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
private def s39020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 909808493555744788) (lf 57349)) (node (lf 62125695688745) (lf 1134999473395925008) (lf 9003074065242245660740) (lf 62125695688745)) (node (lf 102157552558725185994768402) (lf 9150593962542034059310) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 1062954526426628132) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 117658683621392) (lf 945846087204601892) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 783718697226534936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272597) (lf 9150593966940080570422) (lf 6510272597) (lf 6510272597)) (node (lf 1153058410315284664) (lf 990896933328093234) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1548437) (lf 100066497314868) (lf 7674674290458467172394) (lf 1548437)) (node (lf 1548475) (lf 981902372551442456) (lf 1548475) (lf 1548475)) (node (lf 1843297) (lf 8265105231896812109908) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 945864779774967878) (lf 8658067553) (lf 8658067553))) (node (node (lf 127005338427527) (lf 1008919579315667022) (lf 9002902918560800620594) (lf 127005338427527)) (node (lf 114362498449544) (lf 9150539916047970631720) (lf 114362498449544) (lf 114362498449544)) (node (lf 2040037) (lf 860277698713649172) (lf 2040037) (lf 2040037)) (node (lf 3211569) (lf 6789149491433807593480) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 7231952420594004721684) (lf 4630585349)) (node (lf 133602945163411) (lf 113254932578320) (lf 9003074078436385194076) (lf 133602945163411)) (node (lf 8929206032956583854226) (lf 981886979388424244) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528305913909) (lf 990883183862710310) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1220629) (lf 13086654488) (lf 8117396144929766834212) (lf 1220629)) (node (lf 31339638497305) (lf 927837185984806936) (lf 31339638497305) (lf 31339638497305)) (node (lf 67626206978123) (lf 8855446063959214129210) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366109) (lf 990896933730746424) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269903) (lf 138549404860468) (lf 945857082320945200) (lf 1269903)) (node (lf 35738222010417) (lf 7084333443002902364200) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925349) (lf 9150593984532266614870) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 1062960569982378058) (lf 17248952513) (lf 17248952513))) (node (node (lf 31339370061833) (lf 1080981569252753494) (lf 7453367412465659838520) (lf 31339370061833)) (node (lf 7315628107) (lf 837765192095268910) (lf 7315628107) (lf 7315628107)) (node (lf 16040943787) (lf 1004410478975811604) (lf 16040943787) (lf 16040943787)) (node (lf 3440955) (lf 6936777487219280986120) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355901063) (lf 3408249) (lf 7674728321559367811092) (lf 13355901063)) (node (lf 64324987412501) (lf 927847081589604368) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852433477) (lf 1080977167783411764) (lf 7852433477) (lf 7852433477)) (node (lf 1135043461982863588) (lf 122607492284464) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159239) (lf 136352529055768) (lf 7748569349845961801764) (lf 12282159239)) (node (lf 1116998273120780456) (lf 136347495333912) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1810525) (lf 8855401031261475225664) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 990895278490615868) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1843361) (lf 864793393975787578) (lf 1062957271447273520) (lf 1843361)) (node (lf 614467) (lf 1080956277062271016) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 860268901815189512) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 1062964968028889170) (lf 3408145) (lf 3408145))) (node (node (lf 10994736881380117200906) (lf 1135030264486920288) (lf 8707854095871248138296) (lf 10994736881380117200906)) (node (lf 114912858300615) (lf 7822257252446690033710) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 1062930883168428052) (lf 7584211023) (lf 7584211023)) (node (lf 3260741) (lf 7748479262460251439112) (lf 3260741) (lf 3260741)))) (node (node (node (lf 5301739535) (lf 3539327) (lf 9003001981259928535060) (lf 5301739535)) (node (lf 65424633258023) (lf 1080980466318344208) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 1135026961187029044) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 129755190755376) (lf 16577781975) (lf 16577781975))) (node (node (lf 1794203) (lf 819750800632234030) (lf 1098969576328527910) (lf 1794203)) (node (lf 102816351084699) (lf 1008911876090232856) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853205) (lf 9298113889528636407886) (lf 14832853205) (lf 14832853205)) (node (lf 2105583) (lf 945863686705791044) (lf 2105583) (lf 2105583))) (node (node (lf 10773348927598900822020) (lf 963877535526600768) (lf 1098999263142838320) (lf 10773348927598900822020)) (node (lf 15503843527) (lf 7822284270745919422504) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 891787499385962504) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 6567707497755597504520) (lf 3195173) (lf 3195173))) (node (node (lf 1433647) (lf 123151744958480) (lf 9002956967253887303740) (lf 1433647)) (node (lf 5436465169) (lf 9150512897748741242926) (lf 5436465169) (lf 5436465169)) (node (lf 62129722499121) (lf 882795693293994020) (lf 62129722499121) (lf 62129722499121)) (node (lf 3408207) (lf 7674584206371291693076) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 90119) (lf 3178845) (lf 1062930883168043028) (lf 90119)) (node (lf 35737416572945) (lf 864786790262095888) (lf 7748569370736682729546) (lf 35737416572945)) (node (lf 120410953392339) (lf 9298276001523035996206) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 1098968476817285156) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570256915) (lf 131952334995472) (lf 6789203550022498926628) (lf 5570256915)) (node (lf 31339772813353) (lf 864783491727163416) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510272537) (lf 7600923351756606799930) (lf 6510272537) (lf 6510272537)) (node (lf 8255266907) (lf 1004406083345154104) (lf 8255266907) (lf 8255266907))) (node (node (lf 990895282853200020) (lf 107215269134388) (lf 828760191729549360) (lf 990895282853200020)) (node (lf 16980123837) (lf 1135024762163740696) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 8265123246295321624660) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8658034753) (lf 1062958370959122502) (lf 8658034753) (lf 8658034753))) (node (node (lf 8486322021408760414342) (lf 1135020366734786638) (lf 9002956961756329164850) (lf 8486322021408760414342)) (node (lf 6107521035) (lf 9150548923247225389096) (lf 6107521035) (lf 6107521035)) (node (lf 16712081577) (lf 860280997248581652) (lf 16712081577) (lf 16712081577)) (node (lf 3326259) (lf 765686706665242632) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1105927) (lf 3375473) (lf 7748461254658811691028) (lf 1105927)) (node (lf 1089971177395601554) (lf 123151745187856) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5704933445) (lf 1135009369000722484) (lf 5704933445) (lf 5704933445)) (node (lf 112434676557187077582258228) (lf 105014769352746) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10182981059645284720658) (lf 105564055535640) (lf 7674692301558441803812) (lf 10182981059645284720658)) (node (lf 66524816023593) (lf 1080959575597105176) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825608357357961242) (lf 7822347334334842257472) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 1062972119954849848) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564823) (lf 878304194132918326) (lf 882808885621522480) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 8264925063722461151272) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 9298276023513268551766) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 1099000918181838922) (lf 3187075) (lf 3187075))) (node (node (lf 101716168335497) (lf 1135024766928781398) (lf 8707746009480191049784) (lf 101716168335497)) (node (lf 7315628101) (lf 1080959575597154350) (lf 7315628101) (lf 7315628101)) (node (lf 9224444023324234301610) (lf 909832138022010900) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326269) (lf 7231952413996934955016) (lf 3326269) (lf 3326269)))) (node (node (node (lf 13745036271623) (lf 3187075) (lf 9002893894868871446548) (lf 13745036271623)) (node (lf 31339638464533) (lf 1008911876090232848) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995510293) (lf 1008922871206674484) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982748884) (lf 122608163455024) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1677910037) (lf 92369915904040) (lf 9002956954059747770404) (lf 1677910037)) (node (lf 136352328261800) (lf 1008906378532012056) (lf 136352328261800) (lf 136352328261800)) (node (lf 6241869909) (lf 9298140903429819285568) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345131196) (lf 1098981670956818492) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 319523) (lf 981891933633462330) (lf 1062958370958917680) (lf 319523)) (node (lf 1663171) (lf 7822239234749645635624) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1004392885984198664) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 1099000918718709842) (lf 3178773) (lf 3178773))) (node (node (lf 1053944579064422562) (lf 1135039060579942512) (lf 7674728343549600366652) (lf 1053944579064422562)) (node (lf 131405532717255) (lf 9150422825756193669166) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 1099000914557960212) (lf 16175194347) (lf 16175194347)) (node (lf 3211591) (lf 7674728314962298044424) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13892968591) (lf 92369915805712) (lf 7231871364596804927524) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 1080981565829988368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098995421161226388) (lf 1117024657037197364) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 860288695843356722) (lf 2039929) (lf 2039929))) (node (node (lf 1269909) (lf 954858789453594670) (lf 7674674288259443916838) (lf 1269909)) (node (lf 9224227824150620029082) (lf 954876376337989656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980386013) (lf 9150548944137946316878) (lf 16980386013) (lf 16980386013)) (node (lf 2056431) (lf 990899676537126980) (lf 2056431) (lf 2056431))) (node (node (lf 30239724216359) (lf 1008913531800387648) (lf 7453313365971596410930) (lf 30239724216359)) (node (lf 127008023109831) (lf 8855301938875533361192) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892519) (lf 1004413776705437704) (lf 1892519) (lf 1892519)) (node (lf 3326245) (lf 7674512142180183867400) (lf 3326245) (lf 3326245))) (node (node (lf 91277957943850287122169870) (lf 783718697226534928) (lf 7674737355146901635140) (lf 91277957943850287122169870)) (node (lf 7584096337) (lf 8265096203806836424750) (lf 7584096337) (lf 7584096337)) (node (lf 13577380161132323012656) (lf 1004411579561197604) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3539279) (lf 9002749779680795328532) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 7231925398996240449556) (lf 1204359)) (node (lf 11216124835161333678120) (lf 981880382318559248) (lf 8707809069770579001418) (lf 11216124835161333678120)) (node (lf 120410819158163) (lf 963870381587218484) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315699) (lf 860288695038050342) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 138546786885648) (lf 8117369123332002562084) (lf 12013707411)) (node (lf 35737953558553) (lf 1008898681950502936) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120868889) (lf 8265006138411358617658) (lf 8120868889) (lf 8120868889)) (node (lf 16980599003) (lf 1004411580903374904) (lf 16980599003) (lf 16980599003))) (node (node (lf 221199) (lf 117660831105076) (lf 990889780730806320) (lf 221199)) (node (lf 516155) (lf 1117015860944044056) (lf 516155) (lf 516155)) (node (lf 1153045214564843680) (lf 9298167936022699835476) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17249050873) (lf 936859779543466058) (lf 17249050873) (lf 17249050873))) (node (node (lf 31338833174565) (lf 1008922875703066708) (lf 7305757431078695960632) (lf 31338833174565)) (node (lf 119860593516738) (lf 9298140890235679752232) (lf 119860593516738) (lf 119860593516738)) (node (lf 1925227) (lf 1004400583371014164) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 846751500763267080) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3506545) (lf 7231970434992514236436) (lf 4765048839)) (node (lf 31339638579237) (lf 864791188308672528) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045651) (lf 981890277923356724) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 882810541734133802) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295408787) (lf 117658683621400) (lf 7674728330355460833316) (lf 14295408787)) (node (lf 94300641405253634983526424) (lf 102258474123288) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 138003542139083) (lf 9150512907644345892928) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792886373586534460) (lf 882808887433527356) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191210140627507527822) (lf 954870335600754742) (lf 945859281344233520) (lf 8191210140627507527822)) (node (lf 141300197728441) (lf 819747494782468136) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 9298239996915272777818) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 1004423677142073424) (lf 3350935) (lf 3350935))) (node (node (lf 12416524453) (lf 1080983770423492698) (lf 8707773031077955321912) (lf 12416524453)) (node (lf 1495254456089575492) (lf 7084369475098456277038) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 139104396091627) (lf 1004417076045676564) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440961) (lf 7748461248061741924360) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 9002920916466635718676) (lf 9740061023700435124228)) (node (lf 64325524299813) (lf 954876376337989648) (lf 64325524299813) (lf 64325524299813)) (node (lf 134705007206611) (lf 981902372551442484) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986896951) (lf 111063492804656) (lf 7986896951) (lf 7986896951))) (node (node (lf 3825410069) (lf 864783498371137576) (lf 765703199339659302) (lf 3825410069)) (node (lf 67624059232307) (lf 864793387331960856) (lf 67624059232307) (lf 67624059232307)) (node (lf 68725987057749) (lf 9150666030031676768320) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872510601273245884) (lf 1004411581708681284) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1368227) (lf 1116994973108994106) (lf 945870276460675120) (lf 1368227)) (node (lf 125358554259650) (lf 9297978760649094119464) (lf 125358554259650) (lf 125358554259650)) (node (lf 1876133) (lf 1004400582565707784) (lf 1876133) (lf 1876133)) (node (lf 3326229) (lf 1098999268176199772) (lf 3326229) (lf 3326229))) (node (node (lf 1548459) (lf 3489857552) (lf 9002893916859104002108) (lf 1548459)) (node (lf 8781650092566125297862) (lf 7896071250339426730030) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 105014366699556) (lf 16040943823) (lf 16040943823)) (node (lf 3342663) (lf 8117504215927661133832) (lf 3342663) (lf 3342663)))) (node (node (node (lf 44533509398537) (lf 10939170832) (lf 7674611236765148987428) (lf 44533509398537)) (node (lf 101717107859607) (lf 1080983764853276688) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839151175) (lf 7822284278442500816950) (lf 5839151175) (lf 5839151175)) (node (lf 13872528070710259515448) (lf 882810542271004722) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1810587) (lf 1008901984982138926) (lf 828755793683021866) (lf 1810587)) (node (lf 35738222026805) (lf 1080977167783411736) (lf 35738222026805) (lf 35738222026805)) (node (lf 794719) (lf 9298140911126400680014) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 1062972120760156228) (lf 2023647) (lf 2023647))) (node (node (lf 88859811120682653817520134) (lf 1116999922857476160) (lf 9002839868166017318962) (lf 88859811120682653817520134)) (node (lf 13356277897) (lf 8265069178910537269288) (lf 13356277897) (lf 13356277897)) (node (lf 16577781927) (lf 1004418174752014344) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 6567779555349635563528) (lf 3309863) (lf 3309863))) (node (node (lf 131403384971407) (lf 864783491727163408) (lf 9002920942854914785348) (lf 131403384971407)) (node (lf 15101206735) (lf 8265105211006091182126) (lf 15101206735) (lf 15101206735)) (node (lf 17248952557) (lf 936838888822538276) (lf 17248952557) (lf 17248952557)) (node (lf 3277139) (lf 9002758786880050085908) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597587) (lf 3490145) (lf 8117369114535909539860) (lf 1597587)) (node (lf 92487031301390908245950482) (lf 1135002771930857488) (lf 9003002014245277368400) (lf 92487031301390908245950482)) (node (lf 133605361344659) (lf 1135007169977434164) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867109) (lf 1004410480183771174) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013756563) (lf 107213658325016) (lf 7231952429390097743908) (lf 12013756563)) (node (lf 66524279136281) (lf 95661001654296) (lf 66524279136281) (lf 66524279136281)) (node (lf 1549304248285167640) (lf 8855392020763685584954) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16846250203) (lf 936853738202202168) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319055) (lf 131952334995508) (lf 882806686598234160) (lf 1319055)) (node (lf 1564859) (lf 1135043453861691416) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 8265123247394833252438) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 990902981514461258) (lf 17249018097) (lf 17249018097))) (node (node (lf 31338833174537) (lf 1135023667417153620) (lf 8117414170323392626744) (lf 31338833174537)) (node (lf 6241787979) (lf 9150666016837537234984) (lf 6241787979) (lf 6241787979)) (node (lf 16846266603) (lf 860290892853379092) (lf 16846266603) (lf 16846266603)) (node (lf 3522871) (lf 990866690986606600) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 7748479269057321205780) (lf 13355786375)) (node (lf 33538661834773) (lf 864793387331960848) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158293) (lf 1135012667535654964) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028053) (lf 1062954526829281322) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5838675991) (lf 123158389325848) (lf 9002893903664964468772) (lf 5838675991)) (node (lf 136902151184567) (lf 117653515960344) (lf 136902151184567) (lf 136902151184567)) (node (lf 8191345281055680184474) (lf 8855392024062220468288) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719085) (lf 945860937725395004) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362346513) (lf 1080971125167358006) (lf 909834881834975280) (lf 4362346513)) (node (lf 1153027620231151776) (lf 954855485616848936) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990819) (lf 9298276037806919712880) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 1099000918584492112) (lf 3260681) (lf 3260681))) (node (node (lf 1400875) (lf 1080987068958376032) (lf 8707800052675719594040) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 9150404811357684154414) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980517101) (lf 990896931314827284) (lf 16980517101) (lf 16980517101)) (node (lf 3547567) (lf 7231970428395444469768) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11275411590) (lf 3383707) (lf 9002947938064399990804) (lf 11275411590)) (node (lf 93091568025198314593337364) (lf 1117005965339246608) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319253) (lf 1135024762163740724) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130775) (lf 115461539381296) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959644179) (lf 1080956280485314600) (lf 882796790993518630) (lf 3959644179)) (node (lf 67623924883483) (lf 927847081589604376) (lf 67623924883483) (lf 67623924883483)) (node (lf 123709890978005) (lf 8043735292514105196622) (lf 123709890978005) (lf 123709890978005)) (node (lf 974959) (lf 936856480001851455) (lf 974959) (lf 974959))) (node (node (lf 10773132748219717271556) (lf 927847087293972544) (lf 990907372917112880) (lf 10773132748219717271556)) (node (lf 12027736546106338197510) (lf 8264979106917989695528) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443547845) (lf 1004406080123928584) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 1099008059235991647) (lf 3473695) (lf 3473695))) (node (node (lf 15906349221) (lf 113254932348944) (lf 9002920938456868274236) (lf 15906349221)) (node (lf 8781650092016033906830) (lf 9150449847353957941294) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 1004403882979688484) (lf 16040714415) (lf 16040714415)) (node (lf 3375437) (lf 6567779561946705330196) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10035389090458612408334) (lf 107215269134352) (lf 882795691481890852) (lf 10035389090458612408334)) (node (lf 135801968320663) (lf 1135030259721961488) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 9298023804341949300790) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249018101) (lf 1004413779524010034) (lf 17249018101) (lf 17249018101))) (node (node (lf 14832378005) (lf 1116988376039227438) (lf 990885382684278826) (lf 14832378005)) (node (lf 1423205656064114740) (lf 1008922871206674456) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1843423) (lf 9150666037728258162766) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 909835989198389318) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 100616656707719) (lf 954876383787122766) (lf 8117414167024857743410) (lf 100616656707719)) (node (lf 1712325) (lf 7896161319033439420456) (lf 1712325) (lf 1712325)) (node (lf 2040039) (lf 1062924286098661384) (lf 2040039) (lf 2040039)) (node (lf 3244331) (lf 7674584199774221926408) (lf 3244331) (lf 3244331))) (node (node (lf 1071961176664227982) (lf 981877083783626768) (lf 8117513256112264724548) (lf 1071961176664227982)) (node (lf 131956429430990) (lf 8265123225404600696878) (lf 131956429430990) (lf 131956429430990)) (node (lf 1990771) (lf 1004418176631062564) (lf 1990771) (lf 1990771)) (node (lf 3211609) (lf 801722100888240148) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 90117) (lf 3473755) (lf 936830091722620948) (lf 90117)) (node (lf 35737416622097) (lf 95661001654288) (lf 8707773038774536716358) (lf 35737416622097)) (node (lf 102158438002440724053245970) (lf 9298167915131978907694) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 1062939679261450276) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 119857706909712) (lf 990882084149395492) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 92362466721816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120885333) (lf 9150666024534118629430) (lf 8120885333) (lf 8120885333)) (node (lf 2056315) (lf 1062954527366152242) (lf 2056315) (lf 2056315))) (node (node (lf 1810581) (lf 102265520603188) (lf 7674692304856976687146) (lf 1810581)) (node (lf 16980091067) (lf 1008923970718318616) (lf 16980091067) (lf 16980091067)) (node (lf 6510321745) (lf 8855401042256591503444) (lf 6510321745) (lf 6510321745)) (node (lf 8658067521) (lf 1004418178912763974) (lf 8658067521) (lf 8658067521))) (node (node (lf 6715398561535624495238) (lf 1080977171206242382) (lf 9002920932959310135346) (lf 6715398561535624495238)) (node (lf 1663051) (lf 9298113868637915480104) (lf 1663051) (lf 1663051)) (node (lf 16711983273) (lf 1004392886789505044) (lf 16711983273) (lf 16711983273)) (node (lf 3162419) (lf 6936723444023752441864) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 7305739396888977145876) (lf 2483200005)) (node (lf 133603213598867) (lf 116553870114832) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206034056095482002) (lf 1008908577555300404) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329169461) (lf 1004423674323501094) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801155093) (lf 100066497314840) (lf 8707691955289546227748) (lf 46732801155093)) (node (lf 66524279119913) (lf 954858784151683096) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398212635) (lf 9298167921729048674362) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366077) (lf 990893079467360312) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564827) (lf 138546787147828) (lf 990893079265738800) (lf 1564827)) (node (lf 70922862567481) (lf 7600842277067709333544) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990885) (lf 9298167937122211463254) (lf 1990885) (lf 1990885)) (node (lf 17248821441) (lf 1062972121162809418) (lf 17248821441) (lf 17248821441))) (node (node (lf 101716168335525) (lf 1080981571400237142) (lf 7674728341350577111096) (lf 101716168335525)) (node (lf 6241787973) (lf 864786790262145070) (lf 6241787973) (lf 6241787973)) (node (lf 16846250187) (lf 891817739512496148) (lf 16846250187) (lf 16846250187)) (node (lf 3522875) (lf 7674647250169005228040) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 7748515297854340235284) (lf 13356032135)) (node (lf 33538930286629) (lf 954868679756480528) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704818709) (lf 1117005965339246644) (lf 5704818709) (lf 5704818709)) (node (lf 1135043461982863572) (lf 105015708942384) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14429642887) (lf 138551552344088) (lf 8117504231320823922724) (lf 14429642887)) (node (lf 136352328261814) (lf 138546787024920) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555817045) (lf 9150548936441364922432) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664395965) (lf 1062954528037240892) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15101075617) (lf 878307492936286266) (lf 1098986069003108400) (lf 15101075617)) (node (lf 680003) (lf 1116985074618105896) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 666607518017028104) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 1062972121699680338) (lf 3457297) (lf 3457297))) (node (node (lf 12550791339) (lf 1117024659922944112) (lf 9003002001051137835064) (lf 12550791339)) (node (lf 131405666967755) (lf 7896044228741662457902) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584210991) (lf 1062972117538930708) (lf 7584210991) (lf 7584210991)) (node (lf 3293509) (lf 8117414143935113560072) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5301985295) (lf 10939293748) (lf 9003074038853966594068) (lf 5301985295)) (node (lf 65424633258007) (lf 1117009263874179088) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269653364932) (lf 1080987063388209204) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781943) (lf 134153237332016) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 837765199141748782) (lf 6936777503711955402790) (lf 12550627475)) (node (lf 138001260109979) (lf 1080969471201902616) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353243) (lf 8043744299713359953998) (lf 16980353243) (lf 16980353243)) (node (lf 2105567) (lf 945863680263340100) (lf 2105567) (lf 2105567))) (node (node (lf 15369314469) (lf 981890282822516800) (lf 1099008059235991600) (lf 15369314469)) (node (lf 13893165191) (lf 7896071247040891846696) (lf 13893165191) (lf 13893165191)) (node (lf 1958119) (lf 1004411577682149384) (lf 1958119) (lf 1958119)) (node (lf 3227941) (lf 6789068426640514777096) (lf 3227941) (lf 3227941))) (node (node (lf 26941189349415) (lf 131948911722512) (lf 8707854098070271393852) (lf 26941189349415)) (node (lf 62128917192783) (lf 9298086850338686091310) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323242064) (lf 1004410480049553444) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3440975) (lf 7748371182666264117268) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 155655) (lf 3244381) (lf 1098959680723877908) (lf 155655)) (node (lf 62126769446953) (lf 927837185984806928) (lf 8117504252211544850506) (lf 62126769446953)) (node (lf 133605092925651) (lf 837769590141796404) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 1099000915631702052) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 131954482479120) (lf 6936777502612443775012) (lf 5570453523)) (node (lf 31339772813337) (lf 927833887449874456) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120885273) (lf 7822284280641524072506) (lf 8120885273) (lf 8120885273)) (node (lf 8255135803) (lf 882810542673657912) (lf 8255135803) (lf 8255135803))) (node (node (lf 270363) (lf 113262784528436) (lf 846774590507466800) (lf 270363)) (node (lf 16980123837) (lf 1117012562409111576) (lf 16980123837) (lf 16980123837)) (node (lf 1013431976714698912) (lf 8855419056655101018196) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8657969249) (lf 1098987173548294214) (lf 8657969249) (lf 8657969249))) (node (node (lf 8486322024707295297670) (lf 1135020368882270286) (lf 9003001997752602951730) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 9298122875837170237480) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974441) (lf 105013292957716) (lf 1974441) (lf 1974441)) (node (lf 3375413) (lf 6789167505832317108232) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1543577607) (lf 3408241) (lf 8117396136133673811988) (lf 1543577607)) (node (lf 1089973376418857106) (lf 131948911951888) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7852433491) (lf 927847081589604404) (lf 7852433491) (lf 7852433491)) (node (lf 112434528969722038816768052) (lf 860285396771553322) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840614172431630340) (lf 107215269134360) (lf 8117414159328276348964) (lf 83418980840614172431630340)) (node (lf 66524816023577) (lf 1116988373152940056) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357895706) (lf 8043708263219759530048) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 1098983324787834936) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826967) (lf 864791194952532022) (lf 891816085010481200) (lf 1826967)) (node (lf 96718788228421268288176160) (lf 8855220874082240544808) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990887) (lf 8855446081551400173658) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 945870277333106768) (lf 3219847) (lf 3219847))) (node (node (lf 12416524455) (lf 1008926174237950042) (lf 9002893914660080746552) (lf 12416524455)) (node (lf 12249124504285802479684) (lf 1116988373152989230) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1941613) (lf 909808494965243924) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 7305739390291907379208) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271621) (lf 3219847) (lf 9002902902068126203924) (lf 13745036271621)) (node (lf 64325255864357) (lf 1080969471201902608) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045589) (lf 1080980466318344244) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 107764957872176) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 107213658423336) (lf 8707854084876131860516) (lf 31337759301641)) (node (lf 1531963) (lf 1080963973643681816) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 8855446067257749012544) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345000124) (lf 1099000917242314812) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 352291) (lf 1008908582051905594) (lf 936859778536783920) (lf 352291)) (node (lf 1728707) (lf 8264961092519480180776) (lf 1728707) (lf 1728707)) (node (lf 1941733) (lf 747672311309844488) (lf 1941733) (lf 1941733)) (node (lf 3195157) (lf 1062970471157170268) (lf 3195157) (lf 3195157))) (node (node (lf 12684976293) (lf 1135043458626453624) (lf 7748515319844572790844) (lf 12684976293)) (node (lf 113813078204559) (lf 9297996778346138517550) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 860278799299035172) (lf 16175194343) (lf 16175194343)) (node (lf 3227975) (lf 9002893888271801679880) (lf 3227975) (lf 3227975)))) (node (node (node (lf 113261375774854) (lf 107213658325008) (lf 7674593222366639472676) (lf 113261375774854)) (node (lf 101717107957927) (lf 1117010363385823248) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 1135039055815114804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8658034805) (lf 1004403883919212594) (lf 8658034805) (lf 8658034805))) (node (node (lf 12684845205) (lf 954870335063883822) (lf 7674692302657953431590) (lf 12684845205)) (node (lf 9224227824150619963546) (lf 963883575726948376) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353237) (lf 9298122896727891165262) (lf 16980353237) (lf 16980353237)) (node (lf 2056415) (lf 1004423676336767044) (lf 2056415) (lf 2056415))) (node (node (lf 56628540203047) (lf 1080969474624847936) (lf 7674674294856513683506) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 9150449844055423057960) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 936823495659749384) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 9002677715489687502856) (lf 3162407) (lf 3162407))) (node (node (lf 91277957943850287122137102) (lf 92362466721808) (lf 7674755369545411149892) (lf 91277957943850287122137102)) (node (lf 6510223377) (lf 8855392014166615818286) (lf 6510223377) (lf 6510223377)) (node (lf 13577380161132188794928) (lf 909832139095752740) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3162451) (lf 747678905225494548) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 7453286327881157722132) (lf 1335431)) (node (lf 1466419) (lf 1008901980485435408) (lf 8707854105766852788298) (lf 1466419)) (node (lf 133604958691475) (lf 1008906378532012084) (lf 133604958691475) (lf 133604958691475)) (node (lf 16309182643) (lf 1004403883113906214) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 138549404860432) (lf 8707664933691781955620) (lf 14161191059)) (node (lf 66524816023607) (lf 1080956277062172696) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967193) (lf 8855301948771138011194) (lf 8120967193) (lf 8120967193)) (node (lf 16980598971) (lf 909832140437930040) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572614215221262) (lf 123156241842228) (lf 1062947375842476080) (lf 86441664369572614215221262)) (node (lf 516151) (lf 1135030259721961496) (lf 516151) (lf 516151)) (node (lf 843877) (lf 9150666041026793046100) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 1004417079669555274) (lf 17249050865) (lf 17249050865))) (node (node (lf 22542605918217) (lf 1008922877850550356) (lf 7453331383668640809016) (lf 22542605918217)) (node (lf 128656686538946) (lf 8855446054063609479208) (lf 128656686538946) (lf 128656686538946)) (node (lf 7315742763) (lf 860288693830090772) (lf 7315742763) (lf 7315742763)) (node (lf 3408183) (lf 882780298319101960) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597689991) (lf 3539313) (lf 7305757411287486660628) (lf 9597689991)) (node (lf 31339638579221) (lf 1080963973643681808) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995624981) (lf 1008911876090232884) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641320661) (lf 882798991828877354) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14228299922) (lf 117660831105048) (lf 7748515306650433257508) (lf 14228299922)) (node (lf 94300641436780481776779288) (lf 105557411659800) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 138003407855819) (lf 9298086860234290741312) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 1004410481660166204) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214797329) (lf 1008906383028650038) (lf 990895278289027120) (lf 2214797329)) (node (lf 869299194305118368) (lf 837761893560385576) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925315) (lf 9150666047623862812768) (lf 1925315) (lf 1925315)) (node (lf 3482023) (lf 1062963868517261392) (lf 3482023) (lf 3482023))) (node (node (lf 11342749833) (lf 1117012567442522202) (lf 9002920936257845018680) (lf 11342749833)) (node (lf 1695823) (lf 7822239238048180518958) (lf 1695823) (lf 1695823)) (node (lf 16175177963) (lf 945860935041040404) (lf 16175177963) (lf 16175177963)) (node (lf 3473729) (lf 8117396129536604045320) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740061028098481635332) (lf 3441021) (lf 7748569341049868779540) (lf 9740061028098481635332)) (node (lf 64325524299797) (lf 963883575726948368) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330785941) (lf 1008923970718318644) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986667575) (lf 122609103093808) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410057) (lf 878307491728326696) (lf 801731996492890150) (lf 3825410057)) (node (lf 33539064422427) (lf 954865381221548056) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389402717) (lf 9298239982621621616704) (lf 8389402717) (lf 8389402717)) (node (lf 1056891) (lf 909834889686761540) (lf 1056891) (lf 1056891))) (node (node (lf 1400995) (lf 1116999922454822970) (lf 990906273405468720) (lf 1400995)) (node (lf 1630279) (lf 7084387486198430908456) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 860288693024784392) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 1098999263142862940) (lf 3424537) (lf 3424537))) (node (node (lf 15906349227) (lf 100059182202896) (lf 7674755365147364638780) (lf 15906349227)) (node (lf 8191291231262545068174) (lf 8043645202929371578414) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943791) (lf 860285396368900132) (lf 16040943791) (lf 16040943791)) (node (lf 3162443) (lf 8707800026287440527368) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10035244966473436872712) (lf 100066497314832) (lf 801730896981262372) (lf 10035244966473436872712)) (node (lf 135802102669479) (lf 1135026961187029008) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986667591) (lf 8265006136212335362102) (lf 7986667591) (lf 7986667591)) (node (lf 16712130805) (lf 882803389875388466) (lf 16712130805) (lf 16712130805))) (node (node (lf 14832607387) (lf 1008913530592428078) (lf 846770192460939306) (lf 14832607387)) (node (lf 68723839311931) (lf 1117005965339246616) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 8855446074954330406990) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 1098986074036666436) (lf 2023615) (lf 2023615))) (node (node (lf 100617059377319) (lf 1135012670153392192) (lf 7231970451485188653106) (lf 100617059377319)) (node (lf 1712327) (lf 8855364989270316662824) (lf 1712327) (lf 1712327)) (node (lf 15503777959) (lf 990896930509520904) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 6789140484234552836104) (lf 3326247) (lf 3326247))) (node (node (lf 855780147877691534) (lf 927833887449874448) (lf 8117504248913009967172) (lf 855780147877691534)) (node (lf 16174948559) (lf 8855401021365870575662) (lf 16174948559) (lf 16174948559)) (node (lf 16175177937) (lf 1004417077119418404) (lf 16175177937) (lf 16175177937)) (node (lf 3293523) (lf 6789167512429386874900) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 106663500726406) (lf 3514795) (lf 8707664924895688933396) (lf 106663500726406)) (node (lf 92487031319405306755432466) (lf 100059182432272) (lf 9003074071839315427408) (lf 92487031319405306755432466)) (node (lf 8929206034056162730178) (lf 864793387331960884) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867093) (lf 909818390569893926) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161240211) (lf 95668450738200) (lf 7305739405685070168100) (lf 14161240211)) (node (lf 35737953542185) (lf 819750793317302296) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549304248956256280) (lf 9298113878533520130106) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16846250171) (lf 1004417078461595704) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564833) (lf 131954482479156) (lf 891813885987192880) (lf 1564833)) (node (lf 1564855) (lf 783718697629237288) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 9150566962934502342742) (lf 942187) (lf 942187)) (node (lf 17249018081) (lf 990902975072010314) (lf 17249018081) (lf 17249018081))) (node (node (lf 31339370061861) (lf 981902379597906006) (lf 8707709980683172020280) (lf 31339370061861)) (node (lf 7315529803) (lf 9298239969427482083368) (lf 7315529803) (lf 7315529803)) (node (lf 15906726091) (lf 1004406080929234964) (lf 15906726091) (lf 15906726091)) (node (lf 3277113) (lf 1062924286098276360) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3342709) (lf 8117414150532183326740) (lf 11208351879)) (node (lf 64325524299827) (lf 1008908577555300368) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241820741) (lf 963883575726948404) (lf 6241820741) (lf 6241820741)) (node (lf 136905641205973) (lf 1098983323848310826) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5838921751) (lf 131952334995480) (lf 7674755351953225105444) (lf 5838921751)) (node (lf 136901614297257) (lf 119852807651352) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029675162) (lf 9150539929242110165056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 945859282216828988) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509830161) (lf 1116999922186387510) (lf 936856480001851440) (lf 6509830161)) (node (lf 1153027620231119008) (lf 963862685005807656) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8929278100447367282850) (lf 105013293342740) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 990907379560972370) (lf 3293449) (lf 3293449))) (node (node (lf 58827831894059) (lf 1117015863829921888) (lf 9002947957855609290808) (lf 58827831894059)) (node (lf 100949364644900102929465358) (lf 9297978763947629002798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 990873288258060308) (lf 16980484325) (lf 16980484325)) (node (lf 3178821) (lf 7305757404690416893960) (lf 3178821) (lf 3178821)))) (node (node (node (lf 5033517067) (lf 3441023) (lf 8117513229723985657876) (lf 5033517067)) (node (lf 1499191) (lf 1135020364117164048) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 1008926169741606964) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130743) (lf 122609640030256) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107389979) (lf 1116999921246863400) (lf 909818389160394790) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 954868679756480536) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218715) (lf 8265096221399022469198) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 936856487451033668) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10773348927599102173218) (lf 927848738507571264) (lf 1062964968028782640) (lf 10773348927599102173218)) (node (lf 12027736550504384708614) (lf 8855274917277769089064) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 882810539452432392) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 1099008066416705644) (lf 3490079) (lf 3490079))) (node (node (lf 1941669) (lf 116553869885456) (lf 8117504244514963456060) (lf 1941669)) (node (lf 1712209) (lf 9298023799943902789678) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 860290893927120932) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391821) (lf 6789140490831622602772) (lf 3391821) (lf 3391821)))) (node (node (node (lf 82209907429036952849072136) (lf 113260637044752) (lf 891802890870849572) (lf 82209907429036952849072136)) (node (lf 7010591510958326464662) (lf 1117024657037197328) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 8855392018564662329398) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283577) (lf 936846585403932722) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1548449) (lf 1116999921649516590) (lf 6936777505910978658346) (lf 1548449)) (node (lf 1423205656265465908) (lf 1080980466318344216) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1827035) (lf 9298239990318203011150) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 1004413780866187334) (lf 2105473) (lf 2105473))) (node (node (lf 127005875314855) (lf 963883583041880142) (lf 9002857882564526833714) (lf 127005875314855)) (node (lf 14027366537) (lf 8043735271623384268840) (lf 14027366537) (lf 14027366537)) (node (lf 16711999657) (lf 1098983321566609416) (lf 16711999657) (lf 16711999657)) (node (lf 3359023) (lf 9002749773083725561864) (lf 3359023) (lf 3359023))) (node (node (lf 8781505959233624260750) (lf 1008898681950502928) (lf 8707809066472044118084) (lf 8781505959233624260750)) (node (lf 1728595) (lf 8855419035764380090414) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 990896932388569124) (lf 7852679251) (lf 7852679251)) (node (lf 3277145) (lf 828743699055116308) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 945837291111579668) (lf 155653)) (node (lf 62126769446959) (lf 819750793317302288) (lf 8117504250012521594950) (lf 62126769446959)) (node (lf 102158438020455122562727954) (lf 9150666020136072118318) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 1062972118612672548) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422740499) (lf 123156241842192) (lf 1062939679261065252) (lf 3422740499)) (node (lf 1515577) (lf 819747494782369816) (lf 1515577) (lf 1515577)) (node (lf 5839167513) (lf 9298239977124063477814) (lf 5839167513) (lf 5839167513)) (node (lf 8389615707) (lf 1099000916571226162) (lf 8389615707) (lf 8389615707))) (node (node (lf 14832607381) (lf 107214866432052) (lf 7674728333653995716650) (lf 14832607381)) (node (lf 16980091067) (lf 1080981565829988376) (lf 16980091067) (lf 16980091067)) (node (lf 106390194929471084095471648) (lf 9150548947436481200212) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034801) (lf 990900782491205702) (lf 8658034801) (lf 8658034801))) (node (node (lf 8486322024707362447522) (lf 1080977173353726030) (lf 7748569357542543196210) (lf 8486322024707362447522)) (node (lf 6107553867) (lf 8265105207707556298792) (lf 6107553867) (lf 6107553867)) (node (lf 1876137) (lf 860278798225293332) (lf 1876137) (lf 1876137)) (node (lf 3227955) (lf 7231871349203642138632) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 7453313349478921994260) (lf 4630683653)) (node (lf 837769598262853778) (lf 117653515960336) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1744981) (lf 1080966172666970164) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389332) (lf 1098983323579875366) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182836929063844724740) (lf 107214597963800) (lf 9002839860469435924516) (lf 10182836929063844724740)) (node (lf 66524279119897) (lf 963865983540641816) (lf 66524279119897) (lf 66524279119897)) (node (lf 67626072629275) (lf 9298239979323086733370) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727329235005) (lf 1062954527768805432) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826971) (lf 138551552344116) (lf 1062950674377408560) (lf 1826971)) (node (lf 96716463925156082222497824) (lf 7822203205952626606120) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876163) (lf 9150666042126304673878) (lf 1876163) (lf 1876163)) (node (lf 9482761497348356702400) (lf 1098989372571549770) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 92919941079177) (lf 1117010366271782998) (lf 7748515317645549535288) (lf 92919941079177)) (node (lf 7315529797) (lf 954858784151732270) (lf 7315529797) (lf 7315529797)) (node (lf 16846250155) (lf 891794096455729172) (lf 16846250155) (lf 16846250155)) (node (lf 3178813) (lf 9002812823478508863496) (lf 3178813) (lf 3178813)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 8117450179329202356244) (lf 7305658333200028598407)) (node (lf 33538930286613) (lf 963875879145439248) (lf 33538930286613) (lf 33538930286613)) (node (lf 7852433429) (lf 1135020364117164084) (lf 7852433429) (lf 7852433429)) (node (lf 1117027414004498644) (lf 105015977410608) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14429905047) (lf 783718705078321192) (lf 8707800041680603316260) (lf 14429905047)) (node (lf 136351858475176) (lf 864791188308672536) (lf 136351858475176) (lf 136351858475176)) (node (lf 6510321755) (lf 9298122889031309770816) (lf 6510321755) (lf 6510321755)) (node (lf 139104127525053) (lf 1062952873400983612) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1335331) (lf 927843788759089210) (lf 936857579513495600) (lf 1335331)) (node (lf 1614019) (lf 1134999473396023336) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1004384089891045384) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 1098993770618060882) (lf 3490065) (lf 3490065))) (node (node (lf 15772016811) (lf 1117024662070427760) (lf 9003074058645175894072) (lf 15772016811)) (node (lf 114912858300559) (lf 8264979110216524578862) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927727) (lf 1098983322371915796) (lf 7449927727) (lf 7449927727)) (node (lf 3342661) (lf 8707709954294892953608) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11745222791) (lf 10938941456) (lf 747687701318516772) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 1135023662652096528) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 990909030104334484) (lf 1117015860944044084) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577650871) (lf 134148203995184) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 864786796906020910) (lf 9002812839971183280166) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 1116998268757737496) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218709) (lf 8265105228598277226574) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105535) (lf 1004418178778546244) (lf 2105535) (lf 2105535))) (node (node (lf 125355601207458) (lf 981891934036115520) (lf 6936804531906789441586) (lf 125355601207458)) (node (lf 15503909063) (lf 8043645199630836695080) (lf 15503909063) (lf 15503909063)) (node (lf 2023655) (lf 909832137216704520) (lf 2023655) (lf 2023655)) (node (lf 3260709) (lf 6936642379230459625480) (lf 3260709) (lf 3260709))) (node (node (lf 25841409253391) (lf 136347495104528) (lf 9003002003250161090620) (lf 25841409253391)) (node (lf 53331750412305) (lf 7896161322331974303790) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510795824) (lf 891817740586237988) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3457359) (lf 8117306064141126238228) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 155659) (lf 3342685) (lf 6789203541226405904404) (lf 155659)) (node (lf 62125695639569) (lf 954858784151683088) (lf 8707800062571324244042) (lf 62125695639569)) (node (lf 118211795902611) (lf 864791188308672564) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880243) (lf 105014500917286) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 136350381572112) (lf 7231925407792333471780) (lf 10134659219)) (node (lf 66524279136309) (lf 954855485616750616) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967253) (lf 7896071256936496496698) (lf 8120967253) (lf 8120967253)) (node (lf 16980599027) (lf 1004410481391730744) (lf 16980599027) (lf 16980599027))) (node (node (lf 270351) (lf 116561319460916) (lf 882803388063301680) (lf 270351)) (node (lf 2072765) (lf 1135026961187029016) (lf 2072765) (lf 2072765)) (node (lf 1153045214564941984) (lf 8855446078252865290324) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969217) (lf 1098987168514957382) (lf 8657969217) (lf 8657969217))) (node (node (lf 1384489) (lf 963886881576763476) (lf 9003074055346641010738) (lf 1384489)) (node (lf 129207314800843) (lf 8265123222106065813544) (lf 129207314800843) (lf 129207314800843)) (node (lf 2039977) (lf 122605479002132) (lf 2039977) (lf 2039977)) (node (lf 3391797) (lf 801715503818473480) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 8707691946493453205524) (lf 2617319431)) (node (lf 8929061901273685835922) (lf 136347495333904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5704933397) (lf 954868679756480564) (lf 5704933397) (lf 5704933397)) (node (lf 112434676543674628493180980) (lf 860288695306485802) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10182981059645083369476) (lf 113262784528408) (lf 9002857874867945439268) (lf 10182981059645083369476)) (node (lf 66524279021593) (lf 1135002771930857496) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825607806998102042) (lf 8265069192104676802624) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672658288700) (lf 1099000916973879352) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564815) (lf 878307492667850806) (lf 909830483788398640) (lf 1564815)) (node (lf 96718788228421268019740704) (lf 9150368779262130241576) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892547) (lf 9150593986731289870426) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 1004418179583852624) (lf 3285391) (lf 3285391))) (node (node (lf 11342766217) (lf 1008926176385433690) (lf 7674755362948341383224) (lf 11342766217)) (node (lf 1495245659191197764) (lf 1135002771930906670) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 8389533805) (lf 1004413777510744084) (lf 8389533805) (lf 8389533805)) (node (lf 3375425) (lf 7453313342881852227592) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541666230281) (lf 3375485) (lf 7674755343157132083220) (lf 22541666230281)) (node (lf 64325255864341) (lf 1116998268757737488) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 1117009263874179124) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 122608700391472) (lf 8121147479) (lf 8121147479))) (node (node (lf 31337759285257) (lf 819747502097350696) (lf 9003001990056021557284) (lf 31337759285257)) (node (lf 33539064487979) (lf 1116992771199516696) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369947) (lf 9150593972437638709312) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513899808129212) (lf 891820491177246788) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 417827) (lf 1008913531397734458) (lf 990902974870536240) (lf 417827)) (node (lf 1613893) (lf 8855256902879259574312) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 105012487651336) (lf 2007269) (lf 2007269)) (node (lf 3277077) (lf 1062970465587028060) (lf 3277077) (lf 3277077))) (node (node (lf 1400997) (lf 92361661284368) (lf 8117450201319434911804) (lf 1400997)) (node (lf 131405532717199) (lf 7600923345159537033262) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 1004393987374891044) (lf 16175194319) (lf 16175194319)) (node (lf 3260743) (lf 8117477194329896861704) (lf 3260743) (lf 3260743)))) (node (node (node (lf 26939175854089) (lf 95668450738192) (lf 765702099828031524) (lf 26939175854089)) (node (lf 101717107957911) (lf 1135024762163740688) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653250196) (lf 1135043453861691444) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121131065) (lf 860290894866645042) (lf 8121131065) (lf 8121131065))) (node (node (lf 14832328853) (lf 963865988708352046) (lf 7674728331454972461094) (lf 14832328853)) (node (lf 9224227823600260169882) (lf 981897974504865816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520916) (lf 8265123242996786741326) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056383) (lf 1062957277017636932) (lf 2056383) (lf 2056383))) (node (node (lf 88858040197222780681601030) (lf 1080971125838446656) (lf 8117396152626348228658) (lf 88858040197222780681601030)) (node (lf 14027382981) (lf 9298023796645367906344) (lf 14027382981) (lf 14027382981)) (node (lf 16040911015) (lf 1004417075240370184) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 6125057697579801018376) (lf 3211559) (lf 3211559))) (node (node (lf 96218744414351) (lf 819747494782369808) (lf 7748542345840383574084) (lf 96218744414351)) (node (lf 7583965201) (lf 9150539919346505515054) (lf 7583965201) (lf 7583965201)) (node (lf 16175194349) (lf 1004413778584485924) (lf 16175194349) (lf 16175194349)) (node (lf 3195219) (lf 6789149498030877360148) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 7674647256766074994708) (lf 1597575)) (node (lf 32439284441139) (lf 1080959575597105168) (lf 9003074068540780544074) (lf 32439284441139)) (node (lf 133605361377491) (lf 1080963973643681844) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 1004406082137194534) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 138546787147792) (lf 9002812838871671652388) (lf 12013723795)) (node (lf 31339772715033) (lf 1116985074618007576) (lf 31339772715033) (lf 31339772715033)) (node (lf 1549304248956272724) (lf 9150449853951027707962) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16846315739) (lf 909828286174543928) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319067) (lf 123151745310772) (lf 1098976173398310960) (lf 1319067)) (node (lf 516143) (lf 1117024657037197336) (lf 516143) (lf 516143)) (node (lf 942181) (lf 9298239993616737894484) (lf 942181) (lf 942181)) (node (lf 17249050849) (lf 945866985240674378) (lf 17249050849) (lf 17249050849))) (node (node (lf 31339370061863) (lf 1080980471888609364) (lf 7674692312553558081592) (lf 31339370061863)) (node (lf 128657491845314) (lf 9150593959243499175976) (lf 128657491845314) (lf 128657491845314)) (node (lf 7181262891) (lf 828743701672427540) (lf 7181262891) (lf 7181262891)) (node (lf 3424567) (lf 909801896485978120) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3178869) (lf 7453331363877431509012) (lf 10134560903)) (node (lf 64325255864371) (lf 1116992771199516688) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158341) (lf 1080969471201902644) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576213) (lf 945860936517435434) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 119859854393368) (lf 8117450188125295378468) (lf 1237015)) (node (lf 94300641436780481642561560) (lf 113254932578328) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 120410684874907) (lf 7896161332227578953792) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 1004411581171810364) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4362346521) (lf 1008913531129298998) (lf 1062952873400696880) (lf 4362346521)) (node (lf 1153027620231151800) (lf 864783491727261736) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 9298240000213807661152) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 1062972121565462608) (lf 3178761) (lf 3178761))) (node (node (lf 12416524425) (lf 1135026965952036954) (lf 7748569360841078079544) (lf 12416524425)) (node (lf 44535523139655) (lf 8264961095818015064110) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484331) (lf 945837291984273428) (lf 16980484331) (lf 16980484331)) (node (lf 3506497) (lf 8707691939896383438856) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740061028098951421956) (lf 3506557) (lf 8117504222524730900500) (lf 9740061028098951421956)) (node (lf 64324987297813) (lf 1008919572671741968) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 1080981565829988404) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130803) (lf 114362027737136) (lf 16712130803) (lf 16712130803))) (node (node (lf 84626873552489231146975240) (lf 1008898686447255592) (lf 828753594659766310) (lf 84626873552489231146975240)) (node (lf 32439015923739) (lf 1116994970222805016) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369941) (lf 9298276011418640646208) (lf 8389369941) (lf 8389369941)) (node (lf 1056879) (lf 909834883244310596) (lf 1056879) (lf 1056879))) (node (node (lf 1466531) (lf 1135009371618508858) (lf 1062963868517138480) (lf 1466531)) (node (lf 12027736550504854511682) (lf 7600896320263237877800) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906676933) (lf 828737104602660872) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 1099000919389798492) (lf 3359007) (lf 3359007))) (node (node (lf 1941675) (lf 102258473893904) (lf 8117477222917199183932) (lf 1941675)) (node (lf 8781650092566125297806) (lf 8265006131814288850990) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 1004400584444756004) (lf 16040911055) (lf 16040911055)) (node (lf 3195211) (lf 9002947931467330224136) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10035389081661512728584) (lf 102265520603152) (lf 828752495148138532) (lf 10035389081661512728584)) (node (lf 100617327796375) (lf 1080987063388209168) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 8855301946572114755638) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 1004410480989077554) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319061) (lf 1080959579020197934) (lf 882798990016774186) (lf 1319061)) (node (lf 68723570860085) (lf 1135020364117164056) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 9150593980134220103758) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 1098986069003329604) (lf 1958111) (lf 1958111))) (node (node (lf 96218610196615) (lf 1135014321366990912) (lf 7674692309255023198258) (lf 96218610196615)) (node (lf 14027382921) (lf 9150512894450206359592) (lf 14027382921) (lf 14027382921)) (node (lf 16712081639) (lf 990866691188293640) (lf 16712081639) (lf 16712081639)) (node (lf 3162411) (lf 6936714436824497684488) (lf 3162411) (lf 3162411))) (node (node (lf 1071961176664260774) (lf 954855485616750608) (lf 8707800059272789360708) (lf 1071961176664260774)) (node (lf 132506252353743) (lf 9150548926545760272430) (lf 132506252353743) (lf 132506252353743)) (node (lf 17248952529) (lf 945860936114782244) (lf 17248952529) (lf 17248952529)) (node (lf 3342675) (lf 7674611227969055965204) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1409359877) (lf 3539297) (lf 9002812830075578630164) (lf 1409359877)) (node (lf 102816619585683) (lf 102258474123280) (lf 9003002015344788996178) (lf 102816619585683)) (node (lf 8043744303020015894674) (lf 927843783054671924) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867061) (lf 945860936248999974) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161436819) (lf 107214061027352) (lf 7453313358275015016484) (lf 14161436819)) (node (lf 35737953542169) (lf 837765192095219736) (lf 35737953542169) (lf 35737953542169)) (node (lf 1794139) (lf 9150566947541339553850) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 945860937456959544) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826977) (lf 136350381572148) (lf 909828284765110320) (lf 1826977)) (node (lf 1564847) (lf 6715398561528040243240) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 9298140915524447191126) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 1004423676739420234) (lf 17249018049) (lf 17249018049))) (node (node (lf 26940786647049) (lf 1008923975214694486) (lf 9002857885863061717048) (lf 26940786647049)) (node (lf 6241738821) (lf 9298275998224501112872) (lf 6241738821) (lf 6241738821)) (node (lf 15906726059) (lf 882810540257738772) (lf 15906726059) (lf 15906726059)) (node (lf 3359035) (lf 1098953083654111240) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 8707709960891962720276) (lf 13355835527)) (node (lf 29140480991253) (lf 1080966172666970128) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852499029) (lf 981897974504865844) (lf 7852499029) (lf 7852499029)) (node (lf 139104664461525) (lf 105015306240048) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159251) (lf 131954482479128) (lf 8117477209723059650596) (lf 12282159251)) (node (lf 136902151184553) (lf 123151745187864) (lf 136902151184553) (lf 136902151184553)) (node (lf 9224371956933029609626) (lf 9298113881832055013440) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 1004418178241675324) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6510092321) (lf 1135007172595253302) (lf 945863679390810160) (lf 6510092321)) (node (lf 565315) (lf 981877083783725096) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 122606552866852) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 990907373118521426) (lf 3326217) (lf 3326217))) (node (node (lf 10994736881380318601250) (lf 1117015865977405536) (lf 8117513249515194957880) (lf 10994736881380318601250)) (node (lf 100949364644900102929432590) (lf 7084387489496965791790) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399416036) (lf 1004423673115541524) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3195205) (lf 7453331357280361742344) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1171471) (lf 3473791) (lf 8707809040083765051412) (lf 1171471)) (node (lf 31339772796967) (lf 963886874261880848) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 1080983764853276724) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 120959097602096) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269907) (lf 1134999476013858856) (lf 936839987327270950) (lf 1269907)) (node (lf 94905178124558541550665754) (lf 963875879145439256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305051) (lf 8855392031758801862734) (lf 15101305051) (lf 15101305051)) (node (lf 2105595) (lf 936856481008582724) (lf 2105595) (lf 2105595))) (node (node (lf 10773348921001831055364) (lf 954870336271843392) (lf 1098993765584617520) (lf 10773348921001831055364)) (node (lf 98531217821735768159698950) (lf 9150422822457658785832) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369543845) (lf 882780300131205128) (lf 15369543845) (lf 15369543845)) (node (lf 3522847) (lf 6051198663690790535176) (lf 3522847) (lf 3522847))) (node (node (lf 1941693) (lf 117653515730960) (lf 8707800054874742849596) (lf 1941693)) (node (lf 6510223439) (lf 7822347324439237607470) (lf 6510223439) (lf 6510223439)) (node (lf 1974385) (lf 1004406082002976804) (lf 1974385) (lf 1974385)) (node (lf 3457357) (lf 6936714443421567451156) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10035389090458612408328) (lf 116559171977232) (lf 909817289648767012) (lf 10035389090458612408328)) (node (lf 9076653869361651925158) (lf 1135039055815114768) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 9150539923744552026166) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114361) (lf 1004417078058942514) (lf 16712114361) (lf 16712114361))) (node (node (lf 1810593) (lf 1135002774548742190) (lf 7674647268860702900266) (lf 1810593)) (node (lf 12953559227) (lf 1117009263874179096) (lf 12953559227) (lf 12953559227)) (node (lf 1827031) (lf 9298276019115222040654) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 936857580520210502) (lf 8658067577) (lf 8658067577))) (node (node (lf 100617059360903) (lf 981897979403911246) (lf 7674728338052042227762) (lf 100617059360903)) (node (lf 1613961) (lf 8265096200508301541416) (lf 1613961) (lf 1613961)) (node (lf 1892521) (lf 1098953083654496264) (lf 1892521) (lf 1892521)) (node (lf 3457327) (lf 747672308155727880) (lf 3457327) (lf 3457327))) (node (node (lf 35737416622121) (lf 1080956277062172688) (lf 9002956971651933814852) (lf 35737416622121)) (node (lf 50033618231379) (lf 9150566940944269787182) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679219) (lf 990882084351082532) (lf 7852679219) (lf 7852679219)) (node (lf 3293529) (lf 846758097833033748) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 990873288056373268) (lf 286725)) (node (lf 62125695688721) (lf 837765192095219728) (lf 8707854103567829532742) (lf 62125695688721)) (node (lf 102158438020456222074355730) (lf 9298239972726016966702) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 1098983323445657636) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570224147) (lf 123158389325840) (lf 1098968476816900132) (lf 5570224147)) (node (lf 35737953558581) (lf 837761893560287256) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120967255) (lf 9298276005921082507318) (lf 8120967255) (lf 8120967255)) (node (lf 8389615675) (lf 860290895269298232) (lf 8389615675) (lf 8389615675))) (node (node (lf 1810621) (lf 105564055535668) (lf 8117504234619358806058) (lf 1810621)) (node (lf 1581245) (lf 1117010363385823256) (lf 1581245) (lf 1581245)) (node (lf 141302345474257) (lf 9298122900026426048596) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658034785) (lf 1004423676470984774) (lf 8658034785) (lf 8658034785))) (node (node (lf 8486285992611741450374) (lf 1117005970372755534) (lf 9002947954557074407474) (lf 8486285992611741450374)) (node (lf 5302214667) (lf 8855401018067335692328) (lf 5302214667) (lf 5302214667)) (node (lf 2040049) (lf 1004393986301149204) (lf 2040049) (lf 2040049)) (node (lf 3309875) (lf 7674593206973476683784) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 7674674278363839266836) (lf 4630814725)) (node (lf 1089973376620322978) (lf 119852807651344) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6241820755) (lf 1116994970222805044) (lf 6241820755) (lf 6241820755)) (node (lf 112434676557187077582389300) (lf 1099000915765919782) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10182981044251920580612) (lf 107214866432024) (lf 7231970443788607258660) (lf 10182981044251920580612)) (node (lf 35737953443865) (lf 1008901980485435416) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608357357961290) (lf 9298276008120105762874) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68726792364093) (lf 1062950674377728056) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237135) (lf 837769597188259894) (lf 1098979471933243440) (lf 1237135)) (node (lf 96718788228421268288241712) (lf 7895990182247599030312) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876131) (lf 9298239994716249522262) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 1098989367538212938) (lf 3162371) (lf 3162371))) (node (node (lf 11342766245) (lf 1117010368419266646) (lf 8117450199120411656248) (lf 11342766245)) (node (lf 7315628113) (lf 1008901980485484590) (lf 7315628113) (lf 7315628113)) (node (lf 15772246187) (lf 1004411578487455764) (lf 15772246187) (lf 15772246187)) (node (lf 3277117) (lf 6936804508817045258248) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1122313) (lf 3539321) (lf 8707745989688981749780) (lf 1122313)) (node (lf 64325524332597) (lf 981890277923356688) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045637) (lf 963886874261880884) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135041812513980628) (lf 103360468844592) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 963870385950048390) (lf 878297596123529256) (lf 9002947946860493013028) (lf 963870385950048390)) (node (lf 1116998273120780456) (lf 954863182198259736) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725987057755) (lf 9150566950839874437184) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 1098983325056270396) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 303139) (lf 954870335869190202) (lf 990900775847247920) (lf 303139)) (node (lf 1630403) (lf 7084369471799921393704) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 860277697908342792) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 1098993765584724050) (lf 3522833) (lf 3522833))) (node (node (lf 15772115115) (lf 1135039058432458864) (lf 7453367414664683094076) (lf 15772115115)) (node (lf 114912858267791) (lf 8855274920576303972398) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 1098959680724262932) (lf 7449731119) (lf 7449731119)) (node (lf 3162439) (lf 9002857859474782650376) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13892706439) (lf 13086425104) (lf 6789149506826970382372) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 1008923970718318608) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364884) (lf 1135030259721961524) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9150697582724241866934) (lf 134155384815664) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698373275) (lf 878307492130979886) (lf 6936804525309719674918) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 1135012667535654936) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305045) (lf 8855401038958056620110) (lf 15101305045) (lf 15101305045)) (node (lf 2056439) (lf 990899682979577924) (lf 2056439) (lf 2056439))) (node (node (lf 1368103) (lf 1008911880586788928) (lf 7231952437086679138354) (lf 1368103)) (node (lf 14430036103) (lf 8265006128515753967656) (lf 14430036103) (lf 14430036103)) (node (lf 1892551) (lf 909801897895477256) (lf 1892551) (lf 1892551)) (node (lf 3309861) (lf 7231790284410349322248) (lf 3309861) (lf 3309861))) (node (node (lf 61026049810471) (lf 138546786795536) (lf 7453376426261984362564) (lf 61026049810471)) (node (lf 62127843434513) (lf 8043735274921919152174) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991998988336) (lf 891802892548751396) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3490127) (lf 8707601874500905631764) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 6936777493816350752788) (lf 77978150488493595035746308)) (node (lf 62126769446929) (lf 963865983540641808) (lf 9002947967751213940810) (lf 62126769446929)) (node (lf 133605361361107) (lf 954863182198259764) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315731) (lf 860285396503117862) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 136352529055760) (lf 7674647265562168016932) (lf 10403094675)) (node (lf 35737953558569) (lf 963862685005709336) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510256153) (lf 8043645209526441345082) (lf 6510256153) (lf 6510256153)) (node (lf 16980599019) (lf 891817741928415288) (lf 16980599019) (lf 16980599019))) (node (node (lf 221207) (lf 117658683621428) (lf 936846584397054000) (lf 221207)) (node (lf 532543) (lf 1080987063388209176) (lf 532543) (lf 532543)) (node (lf 9445746397716005126304) (lf 9150593983432754987092) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8657838145) (lf 1099000917913403462) (lf 8657838145) (lf 8657838145))) (node (node (lf 26940786663461) (lf 981901280086278228) (lf 7231970454783723536440) (lf 26940786663461)) (node (lf 1053962173398212802) (lf 8855419032465845207080) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117024664420122792) (lf 860285395295158292) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3424565) (lf 828737101985349640) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 9002839851673342902292) (lf 4764803079)) (node (lf 33538930286643) (lf 138546787024912) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995625029) (lf 963875879145439284) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187076642734132) (lf 860290894329774122) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10182981059645284720644) (lf 116561319460888) (lf 7453367401470543560740) (lf 10182981059645284720644)) (node (lf 94298575369917379513745432) (lf 100059182432280) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 121510733439179) (lf 8855365002464456196160) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 882810542942093372) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826959) (lf 927841589735833654) (lf 936852081955274800) (lf 1826959)) (node (lf 106115557171361) (lf 9297942731852075089960) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892515) (lf 9150666044325327929434) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 990906273606893648) (lf 3293443) (lf 3293443))) (node (node (lf 101716168319113) (lf 1080983768276009050) (lf 8117477220718175928376) (lf 101716168319113)) (node (lf 1495254456089575498) (lf 6863008546213539004462) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 13429788193594314408036) (lf 936830092729516052) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408193) (lf 7674674271766769500168) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9739988966106397196292) (lf 3391869) (lf 7748542319452104507412) (lf 9739988966106397196292)) (node (lf 33538661720085) (lf 1135012667535654928) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330785989) (lf 1135023662652096564) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147447) (lf 108858027065392) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677893641) (lf 837761900606865448) (lf 9003074047650059616292) (lf 1677893641)) (node (lf 33539064487963) (lf 1135007169977434136) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510321749) (lf 9298167925027583557696) (lf 6510321749) (lf 6510321749)) (node (lf 9335178535360133824700) (lf 891820484734795844) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351843) (lf 1080966176089964602) (lf 1062960569982206000) (lf 1351843)) (node (lf 11953940565910645915652) (lf 9150404808059149271080) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876165) (lf 860285394489851912) (lf 1876165) (lf 1876165)) (node (lf 3293461) (lf 1062972122370768988) (lf 3293461) (lf 3293461))) (node (node (lf 15906201765) (lf 95660598820880) (lf 8707746011679214305340) (lf 15906201765)) (node (lf 131405532684431) (lf 7822284274044454305838) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 860280998322323492) (lf 16175194287) (lf 16175194287)) (node (lf 3293511) (lf 7748569334452799012872) (lf 3293511) (lf 3293511)))) (node (node (node (lf 26940249612297) (lf 107214061027344) (lf 6789167521225479897124) (lf 26940249612297)) (node (lf 135802102669491) (lf 1008926169741606928) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761367) (lf 9297996782744185028662) (lf 1761367) (lf 1761367)) (node (lf 8658034745) (lf 1004406082942500914) (lf 8658034745) (lf 8658034745))) (node (node (lf 1548443) (lf 981880387217866798) (lf 9002947947960004640806) (lf 1548443)) (node (lf 1548349) (lf 1008919572671741976) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 9150566958536455831630) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 1062957271447494724) (lf 2023663) (lf 2023663))) (node (node (lf 88859811084653856798556166) (lf 1116998271643877440) (lf 8707691962986127622194) (lf 88859811084653856798556166)) (node (lf 1630405) (lf 7822347321140702724136) (lf 1630405) (lf 1630405)) (node (lf 16577781959) (lf 945830694914506760) (lf 16577781959) (lf 16577781959)) (node (lf 3227943) (lf 738665108900970504) (lf 3227943) (lf 3227943))) (node (node (lf 131403384971431) (lf 837761893560287248) (lf 8707773037675025088580) (lf 131403384971431)) (node (lf 62128917192721) (lf 9298113871936450363438) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194321) (lf 936853736860024868) (lf 16175194321) (lf 16175194321)) (node (lf 3227987) (lf 6936723450620822208532) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1335443) (lf 3473761) (lf 7748434233061047418900) (lf 1335443)) (node (lf 63225878470707) (lf 1116988373152940048) (lf 8707854109065387671632) (lf 63225878470707)) (node (lf 133605092909203) (lf 1116992771199516724) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 882796792805621798) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 92369915805720) (lf 6936804524210208047140) (lf 14161207443)) (node (lf 66524279136297) (lf 1134999473395925016) (lf 66524279136297) (lf 66524279136297)) (node (lf 1549291054145634328) (lf 9298023806540972556346) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16846315707) (lf 1004413779926663224) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319063) (lf 123158389325876) (lf 846777889042399280) (lf 1319063)) (node (lf 1581247) (lf 1135039055815114776) (lf 1581247) (lf 1581247)) (node (lf 827427) (lf 9298276022413756923988) (lf 827427) (lf 827427)) (node (lf 17249050817) (lf 1004418179181199434) (lf 17249050817) (lf 17249050817))) (node (node (lf 26940786663433) (lf 1117009268907638868) (lf 7748479288848530505784) (lf 26940786663433)) (node (lf 5436432453) (lf 9298167911833444024360) (lf 5436432453) (lf 5436432453)) (node (lf 16040960235) (lf 1004403881905946644) (lf 16040960235) (lf 16040960235)) (node (lf 3506487) (lf 936823494652854280) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 7674692292762348781588) (lf 11208302727)) (node (lf 33538661834789) (lf 1135007169977434128) (lf 33538661834789) (lf 33538661834789)) (node (lf 46734814781461) (lf 1116998268757737524) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028069) (lf 990896932791222314) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691192343) (lf 123156241842200) (lf 8707745998485074772004) (lf 3691192343)) (node (lf 106115288719529) (lf 116553870114840) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675210) (lf 8265096213702441074752) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180253) (lf 936852082962071612) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6509830169) (lf 1080963977066709046) (lf 1098981670956531760) (lf 6509830169)) (node (lf 9445602264933595545760) (lf 927833887449972776) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990851) (lf 9298276029010826690656) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 1098992666073096272) (lf 3211529) (lf 3211529))) (node (node (lf 828755251310133384) (lf 1080987066810892384) (lf 8117504242315940200504) (lf 828755251310133384)) (node (lf 100949364644900102929465414) (lf 8855256906177794457646) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177957) (lf 1004418175557320724) (lf 16175177957) (lf 16175177957)) (node (lf 3522881) (lf 9002839845076273135624) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11342520455) (lf 3359103) (lf 8707800032884510294036) (lf 11342520455)) (node (lf 93091568025198314593337380) (lf 1080977167783411728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112149942421) (lf 1117010363385823284) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 122609505796144) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 1008913530189774888) (lf 846767993437683750) (lf 1269787)) (node (lf 67623924949035) (lf 1135009369000722456) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839492374438441861204) (lf 7896161339924160348238) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007727) (lf 1004413780731969604) (lf 1007727) (lf 1007727))) (node (node (lf 1351717) (lf 1135014320964337722) (lf 1098992666072973360) (lf 1351717)) (node (lf 12027664488512300269574) (lf 7822257249148155150376) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906676901) (lf 1004403881100640264) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 1099008064269221996) (lf 3440927) (lf 3440927))) (node (node (lf 1548453) (lf 105557411430416) (lf 8707773033276978577468) (lf 1548453)) (node (lf 8781650092566125265038) (lf 8855301942174068244526) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911023) (lf 860288694903832612) (lf 16040911023) (lf 16040911023)) (node (lf 3244363) (lf 738671705970737172) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10035389090457605750792) (lf 105564055535632) (lf 846766893926055972) (lf 10035389090457605750792)) (node (lf 135801968418983) (lf 1117015860944044048) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 9150449851752004452406) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130745) (lf 1004411580500721714) (lf 16712130745) (lf 16712130745))) (node (node (lf 12684894357) (lf 1080971124630487086) (lf 936842186350526506) (lf 12684894357)) (node (lf 68723839311925) (lf 963886874261880856) (lf 68723839311925) (lf 68723839311925)) (node (lf 778319) (lf 9298167932724164952142) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 1099000917779185732) (lf 1958079) (lf 1958079))) (node (node (lf 127005338443943) (lf 954876381639639118) (lf 7748479285549995622450) (lf 127005338443943)) (node (lf 1630345) (lf 9298086847040151207976) (lf 1630345) (lf 1630345)) (node (lf 1974503) (lf 1004423672310235144) (lf 1974503) (lf 1974503)) (node (lf 3195179) (lf 7231862342004387381256) (lf 3195179) (lf 3195179))) (node (node (lf 1071961176664260750) (lf 963862685005709328) (lf 9002947964452679057476) (lf 1071961176664260750)) (node (lf 16175079633) (lf 9298122879135705120814) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011731837136) (lf 945846088077295652) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3178841) (lf 9002776801278559600660) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 2483101701) (lf 3162467) (lf 6936804515414115024916) (lf 2483101701)) (node (lf 133603213631667) (lf 105557411659792) (lf 9003074072938827055186) (lf 133603213631667)) (node (lf 8929188018558074372242) (lf 954865381221548084) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306044981) (lf 1004418176765280294) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 7748434236364146507923) (lf 10939170840) (lf 7674674287159932289060) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 864786790262095896) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398278219) (lf 9298140900131284402234) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 1004418177973239864) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 136352529055796) (lf 936849882931986480) (lf 1269911)) (node (lf 1581121) (lf 6862972514117985091624) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 8855446079352376918102) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 1062960575552520266) (lf 17248952545) (lf 17248952545))) (node (node (lf 31338833158153) (lf 1008923977362178134) (lf 7305793459875714990136) (lf 31338833158153)) (node (lf 7315480645) (lf 819750793317351470) (lf 7315480645) (lf 7315480645)) (node (lf 16040943819) (lf 882786897200971796) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 6789203534629336137736) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 9002857866071852417044) (lf 11208417415)) (node (lf 64324987412517) (lf 1135009369000722448) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820693) (lf 1008919572671742004) (lf 6241820693) (lf 6241820693)) (node (lf 9298276040563618513108) (lf 97862910623792) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429642899) (lf 136350381572120) (lf 8707773020082839044132) (lf 14429642899)) (node (lf 105565532897448) (lf 131948911951896) (lf 105565532897448) (lf 105565532897448)) (node (lf 9224371956382669815962) (lf 8265105220901695832128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527069) (lf 990896933999181884) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1581217) (lf 1135014320695902262) (lf 990899676335603760) (lf 1581217)) (node (lf 581699) (lf 1008898681950601256) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 105015977697340) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 1004423677276291154) (lf 3375377) (lf 3375377))) (node (node (lf 10994736874783047434250) (lf 1135030262339436640) (lf 9002956965054864048184) (lf 10994736874783047434250)) (node (lf 100949364644899552838074382) (lf 7600896323561772761134) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 1062954525352886292) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 7674692286165279014920) (lf 3227973) (lf 3227973)))) (node (node (node (lf 3154255887) (lf 3506559) (lf 9002956945263654748180) (lf 3154255887)) (node (lf 30239992635415) (lf 1008922871206674448) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206549) (lf 1117012562409111604) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880247) (lf 122610311200816) (lf 16577880247) (lf 16577880247))) (node (node (lf 1532059) (lf 95668450787374) (lf 1062940778772693030) (lf 1532059)) (node (lf 103916399648939) (lf 981890277923356696) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766869) (lf 9150539936938691559502) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105591) (lf 1004417079266902084) (lf 2105591) (lf 2105591))) (node (node (lf 88255274414891845003001860) (lf 963875884313002048) (lf 1062970465587003440) (lf 88255274414891845003001860)) (node (lf 14430101703) (lf 7600923341861002149928) (lf 14430101703) (lf 14430101703)) (node (lf 1892455) (lf 1004410478170505224) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 666607514862911496) (lf 3178789) (lf 3178789))) (node (node (lf 129754989936804) (lf 119852807421968) (lf 9002947960054632546364) (lf 129754989936804)) (node (lf 7583965263) (lf 8265069182209072152622) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946225) (lf 882810541331480612) (lf 62129856946225) (lf 62129856946225)) (node (lf 3359055) (lf 7231862348601457147924) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1204243) (lf 116561319460880) (lf 936838887815643172) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1135043453861691408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 8265105215404137693238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018041) (lf 1004418177570586674) (lf 17249018041) (lf 17249018041))) (node (node (lf 14832607393) (lf 1135014320159031342) (lf 9002812842170206535722) (lf 14832607393)) (node (lf 12953559227) (lf 1135023662652096536) (lf 12953559227) (lf 12953559227)) (node (lf 1827023) (lf 8043744303011894837332) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 1004417079401119814) (lf 8658067569) (lf 8658067569))) (node (node (lf 127005875364007) (lf 1008919577168183374) (lf 9002893911361545863218) (lf 127005875364007)) (node (lf 1712265) (lf 8855392010868080934952) (lf 1712265) (lf 1712265)) (node (lf 1974501) (lf 1099000913752653832) (lf 1974501) (lf 1974501)) (node (lf 3506479) (lf 6567788562548890320904) (lf 3506479) (lf 3506479))) (node (node (lf 26941189333009) (lf 1116985074618007568) (lf 9003002007648207601732) (lf 26941189333009)) (node (lf 102158438020456222141603906) (lf 8855446057362144362542) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332403) (lf 1004423674189283364) (lf 8255332403) (lf 8255332403)) (node (lf 3359067) (lf 882786895388868628) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p39020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdaa9b2c06500350d3e19e834ea6c710ac222844120854d8634884e30d95107e1a5841ea6bf10e48fc535d81b61a2c1fe84a8a6b71a4c1735359892212342418b02a6af172c2e4853a908721144215355a6aa4d5c544829315094d5e1558299168d4d56156829705522b129a9c5690b1d4d46824842d23f94d3e83091ff086e48729a0c33d004a02ac983834e883f184c20f533fa6824cfa9a6c34b068a11a29a5c7130b721b229a4c4fd0cc20d9423e5347a07e478421b91d0a2bb450c805843722b9107e04e841e91b7236c460804d111d4d161a485a70a750ba618c82e8a68700dc02c5341a6820a9c1488b4ea6832dac14a8c76a67f2b3454a828f15c94cf60498420a677005402c53398022016299bc03703114cd627d84fd08354cce2b8856d0df14cc60e182e68433053410c532f840e2f62996c34b0126107a995c69305d14a5e3899296a6530d2c20f473b901e1cea993c1510ad20612954c05f0626170c38583ef25521f4e2f4877b8fa61dea0f5c05f03d50bae18c82eaa64b0c6434982eaa6471bf430e86ac83f30c740fc5321862e04fc199531f83ea4c762eb85d30a75126623884988a230fdc38f851086771c8c19d531b98d2317c97c8c6ca6333fec0678f8ea62f48fc98b9319181a0aac60b531985220a6461b5317a47e2b04557829315654c5637f86aca6270c64302860905cd4c460a5805b03811f0e40787c282cb15740b2530f8ab61902986c0830046095421c926f261749a4055474f901e1d3a984c5530d821902983c7c50ea31eac3a852458ae64912982c3170e46050c19b53038e2e1b32980c81725ff20bc41685e8a5fb1c8c0a18338a5f7170c18a820700be07a297cc6ff0d0a16b426686af0bce213c428882aa5ef0c2c38b8338a5eb1c0c19452f389e21c2c1f78504a5e31b4401d801aa5df14fc976c01f24f94bae0eb9128a5d31dd43af52e78bfa111404080ab04321e0c3a452e58d1a1c4437c52d58e464b52971c0d3019e4082970c6770cfe1be296fc0cf088a02aa96ec05b037d4b6e0e28394a47b17f422280810c5a48f410d478390921e0a96cc0cf1ffd4b5e100820b14114b5627c81430a214b4e96985470a864802969d0b70a7e42e2834c19d032e41a286cd07903264362968d2d123ea151490d52d18a7e15048fb52cf813a108a133c31304cd4b3639b87bca53f0c3c94f52cb868e00f4034836aa59309ac92252c78902122457f52c580364924110827ea58703841c852c189fa492c00d80dd02614afe42c877a9fd7033c7eb81931fd54af62f492bb8fa61f7a346c68f0d1a14ea95cd07f21ba064c7cb418782a2061a922c15124894ade8aa839f22954ad618b871d05720cea959c5a307254ac618b833aa55f153433e858ea55b1a4427186cca557170c10085e8a553170c0b481ea87ab13fc03483d4a54f1a5420784baa54b138c18686cea54713c409e929f0a0a4a863da88199036206294fc13d06594a7692a801aa5371a2c06d82dca5330c6434d92978b921be294ac4f909ce1432949c6390d954a46309809d04514a3e301853b0cae1912946c241089a0204056528b8ac200c41ad528983264a1e0ae928580a24a0e3b0873790961cda940c5cf0bed49fe39487baa4fb051c93dc25102c1209641e8824a4f3094493bc6a30c5949d633280c504fd49ce2f885ed0df149c621c8083015949be2a3825502c149b633280c508f549ae05692698eca1d36413874ca4cf19cc33c86f8a4cb17342fb52638232045c0fc86ef050149862e781f8a4bf1a4425d525d89f2144292cc34924b1496e2b481ab04e200fc0c452598b4e0e4a92bc53b0bb6181437c5255811e0234098523d8f06212441a43d58bb20f520fbc31d03ed48a627f85d907b11b4607480f50262023491446cf8d9e1b74368522982a2006c07480f5245120a60aa923c8ee713fc1ea47318e621dca3e7c80f0f9d1f4e42c88288f8f21243e947298e521f1a3f8c14f02c91f7641787dc8eef0d143bb477590921dd2003c0070006164c0df47c9874244fa396c72d0fe11cae39587c8a4a70dbc8a247778ab211841a841f3863a07ca3b6c76d10961dda3b5c8490ed51e163c28779907a1de2928c13709e20fac0268505249f01f4926c8170e8720bc3a1524b817e030c00d5249818202f400d4339862e0ce2923c69101c212ea922c04303110cae187832aa4870fa438584f300be04ec2828733902e1ccc3a180788c93024411446438c92148c3215241a4820a7c143829b169d49069208c7705122daa920c28d05462d1a91fd23f24820a941468ac4a48348fc63b828b15c948fe14f8287053a2b32583c48f091a1204583523d81221824114523b81c20e5291cc151002a14b40c5415d828e0572919c1510a56087c0c548f7a47223dc9195231a46248ec1178243211d48ee8ba8231215123de47b90ad046245ea91cd239048e08bc1219094a46b48d41238243210d48be37286dd01be0ba247bc2350496422a445c88b12da21e410388e6911748bc47b8203111547661a4834523a247641ce91e4a46748cc91cd239047609448445239a14a08dc8b85237840a083c5035235a0ea09448935233a12e459411f919ca46345ac84f8237232948be102820f10dd48b637286e3245700ec914c03f0261489e102820f142d489637186dd01ce12ea911c13d0651) (q (ReplayFast.packedGroup 6 0x1c7c9e683f725514f3e0a084e90a1d4f360a0925ca7970f6c96a53c981c212f29e3c5c107754f1634284aaa5534aa49e2830d060e1c929e2d2a90df631a45a182ef0e2a1c8c6368c370b5a082c0a08a2d02720fb49e1c32b0f5e1ecc41b882d0bce1b5c2e086af188613041f8850aa7831eac42a53bf8b82310a9dec8310bd14eee073869d09794e961af83d70bd71bbc23e45e58bd61b542f252a998d22d0c17792a918ca0fa49dd8c6d274a0c2c61b813d275a13142678c5f189a13ec923840918ae122456053bb87d24ee638582ef0b5a134c9dc8355026e2b029dcc813102e20dc41686af0dae178a954d3b125514ede386832aa55331a49db82ef02824aa29dbcb43041a28b29dac7450f694ece27e8409248d4ec627493a2a75f1c3c19553ad8e1e0cac950d2a106a94eae03083baa7531edc41953a584164e929d3c44122314e961848c36a747050428653a1870a44e29cfc1f70bb2310a9cec5c10bd14e6e1aa881910614e663ef873ea72f173c0fb53958bb207da8aed36322b94e1e03d93778e8e17a29b9c72d0f8112a634284a8a6d70c1c164535d8d5e20dc409433b862e0cea9aac3eb14594d463978810a67f04fc9585331806600d4098531f8a96163a954d25d0a1a0fc428883db09ba4aa2927c3ef249e4bca98dc11310454c3603c85e70e8f1d1c41952f58a8a4dca973c36f08f94b7e1af847ca5bb018403d52dba0f2151484352d783f249842eb858ea58b15443f852b38b9e07d2954cc4318d2170498d52a3813a184c11546b1906e1ac294bc31b2589490e2629242a52705449c3523d863a4c7a0a6c14d24794a360a692e6a513007c944527d82a24daa93cd36326a1436610692a8a0d341a486c526f803a4b7a931c54724f1488e18792a290c30c649bb485f89e64d72347c68f252d07ae18a81ea90bb0c74998485ba6aa4cfa42cc20d25ad214618792f4909f051c986484b8b2a4b72424c7210bed21161a492da907b046c931482f804649ba40dc54724f9203e1a492b2900b009494645058e224a4a0acc14702b10cb6187832c83d30c540f441bd829606f20e0c14b038106fe0a581be87170d041c5435589e2141219fc33f06a90d6e19f835a84d30c4c1344171829205c20b7c14902dd05b60a4816c84cb0c4c13242db86220b6a0afc14702bd056e0a3815a82c3051c0b0421b829a086a3dcc30f24450ca61878328864f0c3c1934325861e0c92201c34308050d5e19f835686b30cfc1ac435d867e0d721ffc34307fd101e1a1840688030d0c20044ab89e612aa1ddc4f70775129e27984a68eaf1ee43ab47b78f721eda3d1c7b90f451e663dc87988e8f1ee43a341139036044a3f3c81b0fcd1eae40d88048e8b206c3a247a98f561ea23b4c7ab0ed11cf63d5873c8f131eac3c4400f901e003a3fec80f0ff91fce40787f2905b20bc41647e5905e1f923bec82f0ef91e3e422878e906f2144427480190a220023edc8510fb51e7e428879e8f1b21443c6481f90b2207a397c8590e5d1ffe42c87fe8fbf21643ef479d90b21e723c8c8590f21209e41388368ff7209c3fd47a7904e1e9a3cdc8270f35202e41e880a8faf20f43eb47f990961fe23c0c84b0f011476424851c8e4f212439347eb90921faa36dc85d0db5215e43086da9047217c36d482190b61b6a40fc8570db5147640f851c8ebb208c28e475b90421472089c75b02251d663ac81128eaf1d7408947558eae044a397c7550225003e397800e8e4f1c9c007527b828e14fc93d539388ba4e4216ec31105b912b627984ac895313cc25443b989ee0ee21dfc4f7077d0ede27b83b6877b13dc1de4405868610129b4c34526d14d6e18c935aa4bf13ec92f451189f214429a1c1a526850cee0a1833aa66f054499b534582a64d12995c31926554cf61a5933ca59315cc96452f382764bca94fc70f253d4c462ca9310a5870d2496152cf8c264b3a94ac14125294a6e188929aa5170cfc94552a789f64a9a930c31d24c1491e271924683eb0c740fa41fb863a07ea1ecc4ff07b10d461a48350896f13ec25b5391868a0d421c8c34907210e3e1a4838e8c93055432443d389fe0f4a1e8c4ff07a10f5e27f83d684fb0c6c13e428186360a02141c31b0505106e1a5841a85db0c6417642e786320b9a172c31905c906260a88188830b05440c2418b82a2062a112c155044908a60aa822888470d2c211441d869610720c1c151030511fe27e847e88fb13f423e447b89fa11ea13dc31b04f509fe18d827e845b0554116422782aa089a115c155045507260a981c886d70d1c1b5439386920e4a1cac349072910861a5842088ef13f423b447989fa11e219ac31706690cde18b833686670c5c199450d89f2143225fc4fb097d12ee27d84ba897313ec25c44bd89f612f291dc3492475142e27c850a8a1313e4284450f89f2143a9b3c34726cd4cd61a59334a71f156c3f84165829e05929c6c13f25ed49b627e926ca52305549485275863649d292dc15124b54e2e2a686408ea721143a95389a132113485253878ad206229c2c20914594e0e0f9806500b14e062b48186a6ff00941a7537da60e0d3a9bdc54d0b1e4de629586408f2b21143ca537783860b929bac04d1f1d4dce315834f0f8620e29b8c08126814dbe09f8338a6db1d3c41c536b80764d940c353698aaa0d429b3c0430ae6) (ReplayFast.packedGroup 6 0x524638e92b0a91f124c2448d28a91b492c23e529d82a64a72a45c64f053219c2a44c299016e193c1345487891612446805485818a11faa41c09b012e04c2a40c40908ed51f609a947ca8ff0504273850aa8fb0bdc381829d065151eea3d8a7707ba2962a3dc3eb07c233d2a3cc31901be04c2a3bc4dd0a1d2eae03385cd175551d606f82eaa8df51bc69954738bb201a41eb5439817650e2a38d44511ed1e7e3cf87aea75f04f49d7546b8b160f6c9e7946aa8df0f7467c546ba8d629dc1f48a7aa8db037c995546b87d60fb469954698c121912a33c13925f61c3495f87ad0659507606f941c87631c2c09d83b0a8cb01940be81f8a44b1b7491247598eb201e2a31c40908f551862a98640a8bf00b40b8543b8bb250eaa2ec1f3024e0a0aa2dc7230a1951663919294a8af0c1c97e5455905a178aa29c6850d5d514610385e6a89f08fc7ce544d8b5a4f42a25c2fd25f951263f28816a88f085494d544581220892a21c0c508f94f4638093d0a88307e40ba817d058950fe9b281f8a87b0d2c1a484b8a87701a40fc54398ca6099a3abc7570fd14e669cc807aa86f1b74370942b897a50a60908772993b1a1c3428c9ca8370adc95894118dbe1b849fd53ff8b86059c0f553fd824212f29f9c17303ea07cc37793f2a7f705cc0fc93f3824e0a02912c0e727f648929d6c40924d94e560b4828921a94d5617e93fc98d301a49ca4c658dda1b32516c14126a90606516818107da0fac6348c65270b050428852b78d364aa60e382ea98db4cc400d4c5fa6620162626c13d2759310e04880b2986f4adc89d4c278a4214c43224bab86c60f5a5a1c355249a500a48fc801102524769da929e90c314841ca474180c201e2368d3f3069d0ec62e0806126190606a0d8c37145a06041078c69270a2d0a0c0cc370da24aa448f891d225e06046328141279e31b41798c2707622eac43093ff09ba01a462f8c4307220e148a543b18da24f3c636870302824aa4897941128061d043ed940d18d21c7c28784c10206139c8018c4d0c86455c351844d0761060661b94110da24aa448f891d0e1e50a48a984d32856133c2628c6d18d2313462f80e124be4a9c208801b286e4554a0585bb0b6a07545d5853b030248f2a1bd1530b560ea4367845522754f3e38a93cea86b046492e54338e2616e4940541b945a4aa409f83390df65084634938d18da4bf463286d12836081c5d584d30b5a4bcc40988170fb620b41d7838307aa310c2e085e2a8374aa4a108c69271a4bf4632941b18d94ff6a0081c30672045408c93fca8631ba49eb542f82320ce2a16c21d00354ec638a93b0a83b070c992540781ba006a9e1c5c3277f1c2c98083548eb31d0c3ac539f90021f829bbc0dd01620422560c6df0dce1b32368ca2d25521b4456092fd186e083ca034c17870a4752560d2a91582508461b8a2d0da208245a1c58b16852b0663286d1145a4aa4634820f0e1608341038c3716862eac09f9321271a0ce414282b718da1b8460b8ac1016e0fe426985ad00d24bcc0fc8815102e059c3ca882d04d21b642f148458e2a1a4c36646d18da20fdc422486181be21849ff810901224d92422c6d1145a050495492fd186e31a4a08937727861c34a0892a90b5a21149ff8c2705e64f7c89a806103aa4e7a422c05d00d24efc98646d198ca4aa44229421186e1c3c5169411123e50a4a158e5d1cbe0d5491188170e8601e403e940300ba2eac93086d1283950ae95484d3098a31b462f87130b724ab2a14cc370e1e247c48e84c101e203f41aa9223102e1d0c03c940300ba01845d58c43063a13fc0989249262d509e0d3938ea84b0e14a11c5c70775183630686f8a84304fca0fc7210671315e2e381e8908b28b4a089377063a319463492a9123e247462b8c6d271a30dc1fc84ff0bb201a40fc93ff03ee309c42281d50da21b3ca0f84cf098a313462f863d0c6a491c0708691097a4d1420881810035507e3859411249e488ca0ed007019a2b0262bcc6518d2506c516484580d2176426084eb09c64bcc6268c5f108a20441ec87ff06be315aa0dc4d30b5a50669798817282f20b42f25415816e09a2a09c6e103f14ffe06f93fea8234aa409c813b186e4bf4632537798d24aa45d5937725fa30dc3868141145a502c2d693c3a78631b2a07c69b05d54dde63485c3145a017c632870b26ee01e2a06c5ad2817017c2e1930ca813180c322540787ee31a2a02c57f0d19500e02f820300f150060e186dd0dc20bac09093d6a557205c41692aaa7ff070c9fed3d70dd20baa9fdd29105d14d5638f850ea5534aa49aa53f98e064fde19593f58d5e4ee641b87aea6ab31a49aa93b914594f0e38a84e90a194ee663493f5061a4ee40a08c6905de31b437f85ad060e30dc09c93c2a7eb083c1838c36a77331a463283e9061a31b463293b918d14d76385935d25e54fce3b487c48e7f4afc39f53f187ee4a029f7c68b070a12aa9f6d24905014fae03183bca7d30f6c28453e78d3a12fa9f2c5b70a754f8e1f7820f27594eae2e093aaa553162c95453e18406017c9efc32b27bb4ed403c53db8d2e038c11182eca7b30fdc96a53d7838607da9ead3a90bcd4d561f68a2ca5530c349aa92a918ca0c1c61b813d18da2d0c17784d3270a4eb29e9c0db09554d56954935518c9315e42f8c56a7a34d741aa52a9a552))) (q (ReplayFast.packedGroup 6 0x6347498e0d0a92009c6a78d411b46552c0af954f8ece1cecaa6c0d32a65552e11895231b1d353e01385490492057c3b3874f0e76110c06880ab0102020caa280531a9d551618c831b29f208b43048f449c1b0c6c18e9327035a06340d38e931bca351c6c08021019a54cc39c874d2a8a383411995231ba5551604080831ba653e46fa55419df20c6c18e8569031600a4993818d035a069c74995412a8a1514aa58de51a8e360401080cd089a54cc966834eaa97552c06980d11a81552e2a280270496057c3b387c30e76014c6a0844d069d55166ef8d5b1b3a151c125801f019a057c3b3874f109e0294770808129f239c2aa0cef906360c74993818d035a069caa08ddf0206151c6ad801f0496057c3b287a71c963b9c080954b1d5d550618d831d0ad2062c0089327031a06ac0d681a7020655042a2954500420d3c3e287690f52185c18c831b02020574a388ddb1ba237ecaa5c3210d4a0beaaa2c5452a8a351aaa4c0270da31b440ae55478a8a55161259543804e549aaa0c42501653be618d831d264e06ac745831b063a4c9c0d581a71bae009c0c6854902ba1d9c3e1834f1df2040c21d8ea09df30c6c18e9327035606b46a981a71bae009c2a48569031600a40c68d931df21d9c0af823d2a4639a2a9fcf57088e3d2a3aac7950ea954f629485bcaa77154c31f85310b7954e618c831b012208b23bdc20728a21dec0f55537841e081c5e755358b360e4aa6ad4d516614dc62269370aa6700bc0295531804603340cf94aeaa5f14c4320552d8c0e024c22c9328aa5710941a75529802202caa93c6d102bd549601780cd00a5548e18c831b063a089c112852b2a4300440c5551f86320c6c77994e71ce154761868646aa37041c0ef551987660d62a8bc319063a54562d381c89acb153c6b24e998e9e02b26b2cd851aca0de474c551386320c6ca7355118e5a1f32a87c547047e057a74cc31b063a4c9c18d83170356163498b8e98aa1b4a0c029550b8916124c5334a7794d627942448a769e4b13dc03181129e3f274c14989d69e2b014c785c7371e0b1d840ae4ef98e763a3e06780529ae71cd40294d659aca4e42007c00f0ecd35961ed831b063a0c5c78a8ef91aca0e446b9932706fa069c2c581ab0b1a0e4c2cd93171aa63aac7218d931bae3a9406782550bc22afa6b9c6ed0246115422d84ba9acb3be41ed86e502363a3c2878d7307323592749c31b063a39462b98043031535966d4837d1aca394428180cf00e22782747cef907b63c5409486e502360c6c379831d08b6113c92e847b26ce4c9c1be81ab0b1a51ec782866d1d3a354c7498e8f1b2611c406783b515d53c167318f451e4a3c2c6bd807108e20ed45294d739e3236e41ed8f1506fa0dbc6b98f051cba033c1da807113b13be61ed8f1502521bb4372811b02461bcc3bb939308ae143c25d847b26ce0e4477c8f3b1e0a3c6423883b519ca0fa46738f1f0b0e33a278fc31b063a542c0d593269df33be478f550b9ea219b47504f1f874e0e6478f4f158dee04b418d831d07ae0d841b1818a9df30e6409486f308f6048c37684bb0dca046c1ed850f0dee04b4a848f150ee6140c9b38ef908e234642668d2302021b2aa84c59b0729541e0698052aa0b153c9c9550387824962a80c6d102c153fe2578394a9f71564a7d54fd8c0e18faa7dc45b272153e618c831b29ef0274309822ca9eb166c2de54f38a9e4e42a78c8250b5d53be149829129db02ac9b6862aa9d7033455954e9986a080c5d454e78c12089a708c31b062e0b0a6c2ce111b0a0c6ca72c31729c7163416154e18c0e537e2a6864486b700bc1ad54d1804602ac934815ea99b180404584029c2338446c294cb86360c5c712c58d262d387622c8e0f812602ca706c4430155372e37286f30d01361618c831b062e53449628dcb1c1a383c1139291288a532c3048e1d1b0a30345988e25109e0a9ca6654dd82c218aca67c8270ec938369628dcb06360c5ca67831b29a20c5c6068b31063a3832a6dc3190636089c29187f09c1b38345cf54d186360c5c15f94d0a9b317f431554d78c0e4cf2a68d4d1062e3844a6ad4d5051e0a5455954d595060a4459a54d386360c5c15f54d1a9a24b146e554d1a996383c18d8317299f08c4a66c2bf1c2138360fe8e0ca9970c6418d8227288a148c3048d850fe2389412a8dcaa8a3170ca2854c985ee2142a63c3110d0e207aa62c2f30176194c10a828704ce2144a61c7910f5953063868139041e4f7aa5fc15302a207d2a5ec41708fd1836308860ca9771a1c35754b9a04e46ec12a909ea96f008c0ac5243840e490aa5ac6350c7a4c72a11c1f703f207140bb853a991b018ca11474389d6325c2708c8f0d0a139c648870108b6130430b8ad1026e28e41f5949d1022204c40b87ff106e1d0c35485ad192652d41f58137296e32241f9838106be122464654b780c201d4026858b16a552d651c84c1008e01d4088806100be12ac6448bbd07060fcc1ea54b390321eac1aa810b095552c600f819f0a8e092ca57c0532506057aa56c0e70d3a12eaa55c7110c721a02a54c71b0d01529e27394a58e364e8aa51d3b5065952861819324a93f198c141549d8e02131c1aa549b898a0e141ee920aa9330c1c19c522d8dc248b40fc474182760f943a054978ca602ec1345495857a5242a49c549069d) (q (ReplayFast.packedGroup 6 0x36746bd808106823a0a6cecdb9075236fa6bdc425015905ae0a486d108d639c46ce8d412aae08f401181590102109493541498da205ac0a48d7a9b67151c2fe815f043236263c1875e9af711ac7388d9d047a0c746bd8ba503a238c491c8d409af7367421f81071dcd05260b586d108d6052421d8149088636ca0a4c1d1029236240e88e2b047a0cf62a480272a0105266bd81dd1b7e3a0c2a48027047a0cf40a44d7b9af60ea46d9c1071b7135ee2a48027067a041c1a0823d029305840a4875e86830ea4740416b8da211ac0b58e6d1d5e36640138549047a0d043b387c3069e110c6cc47a78d7e085e2a98646829335040a4831906360c746078c1f174a085caa043419a82057c0c78e4482d71b442358d7b1b3a11ac73882371a820c6418e816b1c620b3491c8ba082d7020401182372a2e3b34a918ed31dda164429085310682150c0b0875f0ed21e0c0b5869f0f4d05ae6a08149063a191c77985fd0d461d7410c816b17591e9e01182371a82150c0b087670eca1cec3d38db31c62545c7698e4b031e0e6c76d837306fe38347478d5a9b670b3417c4d81801a086a6bdc3191af636cc6c78237183e0b346c04db38a92009c6d4c24f2a0135ee6bd84431b1d35ee6bd84431b033624a8b8ecd1b520e7c6df4d7b846e0b3418c831b1816350418e8ba104ba078c72183190636302c6a0831d174205a4a728b328f131e243ae47a58f061e926a7c5ab03bd1b462358ddf0da2375c18d831729c60afa491c3c1095e0e42368c6d1124610ec0838dfa9247374c6ed822f1a82097418d8317181a0c846e847878a4214c431f46d19ba6350412e831b0da236046bd8c0f1ba61b446c08d7b12460a14372831b0de60c5c3c38681262d1e1e6a0825d08b237d4300808b01a608646a78d470f0e37bc3f9840308e20dd46f24d7b845e04046ed4d4f88be0e8c6fd49239a82097418d8aae8da3374c6a0825d1ba2034418d831d062e2b1454d820313a5147628c821888d71b446bd851d29f237d46ef831906360c741129445044e01fc6c085f90a6218240e48dcf08d60774700859312460cf46a081490eb615841d28de506e637ba491c4370fe6101424e839f072a37aa235c3190a620c740e48dcf1c0e37d46ef8d81086e35046ed825308d6078c6e8446b86320c7418b8ba517422e8c23582f309d62eb228ecd4106320c6c18e95452a26089ca6d8531039214746e28e3b03ae3b1c73181e30c4e06c47554627863a0c5c1228db28a3b075caa295131a9e0c6c18c82270a620c7411281c91d323a942fc807f0b5635eca7c86ed0dca1b2428e8e311c6a38e4717451d849a35042c9851d0d463abc31381e31c89189e2268025049a0c6c18e8317173e53bc5d1451d9a82052418d831d062e2eb461c8c19124605ac149851d106a189a752c5ab1a821bb4372831d1b12075c3648d991b16091c75c4e99a9b6551474c81b11b253a6618c831b044a089c298831d039201fca6d8d4f0b56544c6bd94f91a821bb43728e991c62075c3648eaf1d4a392a75cc6a303c62eb274cc5ab1a821bb4372831d03ae1b2474c8e591d7238d4752c1e304a61a8c5d64e999c7206c47434e39889a009412992771d3220e26a7d5130da2353caa281db1b7e3d44752824d1a820c6418d831d062e089c298952303ae38e47618ee11cc13d460d894da9e8b1dac0b74ee183c636ce1908ba29af71b446bd85450a7e377c0ed8eec9af71b4418c831b2a961504a738d4f9c0e076c7ab46d184261b442a485472a3d1b46aa28ee10da235046a786691af63d146d9818f2ab13d1612795131d8e07740838f511ead36ce22195429af7009ca7c83190636113412a8d7b02be1d9c3b2874f104e18ac2fc822d00fe02b26bdc255004e35040a4818f2aaa20ba6a7d4f91a9e10dc22695131e89353e01394f906360c5c6a78d7b1b6609540af87670e9e49c498b8e9c9b6735ec013952706320c6c124955a9af754ac6a04d4f86360c5c6d982c11a9e544c013818d036a35ec067815d0ece1d3c0534db386360c5c1608255004e0634a9346d1a9f236cca898dc5086a362c0138d41031e1b426a7c07f1a9d556ea738eaaaab30c6418d94e71cc55556aaa8e58aaa70c6c18b82bf1c853b86aa294f9042635047708d9d0046554caa5955502be555e0c78e4aaaab17ec21c80830ebe1d9c3b287eb0e9e209c20180ab091618aaaa9c2552a3d49de21c85fb24ed5546315954f8916100aaa5c2132a3d551618c831b288955060b581bb0a3954ae0c781911c85548e18c831d03913d461d48f50a50716b4986523983c6392a766c319063a16740e44e9381a202aa706cd5b005e3b326d1c207041e2a7a6c2d283296d359604180aa9a83361418d831d1aca4c9c0d381ad1df255046a08da31c1a009c0108d469c1b0c6c18e8569264e069c7068e070a9a040c18d831d2472054437681231bf60ea41ce8e011bd654242cd84bb0c0e14ea706ce0d048608c4a9181011cd938362a4831b063a4c9c0c6815f0ece1f0c18d831d0ad2062c008952b0165368e6a095411df20c6c18e9327031a06b40d38e931d9a377c6ad8ef3003e20a473882312a9e05626a0d5411df20c6c18e8569031600a4993818d035a069c6a08ddf1ab6367400f80cd0492014c39b876102b1353e04195449a830c6c18e9327035a15a40c580110052) (ReplayFast.packedGroup 6 0x1e047824e0d82ae38347b5823d1f495836370850cac171304a2d5609a6ce4b2c0f956079a662c54b02c4891a49580e6208a2b07ca318ab00d6012c06274414689d2ac070a641528a1aac0328d40c0828b13c9320e6418181182a0a6455f4c8399060a941468aca9907320c1458b14abff27f44f995fd87c627eaafdc2ad15c557e601f81889edb06840ca8f6cabef4a8c14155f595262e642458b86abe72a4c5bf848f172557beaf78b151a26123c69950cb95ca33342478cbaa17f039c17650b789262e62857d0af217e42dc1ce90caabe3010c0c34f7b9c1a3deaaf2c709026a579252bca5707ba29d2af7d5ef161e123457d55ef89261244686556b8c3a55aaaf6ca7514f657ae24989e2abd3124c0c055e78c9e02dc98d476d8eda05ba3b8c7710f9e4a2aaf2d48929860ca2af1c01d1eed42f62ec83f8a16b139c1fc50afa17a42d41d090aea17b0e7c1d490bca8ab515440b55e185562afaaefcb6917320aac54955dd87860e4aaedc5fd0102086aaecc0812b294bc60a892f0aab710e4aad55d3a97e006aa11d31d284551060329440a817081ca0553df82724f7a94bc537252d574632e95d08c4b14fc312527784a649da6d9c23f1b651dee2e1877aaa630924a9843b187ce0ec29f0c13927c10536120814ca51b090494655b98882574aad0c5632b7122ce04c88b2960f4d64583558582765682a33c0232b093c9618a8f24a84b083ca33522d80ca48b2031c06328494fbe06d93eea80704e4a0153e382764f8aaebc721256156d606095b49de710947794e998b9a3a62a5ec65d29795076181941ca8ef0504a3b47b98e1e1ee2a6bc45929ad2eae1f98baaa48f13ec92355978872565aaeac443069d574e2a2834eaba314e429b924b00360d9c23e54438cca510aae7c5630aca1be2a4cc13f2931570e27095c2ab9b193c13355cb8aa206daae4c3012b8f070c75c55c589ba28b2ae1c4092b83038425d55bf8282142aadec249049a3deaaddc6ef0dd218549ab55b98b2e152c29d55b7807a04c2adac17905010efe03185c7077d56ce040926aab6356c411e8255230d56c682c823f202956be0d992c4ab5b35040c9818f1a9922ce09281230c1a08aa458c8b1116614ea4d2c9a5091226eaad5c13d026a2c42ad4d5a907520e7c8ea55a9a39a0e848e34d2189e213d46904b07960e2c4458384851a41096610a8258ab4f41548618255243156962e8853aab471ba43b955a1840e017c1f7873325e5488e3879222ab3f01841f385c10779516e0a1945aab3b1314979559b8b824c02779c42d088a110c77b8ef31dc9566614982911621565e01182552ab556562fe8218ab2709541208dd4ab231fac201558f88e25332ac6c081047a4d02ac5c60708455626106807aab0f1824320526b804649ac0af5307a60e02b2ac2c24902bd560e2ad81a30fe15606ac08dd5049e39baac0c23d04723772aa8ccdd1a1a0f9453052e980020d3a425d3692aa120be0a3882f25d2212aabfc7cf0ecd549600e95249c3313f427f8e18894713f427f84a2aafb15649c8557ba4d23c0aabcc24f1c293a4e041842d1d2555de21c862aa99f533c0af5575989212246234f03804602aa70fc4fd09fe387c9b38f029c2713f427f8e9126ce384a0a5c14b03c6212aab9d5730462090c73755739d1208dc73554af805a52baab8c4f909fa3dc6ab88f71157955c624384931571493e09d924eaadf06340b2556d88a23bca312c6a10c4955ae3108d14a51300b494455698aba4e42ab3c3b52ab93d462298f509c3337349b38de88eaf1d5c1dd44a39c324d9c76844a18946128498d556589fa13fc71393671e1d388e71193671e0d558e3049561812208aa6d4c5491b51521e2499486aabf123c66b555d806215841ac555b8bf64db49385559892633a2aabc339059155563a88804aaa31bac37184f909f613b408386c8aa9f1154779554b8aaa4e4aaa2c4571ea1550634f8640aa5713ec27f85a7071d549e304822aaa4713ec27f8390aa3f2bbca85c3e915e1540636a8354a90b083ca4254ef89fa13ec76d536da6da18b2a72d2b1247d315e0318c56a9c70a0411340a7a60e029a3dec4970ff21ef2a6dc4f909fa13fca6d8a6707ba294aa6dc3eb09f213f427f83e119c9521638685c102720f9c97fd2ff06594c0638583ef26024bca9fbc70d064d4bfe97f87b2a66b04f43878685098e0bdca648f0ba7721ab202acf0b00a94b3e12d82c4a473078c0b745578aae1fc27b8c48b18a53d4627e84fb1dc13bce30393349dc3024c20e4edb86964b3a766c25502bd3b1e2cd838e9d731a7407382ea9d4b1c0c34293f69d330fcc1eb4a77aa1629da71cc74f0fe6553c0554e35806205ba6e7c5691b9d1b1636284669c1b383411f82411eb938367b082551ee1381e16f826b0449380634884b6909f09540a384390bf6020c427882f0ebe1d943f588272aa137ee0a3882e9beb14a40c34def8b4e0e526f5c51b0715379607084ec9bb7038425f4dcf84d606226dfc26b045136e633294849b53009c0b04d9d8a92009c0ae4d7b831e05721a0c4af267905ae013949282931b44235814902d60d046ce8d7b046e08f46cc4d9d8a92009c2128d8f1b5239b21a0c6d102d6052423581dd068135ee212833c8683041c6bd83411b7e08f474143419b3a08f41a04d7b8a92009c0b087670e9e)))) (q (q (ReplayFast.packedGroup 6 0xe6c1d29138a197432cb3b96b0ab3304d445b4c81ab3232041558ac8925b24b4b51505ba0b610d482257238e1a0cb2b8eccbf09162b82b58d71d15c124b6b5882ab12595c860408db2ae3f1c342f3571d891a2b6ab47c0cf203d521e682848915f94d66a4393592d1e2be2b8dc09d08d15c660e180df06020baab7fc4cd2dfd5c5e0498614ae2b0bc46534c81ab323202a37c35507d251bab51d6a311815c4e3c78258ae03134c1aa56338f5a1e74b8096328787167c1e1838e8f470c44327828d042a215c3cc87a32e235734b80c10f05b93c7eb80820f1e3d5c1626e93a2adff1c0c17993ef278252eab6dc48b19895b3e9518db8acf3162cb3c56c7806205c2b3cd6c70dc252646d1932f2d9e59e424892952dfd59e63709499265e59e4b6d56cf8dc25b3ab78c2f72de15b1e3709499265e368cb8286e129325b1ab82d7052d855c3e1fd926cadab16b4a5d4a33adaa28ca617c48b185d5c3626e93c8a327463c8cd839f23255c2e17b82f519295c2644388f3040625a2679c3e119e55c1e08393a2ae0b124494a96fcae07093c82c5537aa6e5bfeb7f8cb8ae033c7c1018c06adff080c5f556db841e081cb6d56fd948629841028a0cadf7165c2de56f998720a3463c56f797b62e8c17a8bbcadeb407c8b2823d212d5bce06f830105d15b36b668a4eade30bd464956ef8b7614eab6bc8370d515b56b6a820f2dad5bb61f48a4a8f1704f4387878a80eb01d41aa56eb854a368ab74c35f28855b9e24596c4adcb027421056e389b61b1ab70d6e12dc6293415289d6adc70a7414f89e4adc3060450f82ab13a15b56b708c749e3f334c1038bda86bb00c41ae4a3394625b545194a35946a3c7c1558299146128d652689e5052228d2b70c20717615b7eb6889d0adbb139c51656db89222f3ab6cc889040a21dab6bc203176d5b561028a04ada75b4c50154e9a9d2083c1038ba2ada728ac1028a1eada3124451156cfa9325b22b66ca19040a29f2b65c5ad17b55b2699796c32d8f124c6d156c5ad925b1c50756c3ad865b12b64d6cb040e080c66056c3ad86083cb6456cb97a2083c5f956c5ad8a29d2b63ca45040a29a2b61cccb04062ffa997d6c3265e33441018c04a65f489c99756c3ad8629ea6d1d6c71b46275c10289cead93081c5ea56c795c6278c1018aa8ad8b284c1028a48ad87489c52656598dde5964ad256c1ad7e30042448bf4ad7f124c5f8c48b17e15af60498462ad774a8cab18464ad730fe41c056b786c60112b5ac1170501590637486ef2c815ace8dd902704a64652b58c92d05262292b51c971052224eab4fc5530b7906a613f81a905055a763848328ad2b461c11b90c6aceb42a48ba823f23bd158e2b185daac0f581cb4a9675161d5a5e2d69220ad2b124c2458d1eac0b5a74b0296952cea5a7ab02d69d2d2e5814b51569dad3a5a54b4f848715ba081455256958926122cb4a569dad2e5a8c244969c8ad715ac1b556af8c1208a2b56c7070e12332ab55c6e903a20ba4b545287803e4a1a942c01f250a0562b54c5a103915a8eb518b14ad4f004c0bc924900895a962d081dead472b941028aaaad43413482b839f20815a7e5878ae1040a2a9a94bd5b5252d5236b29948cad131824b4444df8dd21b8426f86ccad3b2fd41028cc2ad2b5a545f8569b8c9a3042b4cc59f07255a5e6998ccd040a3002b4acd1f040a32fab49c609261d27ce1f583dd13e55a4610a9438ad1f121c57b568d890e22c2b45c46508da181c3205689ac9e11a2b43c2a516695a1609082ecacef124cb3b50bf82a605544b190bf12815a0eb2f892aad0302d4141567f822e09fab3ec299173d59ee2498be8acf31b8494a5677892232dab3ac4871609595e2709656925b22ac14c892cace7124c45556718926219aa2ec15302a20554a2e566f80c659b63f387b4acd73e1c0ce906aacd3045c288566789be4a9a3d2c7a505f1599613f827d0182061ab31c40b08f559861af8476acbf05440aa827cacbb4a8c936565b8ac6163ab2cc35f2c9156962ea95a4a0bb18848175047a0ba10a48235657881e5702a61d4c32b9959560b982bb2499594e1a5834708ed5946062828324da593e0aa834b0c2614eaa0dc1170bd520f615b941b02e620f2b26c6070c89592e3618642ac93102c23b56478a76102c93652a1827a1c3c26992a105365322b22c2f30d0e186c356484180d604c23c5c4d305ee4a844284257842a193c12b88410f16043cb22484184ae1e2c3c6879d10820b743698670ac8b1e44ae65643853a0602b11c47d2c4611da9cfd3ef273e018ab20c4bf023e11fab1fc61b0c3a2adab1ec62303011ac637e947d05ee187435851f187360e941c991f0ac771c3c09a84d3254251f2b1cc4e3279158de1f583e117bd58ce3c89632ac6b004403556338f3a09940f182daac630314141562f891627dab16cb9909222dfaad8d5b1218e3f84120908eac5712245c44f7b9c1a3deab14c7711c69589e2498b92ac4b045425d5623817e1082b10c0b72b99587e25e84b701ca4ca2b0ec70f25421ee2b0dc4db097958662448d0280ab007c02a46b18d621ebab0bc6a70d46470ab0ac1730585584e1cf83931f590d762b0835cac23039c0718420ac1f0fc496a54f18ed638d2926c0c505013d16013815e9e0b3d143af4763a9e21d8a03ad24d00e938d62b08e348f03) (q (ReplayFast.packedGroup 6 0x5e0cbe7c4f709e65f4c66c4d2b89e213cc4d584f719da13d468c834b2f5e0f6cbe58d2b1a121034b2c9787af9e0f5a695c4f109e60f6c6e397871a560fb4537578789ee13cc2788ced09ea34642e697871a5a188462d57ed87a20f4c37797eb824e11fabf4c4f509e2347c533c4f509e20fb453353fd87a20f4c37493fca85312dc25c86e928514f9e07393e6afcf12fc09083d299af13dc27a8cd69e373b541d18f1aafcb0e5c1cc8ee8afc729741f68d02afa713dc27997d2afc30e6c77757df87460e5c2268f1b020636aab20d64107a11a6634a86990a755f762e6877299d3299c1f68d1e99af335c674861b19d55f1e2a297c6afb729b430d8a6aafb31bbc1e4847eafaf159432e853aafab1c4c2fb57d399de186c67857d1887a3ba2be7c0670035166e38d85088b2b166c29d405b89ee13cc02d859507155f2e27b84f309ea13c468c835f19d95ebe2a797aeaf83040c6e057bf89ba56fabd7c5211b8e5f04be5854b1dde0e6c76a94ff1dc65ebc3f588352f7d5f369778eb0af7f1484a7f97bf1dc55f2ebe0854b1dde0e9c77441bd8b2606f2bdcc7c10ff65ee2be0d7c11b8d5f26229933c8683114c1a057c7886a5f1abe2d373069d5f06220853d07460e941cb97c12f8a5f1e1a793732f855f16290854b1e9a3c84a7f8f40af8713cc27a85fb07fd5f06013854b0aa2380abdfc103020e367c93b8eb0af5f17ec27984f508560ffa6e3d7af1b8e13cc27a97bf1dea00941d183a5072e3d4c7ac8f270b3653fc7a38083086e100439687c1069e15240ed8e08af7f5ebc6e3837d1afa153c27b84f509e24e441b78425019e3c343fbc497005e1fdc3948356af7b13d427880cf085a125cbda87eb0fed5eee3fd87ccaf73033c24b57b78ff6125abdac4f309ea020c20057b38126006abd8c02f06ad5ebebd797b11e4d5ebebd78ef507360e64bd957b1af5e3bd41b797b0af673d64aa58f52af635ebc77a834509ea13c41ed810301d23d4c1d38f590aaa4da4a84859b2a6a02c422b9247097651fc2de86e7175611dc4ce801aaf5f0e8c0818f52af5b01c494457ab8e2e0cd26bdc5491af55ea63858354af4f1a8c29f85aeaf4b0fbc1f38c3eac3b04f4b0e57a38c6218dcad257a18636196c37c53e58b664f92915d22b03155e76bce8255047e4042bcfc66108f95e767ef8241211953762a394dcaf375e6c4cc89cb0c422492bcdd63d132e1874486406580ca0622b1ec61b2c79182e307860b0df11e0632e86f90c1e11fa108c78104215e6630286030df15e5e33e964aaf2b156c3235793872a169e34d85a705d55e4634284cb0d515e3e0589364af1b1e7c16d578b8b8e05a40f546578cae195429d56ef8b6a5bba2f3c5c107ce179abbfc1392efd57de33295f6af13139428457878cb25e161af92df2f07049c1eb578182720134104977fa94601eabbec20f2e455dee2bc85810d191b1e38886c6aef311549c857778cb211f2402c545100a17f49b657758e360fc42845773aee62cac4fe820316d15bf68b0843b228554dea9b96fc8adf15bc37c56d3a9d25b4abb9d773041e08144f457739642081c4f857718e361432bb7d4bf00364d9401b81f8aedb2dac4ff820f173107ee0a881faaed704e4b9f558b88da562c2324c8b85ea0bdc645526982720caa052d2690149106e303841aae935d2489f9161089a401abb4c3e729815d9e17b87031e1651f2bb2c5a3071d5d8e23e8a76aec313ac36754058aee5012b2ed65d24e957de062944324da5774afb575f8dd21b742fb575d859209f29eac71b24b902be38693d5064d02a6057800501515d6e2a585290b324b842c7400f801e05622f1c3850b821bfc2d684cd0d0a178c41887ab0fce12acbacc11107755ac6385870119a55ab6226833cabab0074aea55978a8e565a93bc53f24ed5a362d596b0acc71974b3156578e0a5ab2b0dc6912c35595632d9654ac430a64b1056498cba59229f5c5c727d556e601095b8909753ec42556398d2a595aaf8c6912c714936332924cabbb15ccaf854bd8b3e5772a36c0bf29790c16182946c894313cc250475789ee1d5a71cc0831c7150361f6940ca90f0e6c8d04d0fa90e343a4d2d68d134a22fab46d68d116e122c4ce568d89265a32babc3a3073244e2b96d72d0882110c8055755972a2e142458a9099bf0f8c66f849315d15d4e83f833d22754d8e2458cf4a4f349e49b184430852417ab0cd6191a195d461cb9128ae9f1ba4377847f2e9b047c25d574b804a009c7f05749ae92402c2238ffeae93112c2249142ae8f0aa45885619ac322becba2c481160958662479618ae3b5c74666539b8e164e6c2f3562bac562a542438a8eac57124cb1553a9a7525c8aba1c48517095156385945506a95d065838a8d1702124c5be573fa76e4ea69d4971ea19349e49b1842921915cf62448ce6ae774084817843520513df60cf8f7cae73020c21b9340ae6f151c8b1456d8ada061ab9ac39f20f95cce01092f4a5b74b6c2a3854922855cc6b98844d086e46fab98d1ab08724692b97c5fd0c595cb68a184451ffd5cae0679006ae5317ec3164f87ae525cac7c38f78ae5706640cf906aae5343a484f81931f5d3e1e0c88f86a43f487c900842b23f5487e2148441243d5c9e012844d25e95b9630996e4ae4b008c7b356b18a824b4ab51c953129a24a41499222acef) (ReplayFast.packedGroup 6 0xf242b78d2109e613d4248850909b62c0269dc11b24b934b630286072b8115be2b78d21879e19a42128cf18c86103a2b7c4f509e20f242798d1907b6103c2128d2109c613cc27884f51a321a444ce899f084a13bc678838d0d221b342a980e1248e181ca96853b2b4a042408c811b0ade0f5a690c4f309e213d468c8691081e0f6c36186c119e2393c2ac835099e3587c3039428987b039c34e82e8879f33c41e484f509e22c0c1e48cf11a4213cc27884f51a32103c62980a3187a348c923952d1a760f3a61ec4f519e213c41e48c53187a0bbc17b8cbf027e507c6744c3d8d3e13d467884f10792103c62980a309e634642128c7f0c8e18143038c3d2b821734b7d8d1f0b5a37040828ec498ff15342074c3d89de181430397992b8234ec0828d3e879f13d4278899d133e13cc68c84ef0d225e8cbd086f918fe19d41458d9487930f6c1e48119024e0f3c61e925d09e613c469694098cb24b7a61ec3c9024e109420786690a9a502496f43cf87920f3c9768c3d07b611d41e884af0cc2196409684ef081e5e64212840f2b46149c32255a38692103c1ed8f212f9d30f61e783db07924bb467784758dce11d461e52ed825a049c27783db0df20d7c23f84b307a10f3e1e481270dde0f3c23e4f218b2a1564727ce4f1e413d364fd83ed17253c8677483a51e99393e1d183a71ddd37de2a6863e86d317541b483d68793103c1ed83c91bee393c3038ebb86be33ba727c6ef084a0d7cb114df787b6371a2cac3490aa616521e4c3db0792371e1af83d69a0b5e643038603025211ea20aceef085210ec7a084af1e990f26207854d081e0f6c1e486070dde594c2e885d5082a14ea67bc40f0aa61564576cdf71e420e5c77743c98dde33bc23d83c92b4510561ed93cd0b9a13c44db83ed1109103e20783db279a10542078aed1b8e13dc1ed86df0dba1c7c67b8d051c9e142c08a8117097a11f475d836f2fe53aee66e8a5187da2942727caed09ba103a6fbc39b074a3b52682c4d928c6045c2854cf7882a33ae1ed8cd78dc21b7cbc24a538a5614bc1b497ce882b103c27a841514a61c6c38f8d2507da29aa529c3db081e2bb46e384f709ea142426d84d919d6335c52983ed0b0e339a675c40f15da0f6c28484d9082a13d46758d0514ba0fb42c38d0299d7103c1ed925d02322bb428484db2f5e371cbf797f30ee617442e685bd2fbe5f8476a4415881e2bb4bd78dc709ee13d41ed8cf71bee186c20a850924ba136c08c8ceb1c9e1dca20acdc71bee103c27a871f0e2a1052727d7ef2fe537de2078aed07b637dc26c95be9bef103c1ed84f5279a1c7cbf14cf78cd2103c5768dc709ea0f6c370850909b6136466b85cd2fc61056334861b2fb60fb4693440f95da371c67b8df7081e10541af97f309ea13c462984f509e2188caf88d22882b0f6c67b8dc715da37dc20797f307a20f4c37785cd024e4b7cbf4440f9bee33dc57684f509e2103c727835f082a3402727c40f19ee13d427883db19de34045768df7082b1384231440f9bee33dc57697af09de13d427883db0696393c1c08415133a3404208840f2b4a0f441eb84b5023204b46364e4f869633dc57697af09ea13c41ed835f06c226746808699081e569429d838d0ee6048427084bc9bef33dc57697af09ea13c41ed83452fee37dc727835f06c6267468084110035393e1a284f509e210544ce8d010822103cad29786882b105420489912f9d37de27a84f107b633dcbfb8dc706fa0dbc6778d0109ee393c3f687612f8635bc780802f06ae1f343fd8497019e36d422e8f3d074e3d040ed81dd1bee3aec2a392ec9c9f13d427883db19ee5ebc57697f71b8e0dbc6778d010e561fe424a84970cd2393c2ea85650aee0f5c68f812707da5d8a727c4f509e226741b783450d325f9c33484f509e226741b79473068a13dc1c6853b2cce00a40338bab06ae0f5c2c796791c9d599e27a84f1133a0d1400d80e52cce348c30e8c52afef5ebcbf757f1afee4e4267bccf709ee13c44c0897f09ea339457697f119b65fde1b797d2afeb039400d57f1af5e33dcbf7c425272133debf784f109ee2bb4bd78dc707b60e042b397f119b633dcbf9c441087a10ac77484af1dc533de27b84f12fde0f6c1c085672f5e2bb46e397f12fe657c467b57f389ee13c466d8623187d5fc627884f712fe260434c84f52b863392bf7c4f709e226044bf84f519ca2bb4bf783772fa55fbe1bb84f709e2336c27a8ce5130225fc9258dc709ea13c427b8ce52eee33d43108c3eafa710249258478af9f56941e883d7071a049cbcf853aab47047c09395a3097d30f609083cb097d2bb627b84f309ea13c41ed8aed187a346467697cb19df11e423b81270dde0f5a61ec4f309ea33bc61e8d1b0e3633c261ec4f509e630f46778d1d1b8e186cbc4ccff27eb0f6ca3f4cf187b64f32677cc3d07b62bb46e38cef08f611dc08b850b27aa139c6784d2ba7ea0ca2678c35f2f9d33be1ed86df279930f61ed93ce95db13cc27a83db1a562bb461e93cf1a3930f61ed8d2b09ea13cc5768dc7279a1c6c68d861b28fe33fa576c3db1a56371c27b84f315da0d7c6778cd92f1233c43118c3caf130f6c9e78d2aaf071c54bc44cef87b651fc6954aeda8fe13dc2799783022e046423e97770dde0f5c66c8cef09222bb2bc1d3d524ba1b7c370871508fa))) (q (ReplayFast.packedGroup 6 0x2c22690cd0709162bfa68dc5290a42163a684c52d0a4a163a680c52f0a4e163a67fc5350a4e16f267bc5330a4a16f20fdc15303f533b6a2195dd249933ae18e871f0b9e1be2674c65b04fd339e1fa8a2c975f350418c831b063a392c6758e3119ce11ac7388ced1ab6065c67481d71d5e0b345d78b1f04ba06c47454ce999d233ac0a48cf18202077a676cced1c9633ac6738319063a33c467f81b519ee2c7a67fcddf19d611ac7388e4b19ce350418d831d1d1609741188b9e99ef33ac2358e711c96339c18d831d163a085458d4cf199da11ac7388e4b19d6339c7188319063a075c0d98eaf059a2c7a676ce4b1a82063cad78dde99d707346748eed02920c7418c95151da60e840818ee699d3076c7258ce903aa339a674cce919d607547184ceb9bbe0c6418e846b1ce20b3411b8ba099d307747574ce79a82078c7184c7fa08e110c21691fa960304d409c89e095db0a3c0b490d494a7548c78e8a531e9e0e6c5764a5394a6076c6ff4aed9e62294c6ff8aed03b63d3a576d5231e3a0de41cf8eea94cf0a2c5194a5398fe3bac5298c7f1dd6548c78e83791e62299c1cd8f4e94cf31fc77583791e62299ca918f1d09f213fc9b4836f1e0e0ed457684711e7e115c6de80cf2a3d2bb627c84fd09fe33941f48ce694cf31fc77584fd14ce150c2a38f4f1eaa0df42f9954f06de162c6bb8f311cbe3cfc783819d00e211c44fb4a6798fe3bac57683791e622c046bb801f14ce05743b3873b00a201c472f4b0198fe2c02576cc7f1dd60df45768d7698ff33a427d84ff18fe0e447988f1d0be60e7c7a74ce989f213fc63f83f91e6131fe27d84ff072e0e4478e4b0186fa3baa576c19d1cbd299e27e84ff005a00bc7114a5386fa35da4d5c547299e5ca24cec3e92f51264604184390bf6101242fc85f203a10d480b485f889a10dc8c447a18aaa53d23b6c76d037d1986782815c8aeb0a3410a864f0d0e1bf430e8575107e19c22cac307021115d63c8879d2e2115beb8987a089c703840a084dd021112d6265885e88eb017c3ac4415822e4ac2207c65908ed0f3e31d86330a750da618e85d70df10d86207836129f610521b0c3db06d20f3c20a847502824f54288947f081e54ec5768361072111d61b0840f0d7e0e44576441587b656fc1b443cf87b65efc1b443c989b6497a1b4c3690a560f221b4c36909ee13c41b084f319da31fc4c0897f081e1a6429d86070726376a1e6c307283d0da6278836109ee13cc676836909c6138463f840f079714c432343c989ee13c41b0840f09e633b41b484e318fe1384323436986d231fc27b84f106c226044bf84f519ca13ccbf88cec86d3103c1b084f709e613c46768d2d01c231fc27b84f106c226044bf84f319da103c72797e506d214a41c98f1a86d31a642ca84bc86c30d8467584f509e20f2c1b08a671a3e1c4c1b083cb09ea13c41e4836914ce347c38c8641081d0f261e4840f0ab2154c72784e1079613d42788361081e154c2ac83c91c9e1aec6918cf71a0210542d68d1f0e322c1a1e5c3c906c21c5438f86dd081e0f6c1e584d9286e142c1c681152d3e12ec22a8e4e87970d8438a871b19e10f261b084f309ea13c41ed83c919ae34621e4c40f0a9a0d8438a83c90cd20da420793f50c7d0f261b083c909e613d42788d190e36346a1e4cceb06c10da61b083690e360f2c1e484f509e6346c58084f509e61244bc4436989e20f2c27983db06c21b7c370840f0c0e13d41b48d188797103c30383610dba57042708361081e1aec36e83c9079a0f2c38c8642879713d42788d1f1a46340430385230a6237942de85ad079612fa1e6c361081e1aec38d8642879710547a08777085a37021e4c361081e181c37086df07b60da61af97eb07ad0d8620783db06c20f24303836906be5fb21e4c40f0a9a0f221b4c3db07960da41e7836087930f6c1b083cb08ea33fc1e484ef09e20f344c884091d7511d61a58349068e59021e6d5a514a65f3c34c853b071a1dcc09684750df10f2e1b4836119fe0f2420784f309e20f6c2b78d0886d30d841af8361081e0f6c1b4860719dd0da61ed84f319fe13c41b489ad13560d841e48d0918fe56941eb81270796103c677979f08aa165472743cb99fe13c42798369135626b41b0840f07b633dc1e597ed07a2181cad243cb86be0d821b4c36107b60da41af93fc86d30d8467f83c9081e13bc2788369024204b41e683cb2f324bb43738661097610244c895a286d30d841ed83690dd2371a1b4c3db06c20da41a48cff0792103c27784f10aea0d7c1eb974f081212d44c88f211b2915d630384bb023e048cbec979886c333fc1e4840f09e613d427883db1a32267c4ce8d011a4215d469186350d2218f4ad2942b071a14ec674836107ad33a627884f519fe267c4ce83c91a02103c2ba8d230c7a18d42798d1907b6348434895a528560e3429d84ef025a573a2baccff09ea13c46748d21079233fc27884f51a0213cc68c840f133e26742a6963901c2365434f85750c814c2e15c83349b2b1a6429d838d097934fe08c95d69a7752dc0118081261534861e48cff09e213d468084f309c2346267fd3f51a420f2427a97e307b6103c2e684f5079234842798cff27d2136c2778d3f1a765e6269fc54d0b0e18fa690c3db24ba045c08c93a48adf114475d43cf895e3aea1e4c3cf07b6) (q (ReplayFast.packedGroup 6 0x2d1ac14c9fb040e2ca2c13c5970b321be2c12c8d110d2080c4625823966a27ac1018b1ab0432cb42498a80b03f2a0410389ccb0372e745cb8493152d5b3eb678338aa7b147ca9e55498a9255221b2c3652ca31994b285789b0365e22bf4d7e9041a082c4eb5789986a5e24515581d96720834511581bb036287c1068b34b037082c10789eab03329f41048cd2b02f082c52158158412332ac09d31d0a7616740fb5811a4da593c976580b891a602abf5d7eb1525603e6678ae709123312c06ca91172a12445be580b951a124c5c0580987d20fb41ef8a54b00f040cadf57f9a8765a64bfc552f8a4254bac02cb7307ca2e4ac01c2bb2fbd600604e926cafff142c28497fd82321b840fb57fb873e46b2bfcd25903e95fde2458d02afe71c6c9e657d9838a077a63acc752fb20a441458c34afe3123c68f57ed8492110caa157eb93c6082457157e9939a2a241078a92ab57103405f95aaafcf368c24796c28c6f18c431b853aafcb0c1c99057e398c60fac51557e185fa558a568cae705ea2b42befd32f2dce368abedd32f1b461244a9b57d9957e0a1c57157cfad86368cbdbc4892d895ebe1458bb8af1308245a0576daeda5e24106820b14995e2653d820919a15d8e530976316fd5e1ebc39031088240fabc3c443088a4742bc2d43b24b15d8e1048cb8aeab08341078b60ae9f1034234573bac565d52b89cb2d040e27fab88c6e903e931d660a8acb053a31d2822d049087a41120a5c14b2209299e5338da2adab196c1415667acce07fc0fe8a42accf2f3c1048a0cac8f12bc234550b8a62542ab20c34706ca591a42cc8592cce5902b67c11903f1599e0ff81fd1495590650a820917ad58fe1f08b70abd757ac53a4417868e0d9405f847b082e14ea56dcaf915b538e62dc81de9b0310b471c41c1859a36040e055438a92550ab18c4931505587eb69911eabf7455c220913aab57196423d45e387be178aad1c18109262acaaa7c3ed28a14df69be80a8aa771994b18552da22a08f48054dc79b8e42e2a8fc4af2dc9542e0e2923caa0f00b40cc9506a8331144a0c4df5872a53b46fa44b18b4612c41ca54ed9bde31a41c854cfaf6e1f32a1bc3c5072150ae2589764a8530624993803b03ed506630384af0841403e11f825104aa403a9fed3fd047a093c8bd53fda07e08dc80e53b5a3ca11348e652fba76a01da3aac0b70eaa58823e9c5c307da1f4c97d53e9852208149d453b7ad9e49d21e5c52107954e661078a22a55b4ab4500820f16d94ab6105820d149d4a0e22d964a982f53ec0844ad58a9617cc2de4acd895e535a185c1cd02910b6e1858b1505b627941079418878708548b2430b8616162c54a8ae504122792185d38d05b7279416d8ae504122a54107858b16290b6e4f28b1905b64d5456a868706160f341839321162a0a140c0820d05ea2a5441e8acd021f085408742db96320f0c58883cd162a099626992f2821f205440887950f3a0b7416d810f037209940b381f49617183411643c393ca0f0c9c28b148787083ca2b8ae486170c2c572830707852bf637f928286170c2c58c830d07850c2e2e78b1506162c442ec8af30b5a1ba4370971915aa5c1457e48bf8a4616f2255c20f07ce5cfa1e1c5d915e6173c58a84ab15ca0f0c58c86e90b7e5c6456a85ad05e60f7c9f488be95fb5bfc58548bfae7e04e44f243c389562b941858b110bb22bcc37486e1118222fc27493cf0d9a1b2ca5a855315fa4c746968609060a060456a82f116160f0c2648c1689570c2c97e8b1086170c2c58c92ad09a612aa956d3fd0a021b84177939929322b92255c5cf162a176457983e30e161b842558355103a1edc95684c315c94ab61858b1927fa173c58a86e9276e0bccb8c8ad489871b84a4c44ab827a4dbc572430ba7fa173c58a85d915e60f8c2df84c3061616ac9cd813b13c90c2e261830b0b9e2c542ec8af307c61c2c37085bf255a2c2c086941d15a904361c2868b01b64fbc2558803021a1f941dd44c386161ba437088c1117e130436686cb0aa652d498e8afd1a5a130c585430ba7fa1404177830b27322b92a0cd38d15c94ff6370949915ca173c58a93e9841e27929cccb110bb22bcc2e78b1507c616fcad58c4d2e7e16ac2e78b150b5a2c6437486e109820c3436643cd827e0f32985c71f27994bb6062866524ea0a0c0b982c8a3f717ec04194eca08f0c1417486970c8d01f68789109059a445a03bc077021a01f27becd0d19b60f9c52f4f559eaa2c3c1ef8aee9eab0f74a854f4f9a82351c0cb8dd09e7f13141c284aa9e6301849cc959e9e43197c48fc2c9050112ae1aa891f09551f261cf87c89e3b16ac1d74f1b8e420cd2783c60929bd3c1634993029ddb0c24bd54eeb8482421a773c6ff2da92be657c8afd1da71c74a4c4eaf8a3e14ac3234e8b87de506257cc30725fa276c09f8307283e2bec334938d15fe2be49aa8ad31d162a341068ab70c8658fc17a91369d1720f45638ab70aeb0bd42ba4af9827e0c1ca0f8afb1546081c2e18af9271a2bfc26993009ce31c749854e5fa576018a727c20d02d2017c2e181eb0e7e01ea725c19103263e3a718cf7d21a9388eb98973a9bff14a4298822b2cc92bb60fe8aec9bbf15ec2c1853a9b8f055cbce917f047a41226dec54b1a3616f26bbc2a92bf5356e58a82a719a1348669084830922) (ReplayFast.packedGroup 6 0x16b44b684e112ca043c4b4870100ea239c1a3834902760d5440887df00c6256c2e683f307a1236e08789690e0201d447388d38f3e259443c813b2b0a0d544b688110fbe232c03183f312b5232e1a4886f2936256a437c347069221fa3acc10f12d21d644b6967310dd223e9f38fcd12851d660878969111e13043ac488f821e25a43cf8965098e1d6603a88e70b86177443c888b02760fbc9cd410f8282144408784e70d3e25b467b85ad12ba1a7c29b8525068a0d2c323921e821f1a7c087982d12da33dc2d691d912ca13341a49213070a0fc44ad410fa3b2259426681410d3e0d1c1a4850f145a1b844b68cf707a216b4903895b242e0ed490940b986920d2c34388d280eb231c03a80b90982223c46d83cd021e242c48d85c10eb2232c10694572602245a3acc88f021e246c09f84c1271a525449281810c9e1bfc463890b0b8213dc9aa9457120a245ca63881125e5043e12d888f0982231c1a4834b28ae4d54bf2938d29320a1436e86e10e3a376c3ac89c9138a26f44a98c9d25e60bd408749c98aea2724453490d85fe24324c3d7e529321c74162493fa01e4ff249cc133009a5622494c7051251236e03a88db017124a603083e70b8208349c348db911e130446d938d060e24a2139c273031124a609f93550672228438e9457079a22e44948987127124a69798813106e261c49f892912761a1c17a9322930f14dc29285330a5a0d1c1a58db91162121c46048dba71a236a4bdc13f2929236e29b8019068e0d2c9aa822b130e36e4c21897b0a6e00649aa822b130e610c46d895328ae2726249894c91b714dc292801926aa08ac4c398430c8220f43f8933b1392272c46d830705ea3f1c7d0823f1ee9272629b852500324d5411589873086190441e87f1068e0d2c6dc89c9091626a24e4c2f50c3a0c1c856810327f9261ea2b9499126a1c74249893a92f724444b0c48b0301255e2498489130e23ac4bd49478dde07d2447c88f28ae221a447ced32ce2223a05cc075271a251c09f9495100602e24a3c3cd29321c7468448038a6e14941a2834b0c82118a3ffc13f29211d664e48957131626d44e588c3127e1704382831101b613dc030868b0266579a05cc79f00320d141a58307293202e49c6871d128e02ccbcd8759269d1f761cf920a87570d241a58e0080eb01d42e78f3e80eb231c4ad8f3f00ea25a41d58943305a0d2c1a493e712ca0e1443c83e1068e4f5c2739719024e2574373847f12c20ff41fb920887570eac03a8969305a3cfa1d5c07512d221e479f87dd075625d23eec3f7279d0eae34384c10e3e231c4ad83e100c24764273896512ba0e149f788030ffe1f743f2884d07761b541d585ab27e13f3617a890887570d241a583ab0d5210d490885f324111f663ec87dd0fbe205ca8083ba90df161c4b840759f9a130443c813b118e256c1f08f3f00c2161c2c589710e0e21bc03a4fcd918e256c79f8349245e1e7c4b284c5070a162c1bf886f1f9948be1a4949b23df1e7c4b24f3f92da21e4463895b0b820f9c79f896902761c2c8f789750b5a134ca2a51ef918e256c1a59247283a25944a1810d898a043279fd3b110f2256c4b683e7068a0d244ba8cf70b5a3cfc8ec922f12ca0e148f7522f92da16b437f887912b60f9c030834923b225943428385099a4f1c90987e1216a20dc4ae84410d513cfe1a28349241a47d41c2839d1e7e25928ecc4dd0f3d3cfe26e921698af1d1403b48c78bb2231a469c9430d0a4f9c4b248c7868e0d2403483d89157047c08b810890df21e4455804d11a521ae435820903fa21ba435c86b0406231a4a3c5370a4a191a475c6592ca521fe2e683d08f3f0384a1e475989aa13244da40b98f3e03844c780df128e048406b80b913261d644ae887f0e1e04f434588eb12f20f9479f48eb868e0d241ec85d90b9a23ac92189948eb350843ac473f8e821cfc62b47598f3e048405c899301c2263c1a383490eb20f4ca4d89788eb326543cf812110fe02e44c980e1131e0d1c1a483f92486476205cc79f01be251c090887f25fa257491783db0eb202e4457522fa45e0d1c1a493cf145a0f4c4cc899512f20bccbb4475981ae04e406f89470622048491780e1131e13cc3ac820f305a2652917c3470692017c03098449263124c244922f132e19644c640b9868e0d2c05b80b9126148be2449653131948a60349228921b48bc9b7479f8f3e2432498c9311b722632c22c97923b348a4475479f8f3e266400c91d905ee257409f80b30211476629b85250f3e191cc22899302825dc4bcd91d8b08b14dc292879f0c8e2664a1e898f068a0d2426391e5308a56a48f15845898e00641a4834b03b642ac12a80b330891e7ea1e898f0a6e0064c23893104520c144a38215115e02cc1458109027e05044ae899305e21ee43cf929ab08f0d1c1a58db9131a006445780b3021205042448992b08b40d481d849f2071610e15c865b04fe045c95a584187ee5712c1fc3e90b5a4e6ac1ed245287560ee39082c8b0730cc41645837855a0aa45735835a376431c12191deaf1b1a1cbc65833a17246ac1249048b063083c5b3582fb05e09449fe582fb05e3fa411d8fd8b05f08e412990948d7b309461a8c6b05e6587235bc6bd0d6e1be2c16c71f274560a6c148b92a9770bcca5d579d89a6133c5c14dc7af3a371ac15c29d0516))))) (q (q (q (ReplayFast.packedGroup 6 0x204a00ac3450696005405c80751c021194050834b002a0d1405c852d00ea380423288eb0032200a03ac0b90a5a23ac64e40198a5a23ac1a3834b1b72005429b8019068a02cc1148463060a185c03a82851dda4c5a03ac0b9068e0d2c2968479022e0054b2986df0a1a1bbc1a4812707b2222c37384b7016a192c4758db90a4a230449d89b30302254c09b80db042a099c3cb87931e4a1e3447d825905e201d2292c0b9068e0d2c2968479022e0054b2986df0a1a1bbc1a4812707b2222c27b86e7096e02d43258db909261c1c45288b51142229c189868b042a57343c987950f1a208412c85c705e2262a05cc347069614b423c8117002a594c36f850d016a23ac6dc8345117226f449a8491053224c423184650c2e028441485251382245c182894d042a57343c9878d04b20bc49c680b88a4b00541a583450a5a0d1c23c81172ca61b7c28688b911d626f4248893108c614dc292954089571704255452d802a14dc29285330a5a1d6431f88b1133e4ec4a528803134e12444c6463f802a18fc4d193b110061e7c457848311811e7e242892c8c7f0054a528ddb0c7e00543cf83450696118ca5386170c7222e44d6891713821a1446d97668eb300541a2834b0a02272c23186170eb2122445686390f3e230c450895d1da602e499a829b0b1a22623acc01506960d144e584630c2e14dc29285330a5a22c424989a70c721e7c4d489111336131c4ad863f9da602e200ac8e70c7e00544698759091222b445e84c1138a219cac283f9118e22723acc01511a618fc6ed88e7117226e42458997137a271444383db07f2041c27584e111ae231c4e0895d0eb24be2473c63f002a234c2c389a3115b121c7a2488b9302255c456486b850e532231fc9930c7e00544c788d28c7f139c00a88d3020647649d897f31efe0fc44578cf7068a0d2c63f89850c7e26d42d689b08c7f0d241a583fd070a2654221904e802b14dc2928345069623ac081801509ce4ec4807863f24f225e200ac347069611e408b8db92ca61b7c47586ef0692049c373811f097e222c1ed810711ce0d1c1a483d907f2507c05c834706920f6400a83450a5a23cc2c58189058e07e443588ffa23244741cf912491e702e40818107098216ac0ea85b928ea4e5c276934d0c2e23ccb84813d0e1e0d5440888130fbe20dc4a4897111fd23ce91196a311e626b49cf8980911723ac1a3834b08f2045c6dc96530dbe041c47381270dde0d141a48381267606d40d6858b067207e44459119223e0e5c88e48d392ea03f4081810711a602e44cf89cb269a3cfc38e867d066d25d6083897511a7040c68491e1131a272c46951e1898213849a689110c2e256a79fc5370a4a040c2758f3e8f0b18043c24f458912230264ec48f23c1272e28085370a4a14cc2968ddb193a26324d1cf451379252635486870d0a25224ccc70d040a17a24cbc5c10b86260446388f2931701d444e4985931616b44c24995868a0d1c1a4834b1395264e1a2834707ee0e042c5933a931f263c4608485132d263e241848b134524c6498899292f30d1cb2986ef06920d2c23c812707b2047c37384bf131e25e44ca85e31331478624688c0a01f0d1c1a5966908f1268e27388ae932f139c4cb48d3933e050428893b113520d141a589a319ee234a7e6c71d26dd393e8f0842923a1342629b85250a6614b427593b11a11235e4de89c1122e0bdc03a80b911e639c409f9495283e24d445c888711ae26e409983ed009a393a469c5ad11a6487a7bfc34706920d2c242848b132e47640a097f32762263c28883f11332265467b89790b5a0e14908847124053d1624588b89e7f19049a64ddb9bb6264c700c931115d376e2408485117134264c6899f193b123c45849cba3da11c48f349c984a20cf24e2c345068e0e042c6933a92eb4bf405c49719316018c4da48e7850a239a4b6c8370f2525a60ce818f1efd259633e86408d5b1a1438186ac92bb22d424489ac92b714dc29285330a5a22c44cd89a90d0a5d9a4a1c19f2a8524b62458996924b049437c491b8a923d12485c65b04f91e1604582cd04361e14988490981be0b92482c2431b51101e27a84f3080d239e19b892c91b7270426689ac91a714dc29288cb8c82529c323488f8e3a0cd243cc1a7031121be23486c308c91f6693f834e8eb3081c47946d38dce1b7434043ad8ac25b1a1d5c6e70d91043e262939e817302e44ba810f276225a2087c0b912ea0eb41d5896500ea043c4b688e7248621e21d6c10f12da21e403a88e709820eb4ac28968875b02e42748974821f02e44ba8879061a16e4087895d09d61b3c31c982d12d259cc4b8410f869202e44ba95f112ca16e4186807511ce017c08784e912d204ec44783ad10de256a1d6c4c900c60e143f087df0fb2200440883ad06aa10a436984a6821f132405c89750e2601d4473982d0d9a25a4349888f1196250c1f9939f12b502e646989050172236c08784e112ba188c484410f92ca234c482810f12d21c0403a88e710f204ec1aa88110fbe1d64031895a8eb321bc485875890df0fcc43748db91a6236c482c10f12d2130426391ee91a7043c4b48879111f0f6c1f783e512da21bc4ad40b9821e25a4380807511ce234c482810f12d21c0405c869f06920d2c43c813b06aa204c41b86ad111e13b2485c5ad12d9241643c875911b6) (q (ReplayFast.packedGroup 6 0x223a261c2b9121511ce00980588763064c7c843458a6a0e4c26284d3135e57c44e342d98dc250ba130c15502a254ec29c85270a6a14bc48589a484b30a6c17888ce83f73f9c1199092821b11cc44040bb8176096444d834511f60fe205dc25905b202ec477875507ca23ec44440bb85b223cc12c80bb113605540a88153297e4acc0f988690dde16fc374888900ba048408c812728ba0bb4086949510ca124c446410d8e1621dc09e887510e613c408681fb061a224c438889d050e587426384d110fa518c44141fb862605540a8815322ea440c13090ea821b21dc43a887b029e054c17782f303be224ca9a95f1021a220a05dc0bb11e60964a5f86e103f6526446841fb84b20b6405d81fb1152124c2c6896e83f7130ca5f40bb85b213c412c889b02a2054c38781fb0176083c32993af076252fc0f986ef0b7e0174a2e88fd125d194e12c82d903f602ec10784a182aa054c1ded10f059a43da05dc70f1136053c0a9875511f602ec17782f3138e077ca5f95350b7e57c408689ae8177018409d815102a652fc0f986ef0b7e1ba4090812728ba24dc05d8291117502ee387830f0f7258743da84c10fce0ef41dd8353070611f425e89a1135e194c05d84a083f7096416c81fb02aa05440a994bf256607cc3749685129d1d5644d815102a64acc4c141fb8e1e226c0aa820f03f631349d783b1128a22844be84c7060a26221d8c7b3105a083c9ce41fb9136053c0a982ef03f625140ef85ab07610b661a28259113625fc47988d511f626dc2e084f702aa05440a994bf03e6221447786ef0dc21ba402e812102325174176893312960c4c47e89670672525417788b71376244c09987050f46085487e82d90ea923f6189815502a2054c107870d0272443c87b90dd04c30b5412fc2d704be098498d48fb82a2054c95948f384b205440a992b304b2226c47d88f311de22241f2898291e7055412c94bf0dd2054c0a881f302420bb4377945d031a053c9c192b911e6083443a887310e208544b4908e91e70554444894f126e22ec479891891f709640c68345029e05440a989b7110a08344779383257123e64b388a90912257a47ac0612efd23ce10a804d1f4523be1a28259113623cc477888491e70d1412c889b07de0f9c4bf48f1a11e427c1198fe091df0f8c43d41fb82aa054c17282e702421ba40fd48eda94e0b22465c5390a4e232a475c2f312052396b8684dd0dba4e8a471c687099a0e149e944ab827212aa470c2f324d1237e1ef83ed10f523161539780913701a42ec81fa868b054c0a88259297e4acc1a2478f87da2bf21a2c6e1274613a467f814f02a6546a12cc3450f1e23c412c886d898260b23c7c25909820d143c784d3098a23f447787130b721a44366478f84b20c3426988fc84b3214c471834504b20bbc18688fd11be1a1c46287af106e4c8c2c388f884b3214c471834504b223940a7815310da04e49c288f10e1e0fac1aa8813106e077c2d585b9297623f21a2c8f5068a238447588e3061a1e3c46f889b04b2239417888ed09d223c41f4961c91db05540a788e9a3ca42ac11f91788f1f23843c7834511c20c3447988e909821314477869127661414476848711f123ce26784c911e223bc38a936091d705540a9830326b52386470889b91be0964472829d1135238647e88f511be096447288e111d65322470c5ad10a6238c343825911ca0bcc38687af106e1aac357861d0c4623e447494a709a623c21a2c8f5068a2382475c13910d9238629c85270c82191c47094a711e1238612c88e511fa237c17b861710a6238c34388c50f5e20dc2699314918b0964472947d1135214e0aa8153060224221a2c345061a096447288f510da083c38692690f6620b40a7815303be16ac1f685e4868b0964472815502a60bbc9ad834511c51e3e9d888f0868b0bc446f42dd829e054c71c425991d6244447d88e111e623141a288e30a720554293869f0d0e04fc183941f11ea1bfc2d686ab10a621343c7879d11be085412c944722f60b7405088ef0c8e035c2708108922323ec470889b0516237a47dc89b02aa0544a9d88ed11f60ae424588f891f705540a8841584fa09ec36f8414918b2314479c34511c6237c17a88eba71a23f2473ccff03bd23161a288e302aa004c46f938d11fa187447c886d11ce0ae415e88e1113601644628215009a0c1c7d048e791be185c0aa814f060e23da1a2c15502a60d12450c0e71141236e46d8429085a408246dd0290886469246bc5d92d31234e4ff89f7090e27ea463c569035a4cda461c0152ef5029e01280a6918331241f78a22917b23642d688dc9173009404180a7814e0d3a193c7031e160c9a45ac3eb254122c64589757229a0e5c89f48b1a296454c1ce913a915f08fca6e48ad888210ac8fc48a7887a10ec21391fc914b1e54b4848a182aa054c34e82ec913b21cc43b8871112621d4a62888091332164bb9488baec65d54c0b89f4910f1c3497f4867afd25faa410c3ed07be2762401c54b0b791e7e09d879787de502a3c9c4cf24451e362e18e5f2e3d1d667258e308c7f1ba436545378cb60a02299d15f0f924532296c6e70d951496ad491d7239e0e748f1434b855604d4bbe410f87ba043a1a4c12707b10d1e3f588352e510d1617f890881730a84156818080eb1f9c3d583df070a5d649e24019adae) (ReplayFast.packedGroup 6 0x3c4678893b117093c46b15863916f2123c547456f8ade511a785d0ad0482422a77ec06700353bae46185049dbb0f9cafe4eb783621fc2747c54d08b2181c33e86449cf71164a704e5f88ee510c32e82288003000400580aa9c97009c0cf950d1235101604184049c8f14bc2b48567008a006a03ac4cd0b8201d20adc6ff0b5a514a0a3c24302b5003e0a3800e9c731364286811728c538c6269983e8ee3024c22b80b2875b1dc41d64e018c0e11549944df18ad205442a6867924ce5e646efc5a50a75376e00e8e8e802b0054c094637802a18da6dcc0152ddd36be00a943e9b2b0054a854d7b802a5eca6b5c0151bbd0f3e00a83ce9a9f00546ca4699802a1a62684c0152fa5341600a97d699ff0054bfa4cf7802a5dba675c0152f1d339e00a94068caf005432b4c9d802a4fb263fc0152f4531b600a9404968700549f24b01802a50b257ec0152cb12b5600a96a693970054ad249c5802a56ea4e0c0152b4126f600a94b493730054ae949b5802a508a4d9c015253926c600a931c935b005463649a9802a49f24d3c01526ad269600a923c9347005497849a1802a4b924cfc0152581266e00a928e8d1b00543464999802a495a4cbc0152491265600a924a8037005400d453b802a14ea4c9c4cd0b8216b437f868500ea2154354498f85ea511a4c6cf710301262e00a92670b4a0f3a4c4ceeb20e5261618381e49303008c457c5fd115d25f6221833c92f325e445182a1120125e614a8289113d2496091892492eb05540a896d491cf148c47348dd8dfe2372130c13904c1238638188e0915b10f445649718e0652ea4b4c5c313312596177982e92bb063c725495b89fa34124abc0271af525560ff978a919f14e44674953ab5a3d3a4a8c7212501253609e8b00929304e4bbe494589f233aa49dc70f2d610d861b08dae926b0d8476e493186c235aa497c3611e5d24b61b08e7a924f0d846f8491786c23cca489c3611e2124461b08f2a91fb0d8479b48fb86c23bf2479c01503c202ec9b248ef8a0251ba475c3132bcd239e295968884af0a3412b48dd840e5032467c65f252d22de38196448f47019cb5b4797852257923c9cc692c111cce3ac906520ea06647b7432b8a72149c4b242dd861a079212fc19300b23e220f2c2dd06564e340f2825981760964101820712d50966b6c80ba83cb053c0a981df0b56096419580bb02a243cc86b81e703ca222443b825f2e7e0f6c1f482d7a79e221212fc32b027a4ec444241e58656079409d81390f2d07960a8825921ae054c87987a31c8e0cac0f2825f0e161c343cb425f865625ac38793b1136d079605d81e50f260b5c0f382d504b20cac18a825f116e25ac49b93e10e660f6c9e789b6916f0fb49864793829e054c0ef815502a60cac9ad887504b202ec2d585b9129e4e342e1820707da5dac4a0477d87d61e4a12cc2dd04b10986101832c84b30cac9c6832b2762239c05d81e104b20bc4489887112325b4c09e83ef116e5c8c142826112020a4444f425984b2239c0aa815306564d6c05d8875129e240c4a5820302720fbc45b9723053e0a1c467425991ce05540a9832b26b602ec0f088990efa21d44a78903129604e412c83ef116e5c8a3bec8e70176053c0a982f1122621c448c88dd0ef9239e0a9832b0176053c43b896b03be16ac9d889670f3f1c2c3cf4797a762259a3bec13d0f2e077a131c77f0efa044c13186da91bb1c2c48c42dd85ba0caa399c4f101760c540aa81510e1e4ebc3da87ad02261ccc40f48cf924e22744a848b78f6a1d14a0180ba8eab1a0c3428687217d0cae195858b0ea922a638f9294913b05540a882bb12151e8e05d815502a2054c87d910b03c6438a250c575120d11ce1b08eb686571e8c45b832b08e625cc4a084a105ea241a250c7a311a202ec47e814f02a6077c3d188d10a6a054486b907703262b5444e8f9088e711cc19588b7017607f40a7815303be22a43aa88cf12aa224c25083eb270a26fa250c0bb03fa17cc25048cf85ee23aa454c14f02a2435c83b81931f220dfc44ec37d2ea244ba239c8b70f4602ec18a81e102aa05440a988dd119e23ec381982510d2435c72390f32216017c09c88e103ce0b543da87ad0226531c05a82630c960a0c466432b916e0cac44e87a311a202ec43b81ff029e05440a98472913b1e8c0a7815102a623bc47388fb08e7077c3aa84730be6571444e88a920fa064c7ca48e78f4623bc0a7815303be44b4a9a950919fe137467347338c965a02195c8b70f460cac47988ef0e6626fc179894a8e6723cc39984d312aa0bc4490473391e61c3c09e80bb0e660bcc4738b4310e91cce05d889300be1cca47dc8dd05e6233a479c7a311a225cc4b3870109a602ec47e88f286571e8c05d832b11a225cc4b384d311f623f60ff887691f71e8c4b9870111e702ec43b805f02761cce1f586af8e660d52195c32b137e1c3c05d889307d64f82195c7a311de02ec0a781510e060cac3da87af0e8a20dc35788f309a6221402f813900e6435c0c9907691e7134c46a48ef817607840fe982486570cac9d795988d5f1c0c45b814f02a623bc6a786ae91df02ec34388cf129607f462688e787d621d245bc15502a62422454d50921b5227629a8394898705540a884c29137124c4db47a382a60f340a788e68f2f16ac3cb4755829e054c4734653857a))) (q (ReplayFast.packedGroup 6 0x7fc02f818d062a05540098151120254ec48784f5010a05140f394c70c960a0c05a811300b2227c16a804d1f1905160b480bb09a207fc0c68013029e054c12f906c810b05440aa89012a76243c27a92bf1242218c05d805f062a14e4293814502a6434486981eb03760b542e2872f016a02144ba81810c8243842fe95950c321e220b4c10d02d20b744904169821a21c40b4810d0b1614bc1f689188a5f1a7c48c81e5060e171a268c10d10e10b5e2e18e3082d32324086c2d7021a05a42e681e507e607742fb42d78eaa13440b482d702aa054436f87210a5e5d7443b47558b0e05a2297c0bb03c226ba268c58b02d112861f584a089870954806432f8dfe16b4aa742598cb21a020b4c1691a020cbc12c8169111a130c0aa8151058654ec440848b10c9130e0f282b710e60c2417e88930aea21d212cc32f02d2223416b8865054a134412c8493067622120b4c32f11120b5c05d815502a221940b4890b10e60a2c26882010b1a21a20b4c32f10ca222416b80bb02aa005c009814f02a216344348059040214bc3dc816910e63faca9d84c301662204476848911090cbe3aa887d065e02ec12c820703fe24dc46c89c3056e22ec19d889a90fb261443e4883a21e455c11f907e90fb096c19782d704b248fc16184d090ef0b0492084d08f7305540a7815110f90cbe19782590eab0b5c0f28155029e1d548439073048204047eb47558eaa0404a964755847e09540808ff88a5f05540a7889c865f079418480130b1a016426182d7021a079405d8155029e054429781ff12f21344197875525720fc444188d48eab0f6c9ea88a08a5f163426182d703ca02ec46c88cd112e081c14584d1065e22f41ed93d50ea913460aa814f068b449c83a823f22110b5e0f280bb0a72149c1a282d704b214bc10381ff09a22362297c25903ca02ec29c85271112080443484d18612238216bc10d0b9a0b5c268834503ca02ec2c4886903fa0c1c43b44d1868a07942688589060e253a268c10d0b9a0b5a1a2c345021a17342c382d787e60b5a1a2c4d111ca23e429788d910d20d14468452f91f2239445181e50d86134408680bb02aa05442978d01255e19ccbba890b0f7224cc49b88732d0604ec2e1829b110d23e64e388a391ca134405d853902aa149c0a88641117a0cac48587b9126e21cc49e85c300be1bfc2f488310e8a24e445148bd90d202ec46c85c303ca0bbc45e976b060e2342472c5390a4e0b74470c58d0c8101e609d807891bf1c2c2f448d5817624dc4398933114624f42e181331c61232e2d693a889a30f6c29c852709a25fcc32297830c8113461ed810d09a222842e6858905ad2286450888907d626da450c3ed07d22212268c15502a213443aa8d010cfa19cc13e87b9126e21cc1f789328f7302ec0a893948eab236443483ef11a913461ed810d0b9a161c16bc1e50a72149c98497d50c81043608682d709a21d543dc489d9ede513c7c6488382d221f68699065047e43823aac3db07c24b544ac44d185ae1344086875505ae02ec101810d07b6079429c80170a4e0c343dc96dd2b8a28b4465939110fa1084082915c90fb0f844bb487b8cfa537a3dcc3e107d625fa3aac3e113050b5e4c2887b09a2222408683dd110a1c7c438885310ea21dc16b889310f61344444810d07b6149c29a96dd28ee232c43e93911106188c8f896fe85af21ec08683db07ba0b5a268c8df021b134408687550176081c38585c3277a02ec09d805f040e1d1403c4755817604340f282ef09a2017c4c287552982259a3aac98505ba043426887550176017c0f282ef298225ca3aac535021a0e4c0f289850176134410385c305de0d1497c88e512c5171e05d82070b8607941778921120e16b4bb544d1821a0794268830d112513462ee898504b221dc05d85c310e213443d9882d0b5a5c7a268d47d10c90d1605d805f03ca0bbca604263a0163fe411f8fd6821b079418387b9068a23840f282ef0176098c43d888510ee13dc2e3870f275e31343da87ad09821f9c64693eb07060b7444984d1098e21f444180e1114212e443a8409021a531a131c1e504c61d5444e830d137d227605d81e505de1c3c9f0475583ca0c344b9426384c61d5444e892b02a20554a9d88f8913b079417784a08eab079417780bb12ce1c0c9f0426383ca0bbc05d826312ce25fc38184f70b8e49a43d692bf12aa23543aa830112951d56a63864f0b1226ea131c1e505de098c250c4d31899098e0f2895904c60c044a042638176171c3aa8701027613c402f831502aa05440a984a112de1624468816912aa434486982d504c51ee61a288e103ca02ec4c287b90406253c4b38301061a25044b98907113a24ac2ba858912dd22760aa81512a7622744af848712dd1ee60f280bb02aa0544442887703fa0c04186886910ea224c43886870f7221cca9d889d1102121c44647b983ca0bbc05d8287042a58cc3dc434591c207941a2830704b10d160f28345060e25aa1a2c9b703ca0bbc1a28c4c938f0c240f249af929e60940fe8876929f02ec0f081ff30492386470871f2e0e0792470c53503ca0c341838393060222244c1894f138e09644b588e10f6a1eac47288e3135d3cfe2a686469e6f104405884649a1f4d645838d0e9e670104adb4f2f8b0215e429d4f2b8dfe187414f86ab27724fda4cec4d31339) (q (ReplayFast.packedGroup 6 0x13e427e8535047608e411b88e511c2365c6ec845f12074e3c2c68d0e91c319f417786e3023a23840d8955691c319f42828a5309f213f46c1845f1a1d14d610983370a6a09044398e892b023b2c33e81b10dc60474aab48bd9b46028ca9b488193c2277424389e490e714140838a528a6b084c19b850514a621cc45e8d9703ae14d46c1956d2f2e36dc212845b1b42240c013854904260ddc4708880920735146c68901833a552247cc5052a0a294a472cead04be382a470d7c52b1d21ce19b8e8911c221cc12f8ddc91c3366c19b8e8911b3141452984f909fa117c33e8d0e919b117c62143379192233419b48a393a60a1c4eb433791460cdc2a882850dd604ac09286f103ae07343f88d9b05d6069c119828129ce39ba466c8c911460cdc2a882850dd604ac09286f105de09141178d910c1207343f882eb034e538a464c5050206294a45ec505020a294a451c11d02560a1437888a302ce0a0437192b10d0248fa451c3370a0a294c451824d048e22f444e81051c2922f62a8889b1b0d228e19b85511136389a19bc50514a60cdcab688bd050a04ac27e86f109fe233446c88d51192090c45181051d7a0a0423893671d6923262828a53066e55b446688bd11b2235412484fd09fe23249b38db708e2369a46cc199032237e46a4847106ee37a2466c8bd05360a8414286e309fa04749588adc866f233414288bd05420a6c15186f10dc61a0419b48d59bf211c470c43378a0a294c371811d020a0cdc57248bd917a23342828a5311aa382c12381051bb9235645e88cd0a0a294c1258243020a3b2a468c4f909fa343a45ec8bd0a9a1414529956d050a04ac27e86f111a209fc46c80a10492224c6fc8e190d86034446a48d9850a1bc409588d1050215a4b2f854d04fe182429d850514a61bac09288d91b060414954956291b313f427f82850de204ac468828126ce09fc304850514a6090c46c88e11e7e109422f845b2a923682470c50514a655b427e86c31d6a3af42388f1091b30a14378812b11a209fc2a6850514a62364361889308be1634a3448d98a9a1634ac348d1917a15342828a532ada0a1427e84ff1146224c36188c926ce231c46c8db71b06369c6a2823108e2034c4688d9091b322f445188c9118e1414529828511261b0c2a6956d09fa09241198df91c32375442988d588e22346ac3858d151d23266c382491b9922f6142850514a604ac37881670502232444988cd2ada1b0c45e8249046236dc6c8854d0c12191c114842508b600446d088890a92009c6d387d910e922f614286f10256059c14088c91126141452988cd0d8655b46fc8d83085a03441198dd50c1208a4008854d1112561c6f48669117923364668e0b049a360a466c24904963722464c2850de204ac0b3828111461b8c34082850de204ac0b38281050a1b8c08e94e4917b21d4bdd849891771414529842508ba552477b48a3850a14145298829020a55cc6ea822f1bb922861209370913f007c0cf89aa913b154444dc1a70fe1225e44b80250042351244bcda1003a357a449c893112e365c1218d9a912f09241278e88912737646c182451bb922366fc8d651b05222627e84ff06d521e62b4887886d7159c1b5488588e221d4a8894cc90e721cc76582371d0922066d3823d1ced21f6012937c90ef21dc1278e150326356243bcd870326351243ac471251521ce11f82511cdd18b627d84fd0a6a3b6c3168db690e3151c11f972e90cb17ec2fe88651bf121a627e84fb1cf23b6c78b4865a9de37523c4c7891c812016120880490c754ac74b4853819e03446ab47b98d02343a3c4cedb1cb518b67a482551bf114d629a8dc91b0608fc6c84535ab263a1411e8e0a8a0b1414a9184f90a6a13fc3168ed707460fe4789462d8a0a548c29a84f909fa13fc1b7837d1df635a41bc862d1e26140c3258dad03763c5c2388ce507be347a397c37f1dbd14161ce83990a6a13e427f850507f23b7a282d52306f218b41cc836f1dfe1cbc29a84c10dea04bc72b81f70a0a0e64260811d024a16d40ee87891e5a55140844505a6d21bac37184f909fa047440181dd06721414b02472f873a0e84a91872f06f20754316472f83aa3bc2325c4f909fe033c7aa45358e5e13fc27d8535071e1ee43258ed71e460e8c2f98f128f73394c37a86e309f213f41be8d6906f2162c2c385f71e26076c0388ded033a234a397c4ff09f614d41c7872f073a0e8431683791de11cbe2f9839d073213e427e8edf1cae162c2c3837d03b635b46f9819d2e7514d629485310a6a2d0c397478989f213f427d849f08e234742698d188eab17ec2fe8ee529de39d2397d5230c5a0de43258f23073a3bc2325c3a907423b5a316c62d074e0e84789462d9e460e6479a461989a6488a2e3c48907c6557a2e2c4d32c3914be2978aa309262fb2297c48d091e2aaa293d80d30162e042478a9489a3080c1048b2885ab0b542c382dd85ba2bcc2438aea85bb1224aac42d599ca2bbc2c3936284bf154475b41c18bfa14fc35185930c5a20d43ba8783038107ae12680cd23f5079e0418437080506ee22b936882d3397c05f8478828b153433e9586821b134c2668c5a810b0794183810d05ba24840b480bb09a207fc0c681e505de054448381390e0649a43da87ad10a6240c042825b057e2bb2042c10d05ba24840b480bb09a2) (ReplayFast.packedGroup 6 0x378c0678726824b148c2c7404f8cd2022433e85870b0221cc00f804f0b8e13bc2a3864b0eaa18ac41d8769024a057a325c6690cfa007c3c444ef803e02242778ef68b8f14145298ef30b8e3bdc6e484291ea23d222e3cef30a0a294c220842b1b423d44772404f90e60de41b7804f1e7222843258dc8809f141452985c7009e17ec45088bb089e3cb43258db69177022427c84fd1892311c24484048ffb067459c45c78a0a294c21584452a46171c7a8954b1e5a3d0c1cd8f168b8f109427c84fd09fe369c6d88dad080a0ed4247848519c9013e2a3801f0112141452984f909fa13fc3158835107220ec394874f0e761ff43b4815f033a228445d804f1b6236dc2278c491896171c202404f8112141427c84ff019e000455a8abd157e566c02748bb811222ec06791fa9177022427e8da71b6200bc2388357092a0f8c62a48a18a0a4e4c5294873868602242828a531c1621944398d831ea237e4215973311f2378a439c34310ca022427c84ff019e5c9c55a8abd157e378c1f183791be51e2604484efaa86067427e84fb1cce13bc2fe85fb0f11214e4398d5706863764429801f0112228474688bb0e721d343dc8e9f010610b405547b98a0a294c37184f909fa1bc4ab6844f0f7122ee2828a530cd6384c1bc854f1d364e44a6d844f08e23a7a450c0890a0a294c2a497391d3e55b4a778ead0e4e39aa439c8731b2d225e00f8193295d21ce2828a531ea23a7c1a18dd910e63a342148089067921ce2828a532a46552c1bc8e971d520e6c74d47278a8a22821a1c34309fa13e40448f7086871bc412f86e306861a0404481808a2f35fc6b884351abd0d0e1a184f909fa240a24cc0d3080b022427c84fd07132adc55e848115710d0e2828a532ada097c22f845b112e0d0c6ab8d451abe35c4068887286871414529845b08be225c212956d04be022427d84ff09323a7c7468d970686214c04180ab26821d2428b85150a821fac0f384051d5211c47638e131d2e00b41c4872689331414529845b08be225c212956d093236dc06688bb2a0e387ca9281a11cb522ee04488778e721d3405444998a0a294c22d845f112e109424c88771127022427d84ff2a0e1cd439c873d0e521d343e288751d260d3c6d3854106e6370c6d88ec710f70e5c6d6487784be1414529845f08b6225c2828a5308be126404484fd09fe034c4398d8726ce369c2388ab890e7109404484f909fa1bc427f80831d264d043a485150fd6101455a8f71030252ac2c38ac30bc62afa24cc50514a6116c22f8425011236840668e930e961cdc3fc9507094655c424c48638e7a376a37ac531071d1bae04484f909fa2632316c52b0c8914d60448d5f25ea35fa277c0891c9a4bd4733433783620592097c4fd09f6354476d8d708257064c0ae4125833a393208ec01f29264b34335408990e613bc044850514a6049409585352b02051435f812f08b6109408e8377066e18b4011824f1d7a3ad475988750a921f62316cdf91bd238146f188750a8200943ec44ef824a047409585352b0213bcabc8dcc8a6b02242828a53025e116c22f8425023a0ddc092812b066e14d46c18da71b6e36446d080270a920d3c3dd872910ea13bc6c3412f8112049433e88d0823b022409581250a6a1414529811d1ab235246a8824f0c12351422f887a823b022409581250a6a141452984fb09fe19f42a6811d1baa0514a3486bf08b638146f1839f072237b208ec0890a9a049433e850514a60474097818d033a18b422f88770592507c9a9462d8a9a049433e853528d23902097c0890a9a049433e812b066e14d42828a530c5a04bc22f94690d8639fa097c125011219f437a812f0dc613e427e811d2e76162c0d5833903f25814724824f1b1918b609280890cfa141452984f909fa18b4687845b1d66093c6d0462d811223640924089825614d40448e0b1d0a3b2c1278dc9012218b405946c388525522316c0890256382c765824f1b9214d4742862d024a1414529842508ba3bdc01388bb0d8635fc1bb8f0f29261eec394887509de389a361c0890256382c0ce8e66811302240958ddd04aa23246cd44ef806e13ba335c01f005a064c02944ef8356373a044c2510256094c4648d82810f34f42fd850509de386446a802f0932100c1ab8497009e19ac043808900c20f9409d935106a918b609583371bf23d241288ebc866f141452983fb2ada3d44316412b8aa23adc092c535066e1bac09581250de239ac3618ead10c63a2412882531bb2365c44e8281121e5112431c3370a0a294c3618ead03ae376412a81051b2d1b0e19b85351cd6141452986eb09f213f4092854d11c22394ac38d0f0d7e1b0c22d8ea911263a34483839f10c60baa472c33709f613f429a8e6b1db63a7c4708d97085a020c2828a530cd2239422d8e8d004a24646ec892106ee3a4423894930f761f0439487eb0ff6100c24a8519067e0dfc1ee8e9a9243152421688531171246619b85351cd6241c0eb86eb024a243e0e682ea920f1534304812b0de2089c44d828091cb0cdc27d84fd0a6a39ac76d8e9f11c2365c092842d0a9a18240aa850514a61bac32386c31d12224cad7885315b60bc456992a91e5d23862a683370a6a39ac30481550a0a294c375812b024a1bc408288292ac6117c14082eb28d2191c2b481c70c6d14d619b850514a6)))) (q (q (ReplayFast.packedGroup 6 0x34c6284c5ba6da02b2629c333066a0464a0942738ae209ca628c0d11ec93136b478fa69877059c6a08131132e1ce261bc7110d912dc60c48ce7132e04c2593c01119ed2c2e0908b0782320422581c0fd01e204c257bc7c32ba92bb60d59352814f110c06795d5014e1f140058862918323046254aeb930a3f82569c54b0cfe17c49a94a53889a0954aa149c7a33a095480f4223844614ea4a5c94b23bd270e32b8504937f1c5cb6749bb8d721d2a4dbc3d907f126ce12690ac935f024400d49898d421a9c89b497792ee26224d6c127013d26ae124824d210d268e124907e93430604b3e8a98933355eca5b498b8dbe1bbc2fb474981063a4c23895910e912616124824d218d260e35386a5243525fe0ff8209174525e650981fd149125de12a952c92eb151c0118ecc92e725cc814844f205525ce22e8457237925be2a1854720c525aea56951492cf265423c4963879e021a4afd09f223e063c8744959938a17da4aac203164d253e0ca819b20d5252e12a903692831834114493fa18a430c35390a8927b0c8463c44bd8d3212f249bc1ff04122f42499cae115922a445768aa692574a8c9dd8eda9243093c128900a92332464124823120292466813823d22d5243e83a82451fad241e071801a9207152ca7a48f9986e59dc8a783972281239615d93f291c324fc7858fdc87870a2c1e148d99a0a523246ad453278212a2468c2df2545232601f803b0261174609092c3247617441eb48bb813a184c6df441b88a2106a450c5492b19224e2ac9778911b15149bf48898482576243dc47b017e02ca218c87b0862417c2239042886310bc218904890f7416c830487380d23a62434c2552d5921961c983910b4612ea429c31730861be43068dde9097212c06980cf1fb5212e7b980d11eb9013e0278f329083013c62f47f9809e37c23dcc04f13151e2602788408f03013cc1346b7809e1ada3aac04f16150da602783688e9b013c3c0460b809e182a3a5c04f2f311ce6027922a8e5f013cbad46f9809e5e82378c04f2b9d1836027860c8dd7013ca3c46e3809e26ca347c04f290519ae02789ac8c97013c998462b809e1a3a2e3c04f266514d602789a28a2f013c9704505809e268227fc04f24cd13f6027927289f7013c94c44f9809e2662240c04f24a9101602786f88263013c09841e783fa07fc522412f95c2120456e4089811204bc5be848916f104be247974281132a3454784811521021e32b8680809f022402780872a46232443d4089aa46079c0418087086e00940278089074a0e5c79181db025e4c1ca4941e783ce013c043850514a60e941cb9523080a55b478b41e7809e021c0f383972a4621a404384a38a8a0094226834f2aaa1f120f3c0870a8a0094226834f0f761fac04485fb2e72128c0f3440589f613fc7ad8ec71e5104be0278087072e0e9427d84ff1c0a3b1c6f6404f809e0dfc202812f08e23cb4097808701121414529956d1ea253bc79c8e7d1b6217f439384a389165c9a202c04f06ee3bfc1bf804e825f013c1bf8405025e548c7894499806e06b49c04405811213f427f8c3a8687123c629412f811213f427d838518a1021e043837d009d02ae1f78b70810f021c04484f909fe30fc027872f009e02ac7688039111102ae1da95231dad021e027837f1dbe0f7404484fd09fe2ad42448c3a809f02ac02783431abd013e055804f050a141452986e309f213f4378834d010e35fc340866d1a1e04bc7a8866a810f021c01380ab009e02242828a532ada35c421494930f8a1d447498d4508be22ea1a1c50514a653ec055804f050a1b8c27c84fd0de235fc340864b1a1d04be0558d7f1ae2145c2fd85348157013c0978087033e0d0c044850514a613e427e84ff093210940699543080a3bdc22e80ab16062bac1ee83791e7110160278087033e022421295430a0a294c2a394b1112e002c01794d109460dbc22e8da6825f1414529956d009e021c0cf801f0112101424c842508b6550c09744998932013a097c0891dca04bc6d087390e9a3a4a202c04f01a614142028a52825f541caa684a2810f013c1a1850514a6352406980871b0604bc202c45f0809057e56d8aff05e62b4a097c343010e360c6a4804f050a02242828a530dc613e427e86f10d02382c6878b0710ca19b422e97331bc5021e1a18d490a0a294c0508087025e55b4a77815f1c1504be1a18d49009e034c0438ef31bc6007405080891bf22234041973911261d2428a88d52b21021e1a18d49003a013c06982850112141452984fd0f7237e42168e930e921d2c39487eb0e6e1fe4a83808711aa382c22d8af6809f214c027862b0dd60d0c6a484f909fa171c6a2844500464d643aa85fd0bf604ba3aac3431a920224a6e45c78c2e1bac2828a531ea235c42fd842b0b8e14d4282884b14a514d61a18d491abe009c29a45c78a0a294c7a88d710856171a375c3431a920224212862b0c960cf46af466b8686352421286170c96357c01394930f8a351423483fb2aaa04ba325c3431a9210942828a5308ba113c6a28d71004617ec041864b080611c41b78d628c9702243fa875124e118ae6bf867d0dd502ae044850514a6113c22d8f491c1637240418471003e033c05595650e961cdc335404f90a6013c37545c7811213e427e8c49090e311a277c3810ace163a0afcdd51b06) (q (ReplayFast.packedGroup 6 0x285a82fcc0503fe29ea76ed713173102aeaff98052bfe3b74055505b93960f5a827c9b103f1411e251907282ff05fc29d4f958cc63c3a45fc531117d3cdeaee85730f2519d633a8781079d227e10481ff17b22f442458a9e8873092c44f41eb887207aa0e0c23b038122e621b88b88f1b0f7c3c64015810a00526d7c1351f29056e266815a9b2b138479b4d53a97e36ba4dac5211b292016226880491cf14c447349a5810a26d24afc085134906660cc8d52832306444af47078e0a1c1a569c1ab15a541161f393aaa08712bc430500f80ae3fae042801a8b8f059c2e3478d840a1e327f3c43923f53e8606f90469f2b170c9f44f7f8e0a4e721b2c36528851f4e10387d28e5f165c3974f2182aa2c02789cffb223241d443491268073161c01c428181fa3dfa01cc059006e00d414083cd010a00e41638f211e2500e614085b300b22eac01b803903b616dc04285f111b24f3416a973b11020f844a74f7f81e22102577c3e107d651ec5778ce5891633927adce6710b53ca67448f289e170ab45264eff849e0944817422384460e94bfd4223a3620e5c8dc40e381c6088a140d5af05012c9e21d8b2694ef29dc8224ef19e163bc26f8ceb91db52c9e2208df085030f349858377164e12641408587058e216c042898b00b252345d58eff2e76220416a894f041207fc1f28bd49dff0df477f4d91ae76220410481ff1b210a061e68b270b0e0b241404f4facce3d3a7a8c46908da13842114281863612644c58281023e045c4204b278b9e2c9c02c4f4f9e9e2d824c2c98529713d3e4fa820316492576304895c9e93094411d90909e8b0a6c1508ae69e873d0c14e829b15213d0e55e82a7167d3ce61d491529e6b454c7e8819d21853cce13f965f132d373e6e78f229c9b39340a8827a9b232a7cb5f8bd8886710cc6c891fc9dff3bfc88f4f2d9f5e067484f4f0b9e160e8c1d391a89e532e045b082ab15192bce15482a715e5373e6e782a7055a3332791cb67172a0aac5484f17a13e55248d14f138aee2d0a788c48b1a453c3eb2f8c9c90df0c0c951886e9e1746e48d183a9236d3bfe89283a522313206305847a98bf320462f4efba12e445c0ce8fa69def0e7c8d74ef3a33646541d2918e8447079411182ea9de347048d383a5236d3b9604c8130833335040cc81951a99354e6a08e43032e354a5a4cb49151906466a08191032a3742563c2a7051e2b1a4afc95f1a813b7e30497949daf2dac5a38b5316da15d459a4e159c2a2b9a5a8cb51152d3b461798d2b8e0634aa766cc03176a30045d3857517893b2e37e861d0ce1088e0e3822305d13b1e4ca847a882f005c20b4d8da69e36349af84309d7b1194347958a9d6f0c5c16040198e0200641aa4eb58556590a4bbc0a112ed3ace84790c1217641c43c290a89d5b1d6483a8f73032e419a73fc7130d990ec683b83b121ad2576303809e8eb31d644ae819d03363e024afce43031e375a4a7c95f129e39fa754c6a31fa93a7eafc898b08f93a6e3a594de9d2f1ba43664e93889a10e48e54dd98dce37626a3cd411d2606640c88d469d2735046a981931bad3a463b181609d1b059c0c285c79a82171a2b5d6630ad530860c990d6983b3084611949b183938565b6829518f12d265b0829116912e2e70a8b66967b2e2c54b8489172d043e5998b37167e2c6c0878b3c8e9b1d34bcf853a9d1302e4744829b05462b92744ce890301387e05f8e1e9d130ab41548ab28833106492f4e85a0fe44ec801911f2fda39fe83f90dd0322447a73ec319026139e68348f929cef120434784689ceb2a2c5ba82ab16bd07ae00e81ea9cdf1104aa34e6b86ce006a733c31b0a76198c30696649b9f5d1c57042e186320b846e74e5f95062a2414f8a948ccf15943334e5b9ffa095489b4e578a865cda729d72b1f312bae06880d31ebd2616575898504964162726c66304fd392633182829c83075c0db4dd5827e575a4d0c9a11baa0a94bd74dd59baa2aaa713cde9036d387e20684789c33574420b946c9c2b2a242448b628d371a6c34b8f2e9c271bc49574e0b954e5afc60047078e0e1bf469a4e058a8a1524b4690ce9bf315343a586409be70e442d44df194ee41826f6caa7092230026f4c5690e71378e3a5860b08d1377e37786e10d0135ae34b869b1ad5361ec00927489f70c6420284fb1b0d3776379812908f937662d48d0485db1a5c1764dd5851a2a6a6e7c131012a25026e6c52f17d13726035899e9b8754841144db78cc610126cbc31d03ea07dc01d8d969b6300ec0c44dada14a42241208fda9b4f4a541fc491f824e247a6a8d0a31aa240b259dca83167e122459d4da1950657a459f4d9b83da0a0a5a8c29116a1365e2e3818882d34a440b44d91889210c26c6c431089a4d3a6c3c6970a75360e2318d0e9aff287c4e88291143531ce0978c72996f5be466a4c73996a32dc2448ada825f04bc2478485197d317e6398c5f199935c609b89d69adb35b4224844b235535b68d3844d238535a6223902a9acb276c531849314bd29de2218445087e47fa331c6630cbe14ea440ca77110135661f48d589ac71c440f080bb0cea0da431b4d5f8b4610126acc3eb14ad355e38d850e9aa308f48b74d4983022adc2498c489a8b480490a839d244134f62ce853a9a3f0fa45144d1d8a1a0fe2680c09f11e5317e14c8ae098a3) (ReplayFast.packedGroup 6 0x2a125a7c2a5169d0a8610a916e852b0a84921428fa37608fc84f428985120a54559828f155d0a5615382951819423646493809bff4e040088dfe9e7f4914afc97768a0b19e433985050e963cfa2b8d26d248a11dc23c85712bf1419e67681832bba0614061979ea0b708d483949c7938e425a7bec24b20ed3af604a822a9d0b48d488b4d1f87da347a692c9cb07a1341eb91832d2cae34ca593cc2305e6319a53bcb2714ed33de2d290f29923324417a8cce99eb11c41d64cf384a25c0a4a5c94b215132d69518058916f135445b4aef87da33ca531c44d218d297652e89db0916298a51dca7905e628ea52fcaef110129461ef8a5092ef071433147818f02200a4b2cd23090a2c4a470c4851a49236646c88e10906122c56d48e195ca121465d48d999862b742488cb48d831244547441da3ee08fc8be43dd8e52557216eca5d14be12244ed412d825a0944140c23722fd04b685c823b211904561798c988157110421591ca80b3259447040399a224b1c68340378d721acc6db403595ba121c572403380661bcc1bb812908fa0dfc09686f707ae046c372925d063a0c5c01c889907ba3952019c08524960a0401982dd0cfa5f9402c8037006a19f429b854d06fe00e41be978920ce219c31986070542236c445403380b200cc01b803526720a042a6837f00720ddc1be82dd0af219e433e86730a6e56bcb57841d11b2050408a8e8512ee14c43a580ab28e65aac07d86c103bd02ae27c80ab03e6074419a4977a0b6191c77680aa91b319cc33c83cf0f02357c47c441d85020b7433e8059006e0dfc1be95af1d0a4ce401a85372d5e0ddc33c803300724f5442092b1015617441e940aba3b2480405542dd80b200cc99c82810a9a0dfc01c837706fa346c09288d920b60b74320864501fa0e4caf8958a85bb0dfc01c812500b200cc2a6837d1082191407880e11d790a0616e80f512ee0b7499c83770502045cbbb837f00720df49338cf724f24ca420e860f0a6204fc07e91f1279125de962837f06fa0a0416e8377022e5ddc9338039234a5cb4bf98cf520c90b7692583770502016401a977710824ce41bf803906fa25dc16e80e1083a49e466fced311150b761bb884106fe0df407885d111610a0614080f505024ce41bf8039024a0df492b82dd19be4ca493c8cf7827e222a66fc2dd06fe00e41bb948d0dde04fc67b42dd86fe00e468d837706fa0b740a08d0e85bb5cb408c811711b24e942a891a50282554466f8f7c8503492c1bf803905020b7496a925d0dc233da92ac9671a1d0b76140925706fe00e41bb8d0f2886523436f82c525624902140d2c505ba0dfc140850a85bb495492b8d0f06fe00e41bb837d12ce26549d282dca4af495c925837d24cf03f42365257908203a44bbc37d050211b216ed1a505ba510c94882c504c625dc8355255824221027aac699097533d61f683e914bd33961278da885bb581c7aa82dd07be339467a51e18a3e4de24bbc18112ee0604598829915053b968f08fd6812b0254772524b81d203d44204d8d82722372251cffd225244dc251910a8867120405944319b1a10c42258432a4931c6c38a8642a4872a141438a8892ef0ab44bb524190ce5db4248888a85430a84c155065a0ca586291ecc63157e122462a523b9abe0e3a73ec099012a39f4113522f9cbe390a4d5c9ab20ea3fec12a9126a457357c1ca4b4f81720a2c5a7521f849e487a840d07b2102563c839521f847a442a90ac4dd29490a26150829b05122b12909d0772a9244a2908c43b0886401a802c443085240122d1c59f0b46145c68d51f1a3e20e4a360c6c12d3d42de85b8a92a417607c54952098c12191a903c249046641ca360c6c10c6207947975203a232110c7fd5201a3fa0a8414d89d715c60f9c56c51fda0ea3fec11e9108a3f70fac68651f9ac8e11b28f8c37728e622626afc59f1abd47be1108282901f5a6440751edaa5e5a7a8f3d81d1895478e8f183ed07be28828f1ca2b07c231027a6cf4d07d60fa44fe49ab93563f5c125900aa3c3094c84351d9ac065e9468f51bd8476094484749a39346400a1e5c3cb2d3d469689d907f22ae21a48014e5f9d12397c8bcceb52d0e2daa8bac2210035396e72d9076a2070244b8d50fda1f62d044f58207163543ee87d81ff041a2ea287dca2b0402280a1a1c485068543de1e894732d5143ce34981c8a1d7400c12a915682ff05fcaee48d191a211a2856d0ad1ffd43a614d82a115b525de14b8aae8e9b0c6c32d87808ceb19ec33a426392ee098a2f5c5eb0e990f767aa980914ae0f7467950e391020fb4b0343dd87ba5cf286dc6d727f1434e38886ca9b6f0c6c6db4acf854e0a3c567506ba23241d4835833ca1a31c4404350cfaff230f285fd6231a1d203e4078404a15b10b489e50ab8e360fe2849d83d28e52d465a88e1482ff07140bf507d826207b429b507189062c126add5df1aee356a097d47324b10226212812f0112082c832d0652e8a2c3a832c4852fe1362610690649303400c83f9157221e11144c04c3d9bde30f4a8a4b499b122222092c52b02492b1e5a48ac718e20a5456d4b5796ae2d841798b82a0db48a41fc505fa0be5bf2835d3a7224d419e44c89b119ef4ce467b8898a0cb082c524505f888210f489f43e3a1ba4514887888522a10b761f182dc9dbb3b7482f8201041a))) (q (ReplayFast.packedGroup 6 0x558407c463f8dc218fa3aac0950ea914b636f852c81f33d24b3a40ed81f203b409852af849e094482452a99446312c1f6860ea543171c2ed4115822a345294ed53d29ea12fa94cc6f1263d183e5118c2d174a312c09c928e8503183c1408474a4bf22fc1fc9409265947fe24681808c1f47fc307521d83ca16ec34686ca99ff429c8b9823f23a1328ea2286490c2251d264fd1c92a9242a2171c13105c63af2456c997050512de348925f096e265c67f87a32a69229e45388ac9917322c65e82f119350a0621d843d050242e2648c2f1193d2c9e5938c9105ee0bc465151ff887610f48e851e5a4da343a8e6cab115860bcc5594b27964e30ca173ceb92dca0b9a456c8ad23fe10a490e460fa3ca11048e642e785ce0b943079610a52f4ed481d528f8b864ea293fc10d18cd436607084b891d323a4b724e7dadd20fe259ccc0f18922e9459c8c4b21b2288a474ceb9254511d673e88e8862b0c5423a478f8b821e3a938d6e52b8e4a8a4dec5530b6a26f401b472f8e5e200a8dec469219b4a4402c4f49a37a5a5273ecf49219a08dc8c54cf39cfa08a24a5ccf31295347e68f97e2a4af0164948927899e733cc86382531fc1474e0b38d4101fa03c44648dd2a397060455a82ab18552bce5d18bd9054a2a7a317caf319620ab43174dd381fa03c43c44c7d845e090c6e944bf8d3212fa638cc7123960a7c1438c7c98e3472c638828d1975471e1d2839b238d0bb61769198a39706046168293181d46c601280211ec9228e34686c8839f228c6bf417f839e05fc2f9930a8eb31d6492b49a7934e17da8d3c4252652388a8d0cdd7046e39a2879cb6705ee2e5a7add617238a1a948e04f0ba26e44d435091329def47248e9839f23b93ab618b922e947728ec5244d6d83b63ab26b4cd6d204235a48174dff89a600626c8cd911a7f37fc69f8ae09bff0a9414e8ccc9bb351d475c97649b23060461982ab157934fe14f8b109903094c93e495b92b632041d48ef6969f02c4074804f0035256e8d491c1073a46c227dc4112b81076659a8b5305ea2db20e7c58702fe13ec042858b0bda152c2f88577169e16cc39981d9039e3c6c9598f5a89f705fc4ad81dd09f5256e0ed817e89f705fc2c580850aee2d0c2f983810be2152c2f68ead2e76149c1af924d0cba102c4ad8469084a27cc27d909f234651c419e417f8b1605fa684cb091626121c58c4b4fae7634fc5a7463d8c6a18f429d4c81a34e0e848d0490b92160a221f2c3e513992de629b828892ab25545b1417f82fe0fdc985817e95174d2429d8d05190121ce7db82551ec51e2e5bc8a8d09162e023acc759054e3c2a3acc9d705522792317caf315b10bb68c783a923350ba617681d105d117be0e3853a82ff161c0bf43e59512080c540428f96d6080c596417f82fe5f9472f4199833606847bc417f8aee05fc687852703320dbc1bc81650eb106660bf85270332343c2bb857f010a0a3c1c085ef0bea0f94733428f82fe149c73383732ebe343c1b385770afe419c94985cf12a260440e285a91de2419c2b8929312a2547c976417f8afe02140bf83f306e617bc317973b2c92387c6d0828f0fe2510c1148101132a040c47b847d15824e2a147c577010a15fcb24853b051e4b14b248e1f288608a42bf8085132a34244b3847d00360e440228dd9024204640e888f708a20422317c17f0bde15dc0cc8e670c5e21cc3c59465126702c44dc478b8f164a4a439c1870f17004429a462f82fe02142bf857706e617bc2fa819906f2399c1f28de30a765f9431781c5258a077c083830d2d1518be4c685f50bde4c9c6ff8d9104ee4b148fe43e5a4e20a3ea219067038a492a0bfc577131605fcb9d828f02ce18bc6a0836f248a4a3c93f428f8afe05fcb9d887321e6262c926828f07ca040c778428f9b425cec1b781652c92387c23b822908aa27cc14743e5ae7649346d091cb15222a244e68a8b12660f94a19878b152d472e21291cb2a924b144254873810a575c42481172cc6269a0bfc5770afe02140cc8e6710e60e0493f95dd248a4a3c9b3879307aa05fcb1c8deea51f361c29a48739cce262cbf28872a4ff15fc1c095dd28665a2c11184e129d9399e962873290e715dc1b78e6710e618bc4408a5f223e3ebc104804d006a5c72317d4430c5d399e0c390671756364452f911e926724cc54489cd15162a041f28203223d0a56205846885130a2414a4dff8aee02142bf93271cce13ec6ff49f393e658fc4fd527d8d46556a939c181091a124455e52718a76341430584768ec71d8c0ae4223844646a4a4391a2a46b3ebc06790269c2b445c91a906a96a32bac5414acf9c2a2b3c5a84295852a5352575caeb263145ae1ce914e9efb55248c7428f851e45aa3dcc1530f713db61b989b69d0b48d47428f7d226d1ee63dc85049d3f41fc7cb819f223d1d6639994431d3d1cce3998ead0eb23db28f8d1f1204211148d552678de214ea930c54f26a5495e4e689ff055627c2925c569285134fe92692611a7e216a921d2c71611480601080251ec547c62208443205d16962a6858e8b433cbc2d085a509fd3cfea218f3e92530134099892895930a5c5644f119e2234da317d5f908f918a631785150c51472e9718fa899db04d4b914b4fae7636846768b4ea2df09448ca50f3810a2eac1af8e1f00352d3e5a78a95051a) (q (ReplayFast.packedGroup 6 0x2747359442a19b183c1b283e325ea5b4c15d90cca43b2c2c0fb50e1961626da307c06506ca16d4388921d0a5613960428f2e80cb0d9401e8555255a16f4307803d0aaa4ab42de859d0b3222fc27290e106ca19a41f181db28ea4cec11382bb00c94cee02c8d1f13014ab601e84eb26d1139601e83650aaa13942de92ad0c1f1c6c30752f5807a15542de859d117e0f8c04288992f12005497a895e89cb00f495684e526d14ab601e836521c20f8c898c36f0b1a059444c978928e629544a550e186f200f2032c5550e5e046c1bc836f27aa349472a40158b7a54f445f89b500ca0052033c3d52bba019a6dccefd13961dca67cd1570d4a454a1b2c36505911b16946910e86cb06c40d5803d06fa0f8c2aa836f06f20d9436284bd14f651fc6924a7ba006455c83f82551b71296652c83ed07c233e252cca7b07be29626dcd00322ae3e5c83f90dd0a8e033c44b46c5807a0d942aa85bd035602144da836f21c10d962be803d06f20dbc0d883e3010a16d46dc92ad06ca5e0cb24898d2f06155413191312c9e1b12956c57d010a36e401e837906de06ac2aa83652f065924161960503aa24921b2c03d0356155416185b506ca4ec46875131a1c64cea770c01d2e4133d6956981917351e061b6944287c7021401e954b07c612f416482bf0636196c33f8781061a3baa639c08506da295e52b83f8897b4da401e44b79dc2038425e43e3807a16342be81ab036a063416181dd0aaa06ec9c8926d084a0dbc1bc84b7100622fc2cc859d300e02c4a3a8c731a4a08ac1f144b78aaa06ec9c8926d04b6552c042863f2f0614b425b80911aa654241e88a552f9e33d24dcc175137144ae32e887a936f0db44db4cf5a1ba451430accf522a114b62968614a1af44ac86b9131110a442a9a4c09312cd00f601e9341836a00ca692c085117e53d46928a54a5e3112c978531d84c6347a960d2c107d20fac53e52f99dfa0f5a8e8d03104aa4742954cefd07f14386161932f1b46510cb73441d883a42c278fc3190449360e5528881040e581a392d5ef1b06432a198c3310e49365e327969a98432afc4e8820715312c1e78f96cc8e9b257c9ed8ff4807b077487088030b3a16642a596fb007a2c1c38d867d0b1a145c3a68d9703b63082583d0e1100616642ce9475007a152ca7a970d117e02142d58dbd035626d4a9781b103560214a2b8285160e4a54a3f84e70ba21b7c1b98463291a108a583d7db160e4aa482f81032e594b6622894fc98430c5c5d7889918414b1e96c8f92a1c34ec401e4dc9a10e43840c98f9c95a736dc16348e194a229841f08cdc8ccb1244470426f8906277201ec1dd007a200c2cc854b2df653d40f281db04de0c5ca4c813f0e5e145c56982b72a5e26d436f81e5258e0e046e48d0f169e19926e4c36719ae3722963c1e506e60fe4a4683d91dfa343c0588665a37a2632137c03d100609bc33f860f8b1a1d3415f426f83ba075401e88030b3251d42a596fb29ea07940ed85ab050a1c9416182c92a5e0c6c0d58781136a199413781e50c1e0e046878425169e01648bacd1f2da65d4a5a7c0f5169d183e0f283db06e60fe4b0283d9160e3bf430780b122e9183e30792c70206417a16cc1f305b207d28bac0591319382e6828e18954b382cb608aa5155543de0cb818f1ef1434ea8a90f69c27104c4a34c73810a200c4da960498434ce42208e62960f41dc7c88c2126391ade3598e12807b4e3401e45d1ad7a11b216ecbaf2a921b4201ec30d007a1a4c0ea947484430f5c2e88b06807b076c01e830d010a16d42a585ab050a0b2433e8677118615e479790d309d607540818e1902921adc2df822111325cb48328c7305ba0fb46c1c94d2751088697c9340807b152c2da80850afa36e48ba858d03560e0404282c30636198cb28899705064a8c1108609003600f45818d82a6830e0470c8792a2eb16340d5808507f20b0c331899705061e8c8ba533ba25e455c128907ea6732ebc4a995491ba14cdebc29514a66b5b0c997848d2a6d41366f783d890ef21dc029501588ee343a209c95f08263fd647981f28f0b40dc7fa9015209a1e14829533382ea006a7a8c20d1d1539de73b8f50954b121c2498aa49c9f08340ff8bfe815702ac727528f82720fb49475331a65e5b142419536a5974b2c0fc532995f6276c1078adaa64734e466a820f14fd4c7e6d18491265d4aa664592a8a63b44a489b844124254c66a0d925ca62b31a46f79228a62300840128f5c96af2d5c909530d9866083c631530996822cd44f5942516354c1e4e8820f15654bfe6259399185941ce11c921f20e519d645f953d0cea0f2a97ccc6907f14bd613580588adb110caa4406787a60f44033856c897b4cb4770852b0979356646482710f1129566ac8a54a5e3111c81852e5a07e11248e846159b721a3430a52e183160aec0c34d01aa5e3924161494783e604840938d00924b251c492513d884e44f2307d2e12e5a098c460860ea5c35f9ca9b52cd878e0fe2963cc8b0c1d47be0fa895f03e61bbc37488f301225c5a577c8f303ed2b5e059899701220a0a492c95f03e6049c171d1ef11e509b6136826f05c6249409846758cea5182568cad105e20bdc56b4a579dfa0f6252acaef14aa0f7c52b52c194f20fb469a47078e0e1c043858d38a5434a8420250ef9faa064c8774f499296) (ReplayFast.packedGroup 6 0x155e31f8d1f2f12469200ac0150b0e223c2ab858d1206166c9b481db0c7e5e24458490386f20dfc48188c194ee222a458d1a52e9223022abc0150b0e223c2c686d30a96155c45f936929ea4f2499e88a7111622c22abc3790af2152c369858d0aae00542c3888f117e53d469e94a528ea40fc4d6904f2ac245d409388a719d22ce200ac5870029240e7a4972d15d62ada00ac88f010a240ca54871b0b1a1b4c32d854b002a3a3444c8103279a0de41bf972d15d62b1c6b68a8c920754f445f888f0cd202142768de50206240c2a5858d1e5e34f494e940f1b9627040ed863f11d2347cbc489809383021401988bf138237941bc8f6d207e0464846889903b61cccb968b56a09f22fc4d6812724bd40fe1b9906c96672ccc5a282f316693cae39d800b00a53bfe118918e9d6718fcab088f69c3351c431f42e98d2e0ba26ecd2591bb131f663e91a0817302e48bc4419810a413a072c0e508311c1e280870689f7138427d4e1588be592a4dac085136926be0aa89ae9a7b054c69e4b7182a22dc26e9c5231c31214e38e88529877054461d4749885a1d226dec2f71e5536862a59358896f12dc291932c9a930d8c97c4c73866a5ff41994c5f8dbe4dba60ec0b1003528d608480dd01c2108a4e3c9a1190626ce103960085332e545a58299152126b604289c11ed924ae1f596ec8f4303440698f688f3f05cc9264785a4e6352232fc52b0cbe59922cec8f30aab26c40fb4435886a5ca2274cc5f07d628d21f1d46502fa0ef63778f0e83770f8c03292fd03b613a41f1803d0aaa16f42ce859928ea5bec032813f03761e8445f808529321b7c9b484250f3e016468f892b02124f24870812101ba339c3b98c1d077a26b490e90fb0f0926b6211836729191e167598785004652dc3b3874f015a020c0409184877b0ef4897492b810a03c42278dbd18e626b44db479f87c600f427485550b7a166403288bf2a7a24ac9a843e383b60f8a3bdc1a723dd14d61038a388a5b059c6a0853487c713a445f85ab0f3e14b43bd932107c626cc08189c703aa03a463495351b425c3486c86dd252a383a6d0c1410a1a1b84916893326d24cf445392fe938f445c89391230d4a30e46358a2f02720fb488f93a907e2170462249b3a64216acb699117224e26cc89186a5175a30e4635928f145d0f8e990877b030214b42748d1f1b42374cae48e15138e0f8c0ea8c6907f246ec8ca86a5236d271e88b912722462c9c35289c69c2b040c3cf4dd39b421dec68f9321030214b43cf84e91ba65e241f1810d020646dc8e183f92c7a1764a1d92ff02ea24ca6d0c52d0ef64c840c084e90f3e5b4c88b91271366448c3528da09ba726cc891810d1b43271c63349b3aa9638523bdc79f09d222fc47b956101221924a9c81d528ea14d43738f0e8a5b1e7c27485ab010a26cc0c093211cbe5b849b890cd193a53a41f687050ef614b40b381b706fe601a64ed2ad030114b60c0852d1b22134c4e3c493158526ce04293211d0a4dc497a482f898a2c323cfc63f26421e7c4d9814109c654244e381e103aa20bc9838c9d2c1a487264ec18109ce4d32417d075224e3fec88e882f21e1271e990863f2da63c4c9ad93f526d126ce990863f1a3e4d6c88096d28f3f4c8431f818109d222fc2d58085262e5b848669371063653a41f6879f028207544cb89b3138e3af41158121002204246e984e707e24da48d249c7810a265c375947501be087477e86e70212474c787479fadc253a40c090cd0a5a3644269879f175926ce0c093172dc2433413d83ed0e0a059c3bd92ac8c7f18fc81f89c713663f724e3c247048a3fa231fc9c71dfe42941298fda8a5b06046c896e11d164332274c4e9271a0192274c1db276213a4835941d063a16ec042863f1b423274a2281d5020647bc29a8177012614b26d0c03326be368231fc4e9010a41aca0e88f728e2558464e812489d341ac9ab84e90c7e075490e5357810a3bb4835937126ae347c880c1d522014d6e9ad8f12a6e3397c64e9316a6af41ac8d681d518d141ae0ed906b07b64f3c68f8eed26ad4cee6c883eb2dc145d644c8e84a0d7076c9d8906b1dda4d5c0c096d3267541ae9d88eed22ea0fe49ab96d320d64c5cb74898ca2eb3bb48b796d322ea46948ab913b088e4db60819152a2df45bcc1a8247049642a29b2c37307b14d8e9a9812512bd4d8630d976ca6bf4d4c399516fb06a45bc84f535b86f2447a9acc57d0a753df67be9096993b32749f994110dce1bbc2ce85851b6d4d5eb648e84a35b0fe452a8984a2030784634953507f246b4813909f220220bc8dd533b86f2447c33691569e934cec7a4503f8492090c125903ea6a308a40718226a69f445c893823b22114d3624892fea60f4c1c55f4c9d82e6327299dd33b2016091489b533b848e09347fe52f5add64cba956caf305562a62866d5e118693d2688b912704a63fea5c4c09504491b063608b89090a2a52360c4830d8106ee0328085007a1554aa593910376516c18380b1271a1e84b7d85bd117e31cc2cc859d1b7251d452a81db1b7b0c1c7a4898d29321b7c763492b856e36f2307c6d7015d0f8e5178c6b041e30e2032c1dd00c90d962c6889880cb0d941f18065007a0de42cd43e3807a155430785bd0b3a5bec3d0806506ca19a41f1808526d2076c23390e1243a433499d92911256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e00b80b29d2f114c707427dacbe09f4304853a9217242c72f4e8da62e390a3b6c5610ed939e68fa91eb074247ca3eec3a90fb939de3708e96937f0c244df4e3994ce5b4a705c68f28311b9e26c84091c72143437396249c0b069c0d9817e9bf3007c78a4de58482576a6cacd95003521de00e88769b8728dc5278a7f0f2e279a6dcc1032745368646482729b1b30746874d71a3a2429a6b6c51f0a46370a6b1c39b2299356622793909a7b11b458189951ced34be352898922c534968af86a322c11db60f180310ed933fe62585ad189d33e609294de8d931b8437486c898cb43dcb354c5986363ada624c1a3039a07ca5d5ce0525a52d5e0a88043003518b628f862c88ff341423f497f92fe3e6a5a8c6e518c923c648c88f09687230c61b4b3b8dbe1b9c560845f0d9108165d68c6b040a30e259cc26b264d2c7661a922318c52b1e41c874f1e051e2e4a6878a937b25344de813314912a365c985ad172d2a2e4fe85ad14012a06093809f1df90706899916122be44440e090f88ae7071c0ef45578ae6155a537c3cd1383161c2c582c8850702144cb8d59050526f64a6878b15c126b61d19140862b04cc18a49819cf241a47bb818f1f09234e03888d292ff3e247c88f9d03823e324a0c40d1d8d05a6a218168920755d455b48bf846e3fe2458c17328751aa613186a8825b04b467f4803898e34ba2d9c4d30b651e2e09d8d708e5f3ff490f90768e4b3c7c4a046c18d8244fa354c6a920f23ffcad9910c8d53550c35490868d83550c84146bf90ca12e235cd3971b6207d235bc3eb0c311aa6aa190471fad197e62c848918cd175689d8443200516f61be8f968aa70fdc687410d821a49fa217ce9f0333066479643cb8d821e2a091c1dd002900de0ff8bd8802b021400a81230baa16f49b48085079600542a981230b6a1acc35c80370cbe5eac2ea9371063a16f432289bb0bb2181c0c685b90d7e076c9d883f914aa10bc78b45bd8b6a16f22eac085002a154c09185b50d661ae401b85d50cbf18dc32b83688bab048c01b831d002a1ae435985b92531165e8cc90a1046e45b2217c3f914aa10ba1e5c123002a16e401e86b3006e16d46b186b90d7e154c04283cb0d520b0c4de817328d20de4a9d85091a1d0f2e2dc803d079626f49b443cb8d6616d46b182c4806f005409185b5010a165c09185b5002a02142ea80370aa6368431a9390806f021400a8123006e175435c85b50d7e154c1e58da10c6a181c304926d1c9a045c2868d0e8797021400a812303b600dc2ea97ab0d7216d42dc86bf262e368431a86070c060f2c1bf83770a1240521e5c0850d661ae46d086030c0e18d42d581b707963be472892a107b626ec23b83f12c0a16fc39245d5824600dcbd580150d721acc2dc88991d5a4a6201bc0150cfa048c00a85b9007a076c2da8553010a197c35482c3006e59e49b481230b6a021400a8553006e1ddc2dc863d08aa49b42ea83792f06263452a907f225e093c80146a9a71a048a32fc1230b72005435c82c506361ada2dec57d0c7910be8db91a3085e46d22ccd109222e08e47fd45978af218da27ed00f036d0f2e0db8e510701048e09184fd002a16348f6412389fa00541e588b1010a00542a981230c6626c418e84fd100616f210bc0e30391048e397812309fa005401985970c86085c757888f0c12197c44c818505121ccc88b9075221208dc599930903724c4a2cbc0330e5e048c27e80150aa60214212859908c247b444786332a7a226429d93390b2d1666397812309fa00542a996fb0b7a47b42cc888f0d52064427f48b189fa47b400a45978b2e200e2cc84fe8e5f00542a987f08dfb10a47f146a9806622645758a9715022a244e68d8d152519d61bf81b6824713f400a8085007a0f2c23081230ce917c637e86a889fb005404284fd0eee15dc2f885ed16861d2c091c1230236305a27ec58b09f9152e13e931689fb021400a854b006605fc0b38d410aee2d0c301860509f9152e2c5854a8b671314664410d821a1314630454b8b660054042854a8b6f43cc59f454b8aa619f49c585f10bda18146fc8db71d6d01ce09c94a300e514de0f38a0e8377080c58e410f8a9629bc2668a7880cb162c019401580ca50840dd803303aa076c0328537115206ec2d985b7002a0214164810f0c7e15dc5a18e0b1319043e45485f301d2040c60e817f0e664acc7ca8bab08ae328c1c9890911ee12e408745f3816214b22b9c97f3045155e4f58a1f03fa280a2a5c4d3098a29ca29bc537002a06ec16492fd00ca507c08b80850e420c5c2d985b70bda2a2c6874537802a01940dd93690be600cc78d85b30b6e05fc1c092452bba15ccc0881d50f2506ee2c580658376005604280150b0e019438888c309d61b2a032c015294e076c03244bd8b1a4b12032c58d0aae12f42a58579117e34f4a7a96fb002a14dc1be836f1a4a01922abc3170e5e223a032c0150b1a01948b7855722623a7c5a84557a2de109422b845d2f12447c89791571f2e41fc8a88cf9087114de01e888f0aae1094058808515de36e444c917514aa5d4a25ec01506f200f4a538dcb06fe152c2bc88bf1a7a53d4401858d135a0fe481f81210232049ca04908d281e14dc0ed8e190e662cea00ac587097a0052267c4cf1892135463344cf899e134c6274015810a00542da85bb21a1) (q (ReplayFast.packedGroup 6 0x83c97d894889fb4934aee93b688473274579829f053a2aaa1ecc65b1e1d0d8e23d833d83ca2652110d02522d208f484e40e583da077a00ac221061a005407286cf01fa4bdc0818363254a5d849d8833d0f0a016431f96e507574794161433d87b20884186801501ca1b3c07e92f702060d8c1d586c92ec20cf49d881a70362073478781f5262e108cb598f49117a51ac82e95368847347cb0f43d984420c3400a80e506c60eacbb081e527620dcca468d0e86c70794388857b0b06228a13ed3650ee503962a6830d03ca08842be868d0b1a005413e8ac1260603941ec8363115a0b0a1b1c2210b1a4ec427e85c91a1e4ec419e82210b1a153418681e50afa1a3400a827d260613f456080e51e1e4c5c73b81cd03ea17242e583d9084a18f431a85a9071a166400883630846581488490d52242221488d459984fa0c340f28c1d115616622e5c3f914aa581488f4599861a0794110857d084a13f42e4801504fa39dc07281cd03ea153434693030b1a2b04787931703660f640c6833d2762339c00d8c1d013e115477883732c0a446c7c78ffb0b324354575803110ed172611081cd002a0c3413e8e77158215340f2857d0d1a16344ca85c90c7a4ecc96f8df28b9315343228c271ba513f6186801504fa2b040728f0f0a9a0794110857d0d1a4c0c2c684fd0a6218d469693910ac70e544dd44fd861a03942a681e5044215f42c6853b0ac6309c05884fc8ac70c3400a827d1582039478783d90a9a0794110857d0d1a4c0c2c6818d2762309c98b85630b2f52344a08e6a8ac710942b184551efa26342cb8d510752426411b91668ac707942b185971aa211941bc83a711e1158e763898c87b3039400a830d04fa2b042a681e5044215f434686090ac606c41ec456381ca0c340f2854d044215f4304853b136a1a3400a827d260639dc560858d031a0cf49d881df0ae64d14ab1856328d210941619527254649b403f80dd021204642e4877314aa581483f9155225e400c127854324d5158e2be83d99e1e4d42072c54d061a0794110857d0d1a005413e93031cee163419e93b10356069c0ef81b901ca182429d93450ae60714ab183d901ba02740848119184e17243b98a550ac517264db84648ac71dcc2b18d912dc21724b698c9d0e7e472a2e4d2f51345158e8ca911f213e409c12796d287b3006c0bc822c81cb08841868015034e077c0d5854d03ca15f4346827d260639dc560858d067a4ec479980e51ca2062c61e803b07b20fe452a93172462587a072c22103560c3400a827d15823ccc0d381df0a9a07942be868d260616340e293330a7618f407293911bde26ea13ec22109d61634613827c89f32534196427d820653ec13e8149061a00540ef822101e213ac2be858d0a9a07949d8853b0b921824b5581f10b9509f611080fd25ee040c07886bb09d615f42c6854d067a0c340f293b1034e06c40e68645184e266c13e86070c12251c2b184f91502172e58189951a1d158e98b8e431b260f4645e96d2802b0c3400a430584ba302a110c30d002a0f4419e830d03ca4ec4182854d0c72088408180f501d239dc2e58d1b0b1e159c2b1866b0c62116492384ef072a295a318c30d04420cf41e883050c72040c73b85cb19f1158e0588cf884430c3419e83d1060a18e42a681e5044218c496285cb18fe26c4b5285628b97079446184fe84430c3419e83d1060a18e42a681e52762346c092965b0b1e4d4c2e485650ace22ac110837f07f2172c3d18109003604641ec83950d2213ec67c4221861a1ad411083928d6b0c340f2948d276257c435a8a3508ca42fa35ac119027e07e444c88f88c7315345a881030fe205221d5c6df07550c16182830d258a077a182c30d0d9e040c952976107a20cf49d881cd1bde4e3418285b90c720f549208a55234918e61fc8373262916e60f28b42860b4e340e6830d0d9e040c952976107a20cf444c830519ee30da182d38d1a36072418296e522ba3ca41648f1287a305942a7833d061a07949d885b929e613ac1bc801506fa0dbcbb08ac11cee115431c948d248e346c9a9839507a229547c3973a8b931aec35a874b24cd16e62a785b927220c340f284eb1dd516e62a7833d061a163c9a9965b29e613ac00a976108c222ac16482c50e2e04fc782949f1166305a19ec30d03ca1c4c2dc8c6d0d9a4d2ca7d87130b720c340f28c6d0d9a13ac9a5857f0b16161c7238c27079a16e4389830d03ca0cf42e48ad29c8f162c9624e059c9a06240bf4dd7a13a0e7c8514d71a55e35c2679c02d032637e263ec1b11c09172e09080dd1c8d172619e83cd061a079436485c90b9618dc164433d867a0c340f286c90b92172c31b8e7709d6173c0ef81c91e0e0c1219ec58b079a0c3467984eb0afe161c38981e518da15dc9a58e9b184e0c6c38981e5114618dc29d8e9b10b6181c3048baf1d0e375c74e8c7d08520cf2679c713061a079463686cc8ec7150c3b149bba62e256a354d7490d511bf6809839f20211ace1618ad5059109b61368cf28bdb17b422186fc8bdb42cc2168fde8b631c4c2a686b30b6217b44dd926687af3ab41eb4cab925232aa1fac3f524c9319663292b884e706ac1394ef9870a411262dc5fd0102316a75bc20b054e0cb21ebc3f106be335ca1a83d6919717041ef88ca84c359bc1304ead87e20d7c74fc6e12631) (ReplayFast.packedGroup 6 0x14ac3038205071e07cc08c81f50dc2010472381db1a3a23e2102c0850d32040c25d419181ea040c2f993771fe901067238041032238740e68c6903b6040c074877710ca256c96281cd27e638920c8d2c5039a391c02081630ef501f69a7807d185103069a7822f048e0142020c041018222640e681d7010a046c6218ca3169e0aec0b497de8183010404896d3039a076c0eb80150206328c29683d92d264bd4367885f160d010644c81d703b6040c02080c10346368c0c882c3294a5b0c102848f2a6d0816a5296c3024e021408d8b4f2eee5eda0c8c8992a76600a060c12701d25b4c00a8b07040a38743bb819112b63bc41e28864808307340eb890901ea03a408196d303b6021408d84810262006c296866b0182010406195291c725b1421282dd002a2c1c42f8e1d08ea5bc417b82f5088e28e223ad16521ce465c4429190888f16b410782072dee466a16ecda30d66529424496c2840b217c0c8ca6719d24bd208dc11b020611ec2358baf0322218c10286d1004e0b747318e3d1cba111ca8787650752209c730887103ba1a9472242dd82020644365820508f60b742358475063a0c5cb6946cb862e0c7416e86e503221bb436596c309a62c1a102c88d039a11ec23582dd0322350437683190dca0c7412f81d70d9608147218eab1d0e38b473486a503c60b345e54205839a350418c831b040a398c71e8e291c8a097416686a518dd08160e68d4106360c5c102825d1146078c71d8e2f0d4a24f2102c31d062e014473686a5048e0812451c31b063a2eec2698bb4911b073423d846b1a820c6418e8e371d0239740f1825f03ae3a8475f822f10fb0b345d04863831a4b14274c18d0066254a23dc47b05ba064437686e506360c7418b88991cc6040c0808e5d1c8a1b2c3528acf2aa5046e372811b0206143223dc58d1c2206446e581290dca046c379837924ba11ec9738d0e88f704a408d83790dca497416e831b0de60c7418b845708f6581472184e91ca90b762c5812310c6097c019895305b9218e37b86e50b16048c2fb83791a82059c019817e85bb1bdc37285f706f22ebc431887d09820b7243ec87d073e040c7a5487d82063c62431d51719e10b763688baf1b3a1d94413819108d60ea47ab8e832a7e21c435281011d85064637b86e503224e3c0ed82dd0bee0de463e42dd83224e3c0d881290de6387423d858d06360c7418b97df1d19064616e831b1052350418e8317032219f44468d470b0e22647218e3d1a9a09740698a8483230b7443e83771bba31640c886e502360dfc92e88632e81223616e803290fb0b7462c86e50236351c43e846129f61434293487d9a82059c18e831702fe226491742dd8eee06344318baf05ba10ec21481031c1e3cea431c42508c20b7242fcf5b233a4664350919a877b07bc1de4293830230641498c3890bb05a420f40e38602038a2f6c5ed049208c48088429202d1e1626284cd172d1dce26086ad171d1cfe0678fe684db1834136468d920e4c9231cc385208a4aec7bf45c99b1229d2224d43110b910562fd95768747113444642b18b1a06020e9c25b0561014602887732301014631c90e508923e940168415212a064c00f81d30d1a461c1d1917f0a9e172402887350e52559c43a91832312115c1a845c988923e94346918700e24452224c5c90747074c34683a3230d074e80e81d308923e941be844322fd11260e984250e7e460c22494f322fd112680e868d230e217c224918b074a12bca84918c8e7f1a348c3873f072e45fa39fc63921ca00b420a909503264074346918706de4604ab388630fa1074e88a863921ca105484a818f03a655248bf41d386de105484a901d00461a348c3863921ca46042b08031222a063caa4917f0e7e150c8c6837d1f4a01c4942805100b21cd43b5923903a643fa39fc415212a1a348c39181222a18e4872818f2a9245fc01886c906fa3e92364c071250d1a3688a863921ca105484a868d0ebe1cfa346c68d082a425431c86c921c91cfe4ab87848d1b1a341bf8fa48d1b18e4872837922fe078c87f887d231a00b41cf873f0d1921f631c90e510fa078c0ea90fe90fb18e48728415212a0de48bf89570ebe1b263b5818f1c6a1b223c2c37922fd1b261b991808c731b2431c91150ee61e148c0473f882a42540ce801f0e7d1e160178415212a067400f81dd231a1cfe2a1815d250e1d9c03887c3230e0de48bf873f07524074082918a8ee718e41b9836f230e45fc1d281dd23191c5e0e881f68c73105431c8059203a445420a90950e2e3e940ce94b70ece1cec3e1873f22fe0dbc8c0802f1bb51cfe20a90950a92575238bc415212a0df44be917e8d933e9431ec1ad006518e631e812323190e8e1d186388c7b18f48bf83790a9e4e4c8c383a723151ad60178df8882b075c8bd825f22e2076c0e6918d222a43fc19095af0aa24b140d390e503c6105435a8ba3048a1b2480e917f2726462c36786a717b51b260e692c5034e097c8b8911521fe43940f186c9082b223c639841513411b269629115039a43fc0d390e503c61544ad7917b04be45c419081db231a1ad45d182450c7a407235acfa504be45c488a832123de407412294ea8d1b433c8c1463d875218e6081918a8c6b12bc6f74631819e110c43e45cb835e00ca2e4c37d22fd16a672d89211dc9166646492928b07))) (q (ReplayFast.packedGroup 6 0x40d421090368c4f0e9481b44e9834e4d4a23ec379206111ae121822f048a3f62224c1c30e990c76924850e838f071c7ca431b997a16b465c431994ca16b4530431783860b940908448861705d47fa430583624e3a03cc20700be01e2144c5cf217906ee09f82be832b151c12a88708293150c23a4129890a34a208dc14906f21bdc37281950ac605241b7811b02521bcc18e83170b1a11f4bef419582361bdc372831d062e158c44c411b832a390c4b7811b0cd206ea08dc11b1b1637440ca8e430512398ca898e3d047a19f40c042899ba2046c6c582550a8e0654721831b062e111427489750ece1d9420a874f104e3964a7c8e3d0102536493786691a9a06d416341bb832a3844721419586360c5ca6582888293189c6a083190636065408d830b08d605246c58e291c7a25bc11c82cd060a390a0cac62702360c2c235814912de06ec0ca462792ae350418d831d1c8a046c185846b1b3205247178e6d12de078c3138e868617046c185462784ba08cc5cf41bb9a82078c18c831d0376364c734823910f906ee6a0831b063a0c5c1908627176209746c7419592de38ac7168d4106360c7418b819504ba28cc63e8b47037627b24abc11b12ad25be0d894d292af075c0a4495388aa59324a6c4610c851e9635182cd0f4925060178561032e48e249eca6f07f1248607e84af29fe1084a1b85311a7918e610686388f4b1e946f248f99d264d1a46fc0cf1f211c1e5ed8b6d03fe293a1aac70706a9234e390856289df1544277427384e63f8400e8f788bd31c142f448bd91164d8467a48b98d4633d2459c82724c5228e8218d58911b150c3fa876902c121c6011897529a23cac3b348638492067ca68484f8a86213a430c7290fd60d5c1c283fe90a710acb94482f819e22e23eec9910fea1da46fd44158eca209c3b3802304aa17ec6c084148a7314c429c468d83ca1a323e9c0212a0d1ee609a8eb68f170e943ee477b8de63682009c0131a911b8e08d86e28cd71c5433543f58e3e0fd23a3c2bb006515564de85010f15147e1a688f88307062429581510a3e15540c146edab0e3402368d29f1a0d14162a685048d9706349af4017802e2b5a364c31d20f917ae6ee85ea8a7314e46e946c782a6214a2cec0850b391a4617790728d1f15343dc44a78d0a131c25346378c6e1b1a335c6912dc5158e09185f6888f16149ac417ba46614ec0bd822886b312440c0407b80f61d1c46f4273803e008c7b441d583aa3dac2b18fe906b209cc824812320c615046e283a5073e0ea482c905120c219ac1a787c50e7a1a3c0d381b1088d1a3e0ea8f6b0ac64b147f4466b884a108493c4563a016048c8318273209237141d2819d20b255241cf842524f229dc8288421a9fe12bc2989437084203f434744479fe2541c817435984e64124010844680ab034c02a4273824609cc2b1836f20960de482c81d51ed6402c1ac83371fd10d66017896f0d9109ce1b7904b205e158c0ea8f6b04e63fa400f954d0e6a1ca4017837920b2402c364851312de0d641d983b52a6a4142139c37920b207547b5900b00e240bc069827313c6076c2f090628ac707547b584bb1fd2067480544bb831a4b121eec01f02ba4a243af83e707b911ee9538d4e864751fcbdf8861272109ce091906304e64144191812320c609cc828839f209109ce091906304e641241d2905906e609cc091906320920e9482c83a920c202142c383f307ee0e448fc84af24a909ce1398fe90aa2402c09181d51ed602141bc836f06a241644c58587291a51fc038888084e7402c09181d51ed602140ce82732092153c1bc836f0b0e162c9c8905913165234a3f88d286470e6c1bc905884e7402c091906303aa3dac1d2905912de067400f815d073e41443af876b0e5209cc7f8802d06460dcc82543238ac2557491c832284e73714805812312de418c0ea8f6b033a007c0ae839f20a20e9482c83a920c212c4a5e85f5080a1d9c39d803b06e609cc825954d205d11d6069819f1bf1111e0ea8f6a871f0634019432387660c8a0eac1d52b5e3fa20eac1d500650c8e92c8ff683ab0df4824900b035a3fc44ab875f0ed60634191906303aa3fdc0f18e3506ee412a191c37d20920dfc1d29058862b08c402842dd95a2473201dc1671a8200ec01f8b0284ff049c13f8db085a73c2c6978d24840b0ea48b541c1a24644741ce911883230b640d193208083023c02040cb856e4c82060c4d3105d023e12f97e48083097c020407d887644f2020d2c502c6010400a8e1d0eee03a408181db0b1a15f4987952f040a233c2b14041811e010472381db03ae01f488b9135226e0304885823502061b3c8998989145e31ac61c8bad07da1c349f040c1a58a058c0e681d7010a310c060809103224b1203ec07d188601f404892c501960646a2288cf0455032e9628163039a075c04280c181d2328c2f9940f1f2901f60e681d71212075c0ed81cd008201f4060808f1c8e021408d8191084a5d8408180e901ea4ddc0e0866b12fe032c35386a522c5032e6148a2f18d630e45d68ac306461f4c1f680cb059a0b4c71f83148323075c02080c103b60b7460f8c2d05e6064462742dd80824b140b181032722417a03ed125224e1a8c484807d0323040c367408f83ae07340c8889d258a058c9c881cd258a058c8f78103136a31a47fa808f12be) (q (ReplayFast.packedGroup 6 0x113427a84f12f7256e2239c37f029f20bc0a784450fee0d820a7c7ef0246245c417814f126a18c448897c30fea1fac3b4883529e611741b0927708e6075c6fd89268c63053c49a87ef0a9e35620a7c7ef105e048c48b814f124e18c4488839f122612bca7f85312f9221a41b04631804e13ccbe187dd111a0d84128810108e5053e3f78123122e20bc0a789310a7e040c083836108e6094c318414f829e1fbc4178123122e1fdc1b0880b122203f407881070c9611cc3518805125a027400d480baf861fac41a927703ae11ca3fbc1030fdf048c48b892f0fde0ea449a47ef925e29dc3f7836109ee13d4278837d06de24c447d80cf0fed1fbe4978a770246245c41786a109e613c4a79845712225f0c3f7880b09ad0d7627b84f506b929de21e882e94eb11044174a5786e63c0249ccd05290123f62a3841490fb1da440642598e360962268c4d116ce07fc5ea482f905e048c7ac482f90fa38240a788fd073e20bc79348fd91fa0de477a487d90fa399247ac4f709ea5ec243ec8fd12723bd41cf8f2711ea150c0ce887d1e1a0f041c883a91ea612bc3618f46941b06740ae493986f223f247acd7d11fa23d41bd8ef491eb23f4042834d073e3c9c1d48f53020e040c4908ec903aa3d1c67284370ebe1facbda487d804e13dc27a819d005e0574abf8356905f20bcad78d7c905f0ea47a98541069a23f408181d5124220bc7a3472381be0bfc0844711991630b460f82f3189d05864a4966d2b3d029601180a502c117b62f688da8d9b1354b4b458989ce4ec4321452f8d9a14bc7698f4f0b1254da366caa30d9a1c445e7829d17491c46297871d0d9a0a1499f46cd8d9a2f3c388938d17dd1c463888be90d9a2f3c5068aa30e02134c391925116491c8e4bd852e8e231c449d88bee8e231b345e78711279628340308143154614bc2888beb0dfe16b42f38831292a1d1449c8b248e232f74366960f179d1b363668a0d154604cc39183250f5e20dc297871b02824ec4b82851117de2f9c0ad8bea8d9b28345f4852f0176048c43e8be50cb223d45f78711061a230c61b84050d9a31fc2609637244523d65068723094121f62448aa28e472e9417b801517dd14be55187230a5e2f3c5f693d92cf514be5f68a0d0a5e2fa4551887d09162f941eb83e117b921f65068bed0e1221f418f8a571e9e14bc5f48aa3164a013447a8a7494af162c391487d97da295c551472395461c8c5e78beb17da2834155852f17d20fb443e8a7589162f741eb8be48d270c0c34992250d991c8e5f58aa30e463732533c2852fc91c8e5068bed02861c8c19d960f17ba24a45928339056e2e945d992f705fa2fbc2ba8bc094af0a945d24a35956e06043cb8c0e92c3258462349c3989655ac68949bd847a34ea261cdb70e4908fe6d6823f03aa08f4028423f847e130a210c0a303a907ae7cb9157200641fc8a8854703d5046e08d84209243046c4904433823610ca2d8c11b0b61166608d859884db046c13649bb8236382a4dcc11b1c4d26de08d8b888507046c14149b382362d3a076c11b01d91d5608d87549343046c581499f82364232282c11b0a09266e08d8ebc8d1f046c3474995823648aa04ac11b0129168e08d85a2901f046c40749898236357a4bfc11b247525f608d8de292eb046c6f4496f8236270a464c11b1191255e08d8b70809f046c0274841823621023c4c11b0f11182e08d860a8e97046c3a5473982361ce2306c11b0c19192e08d864a8c57046c31545178236145a483c11b133d13fe08d84fe880b046c2024131823604c23fcd46308125d322d0c11b03de1fe20a9c11b02a61682469c2492021233612581d490fb04e4107806127ba2522035c11b2a5201ac219423b847208ec0ea44498602070c22481de862f0c0418b487185565a72224c1a302c611223c5c5cf11a51d363278eca8de70504273937700351bc64dc8d528dcb2614a7388f08d2f048c940468d82464fc2313c65928c5087610e8f328b3b046c37844818b9a158a1ecc44108860752182cce7182d078e08d80f52a2a4cdc0f684810a59032e89d8305039a032c0f1817a8197032c0bdc1d72391032e2ee910523464e3c177832102f645f4166822f01960f64639831718350f664848c1b1742194c4d940cb81964fccb69417ba71e156c0a7860910520244466859d02f656d40bc8f950cb64c3c2da8ac082f7024441486092ac24e3c2ad814f120e1a34a07969302f60f620f1d38f0ab60bbc0f283052346189c19086092ac220a404880cb038e44142ce8c7d03ca2f5c0f190ed02f22c020e3cf2102f2071a313d17d05de468c190822f18fa30d4065865319050e763c5920d073a485a23ec62720620de481b8123207a11f41cd903488fb1a5c313903106f240dc2a78123207a11f47ee854306de0d441be90331eca00bc23a901f03560e9c81d803b09c237d234bcfef1ffa189c8188379206e048c81e847d1fba150c34b97ad1ec91a5e313837d206111f63139031024640f47fe837d04be3d9480f81a108fa40dc2f0807101a627342c589e288fb11f4313c6e51eca048c81e837f0c4d085e0f2853b03921a5c10b46e59ffa1b947ee834d024640f41cf903504be407c99086f28def05fc44c46f3a58a31f40d397f92da6163497a46e59ffa067408d8123207a1b0caa483a9073e0e9481c84252076) (ReplayFast.packedGroup 6 0xdd63978691117e3f5a1b8c04116150d861ae9155135a457a1aec35d22760e9c89f435d874a3ce21a0cfff20020e7c804433f935e3cca18ec5871cbd02ce0f6895681170fbc2f2405ba5e24b92027c54d0e9614ea006c08b00b600341b98926801b0dd4027800d004a110c27a84f1019e125c3fd87c1069e150402d837303b6245a045c05b011602cc1b98930816700340278443019e0d72045c37700b7016c0458d6106fe23ea045c05b001a013c221802509ea13c4067835d092e379c3fd87c1069e15040ed8f08809f003402d804f01163b3c47d837b2afa358422a86308117022c1b9893481170034027855906da0dc449897bd2ef22442006c05b001a022c1b083a31b3d022e07a800d0116013c27b84f1020203a408181e51366387421980b31dc624d477483c7084e19ac66d40b3809e15641b68351063a12e4be5408b80b6101c027400d801a022c70e804e81170d84006804f0246370423984c108a20e7c1a0400d801a016c6d2837306c1003619f80b302d61eec3f587c7009e153402d84f709e613d404283a1122223ec20083ff0116159c006851b0bf224b40748101071614ecab185a712250e8619f805b09ea13c40b587bb0f821fac3fd84950cd2295c27984f507fe17e4027801527150dd61ba805b07420ddc47d43a186fe0dd602d893106e635821aec4f509e21ef40b5433f867e0104493433f80b601041b98de6816710a421d81031e79016e02d80b30246245a059c0b300b60cfc1bf81231af23bbc47a87d10ed20d746e0844306e90d7602786070a9a116474780412a3a3a9c70189051d8902ce02d80b302463d0202dc0b300b60d741bf891086bb0cfc027860706ba24d41cf8913074211441d4892e87430054042804f1bee19e433989891e5d0d761bf805a868336ac08d8dba80b70cfc059804f0682016c212835d1dc6357422c83751b3d0d762a083a9084a02cc027835d0fba0d3c3dd872911ea35bc2288d7486bb013c22f84591e790d0619f80b3009e24d448889310a820e7c30388f512261ca43dd95d507520d841a0892e80b7013c2a6833f01660d747718d5d0c0e23d43e587d707423ba408d8ed500b638cc0a9864487430cfc0598ee30c020e846cf8ed5297a013c303854d29ae12cc27f864486bb02cc1cf835d0752135a1aec39f0a8216ac05988f50e521eec1d4864b0a0e23d439487bb2baa0d741a38dba8a0f008447a87290f760d3c3e8873d009e1b9caea872b0236141a395c8f50e521eecaea87d10e7a013c3f78e1b1d1e1f4c74a46e791ea1ca43dd80b30c973cf4aea81031b69141e6dd8e211d1e1f4c32544d79ade35d408d8d6686bb046c08187ee868f024c296412b803e04aa19fc04f01660cfc1bd889312210cfe027855901661ddc9c8842508aa36d41ba8d6e81670cfc02780b3084a109c21686e70eee040c77440b3867e02cc1ae84d7126a367c1ba834689af0de4059835d06c20dd426b435d8fda1cac19f804f0eee0d72059c33f09e613d4bda808b080201fc05985071b3e0de41b04507809e118449a8e731052141cab140b381661b9e027957d1b3d0cfe27b84f309ea10a419f840107fe0014373433f89ee13d43f6872d0e561f0419f83570a264ba2373c00b0a2a1f641ab46a5895e50dc4dd466ba4924e8a325c43b1d4518d637386df0c69141e02784f709e613d4278845f08b252b49368506838f558c304882902aa156c9c7979501be51a415d81c7294118d636e87f88c635ef47804601887e0dd2283cd1907e2338a26bc37d1261101e3bb8ece86bb0d7447a8e170c7a3572045c6010116101a0a7d42b0a0e1012027c04f06f2053a1d1c36d1b490dd627a84f1019e533c47a404f905e013c1ba97d114ea0dd602783a306ea010431a86310752048c41784f309e2040476286a504a2135c43e8da88c63013c1d18375008218d4417810113923b021bac04f07460dd4417863108e518d60918dfd0752380a239c1231b760ea46e043a3809e048c41784f309e23bbc77486a10746202426b43a3905e048c777804f1dd21a8427984f109ae20bc0918eef06ea20343b483a30082040431a43a3905e1ca40a781231dde013c77483a11daa1a841ba84f709e613c447a8ecf078211b466d8cd90cd633821bac085009e053c091882f09e613c42398eef1dd2357435083a306ea3b3c32584d71b3e202440687290ed20d746fd8e1726863782325c4f309e203a407a84d70c9620243f597c31af63b8a1d1c473009e0e8a239c04f0f4a11cc6ba47a5829e048c1d4837f1af118d6be68de087475f44417434786fe3572027c3a3105e048c777853f09e6040c0838d9f1d6211143518253009e3b8c1a38990809f0e8c41781071d62040c6cf81231dde094c22286351c661e9473981e501e203f40a78921013a3b5400d805b0076013c3ea8e171d9e1cac1ae463584a61a8c27b84f3039a3784011927b2b2e1d7c3b387651dc61f1c3a788270c6a02b49318ed5001a37aa3f7cdc1073e36aa3eec021004a350a1d1c4730fde1f746b381031a8620bc2208025029e13d427883a32f8e1eec3e08d6f0e521fec25794ff092a0e4433683c11aaa35841ae8d4b03560fcc2d147dd829e20bc01095b90c621eecbe3872911ea1f740818dab124636d23f7c82f02461fbc318839f2f811fbe091839f1af11f760818da48c63)))) (q (q (ReplayFast.packedGroup 6 0x44620a7c3f1029d12ce01f801a8777259c4c6408d811a16fa110c1170c6e06b40938221012a496c0d3811f04ea26e411282290c225c62110c637034e496c11083ba85d34ac419986e10e2d088631b858d023e15342df8569022e049c61d89a505d21814298925b034e023405e81ad031a005432184fb072a048c1108d5107361b941bc8373096516fe01f85be8c6f15a401f8189017a16fe0a8801a877723dc080823e877315342d0863306d302ec0fb432581d603dc098411587ee2bec65c811505560a9c689858d16fd04561f883f719ba2984030838307b604e408a83251a060da43d887b527621e543f38afb1a2a32341dd83b90e061b641a988c5288658a4a0a8c7a822b0bbc9d88dd902290c9618f83f107ee3374530806124b20e0c1ed83250f621ed43ca87e707761b542df93df111654dc0fa816702e6525c63d432587ee298409c831f07e23374030925907060f6c42883252d3a0ca468a888b2a6e344c36a94ed024623941dd84db0d26312c63d87e3114a32621b4c123063e02141fb8851064a5a741948d152a6e344c37d94ed0cb2230c1b484db131218da3c4c4e307211e160139310804b009401195e28e5b44b4894839f22691c861b994428c6b136431a46e7802a31aa371c48b18a91ae638487031a711a660118d8500a50e661d38399229d19ae625848318a9039609880e50f1118ae3c2866b172118364a590c71fc24314854927d2181182e96083190b5a47ea2f9d79d172e13545be45eb849e09440ea431584960c522e7c0cf0f91167e01a9607041e22022bbc82115e20f844f1456da8e6434a28ec6a123b510ae3b587830a3a517a16ac25b058d03b607685f50b16161c215836f28e61c8438f86df010a5234b9d888105aa00d410483e1063a447a215c58b006605fc07685f50702010c922808508563cdc6c3801a8857162c019817f0b0e03b42fa871f0ad20e0492281c50856343c8f292750afe593a215c58b006607140bf8085248a10ac9b3857f2c8110ae2c5803302fe010c07681ed0bea0214bee8d951bdd03b62c592c502464a041bf842b0246173c042857719e2071402780ec876b03d42f9843281db10ac1da81232502173c042857f0aee0de40bf8cf1038a07b429d860b06f205fc2bb857f0b1603b401f81170dc503b6702952901da118a215c3b502464a042c585870856167c1bf817f0ad215b408c8db12bae49d472f823f07ee26322b6c58b02464a041da842b0b3e0dfc2c385cf272e07142f595d71cbe08fc0bf85690b16048c042857f07e63c4c29d83930c1625f4373856d1c461ff22f5c17f0ad2021408b83730afe0fdc2f5853b12fa343a2cfc12325020dfc2e7874b0a9a10ac1da812325020f6c2c58587010a05fc2b483f70a7607149cb86b903be017408c927505de575c2cf8881006a08249ef8aeb0e1e1c24588459f82464a042c3854d0b160fdc2e7874b010a05fc2b4853b038a0ed435c92752e7510ae091837925010ed609192810b16173c1da842b0e4a0044949837902fd10ae091837f25010ed6091928106fe173c30681232502161c04283730afe15dc1bc83f7288614ec0bf81c504ee077c202862b0202561c34c8edb08d247920eecabf0b5a2b0a0aaca970b5a2a4a03dc13b00f500160028155204100163ee81dd24023d8c002902708563fec4808fdb0faa1eec3b5837320464b140d38fed12821f620eec00506fe409a0aac7d7000b001481583a70fb900160ee83b30fda4084002902506de408c1be8f63005e153c1a8842507b61304a7d897303aa11c42fd83570f9a1cb4ac783ff0806403424e807f02aa0e542cf92f883bb1fb48108005204a153c1a8839109c200148129535205a0e9c81540058fda40842a7839b07320df49c8902d205625cc7b1836f084a0774a7d9023203e075401783b508e217ec1ab88610f9a1d7c3968403000a206c0ed8fda8fdb0e943eec12320591f660e68ff28fab1504215834e8e47150c095443d827e1c8a215c42b084a10f4810839f07520e94812902b204e046c46d443daafa0752215c6170faa10ac814843d2056228c812839b0faf0de481347d5884a40847118d69073e0e94812811b204d1f2e31181d4852b59241b782948bfb161c52a42418bfa0904b9347c98f9212e443947c99ee656f47ae47c7a5aa295218ec2850b16375418e47bda42e1a8c90c47a5b06e2a5c1558b6c8e5f45043e49138838f11840e344d189a225e44fd472b883e493494847138122381a373cfa92c263ed236dccb314b6083c67d4691802a5e522d8d38b0a9a1c4c2d889a68b4f52f42d3466b89a62e32207c40f0c0e588a325cb27021a16cc26284d3192118c69618864887f484421f8ffe8c0322b415f45c7936a3e522d3c4050d3226522b6cdd72131141e3888a35185913de06789bc89eb0ea41d290c289e749640ef44f1803e5c9226bcfd50d423f4a25cc24911990e761ce8e78896712cc851902d0ada46a2259c4b3204242647d4919f019e150c35a44b3873e375caa4844320490a3e99b951a806f0a3c1048036892f22640e181de892b070cb6944738b1a537a22fc2bb036d11662e381868177078405d89b0887731b473f4035ae3a00d4244849319850036006931a880f00344754401801a531a089c00d02250f1e00686da8747003442b43a1801a208a1c5c00d103d) (q (ReplayFast.packedGroup 6 0x447c21794670cda2a0c3b281eb00021e6c0e992908047047c0ac8f970c2e29ec08f900302b241fc06780230ad206ac0b8866924c2048c0c2825b04d61b120c2c18512a20b020b8c11f2006033c0ac907f0a8e095401184450e7e454445d910f01022b1ca6c415984be047c801815902ca447c336824d05610566ad7913b03123e5a08fc12b02e215749c88171038e062c86e815922aa047c8ab842508ae11748a891530bf6189441a8729043321d492941c7823e455c095866d04be447a0c5c89d025505c608f915702e23e5c095913b031356e43e2873d04be447c3e9889d21b9047e0ac811f02060d8208fc12b284e437412f911f271e06340e38461221e0dbc08f914504ba18520b8d5af025505660ed812b82b245440958429084e05c489d412b82564db20b8d50522a505ae00a8642825704ac260812306c104ae091812b0eee455a095d07f22aa150c0ac91510c2e17ec350837d1f2e10e488f816b0ece20e497788530c4a44bc441866902e204ac86e4171812215a40d5826b0e2649844d49397030905ae0ac915120fe4554350837d1f2e10e488f85fb0f9e1fcc1b79145005e563c2388875221e0ffc1ab90dd0122127424f83b31b7e1bd48a54159824605643b8836082b3048c0ac950520fe44ec01395fb22aa455c0b587c50ed249ec082912e82b305c43bb8159227505c630384530f4d0566566851e823f181c34840a1a0fe0284875907f047a443c00a81448003443c1198081014206347cb80cd000241fc08f913b0a921754a68411fa21e3e5c000907f003a08cc0c6811f0ece056208fc01d031a039639d954d24a5000600081a721b9000688782330102063412e80011f2e0074066802d085635ca000d10f031a06cc83f837d04ba08cc04080a12276246c3af87670ed61e0c3a782190a3205c42ea80d1000103763d09234818f066c0cf8f90817f563c9b9816a813f30bc559409b848e09140ea4099911e314c4e3409780224a4c43c80970132027c84c88c7031a02fc1b98f17074a026a05fc84b21323dcc0028025213654cc39e87c5069e150404dc1232145026604b801125260634aa48879118e027c04d858d0132153400284f7016a459a04fc0991126023404c80bf01ba027a05fc011252602f62c6854d016b0054ac34099812e0044949858b031a231c43c858d013202d204dc09b1ee502d631b80b52652440cba785d1047e139c4c640b5800a212c067809baa923ea204cc011252621e4463836f031a0de42b4818b28e6163404b858b000a01fc0468099047e026c4cc8abf156a0f7c84f409b847e001403f884b019e3edc2a3926a813351cc002809d02d2026423380c50b9e258204cc09928e60044091810701fa039204bc0b52fde004443c80970ad2062c00297311ad2026c07e8d69011a04c40f681232a3502d600885852525025e0089293084a11cc04680dd12b9023605e811f022e25d405a80c7017e0234110925b024e059c2df8097012a0054bf283170a0e53cc71140c593b62bec56d948515d102f606380bd02e612ca05ec0bd018a02d40638189017e0234110925b24c204948d38961156d062601f8692818f02fc01f925b0ad216340c48279295215a401f8189018a02d411083890686240a05ac03f24b602d49c080c70482154407684e8848300fc9c0925b01da045c093803f270202fc046822124b6498478982e92f11031e92d803f011a02fc05a8569031209d431e8425000a08843349843018e161cbc483ba818f15a401f80b5031209d4c21925b011a02fc002822102ca19a42c397892212449c1209118816b16342598173034e18f405f808d0442496c09380b502ce031c7b9826910962aba134c181000a193c13487910f5a033c19d898d0b0a0a544d2433b8b162afc19d8ab312922742063c58d0442060421284b302e6162c0c6863d24b602340028127016a059c011815909f6193c1348791107e031c19e849318c610544c6840b0b0a269219ec1810c9e162c0c68abd137a266455f870b010619c40ca85851f3e3ec430989a4818f02d40b3925b007e0884046863d084a16342598173030213ec32782690f2220fc0c68005004605643b3874f0b160cec06380a9016a193c1348791107e0634002802302b2162c093833d0e0a1054a458869019e102c7d4854f13490cf661a879705de0cf2063c02302b2031c03f809713321b8c20ac7052916033c2a384151f6113ee2c58aaf182a13ec609833b181a2bac1078a1a89f7124c55744b3834e162c0c6863d017e496c04680050442045c08f85690e72096c06282750e2e3e3c88490751dc2449a1ddcf8f221241d4893801d115d02fe92d803f024e02fc25984fb0b1a02fc259845508b6088408b815106de0de428583ba89f74e041dc80ed24c112ceabe80bf807e054425980bf003512ce2a68221007e049c08b811f016a059c259929312ea269430284fb0e9613fc37d86170302365c338883f0f2209a4608848b155d13ee01f84b32526047c08b89750b16063443c822124b61b842ec84fb084a369ca3f86e489f7496c08b803f09664a4c37092b1018e025c2c5818d10f2023411088db25fe13ea3e6cd8306765f7a38bd7df06762632372d1d91e2d1b5607693808967054405e84b28d27162c9c0925b01d918de00290751f1e449c5758445032913ee83a92032a86) (ReplayFast.packedGroup 6 0x2a242458b62896712cca5380b9096e13cc27b89f90c6a58ba27bc1350b5a529c05c83ed290a083c9d486d71b7a0d0c59b44f38b5a27344338a8309e304e41f68dbd0dae4ea225bcb8f0c6a57d2259d4a71cbd11ee500847b294e02e4a2c8b6d0f4a12cc4548b9a896752141a18b7688f718ac260847b09660c1c084c13f01c2005c08444b3afca11ee23d8b9b152e2e5c2498587017111ee500981b16da2cf420493ad0cb22b3cb308463a90a2dda230c2ab290910ae24980b88317062c2cc433985b62aaa07acb791cbd02ce0d585851c91029e4b58dee802f04ac0d58041025602cc08081e5020603a407a801728b60f3415e83f90246077c19c857d0b0a0dcc36f86e1291a343c9bb847b1dfa413200bc12b016604040f280f5002e029c4d9858b259a10ca053c12b0b1a029c00b84610585029e00b812b016604040f2810301ea4ddc60e80a705862b542c592a8828b0604b8581812e2a335201ed6f10855005e059837901660fc4081982d007a03d428686dd00820404279970d020603d428686df2762529408081e50586005c45689b302d23b6c0a2846289574d246c644619c1e4792095c12b0cfe19dc33e80b30b0e040ca528379008204040f2812306e616042bc85b9291a118483285a7215e149425b88a7007216b46a282511205118608081e5025602cc08194a50b0e03d40748033183a23241fc87a3132e0eae4c382be8257048c162810103ca02cc164942126de1b7c081945b008203a407a8997026204ac9bb92a88257005c4cf818b03bd02ce230858b02564d041d5810101ea040c0599377300e079460e89b314aa3bf42c686b288c304ac1d5810101ea040c0599377300e079407482c908c20afa23bcefd132e04c2230c99702623bf42fe43ab825602cc08081e501d203d41d582c9057e00044cb813119d6161c44c43ab8002162c09580b3300e163416183ab2886167a1d5c10103ca26ca095c10101ea040c0599377300e07940959421057a06ac0da83390dbe1b844d98d5303ca4be41c0845708ee29546c18000825704ac059810103ca118407a810326ee3bf4a0f87c6825704040f280b308c233ac4d980410756601c25580f902d23f34a108d83025512ae08081e5016626ccc038fcd058a0604a218f7088c303d4074810103ca04c4255899705890eae0598461006604040f289b3070102ce1d580b3095704047e640b3875619dc12f80f5095604040f284b32a520afc00b92e1016613a60918cf0896719dc62185690c0112ae2c683ab9c1e601c1d598071a1e040462f887a893f1bac4db442b986a0bcc6124293827a04ec526425d852632dc143829f190d0206040825d085502fe21480be80f30fbc03c44538cba14e221cc70d0d71109e00f8a0c882b009c278440d8aa213a2205c13510e10ffe2ac895287771c343dc40138022004a172d47501be18441724389a5b61aa2141c2831e650d5e18f86d085c30b843aa4345850a242a19ec9370a6d0ba6582820f15b908d611a824d1fb10b5e0ea8051046608fa08ec6dd0ac5045e08b8127133502e608e80b928ae2e5208ec2d72eda04744ff8b6b01722e5416b833d152a04d45cc8b9d0b5a0ba4255833b16ea2e041a1c3f128fd047608e833d81724ec45ca433b8b5a135418bd0db2e7d0ba616b8b9907da27fa16bc0b9172a0fdc05c930b17290a5638f868c81730a5400a8b9d06760b5c5b58a950172186216bc33b05d22e6400a8b9d13fe04ec18b82d716590cee174976d1dba0c5e0c08015173a4d545ae82f50d0e0ba45cc8295152a04dc18ac4d328990ba614a8015173a0f345b5811d063a171208ecb6b023a2e7214ac3eb13fd09e6380970084eb505c3d9427186fa0372134ceb516320a7c5614241aa920886221800480fb01f48ac8429227d086609c813315c507ae319815283a70d1418a905b210d071e4f78b53041e2d6a0c5c27103da04c20c4c1271b3505c638c90aa82b315ec282411f8d1e1a0208ec2f703010396a3f9390814f02c480740a599de2bf420692f8814311f4b7a82490466422a011c609002a191a000c0a70b7a008c8ab80a70002224c8a840018142000488f811f134641fc801801d01a2029c216808310c614543a492528003047c80180a50142447c02380010046455c05381a721ba039439a8729023a08648a8411d88aa1caa072c0a5034e437408f90030142447c00e9506814b029c0b2811f2006029c1be8f97003a028488f907f134610bca5b80e50ecd0286053802322ae047c801833701420df483f8f97019e04740ac8123221e4554040854301490476053837d1f2e0dbc8a2802f023e400c067833720fe02846328698814f047c2ea913b02e2062488f89a3014e047483f418982e2047c2ea900301425d4a0b8d5af014d04761c79542814f44ec08e8f97023e400c0ed92c522aa06342a080a6823b047c8018f97019e175489d802322ae41fc08e88a121ba443c0ac911f1346250a0acc60902a2153433e81ab0b624d4a011c11f2006056483f82550a8e008c89d81710312071c7cb8c65019e062a0e3c38f0311062e3939739221e22ec8a84189804644ec08f900302b2294c83f4171804644ec0ac907f023e400c222911f2a8e047c801911f02b241fc2228023227609544a1838f1f2d008e1be815920fe151c08f900304aa185c7cb80cf0046))) (q (ReplayFast.packedGroup 6 0x17c1f7807a84fb033c00241e580d209f20e4c3b12425050e2a18e908167279c53c849314fd011602281070cfa02cc00a854d065606ac0a182c3132e1bb20a1c0450cfa02cc00a864308b61534320860325b254bcac3857d035606c40da858b0b12048c486936f0dc2077c1b181c9259650ecb5c40b3808a19f416480b319f2592ca1040b38cfa13ac1e6937a808b0114183867d002a0b24195952f0a9a02d416189970165011633e854d03ca011416481ab002a114437640458cfa0054321854d0cfa050ca10858f002a190430381ab036a04fc00b88ab161611941b780450609050e09f867d0afa15a431682c502864ddca93949f08a3005c455442980c6199483882da860b0794182440580c2170495e93c6804b00947ef43ad913200021cec31d1de10e5e52a8393073909de1c88396829f170c2f440bf82463ed426b837906e63ea47d583a9073e3ecc7d694bd096213fc2288fb1085211c405f814f080a17d435d96070b5a34a458484931a4502fe09184d706e63eac1bc8fb51f520ea47d9839f1f5a11447d88429297a12c427f854d0c06199c1d682771f3e02fc44d8f72875b048c26b83791f6a3ea41cf8fad297a0ea47d984b109fe180c214866704b615941b98fab08a23ec42388f8102fe0eb40c685a48853048c26b83791f523ed41d48fb3073e3eb42288fb1085252f425884ff06e63eac2a68479011a3e0444280b51f3d1146228811a89af3ebc7da83a7074a3ecca7d8fa889674964071c3f901c50c0e37c924a822b0c0c422411180be081c2e183ef009a01ea031cafb096634349d88063138614cc65c8d15189651f43d7883705ee0b5c68584dd2e0a5efc36e81152791018e2998cb9096634349d88d15189651f43da87e70f56044408284d7010a1c6cbf9970507e2342c66e806311c614bc64c8d6b2e3114ce25994571a1912ce28084b31da657ba259ccb9189612cc26bca6123f60f6c57d97f31a26135cbfb452582761aba26bc3d711c112ceb1d84d68223298410482a7022234341f5861909ad044653082a7041204e49d88d150e060cb43da87450f5612cc66e85250222017c29783f1276234540a097bf0a160f5468584c107064f12292c2a714c208249d88d150e06013403944d7802a3452259c209027201341f092dc829747ac0a590ec8957247c163449d86064caa21fc0cf03a90f3e634852e861b135c7e8428f872600d210bd211087e44fa102c751088602a2071ca550739015e94892a3249a37c201ac2050a65006e1be801b02460dfc31e8033036606d42c685850afa4b549e695bf0dbe1b748078f0f01c64c5c14782228037048c00d8033036a5f9200dc01b0b0a00ca00dc63d042e00d41bf801b06fa015cad781de80af005400081d72a360e74bfc933519e25a2a01ac217002a0dfc00d81d1039a02141be8377006606340da8057201e00d42558643061900d600084251c3e3c5c64f832100690c360008085130a5b4cbfc85c7262e088a10bc58d0065006e9a0837f14aa0ddca39808506fa00cc02b858d0b0a06cc2be801b2fca048c10b96c906c1085ea3981072a3615b42b9821684b301842e0807a840b08143974143825610f2082c30d16fe2a4c1e78b410922123c05c8b930e36041417782f726de2da2082c3cf15260c345bf8143169a2d04145848f1726028c24880b90e36188c0828b6904b213745c7856f16b60bfc6dc847c84b304145b48a93061a2dfc247945b17250416549830d16fe050c5a68b410516123c5c980a3092202e418f82bf000a5294260810504b1050e1868b7f152614dc24e871b15260f3c5a0814316d251f43d7883709660c345bf8623294a5c143b94143893a050c95a830d2c5a2a4a259c3cf061a2dfc5a08a9305de0bdc5b48e710a6d127618695f284b30f3c549830d16fe27f40998851091e2e4c3d78837233213745c786ad0c2e09642428b86879f00545cd430d893a2e4c18690b68797174c6ef85d7079d0c367698b69093a3d345c9830d17361494549430d861a13ac1e58a930172589c24ec30f13fa139ca2d8b692762529c94a947f1736356c21c86dd07b60fc42598b73093a0e141308b2b2e3253b45ad91af05e64dac8ea4537892202e2292d63b168105f60be8f0e8a3348dc5e382031479141e9fd897727e50ef61de93f289f7162c2c384fa843f14c410f81c88a0b14141f9893c8a0b1e2c4e044fba8420b2227bd83b24c913ce6288c4c89932acc2498c32896f096c92242d7899a1ab211fc6592cc108d611f82d7049608d2231c2892cf10e5e77b91c723ae0e5c8e743cb83ca3baa187c01504eb130413a85f3061e12dc26484d514020504c208b9b2ee22db405c83cb0f4a0f5c23144c9896e0c3c13a85f309822d844fa94a51e5261045bf948516de0fc4adf44b784ea582c2f9447b82124c12187c275061e2e0c2648b90861f13542668b7a84eb130413a945b04ea130431580e1027e165400b8101264109d623d84d3096e18ac13a830f0d06570c2c3973a861f12dc23d84d304ea161c23d84b709a618ac27985b716ce1c0c18789fb027202e479188510f5a0e2c327864d16964eb45c244f38db212dc23d84d30b6e2cfc13a8b6713f604e42c380b91e4621443d888431d9509d65b3870313f63d345468b93041e16dc13a9268896f11ec26694a710da12cc5b286350172) (q (ReplayFast.packedGroup 6 0x1140cc858b020203744788a82843f49ec0a187650a3622ca10dd28b1c6a11bc0f087cc842325b42f8411d8dd20472050c0a108d600141278239211106fe022938f0e6506ee0e197112e3106d610a828705e25e34a6441b382c605cc2e341ad91f211f20d0c17b0a6606840ce972c83430f647e584451ecd061693c842510ba0ec20bdc0650035050e351814282db4e240024151ad4253fc82a414b88d2222a0a4c52b0ad2538a0a3d1c523560e7c8d940f9997a123c57340eb9b7a0bdc30740cb80420d3a05ec5ad19a90226684948f1e2100e601c8965091e490a043c659081d01be08285ad151a488c5b6406d8b5a0c5a018c443258d00ae08180030202048c0188777005614748ef4031a3ba1ddc015c9830f7900a62b486d50b1d007e6fc802f24090036001818d001a05941be801f18ca00a43b880450a9e048c0c681510ad200ac930818504d62714c1c8562805700a433f818d0ee215c492d856902a201142a78123000201b44ac80f701d63b4c92d818d27aa04c44cf808911e602c466f401f801a000c01594f3031a00a40b280450ad2496c03680f90ee215c4091803106fa11740218055127e007c0ce800080db024413589a90376127a02ac65f1585010e2cd8a2d24c100ae015800280635414367402b831a0df40b28c64805300040c6837d02ca066200fcfd31d523efa006c0032ade007c0c6800300020e3c2178c6502460114014800d033a3da47ea82551bf611143af876511fa1e0c4138fcf0056161c45d8fa305aa2222015cfd524c2222c334844f061a18a2014c18d12a23b4c930400d831a10bc1398c651fc23de402290c7019e003416085870051003612d826b001900a64338000803f0634001956f003e00cc000819d031a10bc6328f69008a4c9c7ea825b04d637ec5a48fa2803f06347f0837d085e31947bc8273008a4c9c863825b04d6033c006d28d211d002e10f85ef045500268638fd5033e46ea001c031000629bc07640038006048c000800906ee3f2401881e10ace002c27785a5216247dc968801f033a057405c875f0cda1dac8d1800d21da00b4967816c801b000c0048567001616948fb800106ee3f2427790b1033a02e433691a3003e4914964825b22fa36cc03f8b568017048c8fa80090062000c2b38085000216040059093287631a42ec800d038a16840e5896f0d8e47dc45c91c88017000c018808500160dac014889d001900a64da84531e5d003633490b10012000400183771f920674082800d2346011492292c905721072006c001000600241bb8fc9033a048c8fa8543003e05743b2879b0ece1cec06980552a0e083c87684b70565002e001812323ea00041bb8fc900520d9c02190ed032e002c8208ddb0e6e1d8439180bd2161002e0148003024647d41bb8fc9001647dc02280cb23460524858400b8006010c01880111aa61b844da8581010a185c00b8086801300248d181ab21da048c02292d1036242c40c6800100060ddc7e4802d084e1d9c39d814a8013000c01883771f9206340f0808500023b641428147034e42c429c801f084e1d7c3b287830f36002463481c50246015422391f500de01b42fc80d308ea002c01581d123920c8412182af056a0844327866d0cde177c8fb860922fa086c16882cf0019002600183771f920a140a381a7216214e49b3858508ea0024229800300620ddc7e48001034e42c429c84270ebe1dd40f08567010a269429d81ed0b2206fc8824147800600c41bb8567010a06dc4da95cb0a76114c05ec0310006159c0e68792806300040018147050a06840d68031216202f40bd41ad86ee577437b41a1806242c40a3817b04960924121823123ee41048e497e122f905ee0a38285000600040bd83772bba05fc87e417b828e000c000858b06ee3f240698c20828f468c0a381b51f92063401890b10002048c02292d1084e1d9c39d81ab21da00b40a5cddb0295051e8d1800306ee3f240a380cf0297005c820414780065774876803121620ddc7e48123008a4b4467940318062097c8d1403180060ddc7e48001050a068401895dd02fe034c9054031828e00c40bd4147834e162c00096d303ae0a14329833506660cac4e34031848e09148fb80cb2081000e2a3858b0062051c8d1838100060004b6981b3216202f6125823123ee02f48be4147836a0e02018c38114ce06d48d1400380064b14001947303c247a4000818d034e43b44da8e350ede1de40e683930295000e2a390b103c2000409191f50a86000c8d181b5031a47a47e4842703561d7ca7890ec800742c409191f50a86151c0c681e123d2000c8e481470ebe1dac71a90ed035a0e02001d0b1024647d42a18547031a07848f4800103a244142c9855d1f9206b4876856100621db400186608abb011c1c0454780660e0220ec41d2f1114e62a1853880ab067402a4539824647d229ad04528924bca284c5090a161b7cb3f4527952e0bdc54142959116161c7a782950a4e432c1048d648a670f647ef8445217101ae212931f091e5b0c0a0806b0a330fc4bf94365884a0d94bed44ff8a322ef429a8519192507ee0fd90a289d70924118901a885b00142168445237d135e05187ca88a30f648fb844520810ec61ec8dc684df04044d5412f84de2792053c12f014d0d8e242849114d50cae36f96b4860b18bc5af407b8b86) (ReplayFast.packedGroup 6 0x343cb74885b27223bc2009c0d50afe00b42c385cd002602cc1b780a5005102ce2c580b2805360b42bf858b0b0e0df41b780291d325cec58581d70e650356016858701aa0dbc74c887f0232228c2888cef1a1e116c723898d020e18fa06ac57f0b16161c2e68013016700cc2c5802902fd00b62e6801309021c7c2c38cd7065500ae53f8273100e00ac05989e709224b54a2d8a6507e2130426c8a5b14e64fbc17e8a3e805702cc015938514f900ae4f38a7f146e09b41398a4f05de370c20587b10fd2211c2458a6d0922299431a8a7307ae296c3ca96210ea61eb43da80b7026a1c24419864f062617041d1802b0d1619c40b7814d005a03540cb83df1efd05be30f8a2e805b29b431a8a730d160f5c52d85c1070a2254448814d01aa00b40b7856107be0eda0b7c6890eb61d743e78731251605bc79284a5077d09ce53f82ef0f6e09cc527840b13cd09ce3cc8a3714fe279cb1082fd145e085451f426d94fe0a34517418583da2692012c785082a009207dd20b092660a2077c41d060e09b400a8107002e03ec07781d7113207446349789030a05c4022827282e322646348171072d09ce67a8d5714aa569c2698275035317246c49814830b4dac077c30704da00540778107002e03ec0c286df081e0cc42138413160e4cbc6d1830103ae09cc16196d30c3a0d94a9b81a90506091cb5d428387e20a0a0d4c1d508ce4a8c0d480cf1ef5104e183840f030a1b842094427830a00542078331020e03ec285441383a258540fa440f8cfe06121cbd3a307f106162c681d1060e09b4083801701f6048c02281ab030a143cb648c69136a0e5ca79854f0826119a0c2c1ab008a075c0e8830704da041c00b83792e0e118c0fa83732da606142369536871313fc58396d3265e15d45194273860e0a24161426d883a09cc0838123006a0d84a5e826d0b1a19dc33f85170af216042d189950d2a0a1a136c12304e6041c00b8361006a52f420e825f002a03bc07d936b02460114236836106e600d40c685850afa0e2442e840f10ca50dc1f8833104d909ce0778107002e03ec0eb804529e6153c1bc846701ca09cc20ec58b0b0e4daa1cec12309ed09ce000827314aa02741ce929083670de400083a71ac5021604281b280170214005440f810a3d521e5c0850b2d0ec604283ca873b021423b438f810a141a0acc08502b1029604280a4809f02140274381810a130a1bbc08512710dae04286f286cf02142234363810a22b2195c0851b190c36042847e85d3021460e42db810a341216ac085097d0b46042869a859f021433142cd810a258a160c08512dd0ad60428ce68567021432b42af810a272a14fc085120d0a260428996850f021429d4273a63a0002137c4e10211099e1c184a6845708ac88c425b84de3a12115d079033e3e4a10fc62f1ce904a66908b190252345a10dd6cb17ad07ee46c81990aa64cc410780630cca0ba424182da833329741b1812f13b505466a884eb03f5050e166910c823f075c0ed86cf03ae3d241698c4e818f050c0a88f7506f23ee410f8fa70436031cbf68ed30b0e16342bc819908fa048c7e386790ce63e440ef811f113236e4144421f82860de47dc81511eea01147e38869002e11f210dc14306f23ee40a88f751f4e031cbf6819908fa3f1c3618e7b1f8106667378fb882a30104962858b097a050c1b98fbb02463f140d8847d1f22069c7c1818d06f23ee48d884430a820d3c3dd87290ed6086a0a1c1431eea010409181511f723f141d28fbe82a305447e28fbf1f2217840a18f7504be3e9c23e92c529f6162c7e384f3049a2afa0a8cfc51f7e0e9c7e1414382863ee47df8123074a3f120a1c1231f8a3efc1d3839b1f863ef4a8288a329f611f47e0884f1f8d04ae14d829f017100ae05b8651071617fc133402787e21e2200fc0cf08f9003609d891d25b90026015858b258a0024022894f085e03b424c40098246162c962802b001a009c0cc801f2432486c07880fd073e483c25888410056162c00490ef0ef609cc4cf401f80560034095801f033205440a1886908f90546015800d024604ac0cc886920ad050e015800d0246162c09592c5003e252c0cc8da90eca209c1a692d12e96009c2ee81430d46087c2c88435089a054482941998246162c09592c5003e252c015800d069a4b44ba58015004e430c86390c521523f84306819901e21a8c1cf8c5b189e42ec84784e12f264a8a095c31d004e162c081812b236d00ae00f802b2842162c000825b008a03b4019822a84e72514282425b8246262cbaf825b128a1414076425b8002162c13992c504b509ce00f84fa84b7007c78d802b0b16252c2ab419994c63f82015c1030056162c091812b073900ae0208027003e048c2c58085069a0df42a7802b272628b42c3836f0876430c90b8fd1172e02e4902854309261ad2013c4c10246162c187800d069a0ea401390c504be0e72013c58b061e00341d484c104e5007e083825b04e6074400f83a9220e164c01385dd03ae019479a87630b16161c2bf95490172109430d921900460662139c0010246162c90b830f033a01947e9425b803e041c0eb812309ea431200fc10703ae162c006801f061e430a00fc1230b16000c1be8101001a041c187921720aa3f441b78543019e007a125c05f0a49091e2ac80b4845703741f241998002))))) (q (q (q (ReplayFast.packedGroup 6 0x3ecc7d7804f084a10dc08d8fb0809f0d3413a80bf073e3eb47c7804f07523ecc01d8feb00fe12c414181cd28ea0054bf280c71f16164c90080050a820d3c3e287bf0ea2209405685af2f4e322c17a82f70e863eda05fc27f017e3eda13fc27f018e0a0e0eb827484ff05fc7d486a3073e3eb47c797e52ff200545834275800a3dcc7d480bf10d23eda027c5dd034e013a139c99f1e1d09c61af9480837f4b140df898108823722136c3531e61080604f83b30246287c1368c3507ce09cc6168015187209d410094a718660fe42d684d3242d080604f83b304da06041008275099209cc6168ab3252a1b7413895c084eb09cc616809f076609b4270820084e72acc139848f186509ce04f83b304da080426e94a506b22aca04fcc2b013e14641398c3304da30d450f82750b5a134c7454275802a30e2139c26d0b1a5e2204fc181185609cc1eb809e84db161c1368273ab4630ca138c409185d09b638f8ab3143e0fdc2c585870d2e019459a8e5f059200dc9ba420b87e20f52100ca1f186230d46158ef90fbe2044ace8c330fc21f6c1c283ed04024ec461c42018b5a13341d741ff80c21e3a0fecf9d04a63d7a0f8c29d244507be9868a2883d70b6c20b41e79b1209ca03dc20700f5079600483ac839f17640f240bf808a02fa0e3c4dd08f50716008830a836b00fcbb641a98246262a0c9c19307b9065e1f48314831f14fc640408b841a022a0c5c1230891060e01f88bc82e30f9c31c416f8b5a2b8a090d6d3160e1874997405b80b64a5a07fcd39100634ca07dcd7f039e0a741458a3081c718fc70c83e3135d013e01f840c806f00dc07f80e2806f00fc76e803702424bf402780fb040207fcaf5412181e6038a07ace5f028d038e01b804f01c607fc10381051e3603d2071c037007e038c05c812125fa3c6c07d412181c603d644c803f01720f94249938509a1038e02781fd01c600fc526885913ae03d4268848b03ce0fdc01440f581c600fc02781fd13ae124c52640e3809e080401b803f25fa3c6caf58edc809f00dc01f804f01c603d450b81211e3628241548a031e362824723801514320bdc77d90970932063c873414b939e124c50b412181c603fe01b84fa81eb038c01b9421007e013c07a80e3809e00dc44c92fd01c6393c50940e381c6013c1068aa9007e124c76e40e3807e3b7424989ce809f00fc02798211651013e4f4803725fa226409183f501fe2c8a01bc037060e155a01bc03f009e038c1e68015060200dc0fe81ff0e0e28e45268575146257dc027803703fa038c1e6803f03fe29340f3848b032d00de180801501c60f34027803701c60f3402783010242134400a803f1432281c50b84870aea0cf4afb8a04824300541e6803f0e3e00dc50b89cf09224a542974037807e0b2410480370e0e2ef40cb85751762122c27e833c81ff0f841fb800881eb0b2407a90671c8e00cc39940f5807e227a079c03f0591013e02780e3860e2262027c015060200fc1e683e5059203cc0718687007e02e430e830f2ece3b5c27e848b009d004e1f9801281e72db459782031401038e5a98b1f040627ba027c95513ed00fe2c3803f1da6226201fc03f002e161c0278ed302e203d401f8123258a060c0be801519ea05bc09080ff01e6062c01f85870246013c7698171258a005467a817d02de048433b812303060afc07188d106c50486bc381210295060e678951b01e905f6168971882e3011401f416faf1200f417a82f7038e083451c4121af12125c65a40f588da2302071c8672f12005467a888b002e135a027c04f01c600fc07a82b90b0e219ca53812111161214105404f81c61c6c01f80f50572161c4338105294e013c44541218e36510c1b693cc809f12149e68781009d038e2c380e306de041401f80f5057209cc43394430912013a071c36f007e03d415c85870352219ca2180e281ef0f7c52040f5807e3b4c15f40e38912082a027cb63041e27da01fced3009e161c00a8cf5007e06ecbc489b51bbe07d40fc81b90242046409386c90b02139415994a9030615544338105038e038c5b38b8b091e598c44540e3836a083c4f6404f81c619e42a680150b0e5e2401f89b50af207ac272804f111648243038867068a060c0f880a3000a12142478433225605045c240e38b0e5e2401f81f503e60ec40938123111603d443380a3000a4e3c678403fa58a5f942c38123007e19e433985a118d203dca8d880f294a05c4433827101c503de01f85a109d100fe01f80f702de0044136416f8ad205bc94989af04fd03de01f85872f1231a413a91ac807f0714272817d03da07bc0e285872f1215a42918655058252a467a8867007e08d426b888b2c72239c6f791ad06f20f5201fc32501ee00fc4ab417d8b0e048c7699789258a125c0ef85a11d6618fc47b8e190caa05f44d7427194aa09c205dc0bb06d2492c13fc65b04fd09d638d86d31bbe0c0c0fa4273b06227ea136cddf15dd082e1368a45041629a2136c209041a33020cbc9d703fe2a7a0c1c0331ccd05be0f981f703061bbc19f414d8012006a06ac03d0dcd02ce00b894a814b16342c593212fb651fcb64402d88a6257a014c58b024603b4833806502fe0dbc014871f1d3e17da014c0650026162c07690670012399c4f940138b0e162c1ce81230b9a212400980d5305a15fc2c581230b0e) (q (ReplayFast.packedGroup 6 0x29202bc009258a058c00181cd03ae01046348191038a097c0d383791c26257c02b89b503ea07cc29586e10232049c2b5830d059a49742cf403b80120fe201cc4b128ea138407e9437072a02544d08531051208b2013c28904f5000e0e681d70082000c2ad802727224e3c00a8edf12125e5432186071da600e4467803b034e251a01dc009160e13fca9b96d314660bd410a847d22e610dc8bb403980125e543038edf2b06251c58384ff07a25b4c17a847c804f005400180390076009c07884ed0ab65e54757860705a900e601c804100b500ee0018039004e156c0208351042e13b4257803a80a700246508ca5147a0fac38080010a4a52f402e805f03ee2f1a01dd005215900e60048003002a3b7cab4803b00c6009c0ed801d039a075c48480390b5a0ea464d814321e900eeab481db03ae07340139129003a0ea400a8038804f00240ed81d7039a014c0328003002a3b7c38d806325fa00742ad804127224f34013890906320c6c39685ad06821c340af803b01a2033c039406582d6000a029c04100a6016eab4821680a701040eb800329f64bf412f9203271e492403281a708e6163437786090a9500ee532805f00c214bc6348ce08073002403183190c1616b40008d1107f256141e740038012076c001801d039a075c020801500a600ec03183190c1616b40008aff1a220fe4634852f2b0a130401c84931156502468b4053aad2000c020972d0012515cab4801503b6000c00e81d70082018c18c831b0b5a0fb457f8001004e0d0406780d10b0500eeab480412e5a000e00180298b1a00fa001c0092ad2005401d81cd03ae076c020800328ae138c029805b02c600a4bed80f118d2014413b84510e21016e0049569008200dc01988670592060ca76822303aa03347ea40538012075c020800309c6515cab4801503b6014c01b82c9030653b407a40538012075c020800309c6515cab48015039a076c0b180292fb603c4a76805100a6257c22981fa80a7068c0b99317232647c4388405185ca06eca078177050d000e00481cd00060fe4634808f2fb5000eab4803b0082053412f800900060f6406e9328807700ec02881b12fc9014600a800900a20734020805318d22c1cb6984d71b45014e00483db14aa5fcc52c84910aed00ee00481cd03ae076c0208037007e31a4029805b002a060cab48789059200ec0a3405b8012073401b8c6914a9014e0048037007e103416c40518012018c0e6808f00b654da014c0510052014a02dcc6914a100a600480510b1a076c0eb86cf039a0104218805b11d20b9c0a2802906e25b4c100921d18920c8446b895a80a700242c681db03ae1b3c031953704be0214638885f197a083c532405180825d2412f811e808708dc028401d8012007400d8f9a803b010c029801d0a9e0de4a79939306de000422b915f0732029c678404380820076008825f210a00740229163228221a4804401d8022097c842900902f63e6c06780090086457c1bc9009002201148b182551cae153c142817b1f36007444b90df088a06ac57686691fce456c451844f00ce0312021c00920120044022916304aa395c0bd8f9b0982112c1bc8195112e00040c690df0086347a008c17b1f36014c008836f22910046804817b1f364494066801d005e004484282492a62392c28a8e5722821d24449915a802305ec7cd80532ade00240bd8f9b005e0d4c8049125019a376c39a872900220d6c945855f21be069c2068f3f151d00460bd8f9b005e40246ed8735224a0334237847122b600448b18445049a21da008c0090aa244940bd8f9b2012181c22a8e01083e004488982330102437c0d38569270210342d080ba80a7450402990850a92021c80495d50f8a1da4842854900420574434819f22c60114892408780a642140719149010e040c01a4087820633c4a81836080a7010400490092282110c06780530002147c1b081cd03ae12c400a80f1226a0bac076815f13c651fc1f489e080a74024043805306e64522043d009019e45040108373229200bc00483732292097c89291410a8a458c29e85130a2a40240eb9135048a1d248ad8087040a0fe43e89518810f00241f8801509c6009c01a90b50836021c96c40ed801200041f683eb00c651fc5874053805e033c8a0802108860d3c3e2873d0976014a071d1410a9200bc00b8475224901fe464836280cb1d2c348403b8eb20f8410f400980ca29bc00440298c4208ec02840098b0e0022009c3470c620f141da4009863a048c03f9125001244640bf85690b1603b40c383a90076448a004c0e306f2004c454802914be0022071d4f300fe048c18e9119224a038c1d4912281c7038c18e807f000e004c88c80210246449400a8103020e001488b88ff0726046c3c39121031e449a071c17f0b1604740d480e30e3e251422c803b1459038e0148d0e80ff162c03f40bf81c623da056cac3145e01345a240a98066001a041c17b000d01fe0768036809f09540024007800e3ebc02783791f51001e0278fa902463ed41ed83a707363ecc7d694fb1146040c7db8fb1002a041c002842d0bf6031c129927701061a8c0c78835107220ecacb87750fd61d3c3d48f73080602a417d82f9039a122418f82cb1f160c8c7c78007040628ea027c04f02463ed2027c04f07523eca027c103000a0e7c1d483a51f5a) (ReplayFast.packedGroup 6 0x3be41c2868b01b61f843f283c7080e20043268c79095a5c3c66240878dc2038404386f081af0054573834f002a0a3426e94ed0415014600a8ae7016e0c4c0728a4f07da04cc14682e7196617040308351098213746648ef9070a1f843ab87db01ae036c0398301038601440b18f1d03bd0d4600a8ae7069f4e8c38d849104fd0bb61008015051a0b9c13f82c30c4222c465e82ed0dc25104077836a85db139c0a082ed0a1d03fe2d6801c8013002407f40d5801203521a6c0090711086e004821a868f0024af6406f801201ba0eec00903b90d16004842880d70024035433d80122bb2198c0090f990cae004859e80c70024031410580120412192c00909650c8e0048e7c8433002410c431d801210e218dc0092fb50c6600492c0862b0024335415580120552186c00926510c2e00484968607002424a42fb8012438a17cc00906350bb60048da685d700241aa42e7801233d2172c00919fd0b6e0048b1c85b3002454642d580122a2a169c0092d910b3600486ca859700249b142c1801224aa15ac0092fbd0ace00490cc8553002497a428d80122c1a0f7c00903dd0a260048c20850f002468f428380124bfa13fc009264509ee004835684ef00249bd42758012479a12ec00914a9095600491e284a7002491e424d8012356a092c0090249092e0048f4c848b002463a423b801235da11cc0092bd506d600481b4845f0024433422d80125e22111c0091275087e00488ee842f0024a9b420580125b4a101c0092c0d07f60048da283f70024b6141f780124cba0edc009216907560049352839b00242c741c58012176a0d9c00913c506c60048c24835f00245eb41a980122ea20d3c009155106960048c4083470024657419f80122c520cac009161d06460048bf2831f002453441878012292a0c1c009145505fe0048abe82ef002462a416f801233420afc00918c505360048cca828f0024565414380123012098c00914f904860048a14823f00245e3411d801231aa08dc00917fd03d60048bb681e3002457140ed80122c5a072c00919a5038e0048d3081bb002469340cd801234d2062c00919f502ee0048c84814f002460340a5801234e204dc00914e102660048c5c811f00245fd402fa4123e8200dc0550036000c083800929f60de4000854f2a0a16a40728d1e803700242d5801b06f206cc00083a700063e64841836f0a860c8c8a38015258200bc23a9123008a03bc169405d8012018c670831b290a299202dc0ef002e16a202bc35f02d10156091801c80a7014c2d480ef1355014e2a887f12b5e06c40d38e411e9100f602380828073077c001c01500aa000c12f8038800700f402b92c5039a31a40e280090006075c0ed94a71fd60ad41fc808704ed00e60048003258a075c329803d00a6015c0e681db2da6368c02d8a331c72464c77982ed096200e4a3a83c309fd016e96281d70cb6010478781a509e5015601e805300ae4b140b18003039a075c0ed804100aa017404297e500125b4c09092f52326016c8ce952f07290176004847d034606bc15b8925018e033c6d1405584be002402a803d00a6015c0e681d703b60174bf2808f0b5a320c8c982ed29da12c4a3a8388811f4c5c8cd405d807a015c00181d703b6016cbf2931680ab00f402b800303ae076c02a825f00b65f9412e405b89c20bb202ad2c500b6068c02a405b801200f4029805703ae076cbf28b0704ba53b48c94055807a014c02b81d703b6097c00480552326026412e405580125fe4bf28b06807b002402992c5000607340eb803d25fa0644329936f0dbe0f2c6c1403d8012014c9628003039a075c0ed805500b631a40e2836b1fd60ad45938a5507f2021c325808f007a017410082f3041e2872047c0090db601cc047832105e21af404ac20f145d023e0048cd3149e33241c28534810f138420886be80e7002464b8a3f041e329202ec0092de20bdc26982f50b5a322451c92170a6a13841c28c8e80b70024b69805b160d01560298057258a058c0e681d703b63ae448482e501be0144a079793050e15ec00496d300820484b49809b04be051a029c00900a6076c00e8057000610940e681d700820154894872d075244cc85a84e101e203f401c8c69078a0f041ca81310a520a2425187390d4a435a02ac00900a60f6c0ed801d00ae4b140b18003039a075c020807307f2017463481dd0012020424981810ca624ec04380550cb20f2a043c0090b5a1a9c515824b175102060048c670b5a318a039c4e7294e5a2a02ec04100ba3ffc122825f2231017600e80410752097c02e9007048a448a02ec05d0682001401c822f1ff1017611c8245221200e447f40538012076c00e8057000607340eb800100ba0e941ae83a725d6139c27080f12582347cbc985ad05ea014a02ec00103b60074b3b805783b6015c00e805d010e019402b8379000201740ed801d06fa000c0eb804100e6023c729845b0101023e0048094810f002402b8379000201740ed801d06fa075c020808700e6023c04ac6a72581023e02b83790002021c1be8041011e53ec729408f80ae01041be805d06f2000404381db003a075c040408780120fac1f489e28103002403992c11a3e1a8c21f81fc80e7237c23e4067801205bc573406580122c4c2d68b0e80bb0de4a3f800280b70bd427f4057a58a015c0eb825f06f2))) (q (ReplayFast.packedGroup 6 0x48c01f82052caa091401e961c8093124c007403d85de03541818038801f003c02a403b810a05cc33a8000801f299c01e80b100aa2af415b8c13016e0c4c15e81810c9e057c3828a290266063404a8027122a048c09f83072932005401c86e118ce020446e8ba726aa5104611868700d230fc01d92590b8201847e9920d0742044c001804b00920e1c06c800f218901a6034829f131901560548054819308044a487b3105a009c4b4405583de015205dc027000102c60af8a29167e0834091801d015300540404095a68200f655e803d2fca025201ec03d000e28a455e804d0b1a2cfa04ac201131a025416180a8812b057c51496e92886025461f40a98302122c4c68a2902be08044a487ad257e07bc05480b118261e7c92693ff174d02c6514815f03de009c10089490f6620b43da87e70f621e54a44814f02ce06340af8a29174e58a4a1d959f187d02a65148b3f1e8601340544027804e06041ed97f3050d0296a048ebb06be049c1fd826707a5009e1f68027144a122c4e84027804e0a1a04fc0ff145d024e0ee801c80ff16b402a4051807e006a014c0290035009e1eb8254802305bc0088a4d002a33546668293133a205c416832f17b2204c41b84d32b9232540a28ee68023024c526816f276213740708ae519aa02f4099809f254e08040918145004e01fc028800303a223740a8801117b2089c9f981b480ff024c0b793b1017a027c09180e109ba4a9c0a08c952ac202949d186df00fe0ba2052c20118ee4c5c16182a0804f038426e92a70282138c9bb80170a5a55848cd8027262d027e0b793b1017a335426e8cbb09aa048c321963d2441024e04995c903ed02760b997f88127024c073869d07921c5426d961b022a1274a5085b50b76184c04e9259055e0e02049c16f017a0152044c3a90206428203cc14713a601ec54d40778cd20a641568ac880e7068c1f0818680df08a43248096808f1a04319863b07721062020c05d0026011c03b804100de448c081837f15d501be03b801701de01e407e8017005601dc01d83b307b6048c00e801506fe16341d592b500de01347af807300063dba03cc4251ca600cc1bd85cb0e8e063423286c125220dd203bc02b002a01da023c02b002a011c03bc3190001011e009805d008200ac00a83db00f2015c066929f0f6a1d14023807680f31304009805d0056005401d8079002e03bc00d88ab08da502433d9499301d01e6260802b002a1ffc2c08ccf301e16cc1af801b03820e341bb405787b6160c023c04d008d00d600d8034808f1634187401380ba0104099802b002a029469b83ef0002024c044805719aa09ec91187b509821d14161874100f2160c67e8c09008e0d7ca1d922900262baa02bc015005634dc2478d170112010405283ef0002027c17f8057002e4c8204fc181002a00ac69b848f1a2e02240498c87008202941f7800100ba329c10a809f221202c400b8ff88163033c1bf8f8c813f53dca738169288a0db42344057887a243402b81da8127010401580151a6e02941f7805d0266027c0588cd5107a02e402684891a520294b7480928163029404496e92886025467e409f808200ac00a8d37014a0fbc02e81331812170c058809f110e3352058cc09014a044405c409f827e00ac00a82b706660bfcb2e808880bb0054142805d013e5f9466a409f80ba3ad2049ccfd04da510a02ec285005600543ff805d199e0a74633405d850a1ffc020802b002a017407283ef0002024c191980e8127017400a82850ffe31e4145805d050a1ffc100405d802a0a741488c19054e0174000802b002a16341918b3c808300ac00a8a7914fe01042478a6480bb00ac00a8318808300540158319002a3b4c527802b000228bc53c81f1091229b432c803b04e2043a015c02b0036024c00a804107e20f5ca3f81288083048c015805d09ce00d414792590a42027c0208cf0813f005427380932d15017609180b10126515c00a805d01da2b9c4f3809f15e90176015801d28ae005405d849100b902eea2b82a505560802058c09328ae005453f80a519aa33f404fc269290902561a9816081271c6cb8297f307e20e4409194a728ae00ac00a80930036025457f8b0d15ea110c9d04095803a034402e84430146311489c838518c1024e38d97052fe6050428683f10722048c015801b02060d02039c28501de031c127809f145e160c08e405181de138a015d45700a200540a0809502c6024c058830100e600ac083977080570bbc04a826904fe0b0c18e802b000a083c10c80ed01760ca40648215298502c614682e7028202c406b84e7252a4ddc37086f081630a34173847d06420bc4002818b00e5024e00a828d05ce040ca5293a30dbe1b8437880b1012621ec0944163802a014404a828d05ce05cc0dd8073010e139c17880d70206041c23e40d781ae083c4f380a314c9035e07680a300c5025604a811c810f4e8c36f86e128ca07d40fc8189135e07445854051802a0a34173805118d250ec06b8175197a07441b54051802a293c072828d05ce32cc04384c109ce137465e8cc900a23be463c87e102e620040dd93ef00e5021e00a8ae7051a0b9c9d186df0dba1b8438d827f2e3201cc0438cbd00a231e40b9941103ea07e40c482010c860bb46218420810f0c4437d8015149e32cc03080e50b822b9c09980871992) (q (ReplayFast.packedGroup 6 0x2754030807b2e3207f203dd3b113ce06cc34389d50d0a277c030802713b616b4a5396e1001e275c17b86d727ea02ba030c2ff038d015600a89e6809706cc212869f0c86137409186cc807b06cc2d6803d0c46003a01ec9dd00961c6c01389d50d0e00f40d986ff0d5621543d584b52e0a277a025c48313c9009e025803d13ae06cc4e781fd008216b426a805513be1e3401389d907fa0f5c4ee40558602137489940418366273c2e181fd13c21554718403d93ae00ee17b800e804f06cc37f89d70d0a235408580db1d4a34ac4ea81fd045e0a140e18054801f003c01394570401009e007802707e25fcc0c0834307ae00ec18f803d041e0a0c2418176807b003c01383f12fe606041a183d701760c52013c00f0056009c0d285ad0101009e03081810e06010401d803d004e083c93487b3105a3dfa01ec0410e0600ec09c831f00c2060415983290f5e20dc3da87ab007a06c44718099116e018c007817f0c6a122c0bb40618e060104007803b2fe652941ed84c1010a018403d817f118a1634082403d860200f203dc03b027201ea042c03b0272069403dc20f00d90106091800f00764ec403d81a500823112040c12300760694107801c80f7003c015812305e600ec177803d0362010610780fe807b003c0a0803d0e36037c95b82d12e325bcca3a859d038a1be4392963505c100f601e803b041e04e40ff403d83023764381803b001e0c7c1598255007a4a542739401277606a41308098807b05fc0c0849100c500ee007803d1da608044e88183008227ac153803f007604d401393b1145e048c2d688cb23720fc451040418306003c9d88a2f0b5a048c00e800f276228bc01e94a7144613540918ed30402081490a8a270082003c01e8ed3040a060c9d88a2f0b5a08044e881350d0a056c695885501f601d44588a208077003c01e8ed3007608b4a53807a80770a14007803d1da608044e88135276228bc0c197f307e200ea03dc03d0576286c5118285001e3b4c10089d1026a060c01393b1145e13542d68daf1406062c50e86871da100f64e8800f007a13049d186dd0302122c512807b144e570cb68407b801e00f49d884cd145d010617782f30072070c50e403d830200f400794592dbd00f600793b1145e060cb70803d045a081402084e700f60b0c09185ad238101ee00784e700bb05cc043404193a25b440c0403dadc2274410081812da2003c4e88135276228bc0c183430077232c510400f802a00ec01e8123013e003c7698040801f0814007804080ab4fcc07d400f8076012c0078a1c8097048c042400f8076003c7698201027a0054517803d05e6012634381968083060401d800f0926274201dc015009200ec01e8041019100ee01d8041040a080401e8027001e18645d6404980760104102800f007a01242e18bad009616b4745404b89a6003a024c03b00820814007813b007a01247188bac809300ec0208205001e04ec01e80272786134c561849300b90106020800f00960c24561804909260ac2025c041001e4e3456180490ca657a2024c041009200f400780ad00f50126020803b002a2eb2023c03701fd0106058869f0076048c0248289012500ee01d804109825f94183801502120432020c0150402003c01e820f0076134c02a800f189e2b0c24980408077048c007803d008e08049f182ef25e620743db803b002a012c100803d16660eec16e404781020254045871d0cb64ad415c8119008d022e01d800f030258c40c08015001e00f49798817105a124c0ee808a812b005401d8055024609d4172801c8077020401e8027001e20f4100820f24460a1401d4081812a020400a8c18810302540408aaf2bd2003a040c00f007a4bcc04a808112f6080410780b6810320743db800f007a2cc45578493077602040c04095801e00f401380950402083c9118291015202de03f803c815300545614095930e003c01e92f3102a1e540548095056205d40078123092604fc18397e500720a140f69497053e2ae204ac00f007a4bcc408809501633b4c0c040958626025400740a99da6059c189800f007a4bcc4088181012b193c249943b26aa0154007803d0e16048c5588af9156a1704200838b15861a2c18489bf09be2aea042c301009501569398015015228bc042800f007a009c04a8201027a5ea4409883700aa0bbc1808ee71439015602a80a9140600545178085001e00f40138095040204f4bd48813106e048c01c81c3143a0bcc77340a9802a0214007803d004e0254100813d2f5220743db805527c625240548bad05e62e8454c83bb05222c6c5cf865b050a0874ada8fea81530214007803d004e0254100813d2f5220743db8949050a4f8c177820f002a19a409180a9007600e40e182dd00ba0a441798c0a81530214007803d004e0254100813d2f5220743db894927c600540be8b33054e0b7204aced324e5015602a8085884a00542674055807a170c0f08027001e01541008205027a4efa02ac00f23fe00f42e1800f002a0214517830713a2015409b8e30810b00f42e1800f040e4c02025c1c3007100f6143800f009600f4040ced3040101a69aa803680ab194c01f404b8302124c0bf403d82fe094c007803d091e018a01ec049030256ac01e862701863faa01ec00f063e0264262803d05b609141918000807b01240c0831f001e) (ReplayFast.packedGroup 6 0x44007812b02ca001c83a911b21aa0b342a181930209019e2a7807300a20b2c01b8125039a00a402d8eed05fa003c0b291e100ce074a039c1d1005300a402d836f06f2153c00180750116003c47b804102d201cc621408b800600544a69587010101d60078003003202d4918405b86f2011419b8075012601d41bc810100b6025419b804506de022c000800f2b6205a415a408b8a9e016c19e808b024e0262045c54f00b60cf4045809983a207ca045c54f00b60cf404589b506ce026416782e28133016c04a82c28117153c02d833d012a01d41bc81e5039a1594255808a812b01d419b804506f2003c18380b2812702cc007408b867a4b5a03ac337008a0dbc1bc805b001e005ca7980ef00b205a4039d47f05f5016e2c6803f02ca011402d800e80a7014c007406b81a609f2033c565022e052200cc01922dd012605382f7035d00f650c82f7141100d60138ac5041e051a018c21700d607f200cc1011309003616a801c8013018c00c810500221c3c28080090472009c1a381b5054e005427c81310f6a1eac280861907b6097411f80a50812026a004c105002200c4008810504120064387813d0a02124c153804d09f2020c3da8819001a0b1c9d696e9002a002410f400d8022041410482a7009a00541f592230c32003426280c500ea038a00cc10500221404101803f002a00640188489054e1adc06e4031802a03b445a800e8033009c244818e8023004401a8073006a004400a803d01f1004601880350092005400c85b3002203c40338f50802300d402480150b66088c008803f24a2006203ac65904e100c6008803f002a00d416080490276088c00c803104f2134c03a80f100ce38c495586d7153e4d74ae482dc80eb00d4024803109a60064008803f002a088c9284031801e012400a80310032603c5738f45275a013415f808280930054024407380c6123c078404b832e0bd40074049949e061c01ec08b002100d60188011002a333c045814c802300d40188019002200f40258073004e08bc56c80492b3501ce00c8031006a004401e8493009729245708929195900f60088031003200f45248dcf15c201342458083197e5ba4163403d8022124c01a8019004e012401e8f508093134c00a8ae6807b00540334011806200d400c81b5149a2b940268011198e333452684c5249d00d60b78187003208ec01e80f0806300c401a83d70686236201ac031003200d40c380f1049a00f602682c9010500d6018804927620064025803d006a02545734035a762012402580350b5a17944188073148201d45234073a7620124018804b007a00640398cab15bd01ce01a93b1009200c4025803d003216b42f2882b106e05c434284cd15b20c142f8804d0c36020c4768ca8807b335405e8cc7149a32c437f803c80970064173820d1482178c5234035812601ca018d7f307e2529c02480312762529401f801902f616041bc87f1020600d40d0841b008a4014115403580c6290c65e8ca900962b6a018c65900921c6c1eb897f2762048c01f8033003a019c01a801b003a4ec4a53810305f200c41a0409581ca293c4948cb281270fb407b408b807e01fa024c4dd00325294b8297bf00221bec36e83db07e24f241c180490116009c11780f1080a2b62045c49100c6290c4948ca880931374a528011276258e431a80492db62b9a024c0191d120b2404193b1024601242d68067009a061a024d3b1001e3a24164861d2716471200cc09300322d9c544804916ca1244245808a809300645b38a8927622db4049810509222d841a185e316bd0066187801516da01245b28685020a27c41f7813b012616b400c861d001d01265b6810513e24bcc40b882d00920bbc1978b212b8e0762024c095024604144f8813b007202640248b52813327c408281c316420c3cac2409586022d4c08289f10276012600a804916d9024e049801516d9024e09181b501fe0412045cb630c6a2d82043c8f7001d0216124847c81030284007407b846a003a030c061046609248484061a03208c47f2405d8286029c08f857501e9015686485eb0359012e09981fe808318fc007403d8bce01d441840278366003c01389e1009600544f3803d13ae155417b80412b9201244ea4041802a279c01e80270081012e02a81b30b5a009c4f081b307d2277c342802713c2131c01e802713c2003c4eb855505ee4f4201eced30366009c4f0870b001e279400a89e70c3a16b41f484d3007a277c34289931bfe17c44ec810b10aa1eaca5984a9070622041fd835f2cc211e43778348807b009c4f0801513ce134c0d985ad001e279430e848d13b6048cb1c84e127164882013c0271da64ec401e864313b6003c4f389e50c3a06cc09185ad09aa488426e89df132627641eb812e807b5164013c0612762279c00781b313ae017401389db294e27942d68dbc804f01749d889e7001e275c17b8061004e00f4311804b13be132c19382852cba03ea02ed3b113ce003c4eb82f703fa08bc03d89df00ba276c013803d0996188c4ea86ad109a1e74a23929b13a6084cb2a92ec80bb4ec44f3800f09ce529c4f292950dba5c644ea857500ba274a03dc22f03fa012c4ed807b0dba4a52025c4dd2762279c0078623294a012a03dd70d2b9227549d889e7001e529c4f28575013a274a030d3b113ce1a0c342868713be)))) (q (q (ReplayFast.packedGroup 6 0x79c18b401b80220a74911963b05cd004e0138013020a00f4548801b26aa00545438a970d0e012a013c015004d00f601e92fd2762009e11780110a4e009a01ed3b105de0c1c008822f004f009c09c8a97020a055418783ed062d00c616c801c802700540098037020a515c548801b0012170c7188a9680270024a2b80150026065418397e50ca6067c00780ed004e0fac00d8279102a210c14282b70e9a051a009c02700be048c2e183ed040e007403285ad003625ecbf28307163200e424681b915fe07a4137877f018220641754009801200c4a258012806300c401e8bd9008e14bc248804c807b00f43f08009006206bc50497f3294a13741f88bd31df22f3201ec00f106e00c400493b1043606bc5ed86ff009200f426e852f17a6188cbc8404d80622a7a024d4a50011011e0188a9f007a2f64023848b17a1011e018800927622f6c0d7863507ae2f4c2f18bcc807b529c004c015009a011c01e852f00622f5400480510ca637b2023c03117aa0bf4009403d80622f54009811b0012014417e8aa70ca60174007803d056e2ed402392f718061874486826f04262fe42d696210d0a13341084047806204fc5ea403d80625f945ea403180e20c7c0358057008e07ec9d8828d001e00c4913947d09161ebc41b820f007a12440ad80490a5d01c603a8071276201ac02b8eb5026a00c40398a1718120fb4a42833b17c20d0c297407380e24ec403580571d6a00c409a80731432232c03b8a0a80e701c403580571d6a00c4007807300f214bca3f83db0b5a03aa03cc49100ad01de02b8343092214ba039c071276201ac02b8eb500e600c203ac071276201ac02b8eb5001e00c418f82f7007a01cea428be306860f5c297848517ed01c60358057008e284c0188eb5290a2f7c67687b100e201ac02b804700ba5ba45f8407180d6015c023805d10863ad40078bb5002a193c7658c0280bb011c6004057801e01ac018831f0846009c0fe8aab008e2a9c9d88aad0b5a13c2024ca0f0c6a2842018c031002a029a018c1a700ae00c41808071001e1a1c024852f0c461354bb340498d3e003c18081a7294e050c02e848b032203bcb2e403180ae069c34f831f0062529c0a1800f009251f430e87af106e122c0c8863500e500c60d380310a5e12440a140318a5e015c34f812102720c7c00480510e3600c415d80f5001e21ac02486230f5e20dcb82807385ae023a018c52f034e1a7c18f800f0092028c14e80050062445a02bc11b0d3e0136035804d00ad004e0098073002a515c601407380d6011e023801500ad004ea2b869f0012014409f80132fca52540394013827e00240289495002501ce0048051056e3b32038c06b179200540268bc528ae01ac5e48015009a2f1454e811f140e2ef42308bbf07ae122c5e1406b80121634028405780263022026c01300d5011e009801500d5004e0a5800900a204ec009814307de011c55597e529320c1c14282b70dbe003c5dc848f0a5e09bc5fe949d102a20443ca879d0fbe263c5e4890d04264a44a1c8ef917ea59845f04047802607dc5ec800f05ee1282009c04700fe004a023c01304ca205442185010012014424982d3001e5f9414282b71d96193c54d40138926069a004c18d001206340268047155600dc0094047824601340a1818d008d00267698008809b063401b8071009a048c00e85ad002a015a038c669031a01cc0388aa52dd201d4162808280e701cc038818d006e01dc24983e9004e09645504077954e284c4948bde80eb063403b82ad052e01e2039c071034e124c08d40718cd20634004800f054601c40d3848b0322020c96a8721058901c60c68123008e4ec455693b1014e2864245892917ee0f5c5f1405ba4ae003a026c121009a069a02bca19009a2ab200dc13b026e009a004c01b001200dc03f802a803700249d8801100b604e40288037014e048c00d8703003a00cc0d382a7009a0cb47c987b5074a315a004c01100a2002414d800e8013016c02b811b002200dc3be800880af00dc091801d0b5a0054008803700b6014418c8c0303ca01ac6048057054e2ab202bcc030632488c02b8aac80d7124c556405b806e0484091801d0b5a005450c40518246041401b801d002a16b4597402f824600a49628051005e33c2028c01504ed00be9628123005200bc0808086805f4b1400781252ac2192416f802f06163a12017c0df066a04fc36f81c304e500a60bd800f00a212f42c6803f0246007400c802f005226ac00a86330c0e18240aa85ed21d247f2017c4bd0b1a00fc2c081230032096c08080e90cf2005431986090e9600bc678810303c636e4b5581cf0649014625e84e5001e0144007858d007e048c12d815319e1014625e858d007e048c00e8019005226ac33c8673002a26240aa834111fe08ac12497348053163401f8aea8033016cbf2800f00a2163403580190552006a00cc06b001e01442c6802900b6048c1b7837906fa001c0eb81d11c82006404683ff048e11e415a8cf123f901ae00780510b1a00a402d812306f2153c1be8067247e001c0398019801e075c0e8825b003201c40138cf100d501ce02d800f00a216341be854f00ce48fc014836f06f20ffc94181d11c825ffc046847905f60cac0004067877a0e3a028c05b02460dbc1bc854f06fa01cc02881d5059600dc000801d00ce) (q (ReplayFast.packedGroup 5 0x5cc004400782560042002c005001a003c0038005002a05ec0ab80310e6600ec0e940078036003c00b8006803700140064007808a00540bd815704c606747064005831a00540ab800f0036006400288f7000e5524212802902d5001e00382371dfd001e00a91730486459a002c10102ae05ec00d818d0032008c091800f002a007c0038151004a150c0ae87670f8600acaea9549074a001437e83a9084a2464a5e806102b2592a015c01f002a234c8b34023802a055c080807a8037003c0c6801502ae03bc00c8045003604b402c954901563a5c1404007803e00540bd800704923d8200fc231047a001200dc01504a2010a00ac0190036011400d800f002a007c00b817b02ae17ac2d4819d018d007e006801b024600540c6801702ae2eac007817b004a17ac00f815d018e11f457b87668037003c011801502ae048c00d8039038600f405f401b82ae0054007802302f606dc0ba8173005620a4b57801b012d00ae4d78040804700540bd8157005600cc01b803f004606fc006403f806600dc007802b002a011459c817b02ae00fc12891431b92552201fc17b02ae0722019c02b002a055c0198023002e055c0bd8045084a003c02d85a908be00fa011c425001e22ec1358d6d0046310c02a403f856e0c6a019c02b002e0634007802b002a0114aa4801e805700540ab800f0066003c00a817b02ae063499081b7005602442964033806e00f4742402b803609040194015820200ac0228014807b05ec0ab800d0e6600ee2a6802903a900ce0bd803303fa3ffc1249118802b0054015c0ef02f6055c00787c9097200ac4d5819d048100ce971800701a23d9a018c17b033a066c003402b82ae12e40279832802b005430480292715007e0ab8d708037090c042401391b206641078344801b006c009842b1da6003200dc00d1da6003400d83070056005400980b90a6e2df401d803116b200f4bf2803326de1b84007944105ea24cc00f80c6807b122cafb8b848077261c006403182464d5401b803080570054006801b172e004c769842a804f4d54004401ba8ae00360098011026a009c01f800d003600f4008803b003700ac00d403d820a0c3c1f6806c801b009c0918015007e0032013c027002a2804009801101720b5418786b1001d009e00d803d09ce009c05c80130022041410782ab07da16b4075800e807b041400d8013002202e41a587b3105a00549d195bf0dba0f6c1f8803d2e32011c2308b76808f0044082834b0f5e20dc18784610b5a25c45aa403d80221c3400494510b5a00aa013c0b9002600542488b828037003c1258013002204d400a8105061e006c16c8b970b6e) (ReplayFast.packedGroup 4 0x2c028830d05be013400988e700dd001e004807b002e003c0148019000e06d400f80730c3a0a5443782e6802f000c0078009005200542c28053016a00ec0124015801200a40038024801701ec02b8075061a0144234801529ed00260048ed304be005c0078009008a002c07792fd0b52011402c80090032048c03a8063006e0adc2c28d651a1e081c0b4802700d607ac1124037824a00dc013805f23ca089a005c00f0012011400c80ef0b52016423491bd25460adc0344009802e097c09180ef0072011400c800f00b216a407981ab0b1a15f42c282c3001601b402f926d0011002e23491032c9e002c02a403ba40e00ea03cc05100f100460068011054e08ba009ce5f002a48fa004c0130011019e0338008800b0014044407f800a243a01bc1e1006d00b6016800880f30614004407783c20d3203ac0050a6501ce002816c80170784005407183c20cc2036c1e1063501aebec800880cb0784169406183c20aa202fd271001101768f7800880b700148404057800a212a02ac9b5001101460f081fc809f001412b404da7e60022025c1f3001101260fa8008808f001484c4043800a41e201fc005214500f6002906e807700147eb4033800a420a018c00520ed00ae0028f6e804b001483a4023800a421a00fc0052149006e002907a802b))) (q (ReplayFast.packedGroup 3 0x12402e802d02321b8470a850d0655002e00080090052003c00580610022004c0db400b8012001c00c8123000b00fc00280468003000c003800900520064091800b001e153473d8e15016a0074012802b008601f4019854101961eec3f5805b06e60004281923f0a1234fa005c00900520064012802b0086008c010866d2b72110406987c50f821cf43fd849b0a02003c00a818d2a66006c1b9933b0001001e0018017001e0bbc00480290032048c00386170a9a02d402b8151045e01440db806700260ce401a8083008e013c2a08221019607443dd803d0eea06f2003c017001e00240148007036e01ec00c805700ea) (q (ReplayFast.packedGroup 2 0x340db8005247e05e4467833f0c8a2cec9c54005800e048c00480190009002e0048087012200bc29681b6800f000c09180010072003c004802900821534166800d036e001c03f8030800f020402b860900f1000600380010016072c2a8889d001200a4008806500e24ec4926830100ed004600480290096) (ReplayFast.packedGroup 0 0x125f940bd8003000e003c00080090052048c005854d059a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39020 : (runProg 6 (evenMask 217) (s39020,get4 s39020 0) p39020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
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
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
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
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h70 h76 h78 h86 h88 h90 h100 h102 h108 h116
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u86 (R u78 (R u70 Z281 70) 78) 86)
  have u72 := (R u86 (R u78 (R u70 Z287 70) 78) 86)
  have u66 := (R u86 (R u78 (R u70 Z290 70) 78) 86)
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R Z7087 u88 88),(R u1 Z3 1)⟩,⟨Z1189,(R Z4783 u72 72),Z7768,Z1189⟩,⟨Z2105,Z5504,Z2105,Z2105⟩,⟨(R u49 Z2932 49),Z6226,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4026 u72 72),(R Z7209 u88 88),(R u1 Z414 1)⟩,⟨Z1392,(R Z4922 u76 76),Z1392,Z1392⟩,⟨(R u44 Z2243 44),Z5648,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3120 u108 108),Z6434,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z4370 u90 90),Z7427,(R u78 (R u70 Z714 70) 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5042 u76 76),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2454,Z5839,Z2454,Z2454⟩,⟨(R u63 Z3267 63),Z6579,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z962,Z4636,Z7604,Z962⟩,⟨(R (R u100 Z1866 100) u108 108),Z5296,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6102,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3546,Z6767,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,Z7108,(R u1 Z39 1)⟩,⟨Z1277,(R (R Z4818 u72 72) u90 90),Z7851,Z1277⟩,⟨Z2134,(R Z5527 u90 90),Z2134,Z2134⟩,⟨Z2981,Z6279,Z2981,Z2981⟩⟩,⟨⟨Z459,(R (R Z4068 u76 76) u90 90),Z7234,Z459⟩,⟨Z1408,(R Z4958 u76 76),Z1408,Z1408⟩,⟨Z2303,Z5702,Z2303,Z2303⟩,⟨Z3194,Z6478,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z748 79),(R Z4418 u90 90),(R Z7506 u88 88),(R u79 Z748 79)⟩,⟨Z1617,Z5211,Z1617,Z1617⟩,⟨(R u113 Z2526 113),Z5858,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),Z6623,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z987,Z4682,Z7644,Z987⟩,⟨(R u38 Z1932 38),(R Z5419 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2739 113),Z6132,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3593,Z6807,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,Z7130,(R u65 Z129 65)⟩,⟨Z1298,(R Z4851 u72 72),Z1298,Z1298⟩,⟨(R u44 Z2150 44),(R Z5563 u90 90),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3013 u90 90),(R Z6352 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4116 u76 76),Z7272,(R u79 Z555 79)⟩,⟨(R Z1442 u90 90),(R (R Z4977 u76 76) u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2348,Z5740,Z2348,Z2348⟩,⟨Z3221,Z6519,Z3221,Z3221⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4470,(R Z7529 u88 88),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5232 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z5958,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3393,Z6667,Z3393,Z3393⟩⟩,⟨⟨(R Z1048 u22 22),Z4720,Z7683,(R Z1048 u22 22)⟩,⟨Z2004,Z5447,Z2004,Z2004⟩,⟨(R u63 Z2814 63),Z6163,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3637,Z6833,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),Z3886,Z7169,(R u15 Z309 15)⟩,⟨Z1356,(R Z4886 u72 72),Z1356,Z1356⟩,⟨Z2182,(R Z5580 u90 90),Z2182,Z2182⟩,⟨(R u127 Z3061 127),(R Z6394 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4318,(R Z7319 u88 88),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1490,(R Z5008 u76 76),Z1490,Z1490⟩,⟨(R u78 Z2381 78),Z5822,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u127 Z3250 127),Z6546,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z889 u22 22),Z4532,(R Z7563 u88 88),(R Z889 u22 22)⟩,⟨(R u100 Z1797 100),Z5261,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2610 49),Z5995,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,Z6735,Z3489,Z3489⟩⟩,⟨⟨Z1129,(R (R Z4747 u72 72) u76 76),Z7722,Z1129⟩,⟨(R u38 Z2034 38),Z5486,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2875,Z6195,Z2875,Z2875⟩,⟨Z3682,Z7046,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3742,(R Z7093 u88 88),(R u1 Z8 1)⟩,⟨Z1199,(R Z4802 u72 72),Z7797,Z1199⟩,⟨Z2110,Z5508,Z2110,Z2110⟩,⟨(R u113 Z2947 113),Z6231,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4038 u72 72),Z7215,(R u1 Z424 1)⟩,⟨Z1396,(R Z4926 u76 76),Z1396,Z1396⟩,⟨(R u44 Z2249 44),Z5655,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3138 63),Z6452,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4380 u90 90),(R Z7489 u88 88),(R u78 Z720 78)⟩,⟨(R u86 Z1541 86),(R Z5046 u76 76),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2501 u108 108),Z5843,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3271 63),Z6595,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z967,Z4646,Z7622,Z967⟩,⟨(R u38 Z1880 38),Z5301,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u116 Z2691 116),Z6110,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3561,(R Z6779 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z88,Z3826,Z7112,Z88⟩,⟨(R Z1285 u90 90),(R (R Z4822 u72 72) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2138 44),(R Z5531 u90 90),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2988,(R Z6294 u88 88),Z2988,Z2988⟩⟩,⟨⟨(R Z482 u14 14),(R Z4078 u76 76),Z7241,(R Z482 u14 14)⟩,⟨Z1412,(R Z4963 u76 76),Z1412,Z1412⟩,⟨Z2318,Z5725,Z2318,Z2318⟩,⟨Z3198,Z6488,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z752 79),Z4424,(R Z7512 u88 88),(R u79 Z752 79)⟩,⟨Z1629,Z5218,Z1629,Z1629⟩,⟨(R u113 Z2530 113),Z5862,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z6628,Z3318,Z3318⟩⟩,⟨⟨Z1004,Z4692,Z7650,Z1004⟩,⟨(R u38 Z1941 38),(R Z5428 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2750,Z6138,Z2750,Z2750⟩,⟨Z3604,Z6819,Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z146,Z3866,Z7136,Z146⟩,⟨Z1302,(R Z4855 u72 72),Z1302,Z1302⟩,⟨Z2154,(R Z5568 u90 90),Z2154,Z2154⟩,⟨(R Z3017 u90 90),(R Z6360 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4198 u90 90),Z7282,(R u44 Z569 44)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z4987 u76 76),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u38 Z2353 38),Z5746,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3225,Z6531,Z3225,Z3225⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4496,(R Z7537 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5240,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),Z5964,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,Z6672,Z3412,Z3412⟩⟩,⟨⟨(R Z1075 u69 69),Z4728,Z7690,(R Z1075 u69 69)⟩,⟨Z2015,Z5452,Z2015,Z2015⟩,⟨(R u127 Z2834 127),Z6168,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3644,Z6841,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z3982 u72 72),Z7178,(R u79 Z346 79)⟩,⟨Z1366,(R Z4891 u72 72),Z1366,Z1366⟩,⟨(R Z2186 u108 108),(R Z5584 u90 90),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3071,Z6402,Z3071,Z3071⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4342,Z7336,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1496,(R Z5029 u76 76),Z1496,Z1496⟩,⟨(R u78 Z2390 78),Z5826,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u127 Z3254 127),Z6555,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z922,Z4540,Z7570,Z922⟩,⟨Z1808,Z5265,Z1808,Z1808⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6000,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3496,Z6741,Z3496,Z3496⟩⟩,⟨⟨Z1153,(R Z4769 u72 72),Z7734,Z1153⟩,⟨(R u38 Z2044 38),Z5490,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2884 u52 52),Z6200,(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3688,Z7052,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,Z7097,(R u65 Z25 65)⟩,⟨(R Z1204 u22 22),(R Z4808 u72 72),Z7806,(R Z1204 u22 22)⟩,⟨Z2116,(R Z5515 u90 90),Z2116,Z2116⟩,⟨(R u113 Z2956 113),Z6246,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4045 u72 72),Z7223,(R u65 Z440 65)⟩,⟨Z1400,(R Z4933 u76 76),Z1400,Z1400⟩,⟨(R u44 Z2258 44),Z5659,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3153 127),Z6460,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4400 u90 90),(R Z7497 u88 88),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5052 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2505 u108 108),Z5849,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3291 127),Z6603,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z972,Z4658,Z7634,Z972⟩,⟨(R (R Z1919 u69 69) u102 102),Z5306,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨Z2700,Z6120,Z2700,Z2700⟩,⟨Z3572,(R Z6795 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,Z7118,(R u1 Z104 1)⟩,⟨Z1290,(R Z4827 u72 72),Z1290,Z1290⟩,⟨Z2142,(R Z5537 u90 90),Z2142,Z2142⟩,⟨Z2992,Z6310,Z2992,Z2992⟩⟩,⟨⟨(R u78 Z492 78),(R Z4098 u76 76),Z7250,(R u78 Z492 78)⟩,⟨Z1418,(R (R Z4967 u76 76) u90 90),Z1418,Z1418⟩,⟨Z2329,Z5730,Z2329,Z2329⟩,⟨Z3203,Z6495,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z757 79),Z4444,(R Z7516 u88 88),(R u79 Z757 79)⟩,⟨Z1645,(R Z5222 u90 90),Z1645,Z1645⟩,⟨(R u113 Z2534 113),Z5867,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3328,Z6640,Z3328,Z3328⟩⟩,⟨⟨(R u116 Z1011 116),Z4700,Z7665,(R u116 Z1011 116)⟩,⟨(R u38 (R Z1950 u6 6) 38),Z5432,(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨Z2781,Z6144,Z2781,Z2781⟩,⟨Z3616,Z6823,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3875,Z7151,(R Z164 u36 36)⟩,⟨Z1306,(R Z4876 u72 72),Z1306,Z1306⟩,⟨Z2168,(R Z5572 u90 90),Z2168,Z2168⟩,⟨(R u63 Z3031 63),(R Z6370 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u44 Z581 44),Z4210,(R Z7293 u88 88),(R u44 Z581 44)⟩,⟨Z1454,(R Z4991 u76 76),Z1454,Z1454⟩,⟨Z2360,Z5750,Z2360,Z2360⟩,⟨Z3229,Z6536,Z3229,Z3229⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4506,(R Z7546 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1763 u66 66) u102 102),Z5246,(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z5980,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3420,Z6698,Z3420,Z3420⟩⟩,⟨⟨(R u86 (R u70 Z1110 70) 86),(R (R (R Z4737 u72 72) u76 76) u90 90),Z7696,(R u86 (R u70 Z1110 70) 86)⟩,⟨Z2024,Z5458,Z2024,Z2024⟩,⟨(R u127 Z2846 127),(R Z6178 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3651,Z6865,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z372,(R (R Z3994 u72 72) u90 90),Z7195,Z372⟩,⟨Z1375,(R Z4895 u72 72),Z1375,Z1375⟩,⟨(R u44 Z2191 44),Z5601,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3093 u52 52),Z6410,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u78 (R u70 Z706 70) 78),Z4354,(R Z7399 u88 88),(R u78 (R u70 Z706 70) 78)⟩,⟨Z1501,(R Z5033 u76 76),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5831,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),Z6564,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z941,Z4548,Z7577,Z941⟩,⟨(R u100 Z1848 100),Z5288,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2635 113),Z6008,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,Z6751,Z3505,Z3505⟩⟩,⟨⟨Z1171,(R Z4773 u72 72),Z7747,Z1171⟩,⟨(R u100 Z2061 100),Z5495,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u116 Z2896 116),Z6207,(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨Z3703,Z7067,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3762,Z7103,(R u65 Z32 65)⟩,⟨Z1259,(R Z4812 u72 72),Z7829,Z1259⟩,⟨Z2128,(R Z5520 u90 90),Z2128,Z2128⟩,⟨Z2976,Z6256,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z449 65),(R Z4056 u76 76),Z7228,(R u65 Z449 65)⟩,⟨Z1404,(R (R Z4952 u76 76) u90 90),Z1404,Z1404⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5690,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3164 127),Z6466,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4410 u90 90),(R Z7502 u88 88),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5056 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),Z5853,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3295 127),Z6614,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z978,Z4672,Z7639,Z978⟩,⟨(R u38 Z1926 38),Z5310,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2731 113),Z6126,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3579,(R Z6802 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,Z7122,(R u65 Z118 65)⟩,⟨Z1294,(R Z4838 u72 72),Z1294,Z1294⟩,⟨Z2146,(R Z5541 u90 90),Z2146,Z2146⟩,⟨Z3003,Z6342,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z519 15),(R Z4108 u76 76),Z7256,(R u15 Z519 15)⟩,⟨Z1427,(R (R Z4973 u76 76) u90 90),Z1427,Z1427⟩,⟨Z2343,Z5735,Z2343,Z2343⟩,⟨Z3214,Z6510,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z766 15),Z4460,(R Z7523 u88 88),(R u15 Z766 15)⟩,⟨(R Z1656 u88 88),(R Z5228 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2538 113),Z5872,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3355,Z6652,Z3355,Z3355⟩⟩,⟨⟨Z1023,Z4712,Z7671,Z1023⟩,⟨Z1999,Z5441,Z1999,Z1999⟩,⟨(R u86 Z2794 86),Z6154,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3620,Z6829,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z3881,Z7157,(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨Z1311,(R Z4881 u72 72),Z1311,Z1311⟩,⟨Z2172,(R Z5576 u90 90),Z2172,Z2172⟩,⟨(R u127 Z3050 127),(R Z6378 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4242,(R Z7310 u88 88),(R u15 Z630 15)⟩,⟨Z1467,(R Z5004 u76 76),Z1467,Z1467⟩,⟨Z2375,Z5818,Z2375,Z2375⟩,⟨(R u63 Z3241 63),Z6541,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z885 u22 22),Z4522,(R Z7553 u88 88),(R Z885 u22 22)⟩,⟨(R Z1788 u36 36),Z5254,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2575 113),Z5988,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3464,Z6711,Z3464,Z3464⟩⟩,⟨⟨(R u86 Z1120 86),(R (R Z4743 u72 72) u76 76),Z7711,(R u86 Z1120 86)⟩,⟨Z2029,Z5462,Z2029,Z2029⟩,⟨(R u127 Z2852 127),Z6188,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3671,Z7040,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z377 u6 6),(R Z4008 u72 72),(R Z7205 u88 88),(R Z377 u6 6)⟩,⟨Z1387,(R Z4900 u72 72),Z1387,Z1387⟩,⟨(R Z2237 u108 108),Z5607,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u116 Z3108 116),Z6420,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u78 Z710 78),Z4362,(R Z7407 u88 88),(R u78 Z710 78)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5038 u76 76),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5835,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),Z6570,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z951,Z4624,Z7584,Z951⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5292,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6023,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3521,Z6757,Z3521,Z3521⟩⟩,⟨⟨(R Z1180 u88 88),(R Z4779 u72 72),Z7755,(R Z1180 u88 88)⟩,⟨(R (R Z2080 u72 72) u102 102),Z5499,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2912,Z6212,Z2912,Z2912⟩,⟨Z3726,(R Z7082 u88 88),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R Z7088 u88 88),(R u1 Z4 1)⟩,⟨Z1190,(R (R Z4799 u72 72) u90 90),Z7774,Z1190⟩,⟨Z2107,Z5505,Z2107,Z2107⟩,⟨(R u113 Z2940 113),Z6227,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4030 u72 72),(R Z7211 u88 88),(R u1 Z415 1)⟩,⟨Z1393,(R (R Z4923 u76 76) u90 90),Z1393,Z1393⟩,⟨(R u44 Z2245 44),Z5650,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3124,Z6442,Z3124,Z3124⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4374 u90 90),Z7437,(R u78 (R u70 Z715 70) 78)⟩,⟨(R u86 Z1535 86),(R Z5043 u76 76),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u44 Z2465 44),Z5840,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u63 Z3268 63),Z6580,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z964,Z4638,Z7611,Z964⟩,⟨Z1871,Z5297,Z1871,Z1871⟩,⟨(R u116 Z2688 116),Z6104,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3553,Z6768,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,Z7109,(R u1 Z43 1)⟩,⟨Z1280,(R (R Z4819 u72 72) u90 90),Z1280,Z1280⟩,⟨Z2135,(R Z5528 u90 90),Z2135,Z2135⟩,⟨Z2984,Z6280,Z2984,Z2984⟩⟩,⟨⟨Z475,(R Z4070 u76 76),Z7236,Z475⟩,⟨Z1409,(R Z4959 u76 76),Z1409,Z1409⟩,⟨Z2304,Z5704,Z2304,Z2304⟩,⟨Z3195,Z6479,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z749 79),(R Z4419 u90 90),(R Z7508 u88 88),(R u79 Z749 79)⟩,⟨Z1619,Z5214,Z1619,Z1619⟩,⟨(R u113 Z2527 113),Z5859,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3300 127),Z6624,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z998,Z4684,Z7645,Z998⟩,⟨(R u38 Z1935 38),(R Z5420 u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2743 113),Z6134,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3596,Z6811,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,Z7131,(R u65 Z130 65)⟩,⟨Z1299,(R Z4852 u72 72),Z1299,Z1299⟩,⟨(R u44 Z2151 44),(R Z5564 u90 90),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3014 u90 90),(R Z6354 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4120 u76 76),Z7274,(R u79 Z556 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z4978 u76 76) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2349,Z5741,Z2349,Z2349⟩,⟨Z3222,Z6526,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z794 79),Z4472,(R Z7530 u88 88),(R u79 Z794 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5233 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),Z5959,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,Z6668,Z3395,Z3395⟩⟩,⟨⟨(R u86 Z1051 86),Z4722,Z7684,(R u86 Z1051 86)⟩,⟨Z2006,Z5448,Z2006,Z2006⟩,⟨(R u63 Z2815 63),Z6164,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3639,Z6835,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z3919 u90 90),Z7172,(R u15 Z320 15)⟩,⟨Z1357,(R Z4887 u72 72),Z1357,Z1357⟩,⟨(R Z2183 u108 108),(R Z5581 u90 90),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6398 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4322,Z7321,(R u79 Z656 79)⟩,⟨Z1492,(R Z5009 u76 76),Z1492,Z1492⟩,⟨(R u78 Z2384 78),Z5823,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u127 Z3251 127),Z6547,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u86 Z903 86),Z4534,(R Z7566 u88 88),(R u86 Z903 86)⟩,⟨(R u100 Z1798 100),Z5262,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z5996,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3491,Z6736,Z3491,Z3491⟩⟩,⟨⟨Z1130,(R (R Z4748 u72 72) u76 76),Z7728,Z1130⟩,⟨Z2038,Z5487,Z2038,Z2038⟩,⟨(R Z2880 u52 52),Z6196,(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3683,Z7047,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R Z7094 u88 88),(R u1 Z9 1)⟩,⟨Z1200,(R Z4805 u72 72),Z7799,Z1200⟩,⟨Z2112,(R Z5509 u90 90),Z2112,Z2112⟩,⟨(R u113 Z2952 113),Z6232,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4040 u72 72),Z7216,(R u1 Z426 1)⟩,⟨Z1397,(R Z4929 u76 76),Z1397,Z1397⟩,⟨(R u44 Z2252 44),Z5656,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3140 63),Z6454,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4392 u90 90),(R Z7490 u88 88),(R u15 Z726 15)⟩,⟨(R u78 Z1542 78),(R Z5049 u76 76),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R Z2502 u108 108),Z5844,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3272 63),Z6598,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z969,Z4648,Z7629,Z969⟩,⟨Z1897,Z5302,Z1897,Z1897⟩,⟨(R u116 (R u100 Z2692 100) 116),(R Z6114 u88 88),(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,⟨Z3563,Z6781,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3827,Z7114,(R u1 Z90 1)⟩,⟨(R Z1286 u90 90),(R (R Z4823 u72 72) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2139 44),(R Z5534 u90 90),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2989,Z6298,Z2989,Z2989⟩⟩,⟨⟨Z483,(R Z4080 u76 76),Z7244,Z483⟩,⟨Z1413,(R Z4964 u76 76),Z1413,Z1413⟩,⟨Z2319,Z5727,Z2319,Z2319⟩,⟨Z3199,Z6490,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z753 79),Z4426,(R Z7513 u88 88),(R u79 Z753 79)⟩,⟨Z1630,Z5219,Z1630,Z1630⟩,⟨(R u113 Z2531 113),Z5863,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,Z6631,Z3320,Z3320⟩⟩,⟨⟨(R u116 Z1005 116),Z4694,Z7651,(R u116 Z1005 116)⟩,⟨(R u38 Z1945 38),(R Z5429 u90 90),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2753,Z6139,Z2753,Z2753⟩,⟨Z3613,Z6820,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z152,Z3868,Z7144,Z152⟩,⟨Z1303,(R Z4856 u72 72),Z1303,Z1303⟩,⟨Z2155,(R Z5569 u90 90),Z2155,Z2155⟩,⟨Z3018,(R Z6362 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z573,(R Z4200 u90 90),Z7288,Z573⟩,⟨Z1447,(R Z4988 u76 76),Z1447,Z1447⟩,⟨Z2354,Z5747,Z2354,Z2354⟩,⟨Z3226,Z6532,Z3226,Z3226⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4498,(R Z7539 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5243,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z5967,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3413,Z6694,Z3413,Z3413⟩⟩,⟨⟨(R u86 Z1107 86),Z4732,Z7691,(R u86 Z1107 86)⟩,⟨Z2016,Z5453,Z2016,Z2016⟩,⟨(R u127 Z2837 127),Z6170,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3645,Z6847,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R Z3984 u72 72),Z7181,(R (R Z349 u69 69) u72 72)⟩,⟨Z1369,(R Z4892 u72 72),Z1369,Z1369⟩,⟨Z2187,(R Z5585 u90 90),Z2187,Z2187⟩,⟨(R u44 Z3083 44),Z6404,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u78 Z703 78),Z4344,Z7346,(R u78 Z703 78)⟩,⟨Z1497,(R Z5030 u76 76),Z1497,Z1497⟩,⟨(R u78 Z2393 78),Z5827,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u127 Z3255 127),Z6556,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z935,Z4542,Z7571,Z935⟩,⟨Z1817,Z5266,Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z6003,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,Z6747,Z3498,Z3498⟩⟩,⟨⟨Z1154,(R (R Z4770 u72 72) u90 90),Z7741,Z1154⟩,⟨(R u38 Z2045 38),Z5491,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2885 u52 52),Z6202,(R Z2885 u52 52),(R Z2885 u52 52)⟩,⟨Z3697,(R Z7054 u88 88),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,Z7099,(R u65 Z26 65)⟩,⟨Z1235,(R Z4809 u72 72),Z7813,Z1235⟩,⟨Z2119,(R Z5517 u90 90),Z2119,Z2119⟩,⟨(R u113 Z2958 113),Z6248,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4046 u72 72),Z7225,(R u65 Z441 65)⟩,⟨Z1401,(R Z4934 u76 76),Z1401,Z1401⟩,⟨(R u44 Z2261 44),Z5660,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3154 127),Z6462,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4406 u90 90),(R Z7499 u88 88),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5053 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),Z5850,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),Z6604,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z973,Z4660,Z7635,Z973⟩,⟨(R (R Z1920 u69 69) u102 102),Z5307,(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,⟨(R u49 Z2707 49),Z6122,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3574,(R Z6796 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3832,Z7119,(R u65 Z115 65)⟩,⟨Z1291,(R Z4835 u72 72),Z1291,Z1291⟩,⟨Z2143,(R Z5538 u90 90),Z2143,Z2143⟩,⟨Z2994,Z6311,Z2994,Z2994⟩⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R Z4100 u76 76),Z7251,(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨Z1419,(R (R Z4968 u76 76) u90 90),Z1419,Z1419⟩,⟨Z2338,Z5731,Z2338,Z2338⟩,⟨Z3208,Z6496,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z763 15),Z4454,(R Z7518 u88 88),(R u15 Z763 15)⟩,⟨(R Z1653 u88 88),(R Z5223 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2535 113),Z5869,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3335,Z6647,Z3335,Z3335⟩⟩,⟨⟨(R u116 Z1012 116),Z4704,Z7666,(R u116 Z1012 116)⟩,⟨Z1977,Z5436,Z1977,Z1977⟩,⟨(R u86 Z2783 86),Z6146,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3617,Z6825,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3876,Z7152,(R Z165 u36 36)⟩,⟨Z1307,(R Z4877 u72 72),Z1307,Z1307⟩,⟨Z2169,(R Z5573 u90 90),Z2169,Z2169⟩,⟨(R u63 Z3037 63),(R Z6372 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u44 Z585 44),Z4212,(R Z7307 u88 88),(R u44 Z585 44)⟩,⟨Z1455,(R Z4995 u76 76),Z1455,Z1455⟩,⟨(R u38 Z2362 38),Z5751,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3232 63),Z6538,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4508,(R Z7548 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,Z5247,Z1765,Z1765⟩,⟨(R u113 Z2572 113),Z5982,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3434,Z6699,Z3434,Z3434⟩⟩,⟨⟨(R u86 Z1111 86),(R (R Z4738 u72 72) u76 76),Z7705,(R u86 Z1111 86)⟩,⟨Z2025,Z5459,Z2025,Z2025⟩,⟨(R u127 Z2847 127),Z6182,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3661,Z6867,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z374 u6 6),(R Z3998 u72 72),(R Z7202 u88 88),(R Z374 u6 6)⟩,⟨Z1376,(R Z4897 u72 72),Z1376,Z1376⟩,⟨(R u44 Z2197 44),Z5604,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u116 Z3099 116),Z6411,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u78 Z707 78),Z4356,(R Z7400 u88 88),(R u78 Z707 78)⟩,⟨Z1504,(R Z5034 u76 76),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5832,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z6566,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z948,Z4550,Z7578,Z948⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5289,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u113 Z2636 113),Z6014,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,Z6752,Z3506,Z3506⟩⟩,⟨⟨(R Z1176 u88 88),(R Z4776 u72 72),Z7750,(R Z1176 u88 88)⟩,⟨(R u100 Z2062 100),Z5496,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u116 Z2897 116),Z6208,(R u116 Z2897 116),(R u116 Z2897 116)⟩,⟨Z3704,Z7070,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3763,Z7105,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1260,(R (R Z4813 u72 72) u90 90),Z7832,Z1260⟩,⟨Z2130,(R Z5521 u90 90),Z2130,Z2130⟩,⟨Z2977,Z6263,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z450 65),(R Z4062 u76 76),Z7229,(R u65 Z450 65)⟩,⟨Z1405,(R Z4953 u76 76),Z1405,Z1405⟩,⟨(R u44 (R Z2268 u36 36) 44),Z5692,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u127 Z3165 127),Z6468,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4412 u90 90),(R Z7503 u88 88),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5208 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2518 49),Z5855,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3296 127),Z6615,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z981,Z4676,Z7641,Z981⟩,⟨(R u38 Z1927 38),Z5311,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2732 113),Z6128,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3585,(R Z6804 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3849,Z7124,(R u65 Z126 65)⟩,⟨Z1295,(R Z4845 u72 72),Z1295,Z1295⟩,⟨(R u44 Z2147 44),(R Z5560 u90 90),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3005,Z6346,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z531 15),(R Z4110 u76 76),Z7265,(R u15 Z531 15)⟩,⟨Z1429,(R (R Z4974 u76 76) u90 90),Z1429,Z1429⟩,⟨Z2344,Z5736,Z2344,Z2344⟩,⟨Z3215,Z6511,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z767 15),Z4464,(R Z7524 u88 88),(R u15 Z767 15)⟩,⟨(R Z1657 u88 88),(R Z5229 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2540 113),Z5883,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,Z6658,Z3357,Z3357⟩⟩,⟨⟨Z1038,Z4714,Z7672,Z1038⟩,⟨Z2001,Z5442,Z2001,Z2001⟩,⟨(R u86 Z2797 86),Z6155,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3632,Z6830,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3883,Z7159,(R u1 Z213 1)⟩,⟨Z1341,(R Z4882 u72 72),Z1341,Z1341⟩,⟨Z2179,(R Z5577 u90 90),Z2179,Z2179⟩,⟨(R u127 Z3051 127),(R Z6380 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4248,(R Z7312 u88 88),(R u15 Z634 15)⟩,⟨Z1469,(R Z5005 u76 76),Z1469,Z1469⟩,⟨Z2377,Z5819,Z2377,Z2377⟩,⟨(R u63 Z3247 63),Z6542,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z886 u22 22),Z4524,(R Z7555 u88 88),(R Z886 u22 22)⟩,⟨(R Z1789 u36 36),Z5255,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2576 113),Z5990,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3465,Z6712,Z3465,Z3465⟩⟩,⟨⟨(R u86 (R u70 Z1121 70) 86),(R (R Z4744 u72 72) u76 76),Z7714,(R u86 (R u70 Z1121 70) 86)⟩,⟨Z2030,Z5463,Z2030,Z2030⟩,⟨Z2855,Z6190,Z2855,Z2855⟩,⟨Z3672,Z7041,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z378,(R Z4018 u72 72),(R Z7206 u88 88),Z378⟩,⟨Z1388,(R Z4901 u72 72),Z1388,Z1388⟩,⟨(R Z2238 u108 108),Z5635,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3110,Z6423,Z3110,Z3110⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z4364,Z7412,(R u78 (R u70 Z711 70) 78)⟩,⟨(R (R Z1526 u14 14) u22 22),(R Z5039 u76 76),(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5836,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,Z6572,Z3264,Z3264⟩⟩,⟨⟨Z952,Z4628,Z7587,Z952⟩,⟨(R u100 Z1857 100),Z5293,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 Z2682 116),Z6026,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3536,Z6763,Z3536,Z3536⟩⟩,⟨⟨Z1181,(R Z4780 u72 72),Z7757,Z1181⟩,⟨Z2083,Z5500,Z2083,Z2083⟩,⟨(R u49 Z2920 49),Z6218,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3729,(R Z7083 u88 88),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R Z7089 u88 88),(R u1 Z5 1)⟩,⟨Z1191,(R Z4800 u72 72),Z7778,Z1191⟩,⟨Z2108,Z5506,Z2108,Z2108⟩,⟨(R u113 Z2943 113),Z6228,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4034 u72 72),(R Z7213 u88 88),(R u1 Z420 1)⟩,⟨Z1394,(R Z4924 u76 76),Z1394,Z1394⟩,⟨(R u44 Z2246 44),Z5651,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3127 63),Z6448,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4376 u90 90),Z7446,(R u78 Z716 78)⟩,⟨(R u78 Z1536 78),(R Z5044 u76 76),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2478,Z5841,Z2478,Z2478⟩,⟨(R u63 Z3269 63),Z6586,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z965,Z4640,Z7612,Z965⟩,⟨(R u38 Z1873 38),Z5299,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6106,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3557,Z6769,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,Z7110,(R u1 Z44 1)⟩,⟨(R Z1282 u90 90),(R (R Z4820 u72 72) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2136,(R Z5529 u90 90),Z2136,Z2136⟩,⟨Z2986,Z6290,Z2986,Z2986⟩⟩,⟨⟨(R Z480 u14 14),(R Z4072 u76 76),Z7237,(R Z480 u14 14)⟩,⟨Z1410,(R Z4960 u76 76),Z1410,Z1410⟩,⟨Z2315,Z5706,Z2315,Z2315⟩,⟨Z3196,Z6486,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z750 79),(R Z4420 u90 90),(R Z7510 u88 88),(R u79 Z750 79)⟩,⟨Z1627,Z5215,Z1627,Z1627⟩,⟨(R u113 Z2528 113),Z5860,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3316,Z6626,Z3316,Z3316⟩⟩,⟨⟨Z999,Z4686,Z7646,Z999⟩,⟨(R u38 Z1936 38),(R Z5424 u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2744 113),Z6135,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3598,Z6817,Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z139,Z3861,Z7133,Z139⟩,⟨Z1300,(R Z4853 u72 72),Z1300,Z1300⟩,⟨(R u44 Z2152 44),(R Z5565 u90 90),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3015 u90 90),(R Z6358 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4194,Z7276,(R u79 Z557 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z4980 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u38 Z2350 38),Z5742,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3223,Z6527,Z3223,Z3223⟩⟩,⟨⟨Z811,Z4482,(R Z7532 u88 88),Z811⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5234 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z5960,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,Z6670,Z3397,Z3397⟩⟩,⟨⟨(R u86 Z1053 86),Z4724,Z7687,(R u86 Z1053 86)⟩,⟨Z2007,Z5450,Z2007,Z2007⟩,⟨(R u63 Z2824 63),Z6166,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3641,Z6837,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u79 Z343 79),(R (R Z3974 u72 72) u76 76),(R Z7174 u88 88),(R u79 Z343 79)⟩,⟨Z1362,(R Z4888 u72 72),Z1362,Z1362⟩,⟨(R Z2184 u108 108),(R Z5582 u90 90),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6399 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4326,Z7331,(R u79 Z657 79)⟩,⟨Z1494,(R Z5010 u76 76),Z1494,Z1494⟩,⟨Z2386,Z5824,Z2386,Z2386⟩,⟨(R u127 Z3252 127),Z6548,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z4536,Z7567,(R (R Z914 u66 66) u90 90)⟩,⟨(R u100 Z1799 100),Z5263,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z5998,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3493,Z6737,Z3493,Z3493⟩⟩,⟨⟨Z1141,(R (R Z4749 u72 72) u76 76),Z7729,Z1141⟩,⟨Z2039,Z5488,Z2039,Z2039⟩,⟨(R Z2882 u52 52),Z6198,(R Z2882 u52 52),(R Z2882 u52 52)⟩,⟨Z3684,Z7049,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3749,Z7095,(R u1 Z12 1)⟩,⟨Z1201,(R Z4806 u72 72),Z7801,Z1201⟩,⟨Z2113,(R Z5510 u90 90),Z2113,Z2113⟩,⟨(R u113 Z2953 113),(R Z6238 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4042 u72 72),Z7217,(R u65 Z434 65)⟩,⟨Z1398,(R Z4930 u76 76),Z1398,Z1398⟩,⟨(R u44 Z2254 44),Z5657,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3151 127),Z6456,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4396 u90 90),(R Z7491 u88 88),(R u15 Z728 15)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5050 u76 76),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R Z2503 u108 108),Z5847,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3273 63),Z6599,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z970,Z4652,Z7632,Z970⟩,⟨Z1911,Z5303,Z1911,Z1911⟩,⟨(R u116 (R u100 Z2693 100) 116),(R Z6116 u88 88),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3564,(R Z6793 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,Z7116,(R u1 Z91 1)⟩,⟨Z1287,(R (R Z4824 u72 72) u90 90),Z1287,Z1287⟩,⟨(R u44 Z2140 44),(R Z5535 u90 90),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2990,Z6302,Z2990,Z2990⟩⟩,⟨⟨(R Z484 u14 14),(R Z4092 u76 76),Z7247,(R Z484 u14 14)⟩,⟨Z1414,(R Z4965 u76 76),Z1414,Z1414⟩,⟨Z2321,Z5728,Z2321,Z2321⟩,⟨Z3200,Z6492,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z754 79),Z4428,(R Z7514 u88 88),(R u79 Z754 79)⟩,⟨Z1631,Z5220,Z1631,Z1631⟩,⟨(R u113 Z2532 113),Z5864,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,Z6632,Z3324,Z3324⟩⟩,⟨⟨(R u116 Z1006 116),Z4696,Z7660,(R u116 Z1006 116)⟩,⟨(R u38 (R Z1946 u6 6) 38),(R Z5430 u90 90),(R u38 (R Z1946 u6 6) 38),(R u38 (R Z1946 u6 6) 38)⟩,⟨(R u38 Z2767 38),Z6140,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3614,Z6821,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z158,Z3873,Z7145,Z158⟩,⟨Z1304,(R Z4857 u72 72),Z1304,Z1304⟩,⟨Z2156,(R Z5570 u90 90),Z2156,Z2156⟩,⟨(R u63 Z3024 63),(R Z6364 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z579,Z4202,Z7289,Z579⟩,⟨Z1452,(R Z4989 u76 76),Z1452,Z1452⟩,⟨(R u38 Z2356 38),Z5748,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3227,Z6534,Z3227,Z3227⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4500,(R Z7542 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,Z5244,Z1712,Z1712⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z5974 u88 88),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3417,Z6695,Z3417,Z3417⟩⟩,⟨⟨(R u86 (R u70 Z1108 70) 86),(R (R Z4734 u72 72) u76 76),Z7693,(R u86 (R u70 Z1108 70) 86)⟩,⟨Z2019,Z5456,Z2019,Z2019⟩,⟨(R u127 Z2840 127),Z6172,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3647,Z6859,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z359,(R Z3990 u72 72),(R Z7188 u88 88),Z359⟩,⟨Z1370,(R Z4893 u72 72),Z1370,Z1370⟩,⟨(R Z2188 u108 108),(R Z5586 u90 90),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u44 Z3087 44),Z6406,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u78 Z704 78),Z4346,Z7355,(R u78 Z704 78)⟩,⟨Z1499,(R Z5031 u76 76),Z1499,Z1499⟩,⟨(R Z2395 u102 102),Z5828,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3256 127),Z6562,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z938,Z4544,Z7574,Z938⟩,⟨(R u100 Z1845 100),Z5267,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2633 113),Z6004,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,Z6748,Z3500,Z3500⟩⟩,⟨⟨Z1167,(R Z4771 u72 72),Z7742,Z1167⟩,⟨(R u38 Z2046 38),Z5492,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u116 Z2886 116),Z6204,(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3699,Z7056,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,Z7100,(R u65 Z27 65)⟩,⟨Z1236,(R Z4810 u72 72),Z7817,Z1236⟩,⟨Z2121,(R Z5518 u90 90),Z2121,Z2121⟩,⟨Z2961,Z6252,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),(R Z4047 u72 72),Z7226,(R u65 Z446 65)⟩,⟨Z1402,(R Z4935 u76 76),Z1402,Z1402⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5661,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3162 127),Z6463,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4407 u90 90),(R Z7500 u88 88),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5054 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),Z5851,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3293 127),Z6606,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z975,Z4664,Z7636,Z975⟩,⟨(R (R Z1922 u69 69) u102 102),Z5308,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R u49 Z2719 49),Z6123,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3575,(R Z6798 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,Z7120,(R u65 Z116 65)⟩,⟨Z1292,(R Z4836 u72 72),Z1292,Z1292⟩,⟨Z2144,(R Z5539 u90 90),Z2144,Z2144⟩,⟨Z2997,Z6326,Z2997,Z2997⟩⟩,⟨⟨Z512,(R Z4104 u76 76),Z7253,Z512⟩,⟨Z1420,(R (R Z4971 u76 76) u90 90),Z1420,Z1420⟩,⟨Z2339,Z5732,Z2339,Z2339⟩,⟨Z3209,Z6500,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z764 15),Z4456,(R Z7520 u88 88),(R u15 Z764 15)⟩,⟨(R Z1654 u88 88),(R Z5224 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2536 113),Z5870,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,Z6648,Z3351,Z3351⟩⟩,⟨⟨(R u116 Z1016 116),Z4708,Z7667,(R u116 Z1016 116)⟩,⟨Z1978,Z5439,Z1978,Z1978⟩,⟨(R u86 Z2788 86),Z6147,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3618,Z6827,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3878,Z7154,(R Z167 u36 36)⟩,⟨Z1308,(R Z4879 u72 72),Z1308,Z1308⟩,⟨Z2170,(R Z5574 u90 90),Z2170,Z2170⟩,⟨(R u127 Z3045 127),(R Z6374 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z586,Z4238,(R Z7308 u88 88),Z586⟩,⟨Z1464,(R Z5000 u76 76),Z1464,Z1464⟩,⟨(R u38 Z2365 38),Z5752,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3234 63),Z6539,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4510,(R Z7550 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1786 u36 36),Z5250,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2573 113),Z5983,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3460,Z6700,Z3460,Z3460⟩⟩,⟨⟨(R u86 (R u70 Z1112 70) 86),(R (R Z4739 u72 72) u76 76),Z7708,(R u86 (R u70 Z1112 70) 86)⟩,⟨Z2027,Z5460,Z2027,Z2027⟩,⟨(R u127 Z2849 127),Z6184,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3663,Z6868,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z375 u6 6),(R Z4002 u72 72),(R Z7203 u88 88),(R Z375 u6 6)⟩,⟨Z1381,(R Z4898 u72 72),Z1381,Z1381⟩,⟨Z2229,Z5605,Z2229,Z2229⟩,⟨Z3101,Z6412,Z3101,Z3101⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4358,(R Z7401 u88 88),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1507,(R Z5035 u76 76),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5833,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),Z6567,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z949,Z4552,Z7581,Z949⟩,⟨(R u100 Z1851 100),Z5290,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 Z2678 116),Z6015,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3517,Z6753,Z3517,Z3517⟩⟩,⟨⟨(R Z1177 u88 88),(R Z4777 u72 72),Z7752,(R Z1177 u88 88)⟩,⟨Z2064,Z5497,Z2064,Z2064⟩,⟨(R u116 Z2902 116),Z6210,(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3706,Z7075,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3764,Z7106,(R u1 Z37 1)⟩,⟨Z1273,(R (R Z4814 u72 72) u90 90),Z7839,Z1273⟩,⟨Z2131,(R Z5524 u90 90),Z2131,Z2131⟩,⟨Z2978,Z6270,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z452 65),(R Z4064 u76 76),Z7230,(R u65 Z452 65)⟩,⟨Z1406,(R Z4954 u76 76),Z1406,Z1406⟩,⟨Z2295,Z5700,Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z6470,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4414 u90 90),(R Z7504 u88 88),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5209,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),Z5856,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),Z6616,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z982,Z4678,Z7642,Z982⟩,⟨(R u38 Z1929 38),Z5312,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2733 113),Z6130,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3589,(R Z6805 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,Z7126,(R u65 Z127 65)⟩,⟨Z1296,(R Z4846 u72 72),Z1296,Z1296⟩,⟨(R u44 Z2148 44),(R Z5561 u90 90),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3008,(R Z6350 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z550 79),(R Z4112 u76 76),Z7268,(R u79 Z550 79)⟩,⟨Z1438,(R (R Z4975 u76 76) u90 90),Z1438,Z1438⟩,⟨Z2345,Z5737,Z2345,Z2345⟩,⟨Z3217,Z6512,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z768 15),Z4466,(R Z7525 u88 88),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5230 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,Z5886,Z2541,Z2541⟩,⟨Z3359,Z6659,Z3359,Z3359⟩⟩,⟨⟨(R Z1045 u22 22),Z4716,Z7674,(R Z1045 u22 22)⟩,⟨Z2002,Z5443,Z2002,Z2002⟩,⟨(R Z2800 u102 102),Z6156,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3633,Z6831,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z300,Z3884,Z7161,Z300⟩,⟨Z1343,(R Z4883 u72 72),Z1343,Z1343⟩,⟨Z2180,(R Z5578 u90 90),Z2180,Z2180⟩,⟨(R u127 Z3056 127),(R Z6386 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4250,(R Z7313 u88 88),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1470,(R Z5006 u76 76),Z1470,Z1470⟩,⟨(R u78 Z2378 78),Z5820,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u127 Z3248 127),Z6543,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z887 u22 22),Z4528,(R Z7556 u88 88),(R Z887 u22 22)⟩,⟨Z1791,Z5256,Z1791,Z1791⟩,⟨(R u113 Z2577 113),Z5991,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3467,Z6731,Z3467,Z3467⟩⟩,⟨⟨(R u86 (R u70 Z1122 70) 86),(R (R Z4745 u72 72) u76 76),Z7716,(R u86 (R u70 Z1122 70) 86)⟩,⟨(R u38 Z2032 38),Z5481,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2859,Z6192,Z2859,Z2859⟩,⟨Z3675,Z7042,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z379 u6 6),(R Z4022 u72 72),(R Z7207 u88 88),(R Z379 u6 6)⟩,⟨Z1389,(R Z4902 u72 72),Z1389,Z1389⟩,⟨(R Z2240 u108 108),Z5636,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u116 Z3112 116),Z6424,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4366,Z7416,(R u78 (R u70 Z712 70) 78)⟩,⟨(R u86 Z1528 86),(R Z5040 u76 76),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5837,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),Z6575,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z960,Z4630,Z7590,Z960⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5294,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6027,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3540,(R Z6765 u88 88),Z3540,Z3540⟩⟩,⟨⟨Z1187,(R Z4781 u72 72),Z7758,Z1187⟩,⟨Z2084,Z5501,Z2084,Z2084⟩,⟨(R u49 Z2921 49),Z6219,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3730,(R Z7084 u88 88),Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R Z7091 u88 88),(R u1 Z6 1)⟩,⟨Z1192,(R Z4801 u72 72),Z7792,Z1192⟩,⟨Z2109,Z5507,Z2109,Z2109⟩,⟨(R u113 Z2946 113),Z6230,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4036 u72 72),(R Z7214 u88 88),(R u1 Z421 1)⟩,⟨Z1395,(R Z4925 u76 76),Z1395,Z1395⟩,⟨(R u44 Z2248 44),Z5652,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3128 63),Z6450,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R Z4378 u90 90),Z7470,(R u78 (R u70 Z717 70) 78)⟩,⟨(R u86 (R u78 Z1540 78) 86),(R Z5045 u76 76),(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,⟨Z2494,Z5842,Z2494,Z2494⟩,⟨(R u63 Z3270 63),Z6588,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z966,Z4644,Z7617,Z966⟩,⟨(R u38 Z1875 38),Z5300,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6108,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3560,Z6772,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,Z7111,(R u1 Z45 1)⟩,⟨(R Z1283 u90 90),(R (R Z4821 u72 72) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u44 Z2137 44),(R Z5530 u90 90),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2987,Z6292,Z2987,Z2987⟩⟩,⟨⟨(R Z481 u14 14),(R Z4076 u76 76),Z7238,(R Z481 u14 14)⟩,⟨Z1411,(R Z4962 u76 76),Z1411,Z1411⟩,⟨Z2316,Z5707,Z2316,Z2316⟩,⟨Z3197,Z6487,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z751 79),Z4422,(R Z7511 u88 88),(R u79 Z751 79)⟩,⟨Z1628,Z5216,Z1628,Z1628⟩,⟨(R u113 Z2529 113),Z5861,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,Z6627,Z3317,Z3317⟩⟩,⟨⟨(R u116 Z1000 116),Z4688,Z7648,(R u116 Z1000 116)⟩,⟨(R u38 Z1938 38),(R Z5427 u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2745 113),Z6136,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3602,Z6818,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z141,Z3864,Z7135,Z141⟩,⟨Z1301,(R Z4854 u72 72),Z1301,Z1301⟩,⟨Z2153,(R Z5566 u90 90),Z2153,Z2153⟩,⟨(R Z3016 u90 90),(R Z6359 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z562 u76 76),Z4196,Z7277,(R Z562 u76 76)⟩,⟨(R Z1445 u76 76),(R Z4984 u76 76),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2351,Z5745,Z2351,Z2351⟩,⟨Z3224,Z6530,Z3224,Z3224⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4488,(R Z7535 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5236,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z5962,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3399,Z6671,Z3399,Z3399⟩⟩,⟨⟨(R u86 Z1058 86),Z4726,Z7689,(R u86 Z1058 86)⟩,⟨Z2010,Z5451,Z2010,Z2010⟩,⟨(R u63 Z2826 63),Z6167,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3642,Z6838,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u79 Z344 79),(R (R Z3976 u72 72) u76 76),Z7176,(R u79 Z344 79)⟩,⟨Z1364,(R Z4890 u72 72),Z1364,Z1364⟩,⟨(R Z2185 u108 108),(R Z5583 u90 90),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3068,(R Z6400 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z660 79),Z4328,Z7332,(R u79 Z660 79)⟩,⟨Z1495,(R Z5011 u76 76),Z1495,Z1495⟩,⟨(R u78 Z2387 78),Z5825,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨(R u127 Z3253 127),Z6554,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z917,Z4538,Z7568,Z917⟩,⟨(R u100 Z1800 100),Z5264,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z5999,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3495,Z6738,Z3495,Z3495⟩⟩,⟨⟨Z1142,(R (R Z4750 u72 72) u76 76),Z7733,Z1142⟩,⟨Z2040,Z5489,Z2040,Z2040⟩,⟨Z2883,Z6199,Z2883,Z2883⟩,⟨Z3686,Z7051,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7096,(R u1 Z18 1)⟩,⟨Z1202,(R Z4807 u72 72),Z7802,Z1202⟩,⟨Z2115,(R Z5514 u90 90),Z2115,Z2115⟩,⟨(R u113 Z2955 113),Z6242,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4044 u72 72),Z7220,(R u65 Z437 65)⟩,⟨Z1399,(R Z4931 u76 76),Z1399,Z1399⟩,⟨(R u44 Z2255 44),Z5658,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3152 127),Z6458,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4398 u90 90),(R Z7494 u88 88),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5051 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2504,Z5848,Z2504,Z2504⟩,⟨(R u63 Z3274 63),Z6600,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z971,Z4656,Z7633,Z971⟩,⟨(R Z1918 u102 102),Z5304,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u116 Z2695 116),Z6118,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3566,(R Z6794 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,Z7117,(R u1 Z92 1)⟩,⟨Z1289,(R (R Z4825 u72 72) u90 90),Z1289,Z1289⟩,⟨Z2141,(R Z5536 u90 90),Z2141,Z2141⟩,⟨Z2991,Z6306,Z2991,Z2991⟩⟩,⟨⟨(R Z485 u14 14),(R Z4096 u76 76),Z7249,(R Z485 u14 14)⟩,⟨Z1415,(R (R Z4966 u76 76) u90 90),Z1415,Z1415⟩,⟨Z2326,Z5729,Z2326,Z2326⟩,⟨Z3201,Z6494,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z755 79),Z4438,(R Z7515 u88 88),(R u79 Z755 79)⟩,⟨Z1644,Z5221,Z1644,Z1644⟩,⟨(R u113 Z2533 113),Z5866,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,Z6639,Z3325,Z3325⟩⟩,⟨⟨Z1010,Z4698,Z7663,Z1010⟩,⟨(R u38 (R Z1948 u6 6) 38),Z5431,(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨(R Z2775 u22 22),Z6143,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3615,Z6822,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3874,Z7146,(R Z163 u36 36)⟩,⟨Z1305,(R Z4858 u72 72),Z1305,Z1305⟩,⟨Z2167,(R Z5571 u90 90),Z2167,Z2167⟩,⟨(R u63 Z3025 63),(R Z6367 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4206,Z7292,(R u44 Z580 44)⟩,⟨Z1453,(R Z4990 u76 76),Z1453,Z1453⟩,⟨(R u38 Z2359 38),Z5749,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3228,Z6535,Z3228,Z3228⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4502,(R Z7544 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1736 u36 36),Z5245,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z5978,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3418,Z6696,Z3418,Z3418⟩⟩,⟨⟨(R u86 Z1109 86),(R (R Z4736 u72 72) u76 76),Z7695,(R u86 Z1109 86)⟩,⟨Z2022,Z5457,Z2022,Z2022⟩,⟨(R u127 Z2841 127),Z6174,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3649,Z6863,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z370,(R Z3992 u72 72),Z7190,Z370⟩,⟨Z1371,(R Z4894 u72 72),Z1371,Z1371⟩,⟨Z2189,Z5597,Z2189,Z2189⟩,⟨(R u44 Z3090 44),Z6408,(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4350,Z7382,(R u78 (R u70 Z705 70) 78)⟩,⟨Z1500,(R Z5032 u76 76),Z1500,Z1500⟩,⟨Z2401,Z5830,Z2401,Z2401⟩,⟨(R u127 Z3257 127),Z6563,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z940,Z4546,Z7576,Z940⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5285,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u113 Z2634 113),Z6007,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3501,(R Z6750 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z1168,(R Z4772 u72 72),Z7746,Z1168⟩,⟨Z2050,Z5493,Z2050,Z2050⟩,⟨(R u116 Z2891 116),Z6206,(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3701,Z7057,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3761,Z7101,(R u65 Z31 65)⟩,⟨Z1248,(R Z4811 u72 72),Z7828,Z1248⟩,⟨Z2125,(R Z5519 u90 90),Z2125,Z2125⟩,⟨Z2965,Z6255,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),(R Z4054 u76 76),Z7227,(R u65 Z447 65)⟩,⟨Z1403,(R Z4936 u76 76),Z1403,Z1403⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5662,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3163 127),Z6464,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4408 u90 90),(R Z7501 u88 88),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5055 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2513 49),Z5852,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3294 127),Z6608,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z976,Z4668,Z7637,Z976⟩,⟨(R u38 Z1925 38),Z5309,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2727 113),Z6124,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3578,(R Z6799 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,Z7121,(R u65 Z117 65)⟩,⟨Z1293,(R Z4837 u72 72),Z1293,Z1293⟩,⟨Z2145,(R Z5540 u90 90),Z2145,Z2145⟩,⟨Z3002,Z6334,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z518 15),(R Z4106 u76 76),Z7255,(R u15 Z518 15)⟩,⟨Z1425,(R (R Z4972 u76 76) u90 90),Z1425,Z1425⟩,⟨Z2342,Z5734,Z2342,Z2342⟩,⟨Z3211,Z6507,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z765 15),Z4458,(R Z7521 u88 88),(R u15 Z765 15)⟩,⟨Z1655,(R Z5227 u90 90),Z1655,Z1655⟩,⟨(R u113 Z2537 113),Z5871,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,Z6651,Z3352,Z3352⟩⟩,⟨⟨(R Z1017 u88 88),Z4710,Z7669,(R Z1017 u88 88)⟩,⟨Z1998,Z5440,Z1998,Z1998⟩,⟨(R u86 Z2792 86),Z6148,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3619,Z6828,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3880,Z7156,(R u100 Z177 100)⟩,⟨Z1310,(R Z4880 u72 72),Z1310,Z1310⟩,⟨Z2171,(R Z5575 u90 90),Z2171,Z2171⟩,⟨(R u127 Z3049 127),(R Z6376 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z618,Z4240,(R Z7309 u88 88),Z618⟩,⟨Z1465,(R Z5001 u76 76),Z1465,Z1465⟩,⟨(R Z2371 u14 14),Z5817,(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨(R u63 Z3238 63),Z6540,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z864,Z4512,(R Z7551 u88 88),Z864⟩,⟨(R Z1787 u36 36),Z5251,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2574 113),Z5984,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3463,Z6710,Z3463,Z3463⟩⟩,⟨⟨(R u86 (R u70 Z1119 70) 86),(R (R Z4740 u72 72) u76 76),Z7710,(R u86 (R u70 Z1119 70) 86)⟩,⟨Z2028,Z5461,Z2028,Z2028⟩,⟨(R u127 Z2850 127),Z6186,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3665,(R Z7039 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z376 u6 6),(R Z4006 u72 72),(R Z7204 u88 88),(R Z376 u6 6)⟩,⟨Z1382,(R Z4899 u72 72),Z1382,Z1382⟩,⟨(R Z2236 u108 108),Z5606,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u116 Z3106 116),Z6416,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u78 Z709 78),Z4360,(R Z7404 u88 88),(R u78 Z709 78)⟩,⟨Z1513,(R Z5036 u76 76),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5834,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z6568,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z950,Z4622,Z7582,Z950⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5291,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6016,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3519,Z6754,Z3519,Z3519⟩⟩,⟨⟨(R Z1179 u88 88),(R Z4778 u72 72),Z7753,(R Z1179 u88 88)⟩,⟨(R u100 Z2073 100),Z5498,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2909 u88 88),Z6211,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3725,Z7081,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3765,Z7107,(R u1 Z38 1)⟩,⟨Z1274,(R (R Z4815 u72 72) u90 90),Z7842,Z1274⟩,⟨Z2133,(R Z5525 u90 90),Z2133,Z2133⟩,⟨Z2980,Z6272,Z2980,Z2980⟩⟩,⟨⟨Z455,(R (R Z4066 u76 76) u90 90),Z7231,Z455⟩,⟨Z1407,(R Z4955 u76 76),Z1407,Z1407⟩,⟨Z2300,Z5701,Z2300,Z2300⟩,⟨Z3177,Z6472,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),(R Z4416 u90 90),(R Z7505 u88 88),(R u79 Z747 79)⟩,⟨Z1606,Z5210,Z1606,Z1606⟩,⟨(R u113 Z2525 113),Z5857,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),Z6622,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z984,Z4680,Z7643,Z984⟩,⟨(R u38 Z1930 38),(R Z5418 u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2738 113),Z6131,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3591,Z6806,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,Z7127,(R u65 Z128 65)⟩,⟨Z1297,(R Z4848 u72 72),Z1297,Z1297⟩,⟨(R u44 Z2149 44),(R Z5562 u90 90),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3012,(R Z6351 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z551 79),(R Z4114 u76 76),Z7270,(R u79 Z551 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z4976 u76 76) u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2347,Z5739,Z2347,Z2347⟩,⟨Z3220,Z6518,Z3220,Z3220⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z4468,(R Z7527 u88 88),(R u79 (R u78 Z787 78) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5231 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z5911,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,Z6660,Z3392,Z3392⟩⟩,⟨⟨(R Z1046 u22 22),Z4718,Z7677,(R Z1046 u22 22)⟩,⟨Z2003,Z5446,Z2003,Z2003⟩,⟨Z2806,Z6162,Z2806,Z2806⟩,⟨Z3635,Z6832,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),Z3885,Z7162,(R u15 Z308 15)⟩,⟨Z1355,(R Z4885 u72 72),Z1355,Z1355⟩,⟨Z2181,(R Z5579 u90 90),Z2181,Z2181⟩,⟨(R u127 Z3057 127),(R Z6388 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4314 u90 90),(R Z7318 u88 88),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1478,(R Z5007 u76 76),Z1478,Z1478⟩,⟨Z2380,Z5821,Z2380,Z2380⟩,⟨(R u127 Z3249 127),Z6544,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z888,Z4530,(R Z7562 u88 88),Z888⟩,⟨(R u100 Z1796 100),Z5260,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2594,Z5992,Z2594,Z2594⟩,⟨Z3488,(R Z6734 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R (R u86 Z1124 86) u88 88),(R (R Z4746 u72 72) u76 76),Z7717,(R (R u86 Z1124 86) u88 88)⟩,⟨(R u38 Z2033 38),Z5484,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2863,Z6194,Z2863,Z2863⟩,⟨Z3680,Z7043,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z406,(R Z4024 u72 72),(R Z7208 u88 88),Z406⟩,⟨Z1390,(R Z4903 u72 72),Z1390,Z1390⟩,⟨Z2241,Z5639,Z2241,Z2241⟩,⟨(R u116 Z3115 116),Z6428,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u78 Z713 78),Z4368,Z7422,(R u78 Z713 78)⟩,⟨(R u78 Z1529 78),(R Z5041 u76 76),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5838,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),Z6576,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z961,Z4634,Z7596,Z961⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5295,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6028,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3542,Z6766,Z3542,Z3542⟩⟩,⟨⟨Z1188,(R Z4782 u72 72),Z7765,Z1188⟩,⟨Z2104,Z5503,Z2104,Z2104⟩,⟨(R u49 Z2930 49),Z6220,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3733,(R Z7085 u88 88),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39020 ok39020)
