import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s11760 : Store4 := (node (node (node (node (node (lf 90119) (lf 1728595) (lf 3211529) (lf 1004423674323501094)) (node (lf 119859250954395) (lf 139103322218653) (lf 3490145) (lf 134148203315208)) (node (lf 1071952929991475342) (lf 2064624) (lf 138548935098396) (lf 1098979471933243412)) (node (lf 614467) (lf 16712114409) (lf 981902379933450326) (lf 614467))) (node (node (lf 2885804043) (lf 14430134471) (lf 3440927) (lf 1004413780195098684)) (node (lf 1319067) (lf 12987084341976450596896) (lf 3375485) (lf 1098976173398310920)) (node (lf 1548473) (lf 70926084153425) (lf 136351119769646) (lf 9002857882564526833714)) (node (lf 15570903238) (lf 16846119099) (lf 14965374984) (lf 15570903238))) (node (node (lf 5301723143) (lf 1117015867253129368) (lf 3547567) (lf 134148203995204)) (node (lf 6509830161) (lf 7047274567) (lf 113259361976336) (lf 846774590507466764)) (node (lf 16711622839) (lf 16577896691) (lf 15033172044) (lf 111056043720772)) (node (lf 51132458688581) (lf 115457138689183988937637950) (lf 122607492284428) (lf 51132458688581))) (node (node (lf 3691192343) (lf 53332555816989) (lf 3260753) (lf 134155384815696)) (node (lf 126456052433063) (lf 1117024664621465800) (lf 9297861658262689251352) (lf 5369266188)) (node (lf 12685107357) (lf 8121147447) (lf 13422395436) (lf 12685107357)) (node (lf 1071978770998051014) (lf 17249050873) (lf 122606686879764) (lf 1071978770998051014)))) (node (node (node (lf 1543577607) (lf 12470512451469747699730) (lf 3326221) (lf 97862910771250)) (node (lf 51129505521685) (lf 794719) (lf 3211625) (lf 5368872968)) (node (lf 1974417) (lf 7449731119) (lf 927827290380402716) (lf 1098981670956531732)) (node (lf 1459221259950268482) (lf 9445854497302812360888) (lf 1008926169741606988) (lf 1459221259950268482))) (node (node (lf 24740957921293) (lf 9076798001593970114710) (lf 3162407) (lf 1099000917242314812)) (node (lf 1269911) (lf 876645) (lf 3539325) (lf 103359462211592)) (node (lf 1499191) (lf 16175194345) (lf 12482871354) (lf 1098976173398556722)) (node (lf 99740291233317385855918146) (lf 16980599029) (lf 122608163454984) (lf 99740291233317385855918146))) (node (node (lf 1187857) (lf 121510733439179) (lf 3260741) (lf 1099000917913403462)) (node (lf 15100813469) (lf 16577798375) (lf 109960826814480) (lf 909828284765110284)) (node (lf 33539064487979) (lf 16577880243) (lf 123159127523406) (lf 134148203872324)) (node (lf 44535388872717) (lf 2105567) (lf 14965833740) (lf 44535388872717))) (node (node (lf 117659959230615) (lf 68725987057741) (lf 3424599) (lf 1098993765584724050)) (node (lf 90068884532266470469812234) (lf 1925227) (lf 1134990677303197720) (lf 990902974870536204)) (node (lf 1548445) (lf 16712130775) (lf 136347495530540) (lf 1548445)) (node (lf 53331750412365) (lf 17249018097) (lf 122608834625556) (lf 53331750412365)))) (node (node (node (lf 4765048839) (lf 16309248211) (lf 3195157) (lf 1044957721042681906)) (node (lf 85837127663781805736280076) (lf 1843423) (lf 3482023) (lf 801734195516096520)) (node (lf 11289920815357025861650) (lf 16040943823) (lf 12482723884) (lf 1098989367538040852)) (node (lf 127007486189767) (lf 16980599027) (lf 8265123242996786741326) (lf 127007486189767))) (node (node (lf 9887797112474236461066) (lf 1761433) (lf 3162419) (lf 122609103093828)) (node (lf 1826967) (lf 106994141370981130044981282) (lf 16643981347) (lf 93461307097100)) (node (lf 135801968418983) (lf 2105585) (lf 13826064462) (lf 101160439021624)) (node (lf 129207314800843) (lf 17249050845) (lf 122609103093768) (lf 129207314800843))) (node (node (lf 10738606222) (lf 9224371956933029675210) (lf 3227975) (lf 1044957722653294666)) (node (lf 1843361) (lf 16040911015) (lf 1008916277358231568) (lf 1098979471933243404)) (node (lf 1126003273486450858) (lf 68727597867109) (lf 138553095848026) (lf 1126003273486450858)) (node (lf 12249052440094493409292) (lf 2023663) (lf 6375997452) (lf 12249052440094493409292))) (node (node (lf 31338296188937) (lf 12839492374438441861196) (lf 3440987) (lf 1099005860212703327)) (node (lf 33538124898317) (lf 1925323) (lf 9298167903037351002136) (lf 134148203872268)) (node (lf 516151) (lf 16577781975) (lf 1008908577555447866) (lf 516151)) (node (lf 62127843434513) (lf 2105569) (lf 122610311200788) (lf 62127843434513)))) (node (node (node (lf 145137145552902) (lf 2007261) (lf 3391773) (lf 1004423675531460664)) (node (lf 120958896808090) (lf 1843297) (lf 3252619) (lf 846774590507466760)) (node (lf 133053390700723) (lf 16040714415) (lf 16643981356) (lf 91264834371622)) (node (lf 126457663258823) (lf 16846315739) (lf 122606687084582) (lf 126457663258823))) (node (node (lf 1140973575) (lf 2040033) (lf 3178809) (lf 120952655151172)) (node (lf 2214830097) (lf 16242262246) (lf 9664036880) (lf 134148203380748)) (node (lf 1515577) (lf 7852679219) (lf 16644636792) (lf 103359462277180)) (node (lf 128657491869899) (lf 16980353213) (lf 134148203995144) (lf 128657491869899))) (node (node (lf 1243008891927830546) (lf 9224371956382669815962) (lf 3408207) (lf 122610311200848)) (node (lf 10847144907794593103878) (lf 9076870068535266164902) (lf 1008885487811264528) (lf 103359462211596)) (node (lf 33539064438813) (lf 16980582645) (lf 136355548954736) (lf 33539064438813)) (node (lf 100949364644900102929465358) (lf 8658067569) (lf 127550328922124) (lf 100949364644900102929465358))) (node (node (lf 6107389979) (lf 16980353243) (lf 3318163) (lf 97859890413576)) (node (lf 11745452199) (lf 16913400042) (lf 10469605404) (lf 1098971775351734292)) (node (lf 2105529) (lf 66528306077753) (lf 119860189937740) (lf 2105529)) (node (lf 62128917192721) (lf 3285391) (lf 1004400584578973734) (lf 62128917192721))))) (node (node (node (node (lf 155655) (lf 63228026183699) (lf 3293449) (lf 1099000915765919782)) (node (lf 1286173) (lf 16980353181) (lf 3514795) (lf 93461307097096)) (node (lf 1433745) (lf 7584211051) (lf 109961632120860) (lf 103358656905236)) (node (lf 680003) (lf 17249018089) (lf 1008923977697722454) (lf 680003))) (node (node (lf 5033287691) (lf 16577650899) (lf 3473695) (lf 103360469008444)) (node (lf 1319063) (lf 17248821469) (lf 3391869) (lf 101159633616904)) (node (lf 2007225) (lf 1657386792662138960) (lf 13423263798) (lf 97861904138290)) (node (lf 1663051) (lf 9298289549712696230074) (lf 14965440520) (lf 1663051))) (node (node (lf 5301985295) (lf 51133398278219) (lf 3178821) (lf 1004418178912763974)) (node (lf 10805813401) (lf 7047274535) (lf 123154966773776) (lf 97861903990796)) (node (lf 16711622839) (lf 16846332147) (lf 16107044940) (lf 990902974870536260)) (node (lf 42336231399437) (lf 2105595) (lf 122607894986764) (lf 42336231399437))) (node (node (lf 5838675991) (lf 68725718605901) (lf 3162451) (lf 1004423677276291154)) (node (lf 1400875) (lf 136355549880550) (lf 13423018008) (lf 120952453627916)) (node (lf 16980091067) (lf 7986667575) (lf 117653516156972) (lf 16980091067)) (node (lf 999912930287337614) (lf 17249050865) (lf 122606955347988) (lf 999912930287337614)))) (node (node (node (lf 2617319431) (lf 12470512453668770955282) (lf 3375377) (lf 1004411580500721714)) (node (lf 33537050976269) (lf 778331) (lf 3309929) (lf 127550328307720)) (node (lf 16107552912) (lf 16175194347) (lf 963856087936237596) (lf 5369266196)) (node (lf 12027736550504854511682) (lf 8389615707) (lf 1117015860944044108) (lf 12027736550504854511682))) (node (node (lf 42333143965709) (lf 1843415) (lf 3162411) (lf 108858027065412)) (node (lf 1269903) (lf 942181) (lf 3359103) (lf 1098981670956531720)) (node (lf 31339772796967) (lf 1974511) (lf 123157785346106) (lf 9003001997752602951730)) (node (lf 99739700883462732043010058) (lf 16980599005) (lf 6375899144) (lf 99739700883462732043010058))) (node (node (lf 44531361898505) (lf 138003542139091) (lf 3293509) (lf 111057050402890)) (node (lf 10805780625) (lf 15638257863) (lf 819734302119346192) (lf 101160438923276)) (node (lf 94905178124558541550600218) (lf 16846315731) (lf 123159664394326) (lf 990902974870585418)) (node (lf 51132727140365) (lf 2056439) (lf 122608834625548) (lf 51132727140365))) (node (node (lf 13745439023113) (lf 53332555702301) (lf 3490135) (lf 1044957723861254236)) (node (lf 128655344124075) (lf 7181262891) (lf 9298086838244058185752) (lf 115454224498700)) (node (lf 2072765) (lf 16712130743) (lf 837769591349788726) (lf 2072765)) (node (lf 44535523155985) (lf 2105593) (lf 122609103093780) (lf 44535523155985)))) (node (node (node (lf 1188963496839159814) (lf 133055538446547) (lf 3277077) (lf 122607895085112)) (node (lf 103364831715482) (lf 1827035) (lf 3506545) (lf 93463052107784)) (node (lf 12550856883) (lf 16040943791) (lf 1638444) (lf 134148203872276)) (node (lf 127008023060679) (lf 16980599019) (lf 9298167932724164952142) (lf 127008023060679))) (node (node (lf 9887797121270329483274) (lf 15101255881) (lf 3309875) (lf 6375997508)) (node (lf 1826959) (lf 1925351) (lf 83572547584016) (lf 97859890479116)) (node (lf 828762948696850582) (lf 17248952553) (lf 14631370842) (lf 909828285167910968)) (node (lf 128657491869899) (lf 17249050813) (lf 14965932040) (lf 128657491869899))) (node (node (lf 3422724115) (lf 8191345281055680184474) (lf 3162443) (lf 115455096930384)) (node (lf 319523) (lf 16577781959) (lf 1080973871396290576) (lf 103358656905228)) (node (lf 1126003273486450842) (lf 1675405039932162148) (lf 131956428636256) (lf 1126003273486450842)) (node (lf 1695823) (lf 1958111) (lf 122609640030220) (lf 1695823))) (node (node (lf 101165808427158) (lf 12839366271999406604316) (lf 3539291) (lf 1099005867393450088)) (node (lf 164930771066892) (lf 1925291) (lf 10469343260) (lf 1098969576328445972)) (node (lf 516143) (lf 16577781943) (lf 1116994970222952506) (lf 516143)) (node (lf 62128917192781) (lf 3162371) (lf 127558314950676) (lf 62128917192781)))) (node (node (node (lf 145137145610249) (lf 16376365266) (lf 3473693) (lf 1099000916973879352)) (node (lf 120958896832669) (lf 12986944728738600452128) (lf 3449251) (lf 97861098684424)) (node (lf 1515699) (lf 8855513644349823500462) (lf 13423198254) (lf 9002812842170206535722)) (node (lf 126458200129735) (lf 16846315707) (lf 122608163479612) (lf 126458200129735))) (node (node (lf 3154255887) (lf 1843353) (lf 3506491) (lf 122610311200836)) (node (lf 6509830173) (lf 7852597349) (lf 102264245534736) (lf 828753594659684364)) (node (lf 66524279136281) (lf 7986896947) (lf 16913072252) (lf 990895278289190972)) (node (lf 44535388921925) (lf 9445872513900345000124) (lf 134155384815624) (lf 44535388921925))) (node (node (lf 151734215417874) (lf 1810525) (lf 3178833) (lf 127550328922192)) (node (lf 10847144912192639614982) (lf 1908841) (lf 1116971880478769168) (lf 1044938474622779404)) (node (lf 68723570860061) (lf 2040053) (lf 138555109113976) (lf 68723570860061)) (node (lf 131405532717255) (lf 8658067553) (lf 127558314950668) (lf 131405532717255))) (node (node (lf 12550643867) (lf 139103053766813) (lf 3375457) (lf 103358119641096)) (node (lf 11745452175) (lf 16913400042) (lf 119857237147676) (lf 97861903990804)) (node (lf 140750106329248) (lf 16712130793) (lf 123158724870220) (lf 140750106329248)) (node (lf 12396716473473078771788) (lf 3326211) (lf 1004403883113906214) (lf 12396716473473078771788))))) (node (node (node (node (lf 9518817198302440800262) (lf 12470512453668972421186) (lf 3326217) (lf 93464864260138)) (node (lf 15944730714125) (lf 1135030266232520860) (lf 3162467) (lf 103358119706632)) (node (lf 1974447) (lf 7584211047) (lf 109961632383004) (lf 103359462211604)) (node (lf 178125984538690) (lf 141303956185273) (lf 1008926176720978010) (lf 178125984538690))) (node (node (lf 5033517067) (lf 16577650887) (lf 3490079) (lf 1004418178241675324)) (node (lf 1319055) (lf 1153045214564941984) (lf 3416479) (lf 1044936275599491080)) (node (lf 2007229) (lf 1657395039200723024) (lf 136351656640566) (lf 1098976173398458418)) (node (lf 50033081294923) (lf 2072701) (lf 122606686879752) (lf 50033081294923))) (node (node (lf 13892722831) (lf 104576584825608357357961242) (lf 3195205) (lf 1004423676470984774)) (node (lf 10805813393) (lf 6912794663) (lf 131951059927056) (lf 1098976173398310924)) (node (lf 1515673) (lf 16443662515) (lf 16643981388) (lf 120952453726276)) (node (lf 51132458688525) (lf 2105591) (lf 122608163454988) (lf 51132458688525))) (node (node (lf 5838921751) (lf 51133398229021) (lf 3227987) (lf 1044950569250971730)) (node (lf 32438747504683) (lf 136355080093896) (lf 136349643374616) (lf 108857020432396)) (node (lf 16980091067) (lf 16712130803) (lf 119852807847980) (lf 16980091067)) (node (lf 1071978770998050958) (lf 17249050849) (lf 122607894986772) (lf 1071978770998050958)))) (node (node (node (lf 4764803079) (lf 102158438020456222074355730) (lf 3457297) (lf 1004418177570586674)) (node (lf 51129237020685) (lf 778327) (lf 3285391) (lf 134148203380744)) (node (lf 11289668611578869858322) (lf 16175194343) (lf 1116978477548535836) (lf 134148203773972)) (node (lf 12027736546106338197510) (lf 8389615675) (lf 1135030259721961548) (lf 12027736546106338197510))) (node (node (lf 42334217707533) (lf 1761481) (lf 3506477) (lf 122608834625604)) (node (lf 1826971) (lf 942183) (lf 3383707) (lf 5369266184)) (node (lf 93696104730989123407757334) (lf 17248952553) (lf 136351925076026) (lf 9003056040948131495986)) (node (lf 99740291179273090748661770) (lf 16980598973) (lf 14965833736) (lf 99740291179273090748661770))) (node (node (lf 44531361882121) (lf 138003542139083) (lf 3342661) (lf 1004423676739420234)) (node (lf 1319065) (lf 15638257831) (lf 109960827076624) (lf 945857082320945164)) (node (lf 103916399583387) (lf 16846315699) (lf 123159932829786) (lf 103916399583387)) (node (lf 51132458639373) (lf 2056431) (lf 111057050353676) (lf 51132458639373))) (node (node (lf 18143619751945) (lf 68725987057693) (lf 3359067) (lf 1098999263142862940)) (node (lf 15704899755) (lf 1958123) (lf 8265123213309972791320) (lf 120952453726220)) (node (lf 16980091037) (lf 16577880279) (lf 963872580610654266) (lf 16980091037)) (node (lf 62128917192783) (lf 17248952545) (lf 6375997460) (lf 62128917192783)))) (node (node (node (lf 1188963496839159814) (lf 1810643) (lf 3293461) (lf 1004411580903374904)) (node (lf 120957017759898) (lf 1827031) (lf 3277173) (lf 93463857414152)) (node (lf 16308953267) (lf 16040911055) (lf 622636) (lf 1099005860212703252)) (node (lf 127008023109831) (lf 16980599003) (lf 8265123247394833252438) (lf 127008023109831))) (node (node (lf 9887797121271134789642) (lf 16711950551) (lf 3424567) (lf 14965932100)) (node (lf 999887088542466190) (lf 1990887) (lf 85771570872336) (lf 103358119706636)) (node (lf 1107986675685277846) (lf 1990771) (lf 15034024032) (lf 990893079265935416)) (node (lf 15705161931) (lf 16980549853) (lf 122609640030216) (lf 15705161931))) (node (node (lf 5570207763) (lf 9224371956933029675162) (lf 3244363) (lf 122609640030288)) (node (lf 352291) (lf 16577781927) (lf 963849490866470928) (lf 891816085010481164)) (node (lf 1126003273486385306) (lf 1675407238955417700) (lf 136354475212896) (lf 1126003273486385306)) (node (lf 44535523139655) (lf 1153058960071049438) (lf 120952655151116) (lf 44535523139655))) (node (node (lf 3959660571) (lf 15101305051) (lf 3244381) (lf 1342275592)) (node (lf 1433647) (lf 15772246187) (lf 95667980976156) (lf 846770192460890132)) (node (lf 1548473) (lf 16577650871) (lf 113263120072780) (lf 1548473)) (node (lf 53331750395921) (lf 3187075) (lf 134148203995156) (lf 53331750395921)))) (node (node (node (lf 2885787659) (lf 12618104422856248672278) (lf 3522845) (lf 103360468910140)) (node (lf 221199) (lf 12987084341976450695200) (lf 3187075) (lf 97861903990792)) (node (lf 1548467) (lf 1974385) (lf 113261375242286) (lf 93463857627178)) (node (lf 126458200178887) (lf 16846250203) (lf 122608834625599) (lf 126458200178887))) (node (node (lf 5301739535) (lf 2040009) (lf 3522875) (lf 127550328922180)) (node (lf 2214797329) (lf 7047258181) (lf 13422952464) (lf 91264834125836)) (node (lf 171531867463704) (lf 8255332403) (lf 13825065036) (lf 1098981670956695612)) (node (lf 51132727140427) (lf 1056879) (lf 14965440524) (lf 51132727140427))) (node (node (lf 151734483853330) (lf 53332555817037) (lf 3211601) (lf 127558314950736)) (node (lf 15436464295) (lf 1621357445551800420) (lf 8043483061248158040088) (lf 1098981670956531724)) (node (lf 68723570745373) (lf 2072821) (lf 100060658843692) (lf 68723570745373)) (node (lf 113813078204559) (lf 8658034785) (lf 134148203995148) (lf 113813078204559))) (node (node (lf 14698127515) (lf 16980386013) (lf 3408225) (lf 4563501064)) (node (lf 16040452267) (lf 1966314) (lf 123155772080156) (lf 1098976173398310932)) (node (lf 565315) (lf 136905775456441) (lf 1008919579651211342) (lf 565315)) (node (lf 12396644407632502292496) (lf 3482023) (lf 122606687125542) (lf 12396644407632502292496))))) (node (node (node (node (lf 1006706695) (lf 12470404365078690807826) (lf 3178765) (lf 1004423674591936554)) (node (lf 51129237069845) (lf 1826911) (lf 3178857) (lf 4563566600)) (node (lf 16174669969) (lf 7584210991) (lf 981894680399265820) (lf 1044938474622779412)) (node (lf 178127595151426) (lf 16712016057) (lf 1080987069293920352) (lf 178127595151426))) (node (node (lf 24740957888523) (lf 14430036119) (lf 3522847) (lf 1004423675799896124)) (node (lf 1826977) (lf 843877) (lf 3506557) (lf 103358656905224)) (node (lf 134153036562610) (lf 1657395039200673872) (lf 13423296570) (lf 9002920932959310135346)) (node (lf 50032947060747) (lf 14020102025499227422780) (lf 122607492284424) (lf 50032947060747))) (node (node (lf 13892968591) (lf 104576584825608357357895706) (lf 3227973) (lf 1098987168514957382)) (node (lf 1319069) (lf 16040927463) (lf 136349106503696) (lf 101159633616908)) (node (lf 2039993) (lf 16577880275) (lf 16912449612) (lf 127550328799300)) (node (lf 51132727140421) (lf 2105583) (lf 6375899148) (lf 51132727140421))) (node (node (lf 14429905047) (lf 68725718605853) (lf 3277139) (lf 1044957723190165586)) (node (lf 90068884478223274941366282) (lf 136355549880520) (lf 1116976278525018136) (lf 111056043720716)) (node (lf 139100906021021) (lf 16712130791) (lf 123151745384492) (lf 139100906021021)) (node (lf 1071978770998018190) (lf 2105597) (lf 14965833748) (lf 1071978770998018190)))) (node (node (node (lf 2617368583) (lf 14698602707) (lf 3178773) (lf 1004423675128807474)) (node (lf 51131384569877) (lf 778319) (lf 3457393) (lf 828753594659684360)) (node (lf 11289920813158002606098) (lf 16175194319) (lf 9150593952646429409308) (lf 1098987168514752532)) (node (lf 118211393167559) (lf 8255135803) (lf 8265105228598277226574) (lf 118211393167559))) (node (node (lf 42334217805837) (lf 2040023) (lf 3359023) (lf 111057050353732)) (node (lf 1237135) (lf 876579) (lf 3539327) (lf 134148203872264)) (node (lf 135802102669479) (lf 1974505) (lf 1638476) (lf 909828284765208632)) (node (lf 99740291233316286277107722) (lf 17249050869) (lf 122608834625544) (lf 99740291233316286277107722))) (node (node (lf 10035389081661512728588) (lf 138003407855819) (lf 3162439) (lf 1044946171204460618)) (node (lf 1319057) (lf 16040911047) (lf 927851484065415184) (lf 1044936275599491084)) (node (lf 846779546229620890) (lf 16309182643) (lf 136354072559706) (lf 846779546229620890)) (node (lf 12249052440094493458444) (lf 2056415) (lf 122609103093772) (lf 12249052440094493458444))) (node (node (lf 31337759285257) (lf 68725718491165) (lf 3391835) (lf 1099000919389798492)) (node (lf 15704998059) (lf 2056427) (lf 9298140881439586730008) (lf 127550328799244)) (node (lf 516155) (lf 16577880247) (lf 981886979388571706) (lf 516155)) (node (lf 53331750412305) (lf 2105585) (lf 14965932052) (lf 53331750412305)))) (node (node (node (lf 145136608681990) (lf 2007251) (lf 3326229) (lf 1004418177973239864)) (node (lf 990895282853224602) (lf 1827023) (lf 3309941) (lf 1098971775351734280)) (node (lf 16308986035) (lf 16040911023) (lf 15033172012) (lf 828753596270444582)) (node (lf 1035945575865450695) (lf 16980598971) (lf 9150593984532266614870) (lf 1035945575865450695))) (node (node (lf 1171471) (lf 1843401) (lf 3506487) (lf 115455096930372)) (node (lf 2214830105) (lf 1990891) (lf 900805697044971536) (lf 5368872972)) (node (lf 1107986675685179542) (lf 7852679251) (lf 16107765872) (lf 1044936275599687736)) (node (lf 15705260235) (lf 16980549821) (lf 122610311200776) (lf 15705260235))) (node (node (lf 5570453523) (lf 9224371956933029609626) (lf 3391821) (lf 120952655151184)) (node (lf 417827) (lf 15503777959) (lf 981863889644388368) (lf 909830483788398604)) (node (lf 1548349) (lf 16712114419) (lf 138553498501216) (lf 1548349)) (node (lf 61028197523471) (lf 8658067577) (lf 122610311200780) (lf 61028197523471))) (node (node (lf 6107144219) (lf 139103322218715) (lf 3277149) (lf 93461307031560)) (node (lf 11142328850567594852366) (lf 16980517099) (lf 13423050780) (lf 93463857414164)) (node (lf 1515681) (lf 9150697582724241866934) (lf 117661166649420) (lf 1515681)) (node (lf 62127843418129) (lf 3219847) (lf 134155384815636) (lf 62127843418129)))) (node (node (node (lf 5033271307) (lf 12618104422856248573974) (lf 3359007) (lf 122608163520572)) (node (lf 86441664369572614215221262) (lf 106390194929471084095471648) (lf 3219847) (lf 1044932977064558600)) (node (lf 2007219) (lf 62129856913489) (lf 123156980039726) (lf 9002839868166017318962)) (node (lf 15638012103) (lf 16846250171) (lf 127558314950719) (lf 15638012103))) (node (node (lf 5301723147) (lf 1646745) (lf 3350935) (lf 127558314950724)) (node (lf 6509830169) (lf 7852564549) (lf 9664299024) (lf 846770192460890124)) (node (lf 1515703) (lf 7718199347) (lf 14630469708) (lf 108857020432452)) (node (lf 44535388921869) (lf 1007727) (lf 122606686879756) (lf 44535388921869))) (node (node (lf 151734483877909) (lf 68725987057755) (lf 3244369) (lf 134148203995216)) (node (lf 15436529831) (lf 1621361843598311524) (lf 8264843990133075312664) (lf 111055641018380)) (node (lf 1548475) (lf 8121147479) (lf 109963645501484) (lf 1548475)) (node (lf 131405532717199) (lf 8657969249) (lf 134155384815628) (lf 131405532717199))) (node (node (lf 14698373275) (lf 15101304989) (lf 3473761) (lf 5368807432)) (node (lf 16040452263) (lf 2064618) (lf 136349911810076) (lf 846777889042399252)) (node (lf 581699) (lf 16712130745) (lf 1080977173689270350) (lf 581699)) (node (lf 12396716473473078771728) (lf 3178761) (lf 1004418176765280294) (lf 12396716473473078771728))))))
set_option maxRecDepth 524288 in
private def p11760 : Prog := (q (q (ReplayFast.packedGroup 6 0xde42ef811f0b7a1704029805d011e08642eb40218b7e171415e8123023616f42ef85c10672014c0c38443089a11242188417004116fe15e8187088a0fdc16f85bf0242170a2dfc379024a177a24dc293052e06ce17881b285bf0af414a82970936172c3c185bf05860b7a2e7c1cd0b9d138619e838d0221137e0b2877289bb137427084de8ea70f8c3a944af895e0b7224ec0a1093906be00f81c5035d1ec6045874e8f5f0e5412847ad85e60bf23d5c37105711ea617881b48f4f0bd40db42c185820b7a240c41700b5008623b81110eaa056c1aa400f865e1202002c0d30042003c00247a58862043a3d1c05300b61d6c08747a1885203623cfc06f0ef1004e005806f00251e7615b82fe835f090c0d7479b8eae061a3ccc1870eae005a3cbc21504ad00662268445080a0fdc00c813b0ed91e5615982fe8f270acc17c479185660bf23c7c00d00de00622c3c01d006513460a4855e87fb0bac0c041eb87fa15f40f584d08aff0b040bf44d3869e0462267c2f105f1126e160876c886f11dc1a9434d86720d4a10fc437043d07c61a6849b0afa07c4268449b83f207b4267434d89a615fc0f7858686930d341a4446f8eae0612086c0d10219087606081ef08dd04b61b180650259018e031835f04390e9e137815b074d0a7624d829c86c304ec03083610259138612f84e0895b0c6402381e6883f0bcc076416782ce12b21fec1e903ea133a07dc0ab01f605521ecc26f07b202ec0f983e507fa107a01ec03d017207bc2c5c3e5091e013a211c423009d143e00580da8a1b1434287826f0b15143613682690a19107e1ed841e8f1b083c1e582548f1702ac248441d883a02421d3c075071a0e9c04843fd88fe0efc1fe476980661d7e204844c895f0fdc222418f831e0782251c48f0951032606483ed094511be01e804e829701d40ad814a88471034211445988de1162256c07b0ed10c261b683d483b3069418481d886930d241ea44a98076013a1f2c26d07b6062a1c7c07502970e340a540eb85e603aa140c3e50501091e1c781a5048d125605d81f900521d7424a847f013a103402743a7874e107620e84a88837024420d804e89570f6c134841e894b0b3406e44a384fe0a9224fc07d04ad12760558050892b02ec24e409581860252249c49506490c9e253809b05390c8e19383bd06450a061408492893b1d7424dc4190121126603a8090892b120c150449381920a9220fc41f031512361c683a6890b062c241c09b0925106e206841a8883119c224443f87160e9a20fc47d090a0e9a14fc2bf092d06b6144841e821b0a443af40f781ae0432073c17301ed035606a80e683170a2414f417f82fe062a096c1710259036e06980da81b3034c06c4181830206b2088c0d7022108260c18208831b05fc0c6420583060812106c1830419081e0c18206848f0a2c12341d9851e0762210c441084110f6220843c813f120c04f4005887e0012204c43f0811101621f840488d3126c2344485894a128a237c4a508dd115e2528456884b12b4212446d895a11b223bc48d092911d6246847688c7126423a445f8932117a22ac49908a9117624f845c8563127415843f3893a0fca213c49d08c50f0625783c0884b12ac1e042b1890a0ac204fc425013d108e211809e8843109c04f43fb8842027a002c3fb00090fce1f98004829705bc0a542458516091210ec28d0439087e146821e835706040d541af830206ba0d4c1810351082e0c1820a853b0a2414e429b85120a6a3b7c1450edd1d76060875c8f130d3c109475182fa1d42128c29304a1078e14b81e283c30a5c0f041e7852e079a114c29504510966149825884ab0a4c12a42538526094a12bc29304ad0a9614882a488d701543bc4437886e120c2354435893610d224bc353030e112e22584968f0f014c3bc40fb81f603b220ac415092d1e1617b82b88f070b5c0ce418782fa061a3c0c2cd01bd1076220841c8eff0e5c0a842a185120a823bec2cd05c51dee21884428ef305f402d8767030d1dde05080a900e502c605380b100e51dd616a82d107a9043e06b810e8ee70e5c0a9477187ce05ea245c2c1001a0b7c00c84798916100e23c84028edf03340b5817a8ed30e5c0aa40e98ed203a23b6c2bd05bd0c5e18b8313057103a606a801d01d114162668505005215823b5c2bd030d1d0e0e581c9037e1d0a3b4c42b080d112e23c844a882b11e420a4767889a105e21f841687470acc15a83a28ecb0b5c06f4763815e04023b0c3f101a205ea3afc3f105491d7614483df03f20a7a3adc431081d0e161c883e107a90df61be838507a91d660808047036910c624e8430808b0114028475788021112217c4ad085d106623e8393894a10621c8c39307220ae20f2c297008e0792240c2f105f9026e241848081330264050809a8eab014c02e4401893e10023a9c39707a906260be818887f30fe424a835488a7114c24e84428ea30afc0c4432d865a0ca41ea474f80aa017220fc0bb013e0a7420f84ad08f5104e24684128e9b0dec1c183d48e030bd40da46ff8e021c2409186fe8e03049409087008dfb049408e86fc873f0e7c0a841e586320792248c29703c9113e24e845287eb0fd4227442b893a10aa233c3f908cd122616f83f787ee1222214c49d0851123e23f840d892210321fec3fd091e0c920c2c17d0309) (q (ReplayFast.packedGroup 6 0x17d42238669051e0a2411a844508ba07ec18e828b050e0a3414485790af615dc12582770546088c22c83d4865b007c0d542358bea111c3348189057a19c41458287051a0a242bc857b0aee092c151823504460cb42494447830a110410343df811a09ca103c28b051a015410340198586002c22180190852143a0f7c3df031507ae23481eb0af607bc2ba443d86d60f521b4c36907110d2e016843c868f0d2c1a3436788be111a1a0c34306820f52048c0b902ba00a4048436586ce0d9415c414787d6051c0b44503815e079a0b4c16902590d1e1a383d489df0b4c1ea449384020b82229c169028a04b21bec2b305de0df41714375872e124a16bc39508a5019e1ba806684070b5c06e41838306080a275c5370a6a07cc29744e984e2118c22344e183821b9a26ec4f90a52056428a448586560d3a192c3df090a0c92266c13702310ff6089877e83db14c429a81ed0a6d009601283fc8983033c0b58770893f015415f877885a30b4406e449982d6137224bc33706a9089e1138188892705940aa448387be02fc249432389060c8a240c0ed0efd11ce05180af00a111c60e1873281b709a40c540118022036a234c1eb09990c9e089846902a509b61368326843f1e5c12c41ad843e13040f484be80cb01940d64469815204d20d6c26100ee06b222cc2ed05f50b1e16382e288ab0b1c170434f85da0bf20dcc315037101e61a782b8808701e422c8042864f0c9c246445384f6127a150c3dd054110f60158502883b085412c421f853207d410f44198832107221ac3b90219050e0a18388883b02ec0ac8498882b083c120420980aa0822033c067026d0fee03b841d087d0fe6120821504510f9609583390f45089e3ab801a8337089c0cd414d829a03ba1c7c0170eae06221b1c33900a60442123c4af0311076602980888087010c0ec407980f2091a19fc0bb07c90c460be876a85b70f9c3b74243857a062210fc53d03de1502100c2c705920f520dcc311057104b6063817a81130ce4087408780aa014c306403f856e0bea002c005057a087a002c03f07f6085c01f83fb052e0a540438783043e05f43b5844908ee113422182db031a001410a8600807f087c1fc82db031a114c01f4087843e05f41fc876b089211dc226844305b606342298243000a191410a83fb007f00fc20a877907f20b6c0c6806f02360e3a01fc17d0ed6110c21384310f3e1de4035812c800b06e420b8431043e05f42298435052a0a1c149825b043608043c4843d082a035c3aa84970ef20d54087808701120014136803e8487087c1fc82db031a090c0378123071d090e2298778843f0a5414b8242825b0cfc0878209025a0d8c10f445380aa014c22983fb069e1052229c2950526015410983fa887b0a54149833706720fec3c48415852a0a5c20a4435852a0a5c2ce87830b31105630587830bf10fee14a82970bfe1e0c32143f9852a0a5c2d787830b490e3e14a82970c2a1e0c2fd436188520ffa010c0210b910bae1d28300831b16f424d818c85bf062401ac75f00690366161800b01b10ac617980ee831b01042f5801f0562179c15e81c30312110c1fa844f0bde07540c681810bc20bac2f180f981f2107a158c2df0bcd080e1f9820305610b7e02085e9057a0a5c14a87830bc2168c0058799009a17ba155c4530311090e2fe87830c5906e614a82970c061e0c32441af8c021e0c322406385e60bea020c5f30c7e010416f866b0372085c33380630312113420b824280c7010403182df042e199c02a866b0bb60aa4155820b08ca11540d785be85bf086402042438bb602343a740638082085c10c80630ccd06e631f81c10b7d063600882c50319010631f804109360b7c32840418c7e19cc02085f30402086c1488337057e06242248477089a105c149874f06aa020c1d2828480c719ac12185be8083018c33982bf0312112423b844308621134020859f052a0a1c14986670f1218442f980058672105c15f817d0eaa014c1aa8353016e01dc2708111021e099c122815b00c211c42398435087a10841b08005071d018e33982bf0312112423b844d082e110c218817d0082167c14a82930372199c3c4861101ae0ce410a866b0be61d540298353016e021c087803f04da0d5201fc291052a0a1c14982970b2a16440328063007e11a41fd41b98ce60afc0c48443084e0cdc10580550be502561fc84488083176c0dc8041042e199a020c2190cd6126c3288243008202b404a82930be6023411f85068793070c0c441b98ce60a5414985f303720f243c486110c7e014c17a43c98ce617cc0dc866700aa18fc17ac1a50ea106e624d8651037e19720d2c48108990166149829705ea06e2020c29307920a440d283a5050a020c10a82190be618fc3338673057e015402c84130892061a01fc03f00820fca0d2c293052e126c328841509de13ac0d284e8882b17cc1e483b50ce60f2410a863f0cce0afc02a8337082913c614a82930f1113b60e6818889bb0d741dd441580b610541aa43c9879e0f2427684dd02d60eea26ec66b05220a4c2e184dc89db19ac14882930b860d7426ec4dd09e213b413684ee89e3098413384f08b87029c05685c182d2025a2dfc49b0ca10b7e0dd865c811f0a54149805500a6174c3c485c08043176c2df85c5057a00842e18187089a111420b83f705be) (ReplayFast.packedGroup 6 0x70404b826109f1025e0e0829304be096c05380ad02da025a12fc54704be14fa167c2910a8108be15b82fc8383070424d822e838307040de8634845f173c31841358016003400240a3827e08bc19381350786028a0d4c33103510b161ab82b8856700a42c5409187260242155c3e70931030e061877701250a8e063816d01ad082e05d820a85430f441e38388853b0b3c27742578176095a0c7c1c3031d05960b283fc851f015c2f6428d80ae18ca13bc0570cb509ce02b865684e3015c2e8426d80ae192a133c0570ca5096602b865e84af0f6c136425580ae188a051c0a302f5094e066877084a30c7c1e0424f86260402117c3cb078a057c1178152849b1b6439d808d0e09061e15f818684970f341dd424986d604da0ffc3cb077507a60fa80c103fe00b4251404383d2010a11ac139045508c60508154829f0f0c0bd407b80f6053a008c2c50021010e12e8042809f0304027412f825e037a117c0a102f508ae063816d0ee100f6014803c84530c3c0f04211818e1702107c3b107560f52083c07504d605640178106841b0bb417783d4831307240c440d5857a0b0c1234033803a00cc20384090856113406a82a90311082e0f9826b064907fe06082a083fb0d2c26441fb84ce0fea0f7c2950611077e09f80de83bb0d2408c406587ba01920dfc79305c506be0fc83230eb9035e03e827b012d022604486c70d9606ec364408981121cc40df872e811307242384031839206243af803080b70acc171405986d604d2013c6590c7602242eb85b7009a035c2268417081201642f881dd00b6009c02e40d78c760614044c6590392175a02dc17d03ba035c33782bf03be1d44221844d089210c420b847700b601741a9808b0c4e0474090860f0c3204ec04440d783ba047c092860f0c4e035c045805d081e0fcc0d785b680b300cc2c3801f0c0e016432641e78ed206220d7c295052e002c00681ae83c70f24225849683bb015402981dc83bf0ce419b81dd8c1e13c433141db83e607ba0cac337041505fe01d8422820f02ec14e40a98596065a02bc1fd0512015c147857d0512015c147828d045a163a02bc057015206541e383c3042e041c0d8817e832b02a41f8820c82ff0ebc1f782f8820f07840ee8490815307ec0fe80a905160a242c2822d03fd02a60ff80a9041e05fa054c1ff015202ac0ef878d032902a60ff805703c602a41a18106815307fc143820f04aa02a40ed83d5044a079a0ffc23503fb04340fdc21900ad0656057828707aa07ec0ca824883f708a412781e083ef130c0fb855283c70c540ca81e683bb02ac0ee8258836f0bc40db417f84a2094c1e6878a80af07f40fd828f051a0a240bf81e300ae163c2c9820f04f21eba02bc1fd046a08c411781fb045a078c12581e303fa10540bf81fb00ae0a1c14483c7079a0c3c128849304f209342c641e383fa08320bfc1fd05160a242a681fd051e0a242a481fb02fe092c1d2830f08b105fe0fe81fb00ae05fc147828b051a0a242ca858f04e208f42cb835104560f340dc821103fe096405581e284570a3414481fd04e20a3c2c7828b0b2a07ec02b817f09220784055819103fe08ac108825705de0ae2138c28d0512160c0fec23703f9093632781bb0c7908ae02b817f033e07fc139863c83fb08ac086827503f9092e0f0849104420654055825904930e641ce82b884670c3c24841fb846608ac144854103f6071c0e585c683f707ec31c81c90ba908ce1198235851a0a242a5423383f60432111c2bf09d907ee0fd828d0512088c13a854a83ff067c31e81ff0cc9088e0fd832c83fb0a2c146858083f707f40fd420d85160a242a641db87a2076c11441fd845605fc0fe822303ff0afc12541fd845a08bc11887a9049a092417880570cca07fc10682e108aa0b2c0fe4223851e0a24115822d0afa09e417882f905e2015c126863d041b07fc143830f07de0f520ffc2c906da0ae20fec50307f107ee1458289045608b42c2410785e20ae202bc10700ad063e1558276820f041c0e481c7037617342ea82f1031e0bfa0d4c32b07a9063e13c81b6820f05fc147828d051208cc08381ff03fa07ec024831d05fa0d3c17482f1041a06a401485050a12063c285420d85160a2414082d70b1106a615d828f0516173415581a883ff0aec11a410782fe0aec147828906020c7415140578b8e0a2c143828d03fe116c23083f5089e109c23a82230c5616ac0268107037e072c317863905e20bf417f832b06620eac1ea82d300ae0ae2083c287051a08cc13b862f05e20bf417f820d0c3a03c430287a70e02111c20f810709a908361d2828b05120ee4138863883ff07fc02685aa83ff0a3c14481ff03fa0c740df82fd05e218ba02bc33506920d1c304863700ae0832223c2fd05fe0c3c1f1839507aa11061b687aa86cf04241804233851a0a242b185610466159a196c28b051a0a242c082370b290a8e11a81fa84ef0a3c145832c84e70a3c14582490c9e06ec0c48443089e06ac00f85d88497061c2208204846b0d9c0c44205866e0a2c146820482ff05fc32081c90bb905fe0bf864084470a3c146857e82ff088c147828d051208d40c482a7057a19c40cf86470b7205fc2ee8451009a117c0fe4235851e0a24222845d03fa16e402685dc844717d41458289044619b40c2844908ea09cc04685dc8447))) (q (q (ReplayFast.packedGroup 6 0x4b61e281fe82231c9c0e186c481df021c17140d5879a075a066c17101b903260b9817e808f12b43b28046807b00f406483ef08a501fe03f821e8193032416d803c819300f411d803d019a08fc29d84f70a6a057c0ad8526817b030415940a181e2161a044c0a10a0900f601e8239007a0324044803d07da034415287610772055c13a81090a26138c17a84bd0a7213dc29d8533017a07ea057c225053902860ca81fc811308dc01e406783ea030414d847d08fe115c20681cf043a013c0d18037092100f6033803d028e05ac0af823d09ee14d4293815b0a75019e197803d052a0fa4033814b035208c4093408585b213e401484be80cf0d6c01ec085007a019a042c03d0a26042401e832b066202841978535097a14e404281e90112146c17887588143090417980ef03ba078c1cb879480cf0904033813a810b042418e830b01aa12fa01ec085007a0cbc0d08331065605ec09680a100ba02bc17b8785061a06440da8150815f0bfc17782f104ae0542042c11d065e0684195816b0f2a1e7413082ff01a60bc4112819d06ee12440578132807b00f4198816902d6057c2a0854709f2056c294403d85ae0cac198805d065e0684084817b025a029401e82f7032602143c2830d0a8213e426e8191035a093201ec1090a2a0bfc123803c81ab0c4c088804d0d4603543474085810a059408b82d306ed064e0c981ee8223044435d43138d4a0134367411185860442186c1a106620cac17f83ab000a1e1402ec05d014e049a088c6cf02221b1a185c7370e62035438b403d8a7a12fc2a084f9007a151a184c29b091e0876027821d0076147217cc3b506010bd608480c9097a00a427b40cd819a0fbc0bd42e9810e0ae2170c7ad069e040216cc02f005a12d2023c319008d0b5e082841e827704ec27142cf809a12f2023c047020104ee291813b0a710b163b880a106e90a76020800506ed069600181a484630bcc1f5817b053a08c405642b5820a080a153c05b05f907161f7812c8377033c1f5817a837306e40f0415182a206ec15381c4855f0ebc1d48208854f073427041fb87ae07ea0ebc1d707210a8605a83a905f50a5e1f0838884030f9c14b41c58dc207143a041f783ee07d40f984c4811f023c100429d86d602d213dc27b0131025e04b82fc85270ad41714285860e120a0dec543097e07e42a041718746015208bc39b022d01960b88064812f0bb404b41bb82a21d2c37681c30e8905460de81ba822f045c0a84257883a0a120ddc2930e8606ea0f7c3e30f0a0e440f741dd83ba01020adc15b04ad0a5e1ca8040852b0c2c18682c505410a4e3a287430dc50a4612e826b09f509be134826e850f0bdc198832f06ca06a41d480d2843f0e8410f41cb850602620e3c045033906f60e581bd038e1b7a132c54d04ca13f2137c26f09f9075e1b881d6802b11bc00a402180fa0082130c3ad05de0bfa123c2f1092102a605380a8841f1cc41bc8748837706ec374420d816a0bea083c3dd020d04d61f5813484130754020420180aa037a0f1c2ef07360ae20eec1ef0f55075e0c982d8815302a410d41d586e60dbc15c41b3845a0dda0d5c2f3057106a61b28388832b00bc01684b6831b0ddc059418186ee02d2097c2d5025d010e02182fa82fb017409880b50571052e1e583c30711002e0058017071e0ffc15387a080870d940214113875e029a088c2bd048d03a615e84af031102de36b86d503aa1b62051c0e90b0d014e355804d0e790096089815f0145008e0298339057e1d4417a8443089a1124218844f082e11dc0ec8111004a1d541a6835500c201d40a580b707ae10ec0fd809f004606aa0a9c1c904c1050e3aa8767030d04d61b58142800b001414e40d3800a06a205ac005041902ce002820e816300143a640ad800a0772054c005068d029e0028340812f00141be408f800a10f2043c00504010216002875280bb00141a44055800a1dd2021c0050709010600283d4804f001405a40218a6214bc28d85350a4e010c2994005800a025c10a8026803f0afc3c34005800a007c30b8097004e0a4c14882d7000a007c30d83370c260afc0c3844908ee0d541d285e500aa113420b805d01060a1200fc2d7012e009c10a8085003e021c02080b3014e0144010804d096500862de85c90bbe023c01040878bde198432a849f0c69021602082d7000a01bc167818d0bce02a415f85e9001a1e642f7804d0b7901062d08097004e168c10a85b50b5a0b5c2dd81870b6611340e48417052a1ec42d3811d0b51008615f879e803f02c4002c153031a010404b8027050e0a4c14b81b302420084056817d057a086410a82e1026a0c44221844d089e109c20b80870b36188431486250386007c19b805503c61d3c0ca820905ea0a7c1f983d7071602dc042843f00d60d7c15780d3094e12842128181000a075c04f40878116017408d808685c316a42da85b10f621d9c17040ad814e02b404980b30042187c2d6808b00a218d402684b482a70e1c09083cf015a046c0a983d30166029c197805b0efa03bc080805102150b8615e83c885af025c10c8026859f186c16785f6852b1d44221843100a60a52167c06f0b750a5619c81d9057e1d4417a8449027610da0d2c1a50309098602681e681530a5414b819f0151070619781be80330064121409783820b3c14981c10a7e) (ReplayFast.packedGroup 6 0x3c4279807b01e200742af8149002a1a7c34d82bb0069014633e867902861a02025c6930d2e050c34840478246046c0908001004202a40268031008a008c085813f008e07c427b80ab0502012a026c12302360484000802101520114011804d011619f433c86770d0205240c3877b06c5013604180890cf500de35586a702861a62018c69d0d5e1aa434a81490eaa1d6c1b140218062048404c827f024200c4026811b015201ec05580370046014418082ff04660bbc17680d3025e04040bb80210125014601881210395013617881b704f60bfa025c79305f6042c0ef824e806f00c40908094806300c4022804d0236048405480370002048c0258512809b048405480010236048c084832f00a2022402685270a26056427b404d8da61b7436086db057a007c19c8143053e01b401783d7009a0e9c2974027804e14d2029c065030d012e011804d02de13dc0ac8075097a095401480b900a61b4c36080f30db2007c216804b00d6027a026c0230a4d003600680a680030004018c045004500060908097012a025c0418121008602a4091800100621a1434586750d0e1a2434182bb0392007407882de8063048402180a90236025c041803100f6015c16786fb0dee03c426840318d6a1bd438187070e0a007415e804d0061025e08d81210152025a01bc77f0f2600da04bc051012e01160bb80450005025e04486b500af1acc35881490a4d01463bf8795006d010e1978096805f0d5422583108007000c02b8175019e04243c8830100a2046c3d4819901561dfc297851309ee00bc293853102b202da001c179020604243c8834f0006025c11781a1027e04ec17e40038212000c1bf80b50085021605781a080170edc0054071817609ac017841903b5018e04284f3016612e202bc103083d00ce13e8240803311041b282408017044c1a280fd01d5001e21a876080070bb418d40018d721a3438680e901ee1c4c02680010e2a000c00b8709000e1be407c841f0de603d4005401782d6002606581c0800f055c078803301ea031408540038d1a1c4c02680f70e1a04e408d86ff0152005437c8149003a03c403181e680031a34389804d01ee1c34121844d0812000437f80a90141000607b870d0d1a090c22283f7089a10142218431057a1c4c0268019071e089c00b86f30002000c004800700e21c3c07c815300621d9437c812901e2015c07040a181421be207bc70d01d2070c17e82f10e2103a635c832f0e2a0c7438980f70de60b0c074870c81ef1a34389804d065e1c54084831d01f20b3c25c86f90e1a068407882bd031203a40e4838f0eca1c2422182ad000604a43d286fc81c31bf4384405580aa0382066c3ef020a033206ac0d50aae098c2a040d584ba097a065c38306f60832051c3e701010236116808d07660eb40d08005019e071a046c1090195019e1dc83b100ce0206067817a80cf0424242822d047a04fc04040638552028a02cc2370aa9015e02b810f01ee0ab419d833d02de01d416e84210642094200bc00d002d006e0a08058802b1b1406a871f00c61c6c03380f10e421bf4350806f002a0cbc0a287290e5a006c202844d0e4a072412140158d42035438f806f0e4a023439583b9099e1ca4088804d034a0052046c6a101aa1c7c037808d039a017c20984490309019e08b80d500ce049a08bc1090d42051425c406385e6035408b8721029a03e401e82b109be018a08bc0d502ae049a06ac1210e421b1406a80f101521c6a06ac1170e5a03543628169004613220b4c6a1028b0134394411782421c8435086c50e4a0af4054871b01e200740a98728815302a420f410787c60ea417b832902260ba206ac109012d032e11e82a6818b04240dd84c1037d02a608287ac814f005c23c82c0812b031424e8092810308bc3c8818c80e70ea41d7829c80d3032c0a2847300e500de1cf803680cf05ac180402b8a5e146c27b8537005614d2032c2bf012900fe1e583c3054100de08b82b880570c1c105402781820c22011c23d0046009c0bc803e804f008c0ba80ac80470cac011835d00460cc411680a70f2a060417f4023847e064c1f1832b05ee0cbc08281770342080c06a81a1027e05ac08d8481046e01a40758169065a06dc054825b07560a0c0028081033a009c0e98037005613e403380650ae2008c2b34065820e008c2b5856f0ada01942b941078aba15942b480650ac5019e26c84db09aa135c03284ca805700ac27a84f309fa13fc0f484b48057041c01580670322147c29580e502b21afa083c4c3098e12e408384ba815302a410d4193865e064a0c0c13f0301008e0b7815900521ad402986d30d82008c36b4193827e0fbc0d0879d065604ec17f41918a2a145c03384b882770bbc05780b4807f04fc1ae8793007e04ea0bfc26f0a0209ac2ab40358312072401a41378172106a08ac11503aa04dc18b8762827706cc10640a9827605a41f380a881d70bcc24080ea816700ac28a40ad854e02b43c8822f06020d3c1c881a107ce04fc1dd83b1075602bc05940ad824e1eb41a7879106020f9c1628771015a0294085817d05c105ce107874680a7014c36e416583ca080c0b240a98152084a0b8c50d0ab5035606a81dc82d3080413c812c82cb0b440f040ab81560294049415b897a14dc0fc853482a307dc0de413b878e092a099c29104c9)) (q (ReplayFast.packedGroup 6 0x4c0018005047a004c002800f001605b4006800f002a0022002c00f09d600242978013001e13ac00281cd002e08d40084017800200bc39a4003876e003c001401186960042006c00d00c500560068150802312f4006c00109820d9a004c00d0de2002400086cb0dde00c4370400d8dc2002437782bd002a1adc23582170dd50026021800d094a003400486f10dc21adc166801501fe1e0401d801f02fa1b0a006c00d0d7a1adc3658017025219fc00886e5059600cc0cf824905c9005e35e867f0dc2005436586b707ca1b0c00b86eb00321b94165819f008d006615f879b0f1d005e35b86e1057e11ac00ac6b700021b2c037867e80270c04007c32f001e00540d0400f801e005400980210036004c00a8021061e042402681b7009600041f18395008200a400c40138662004c00b8015045206dc00e8015095a012c18783950412015200ec017002a006e00984ad00ad005e1978015034204240158513000214bc012802d007204140134015856a004e000803c801f000401c400d80121bc2001c0450002000a005c0450159001638580150e46002c024800500021cc40928749001a1c6409581d90866100c00986ac801b0054005802308e600343be801b0f01003600584730d5a00140928749002a0124000874702e60aec007800d00361d9439f4015823a0012005c005002e00043988005024a1d24011810b01ea1d1c0b982bb0d5a00d4007848b027a04d439f84390eca013a002c6e100460014004801c800b1c2c000800502e61ab43988739002a01bc005871d01e213cc061814709cd002e01187ac800b1ab400087310e72008c3858035002a017c01f841108021e3c39f8301006e0ebc279800501e21c7400581aa804700043708023024a00f439c811f0e1603e404587230e3a0524078851100f613ca011c32f06560cc40b9803d0046003a015c1a109790076021802b0efa007402d8293058e0b8c164805300b2042c040849d08e60f0c0284059822a040408c80a5029e03ea029c02b05ce016c0768103015900ae0298001065e00ac1804053870e06ea008c01106c21e3a01ac6ad00de1c2a004c381006a0022027c4290e8e1c6406c86ac80970adc17881b8808b04241808045011a028a01dc33307061df201cc0d107e20a9413e82750ec200f40af80cc804b009401c816d04b6026201cc25b021a096c012804b00fa0842012c025007205fa012c039004a04ca01cc25b021900a60298252801f14e402c851900720a6400781710ab613fc01485590212131c01d80bd067e0274048847c807700a42ac8109098e07d42a24029801e156c01c84ff0a3205741ec8544801f146401c84ff001e09ac2a2400f801e156401c84ff0052131c24a81570a720d74056402980520f9c0b18045010100a6296800f0ab200e427f851900e21512007c00f0a9e00961ca82790555003e08484c70a8a07d428c803909fe09ac0148077001e04dc01d805c801f00e427f80770212131c2a281f50a3200a405d81590a5a0b6c01284e50a4a0184007805c80731514033855903e600e4034810309ca0a14290403980da156c2a2851900ce15640f98065018e12c426380d7018200b4035854f064a076c0d783bf060a0c0c23d847d08fe11b422b840d03a2073c027876d057a069c04e8039090e060c122406d85d6019e0328067038901962a2815702c205b4296855b071a0f6c134848d094e026c03984c700d201b427280bf00c901ce06081f5095501b6084855903e61512035c26b04ba13fc151854e80cf0424263854503ea0304063810502ea1464290802d007612a4205840d085e11fc032855b01ae153c12e818b077a039c07180e502ce14b2032c3db01b50176082852080af1e5406e405385e205ac17f4009865e0022026c15b045207aa023c2210f1201e42698197036201fa019c2cb00c900c61bc803080071dc405283e70006042c18c823d015a0ea40898033055e077403984ac80670bcc1788165049d00ae3b880a5008e00aa001c0470ee2000c052802b85c2042a001c003006608ac0038103011a00aa023c00102d60bf41f380b5008e0d7409340338006028a017c02f07720ed402983b100ae00cc1b4828301460172019c06700ae00cc1dc804c80cf00cc1dc823d01460222019c05307720ed4141805d00d2019c019405d815a0222029c05300ae0ee417b83ab01a60754195828707620174042402f876a015c1d286cf005e0854366402f8da20aec19b802f0d8d014e1da8109042a0a0c04483a50da21b1c366833700a5015e197806b00ce01ac02b823d00d70ec41d5808705ca02c4194834e80cb067c0cd404b81aa14fc025855080af0be41dc80ac80a305542664017865e005a026c359052e0a0c096404b84d21532023c13105aa037a01bc3b7076a026201ac3a9075e041c077400f801e0322011c14b011d003e147800f0046085c1334023801e0864103846508c609c4145828900460f7c139400f801e0964138826d051a0afc0c7400f84b209c4146800f04ee011c1d2803504e600dc2248310808f0bc417f403788ce081410a8266806b0a2c1448223039a13a2018c2bf030e0a7c22282ad0911008e1388273039a0a32010c1ed021207aa00ec001024d0056370808b0e71000601080010242046c09180a9008a008c0268031008e0cbc01b804b00a2) (ReplayFast.packedGroup 0 0x30002001c0094003800a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11760 : (runProg 5 (evenMask 217) (s11760,get4 s11760 0) p11760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  intro h20 h36 h82 h84 h86 h88 h96 h102 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u114 114)
  have u66 := (R (R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have good : Claims4 f s11760 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z2083,Z3352,Z6280⟩,⟨(R (R Z669 u69 69) u73 73),Z2390,Z3762,(R (R Z6730 u68 68) u70 70)⟩,⟨(R Z1181 u95 95),(R u118 (R (R (R Z2805 u86 86) u102 102) u114 114) 118),(R (R Z5072 u20 20) u84 84),(R Z7117 u74 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u108 Z3111 108),(R Z5774 u36 36),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u1 Z206 1),(R u108 Z2217 108),Z3463,Z6504⟩,⟨(R u79 Z742 79),(R Z2479 u44 44),Z3873,(R Z6817 u68 68)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2876,(R (R Z5220 u20 20) u84 84),Z7587⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R u127 Z3166 127),(R (R Z5956 u68 68) u70 70),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩⟩,⟨⟨(R u15 Z318 15),(R u108 Z2293 108),Z3620,(R Z6567 u98 98)⟩,⟨(R u15 Z767 15),(R u49 Z2597 49),(R (R Z4776 u20 20) u84 84),(R Z6960 u70 70)⟩,⟨(R u90 Z1424 90),(R u113 Z2940 113),(R (R (R Z5281 u20 20) u84 84) u102 102),(R (R Z7741 u98 98) u104 104)⟩,⟨Z1929,(R u63 Z3247 63),(R Z6052 u70 70),Z1929⟩⟩,⟨⟨(R u15 Z518 15),Z2352,Z3692,(R Z6652 u104 104)⟩,⟨(R (R Z969 u67 67) u81 81),(R Z2694 u114 114),Z4920,(R (R (R Z6994 u70 70) u98 98) u104 104)⟩,⟨(R u96 Z1529 96),(R u63 Z3025 63),(R (R (R Z5373 u36 36) u86 86) u102 102),(R u96 Z1529 96)⟩,⟨(R Z2024 u104 104),(R u127 Z3291 127),(R Z6108 u74 74),(R Z2024 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z2107 u42 42),Z3380,(R Z6411 u98 98)⟩,⟨Z684,(R u63 (R u15 Z2411 15) 63),Z3794,(R (R (R Z6741 u68 68) u74 74) u104 104)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R u63 Z2826 63),(R Z5157 u102 102),(R Z7127 u74 74)⟩,⟨(R (R Z1737 u2 2) u42 42),Z3119,(R Z5807 u102 102),(R (R Z1737 u2 2) u42 42)⟩⟩,⟨⟨Z261,Z2241,Z3498,Z6532⟩,⟨(R u79 Z747 79),(R u49 Z2510 49),Z3879,(R (R Z6832 u68 68) u104 104)⟩,⟨Z1341,(R u118 Z2886 118),(R (R (R Z5249 u20 20) u84 84) u102 102),(R Z7617 u104 104)⟩,⟨Z1892,(R u118 Z3208 118),(R Z5988 u68 68),Z1892⟩⟩,⟨⟨Z353,Z2326,Z3637,Z6600⟩,⟨(R u79 Z788 79),(R u113 Z2622 113),(R (R Z4789 u36 36) u86 86),(R Z6974 u70 70)⟩,⟨Z1452,(R u113 Z2953 113),(R (R Z5288 u20 20) u84 84),(R (R Z7753 u98 98) u104 104)⟩,⟨Z1937,(R u127 Z3251 127),(R (R Z6064 u70 70) u98 98),Z1937⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z2362,Z3719,Z6671⟩,⟨Z1048,Z2700,(R Z5028 u102 102),(R Z7012 u70 70)⟩,⟨(R u96 (R u90 Z1538 90) 96),(R u127 Z3050 127),(R (R Z5388 u86 86) u102 102),(R u96 (R u90 Z1538 90) 96)⟩,⟨Z2032,(R u127 Z3295 127),(R Z6136 u74 74),Z2032⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u106 Z2115 106),Z3413,Z6440⟩,⟨Z695,(R u127 (R u79 Z2437 79) 127),Z3830,(R Z6780 u68 68)⟩,⟨(R Z1260 u26 26),(R u127 Z2846 127),(R (R (R Z5196 u20 20) u84 84) u86 86),(R Z7151 u74 74)⟩,⟨Z1797,(R u127 Z3151 127),Z5828,Z1797⟩⟩,⟨⟨(R Z269 u2 2),(R u108 (R u106 Z2272 106) 108),Z3553,(R Z6540 u98 98)⟩,⟨(R u79 Z753 79),(R u49 Z2524 49),(R (R Z4245 u20 20) u84 84),(R (R Z6886 u70 70) u74 74)⟩,⟨Z1382,(R u118 (R u88 Z2900 88) 118),(R (R (R Z5269 u20 20) u36 36) u84 84),(R (R Z7645 u98 98) u104 104)⟩,⟨Z1911,(R u118 Z3217 118),(R Z6000 u68 68),Z1911⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z2342,Z3645,Z6620⟩,⟨(R u96 (R u79 Z794 79) 96),(R u113 Z2633 113),(R Z4864 u36 36),(R Z6981 u70 70)⟩,⟨(R Z1495 u95 95),Z2976,(R (R Z5306 u20 20) u84 84),(R Z1495 u95 95)⟩,⟨(R Z1950 u54 54),(R u127 Z3257 127),(R (R Z6075 u70 70) u104 104),(R Z1950 u54 54)⟩⟩,⟨⟨Z582,(R Z2369 u42 42),Z3737,Z6707⟩,⟨Z1084,(R u118 (R u113 Z2732 113) 118),Z5053,(R (R Z7021 u70 70) u104 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u127 Z3061 127),(R Z5676 u102 102),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2040,(R u127 (R u96 Z3300 96) 127),(R Z6156 u74 74),Z2040⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u20 20) u36 36),(R u108 (R u106 Z2174 106) 108),Z3452,Z6480⟩,⟨(R (R Z722 u70 70) u74 74),Z2454,Z3854,(R Z6807 u68 68)⟩,⟨(R (R Z1287 u73 73) u81 81),(R u127 Z2852 127),(R (R (R Z5206 u20 20) u84 84) u86 86),(R (R Z7355 u98 98) u104 104)⟩,⟨(R (R Z1814 u67 67) u97 97),(R u127 Z3162 127),Z5890,(R (R Z1814 u67 67) u97 97)⟩⟩,⟨⟨(R u15 Z305 15),(R u108 (R u106 Z2280 106) 108),Z3581,(R Z6555 u98 98)⟩,⟨(R u15 Z760 15),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R (R Z4768 u20 20) u84 84) u86 86),(R (R Z6900 u70 70) u74 74)⟩,⟨Z1394,(R u49 Z2921 49),(R (R (R Z5275 u20 20) u36 36) u84 84),(R (R Z7690 u98 98) u104 104)⟩,⟨(R (R Z1923 u69 69) u97 97),(R u118 Z3223 118),(R Z6027 u68 68),(R (R Z1923 u69 69) u97 97)⟩⟩,⟨⟨(R (R Z481 u2 2) u42 42),Z2347,Z3682,(R Z6640 u104 104)⟩,⟨(R Z940 u20 20),Z2645,(R Z4872 u102 102),(R (R Z6985 u70 70) u104 104)⟩,⟨Z1508,(R u106 Z3003 106),(R (R Z5310 u20 20) u84 84),Z1508⟩,⟨Z2001,(R u63 Z3266 63),(R Z6091 u70 70),Z2001⟩⟩,⟨⟨(R u15 Z634 15),(R u106 Z2380 106),Z3756,(R (R Z6718 u68 68) u70 70)⟩,⟨(R u88 Z1156 88),(R u118 (R (R Z2800 u102 102) u114 114) 118),(R (R (R Z5064 u20 20) u84 84) u102 102),(R Z7081 u74 74)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z3086,(R (R Z5756 u36 36) u102 102),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2050,Z3324,Z6244,Z2050⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2102,Z3357,Z6292⟩,⟨Z671,(R u106 Z2393 106),Z3763,(R (R Z6733 u68 68) u74 74)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R u63 Z2808 63),(R (R Z5078 u36 36) u86 86),(R (R Z7118 u74 74) u98 98)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u108 Z3114 108),(R Z5775 u36 36),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u1 Z207 1),(R u108 Z2218 108),Z3464,(R Z6507 u104 104)⟩,⟨(R u79 Z743 79),(R u108 Z2492 108),Z3874,(R (R Z6819 u68 68) u98 98)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z2882 u24 24) u54 54),(R (R (R Z5237 u20 20) u36 36) u84 84),(R (R Z7590 u98 98) u104 104)⟩,⟨Z1871,Z3175,(R (R Z5960 u68 68) u74 74),Z1871⟩⟩,⟨⟨(R u15 Z320 15),Z2300,Z3632,Z6580⟩,⟨(R u79 Z785 79),(R u49 Z2598 49),(R (R Z4780 u20 20) u84 84),(R (R Z6964 u70 70) u104 104)⟩,⟨(R u96 Z1427 96),(R u113 Z2943 113),(R (R (R Z5282 u20 20) u84 84) u102 102),(R Z7744 u98 98)⟩,⟨Z1931,(R u127 Z3248 127),(R Z6056 u70 70),Z1931⟩⟩,⟨⟨(R u15 Z519 15),Z2356,Z3697,Z6660⟩,⟨Z1023,(R (R Z2695 u84 84) u114 114),(R (R (R Z4927 u20 20) u36 36) u84 84),(R (R Z6997 u70 70) u98 98)⟩,⟨(R u96 Z1530 96),(R u63 Z3037 63),(R (R Z5384 u86 86) u102 102),(R u96 Z1530 96)⟩,⟨(R Z2025 u104 104),(R u127 Z3292 127),(R Z6112 u74 74),(R Z2025 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z2108 u42 42),Z3392,Z6416⟩,⟨Z688,(R u63 (R u15 Z2417 15) 63),Z3799,(R (R Z6745 u68 68) u74 74)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u127 Z2834 127),(R Z5159 u102 102),(R (R (R Z7130 u74 74) u98 98) u104 104)⟩,⟨(R Z1786 u36 36),(R u63 Z3127 63),(R Z5812 u102 102),(R Z1786 u36 36)⟩⟩,⟨⟨Z262,(R u108 (R u106 Z2269 106) 108),Z3517,(R Z6535 u98 98)⟩,⟨(R u79 Z748 79),(R u49 Z2511 49),Z3880,(R Z6838 u68 68)⟩,⟨Z1343,(R u118 (R u88 Z2889 88) 118),(R (R Z5254 u20 20) u84 84),Z7629⟩,⟨Z1893,(R u118 Z3211 118),(R (R Z5991 u68 68) u98 98),Z1893⟩⟩,⟨⟨Z360,Z2327,Z3639,(R Z6603 u104 104)⟩,⟨(R u79 Z789 79),(R u113 Z2623 113),(R Z4829 u102 102),(R (R Z6975 u70 70) u104 104)⟩,⟨Z1471,(R u113 Z2955 113),(R (R Z5299 u20 20) u84 84),(R Z7799 u104 104)⟩,⟨Z1939,(R u127 Z3253 127),(R Z6068 u70 70),Z1939⟩⟩,⟨⟨Z567,Z2363,Z3722,Z6692⟩,⟨(R (R Z1071 u81 81) u86 86),(R u49 Z2719 49),Z5035,(R (R Z7016 u70 70) u104 104)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R u127 Z3051 127),(R Z5589 u102 102),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2034,(R u127 (R u96 Z3297 96) 127),(R Z6140 u74 74),Z2034⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),(R (R Z2135 u73 73) u97 97),Z3417,(R Z6456 u98 98)⟩,⟨(R (R Z718 u70 70) u74 74),(R u127 (R u79 Z2443 79) 127),Z3831,(R (R Z6783 u68 68) u98 98)⟩,⟨(R u90 Z1262 90),(R u127 Z2847 127),(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),(R (R Z7157 u74 74) u104 104)⟩,⟨Z1799,(R u127 Z3152 127),Z5834,Z1799⟩⟩,⟨⟨(R Z270 u2 2),(R u108 Z2273 108),Z3560,(R (R Z6543 u98 98) u104 104)⟩,⟨(R u79 Z755 79),(R u113 Z2530 113),(R (R Z4734 u20 20) u84 84),(R (R Z6888 u70 70) u74 74)⟩,⟨(R Z1388 u95 95),(R u88 Z2903 88),(R (R (R Z5272 u20 20) u36 36) u84 84),(R Z7660 u104 104)⟩,⟨(R (R Z1918 u97 97) u102 102),(R u118 Z3218 118),(R (R Z6004 u68 68) u104 104),(R (R Z1918 u97 97) u102 102)⟩⟩,⟨⟨(R u1 Z414 1),Z2343,Z3661,(R Z6631 u104 104)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u113 Z2634 113),(R Z4865 u36 36),(R (R Z6982 u70 70) u98 98)⟩,⟨(R Z1496 u95 95),(R (R Z2989 u26 26) u42 42),(R (R Z5307 u20 20) u84 84),(R Z1496 u95 95)⟩,⟨Z1977,(R u127 Z3260 127),(R Z6080 u70 70),Z1977⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R Z2370 u42 42),Z3741,Z6708⟩,⟨(R (R (R Z1102 u18 18) u24 24) u54 54),(R u118 (R u113 Z2733 113) 118),(R (R (R Z5057 u20 20) u84 84) u86 86),(R Z7067 u74 74)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R u127 Z3062 127),(R Z5678 u102 102),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2044,Z3317,(R Z6160 u74 74),Z2044⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u20 20) u36 36),(R u106 (R (R Z2187 u74 74) u98 98) 106),Z3455,Z6492⟩,⟨(R (R Z723 u70 70) u74 74),(R Z2476 u44 44),Z3861,(R (R Z6808 u68 68) u98 98)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2855,(R (R (R Z5212 u20 20) u36 36) u84 84),Z7422⟩,⟨(R (R Z1815 u67 67) u97 97),(R u127 Z3163 127),Z5910,(R (R Z1815 u67 67) u97 97)⟩⟩,⟨⟨(R u15 Z308 15),(R u108 (R u106 Z2281 106) 108),Z3595,(R Z6556 u98 98)⟩,⟨(R u15 Z762 15),(R u49 Z2543 49),(R (R Z4772 u20 20) u84 84),(R Z6920 u70 70)⟩,⟨Z1404,(R u49 Z2927 49),(R (R (R Z5276 u20 20) u36 36) u84 84),(R Z7714 u104 104)⟩,⟨Z1925,Z3226,(R Z6028 u68 68),Z1925⟩⟩,⟨⟨(R (R (R Z483 u2 2) u26 26) u42 42),Z2348,Z3689,(R Z6643 u104 104)⟩,⟨(R Z941 u20 20),Z2647,(R Z4874 u102 102),(R Z6989 u70 70)⟩,⟨Z1510,(R u106 (R u90 Z3007 90) 106),(R (R Z5312 u20 20) u84 84),Z1510⟩,⟨Z2015,(R u63 Z3267 63),(R Z6092 u70 70),Z2015⟩⟩,⟨⟨(R u79 Z647 79),Z2384,Z3758,(R (R Z6720 u68 68) u70 70)⟩,⟨(R u88 Z1158 88),(R u118 (R (R Z2801 u86 86) u114 114) 118),(R (R Z5068 u20 20) u84 84),(R (R Z7100 u74 74) u104 104)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R u108 Z3105 108),(R (R Z5757 u36 36) u102 102),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R Z2051 u36 36),Z3327,Z6248,(R Z2051 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z2104 u42 42),Z3359,(R Z6311 u98 98)⟩,⟨Z676,(R Z2398 u102 102),Z3765,(R (R Z6737 u68 68) u74 74)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R u63 Z2811 63),(R (R Z5148 u36 36) u102 102),(R (R Z7121 u74 74) u104 104)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u42 42),Z3115,(R Z5779 u36 36),(R (R (R Z1734 u2 2) u36 36) u42 42)⟩⟩,⟨⟨(R u1 Z213 1),(R u108 Z2223 108),Z3465,Z6512⟩,⟨(R u79 Z744 79),(R Z2504 u104 104),Z3875,(R Z6826 u68 68)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z2883 u24 24) u54 54),(R (R Z5245 u20 20) u84 84),(R Z7596 u98 98)⟩,⟨Z1873,Z3177,(R Z5968 u68 68),Z1873⟩⟩,⟨⟨(R u79 Z335 79),Z2318,Z3633,Z6588⟩,⟨(R u79 Z786 79),(R u49 Z2610 49),(R (R Z4781 u20 20) u84 84),(R Z6970 u70 70)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R u113 Z2947 113),(R (R (R Z5283 u20 20) u84 84) u102 102),(R (R Z7750 u98 98) u104 104)⟩,⟨Z1933,(R u127 Z3249 127),(R Z6060 u70 70),Z1933⟩⟩,⟨⟨(R u15 Z531 15),Z2357,Z3701,Z6663⟩,⟨Z1025,(R (R Z2697 u84 84) u114 114),(R (R Z4935 u20 20) u84 84),(R (R Z7002 u70 70) u104 104)⟩,⟨(R u90 Z1533 90),(R u127 Z3045 127),(R (R Z5385 u86 86) u102 102),(R u90 Z1533 90)⟩,⟨(R Z2027 u104 104),(R u127 Z3293 127),(R Z6124 u74 74),(R Z2027 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2109,Z3395,Z6428⟩,⟨Z689,(R u63 (R u15 Z2420 15) 63),Z3823,(R (R Z6747 u68 68) u74 74)⟩,⟨(R Z1256 u26 26),(R u127 Z2837 127),(R Z5163 u102 102),(R (R Z7136 u74 74) u98 98)⟩,⟨(R Z1788 u36 36),(R u63 Z3128 63),(R Z5813 u102 102),(R Z1788 u36 36)⟩⟩,⟨⟨Z263,(R u108 (R u106 Z2270 106) 108),Z3533,(R Z6536 u98 98)⟩,⟨(R u79 Z750 79),(R u49 Z2515 49),Z3881,(R (R (R Z6841 u68 68) u98 98) u104 104)⟩,⟨Z1366,(R u118 Z2896 118),(R (R Z5256 u20 20) u84 84),Z7631⟩,⟨Z1894,(R u118 Z3212 118),(R (R Z5992 u68 68) u98 98),Z1894⟩⟩,⟨⟨Z366,Z2329,Z3641,Z6616⟩,⟨(R u96 (R u79 Z790 79) 96),(R u113 Z2624 113),(R (R Z4859 u36 36) u102 102),(R Z6976 u70 70)⟩,⟨Z1481,(R u113 Z2956 113),(R (R Z5303 u20 20) u84 84),Z1481⟩,⟨Z1942,(R u127 Z3254 127),(R Z6071 u70 70),Z1942⟩⟩,⟨⟨Z576,Z2364,Z3733,Z6699⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R u118 (R u113 Z2727 113) 118),Z5047,(R (R Z7018 u70 70) u104 104)⟩,⟨(R u96 Z1542 96),(R u127 Z3056 127),(R Z5674 u102 102),(R u96 Z1542 96)⟩,⟨Z2038,(R u127 Z3298 127),(R (R Z6143 u74 74) u104 104),Z2038⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u36 36),(R u108 (R u106 Z2163 106) 108),Z3418,Z6460⟩,⟨(R (R Z719 u70 70) u74 74),(R u127 (R u79 Z2446 79) 127),Z3847,(R (R Z6786 u68 68) u104 104)⟩,⟨(R u90 Z1265 90),(R u127 Z2849 127),(R (R (R (R Z5199 u20 20) u84 84) u86 86) u102 102),(R Z7171 u74 74)⟩,⟨Z1808,(R u127 Z3153 127),Z5853,Z1808⟩⟩,⟨⟨(R Z272 u2 2),(R u108 Z2274 108),Z3575,(R (R Z6544 u98 98) u104 104)⟩,⟨(R (R u79 Z757 79) u95 95),(R u113 Z2531 113),(R (R Z4751 u20 20) u84 84),(R (R Z6890 u70 70) u74 74)⟩,⟨(R Z1390 u95 95),Z2912,(R (R (R Z5273 u20 20) u36 36) u84 84),(R Z7669 u104 104)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u102 102),(R u118 Z3220 118),(R Z6008 u68 68),(R (R (R Z1920 u69 69) u97 97) u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z2344,Z3665,(R Z6632 u104 104)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u113 Z2635 113),(R Z4870 u102 102),(R Z6983 u70 70)⟩,⟨(R Z1497 u95 95),(R (R Z2990 u26 26) u42 42),(R (R Z5308 u20 20) u84 84),(R Z1497 u95 95)⟩,⟨Z1978,(R u127 (R Z3263 u95 95) 127),(R Z6087 u70 70),Z1978⟩⟩,⟨⟨(R u15 Z621 15),(R u106 Z2375 106),Z3745,(R (R (R Z6713 u68 68) u70 70) u74 74)⟩,⟨Z1129,(R u113 Z2745 113),(R (R Z5058 u20 20) u84 84),(R Z7071 u74 74)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R u127 Z3063 127),(R (R Z5753 u36 36) u102 102),(R u96 (R u88 Z1643 88) 96)⟩,⟨Z2045,Z3318,(R Z6167 u74 74),Z2045⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z2212 u44 44),Z3458,(R Z6495 u98 98)⟩,⟨(R u15 Z732 15),(R Z2477 u44 44),Z3866,(R (R Z6811 u68 68) u104 104)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2859,(R (R Z5214 u20 20) u84 84),(R (R Z7446 u98 98) u104 104)⟩,⟨(R (R Z1817 u67 67) u97 97),(R u127 Z3164 127),Z5918,(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨(R u15 Z309 15),(R u108 (R u106 Z2282 106) 108),Z3596,(R Z6559 u98 98)⟩,⟨(R u15 Z763 15),(R u49 Z2544 49),(R (R (R Z4774 u20 20) u36 36) u84 84),(R (R Z6925 u70 70) u104 104)⟩,⟨(R (R (R Z1420 u20 20) u26 26) u32 32),(R u49 Z2930 49),(R (R (R Z5277 u20 20) u84 84) u102 102),(R Z7717 u104 104)⟩,⟨Z1926,(R u63 Z3234 63),(R (R Z6032 u70 70) u74 74),Z1926⟩⟩,⟨⟨(R (R (R Z484 u2 2) u26 26) u42 42),Z2350,Z3690,(R Z6644 u104 104)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R Z2670 u20 20) u36 36),Z4916,(R Z6991 u70 70)⟩,⟨Z1520,(R u106 (R u90 Z3010 90) 106),(R (R Z5343 u86 86) u102 102),Z1520⟩,⟨Z2016,(R u63 Z3270 63),(R Z6099 u70 70),Z2016⟩⟩,⟨⟨(R u79 Z648 79),(R u106 Z2386 106),Z3759,(R (R (R Z6721 u68 68) u70 70) u98 98)⟩,⟨(R u88 Z1159 88),(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118),(R (R Z5069 u20 20) u84 84),(R Z7106 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3106,(R Z5764 u36 36),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2052 u36 36),Z3335,(R Z6256 u98 98),(R Z2052 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z2105 u42 42),Z3372,Z6336⟩,⟨Z678,Z2401,Z3793,(R (R (R Z6738 u68 68) u74 74) u98 98)⟩,⟨(R u88 Z1218 88),(R u63 Z2815 63),(R Z5152 u36 36),(R Z7125 u74 74)⟩,⟨(R (R (R Z1736 u2 2) u36 36) u42 42),(R u108 Z3117 108),(R Z5783 u36 36),(R (R (R Z1736 u2 2) u36 36) u42 42)⟩⟩,⟨⟨Z255,(R u108 Z2224 108),Z3467,Z6520⟩,⟨(R u79 Z746 79),(R u49 Z2509 49),Z3878,(R (R Z6829 u68 68) u98 98)⟩,⟨(R u90 (R Z1337 u74 74) 90),(R (R Z2885 u24 24) u54 54),(R (R (R Z5248 u20 20) u36 36) u84 84),Z7611⟩,⟨Z1880,(R Z3201 u54 54),(R Z5980 u68 68),Z1880⟩⟩,⟨⟨(R u79 Z346 79),Z2319,Z3635,Z6599⟩,⟨(R u96 (R u79 Z787 79) 96),(R u113 Z2621 113),(R (R Z4782 u20 20) u84 84),(R (R Z6972 u70 70) u98 98)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R u113 Z2952 113),(R (R (R Z5284 u20 20) u84 84) u102 102),(R (R Z7751 u98 98) u104 104)⟩,⟨Z1935,(R u127 Z3250 127),(R (R Z6063 u70 70) u98 98),Z1935⟩⟩,⟨⟨(R u79 Z557 79),Z2358,Z3703,Z6664⟩,⟨Z1046,(R (R Z2699 u84 84) u114 114),(R Z4950 u86 86),(R (R Z7009 u70 70) u104 104)⟩,⟨Z1536,(R u127 Z3049 127),(R (R Z5386 u86 86) u102 102),Z1536⟩,⟨(R Z2028 u104 104),(R u127 (R u96 Z3294 96) 127),(R (R Z6132 u74 74) u98 98),(R Z2028 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u106 Z2110 106),Z3412,Z6436⟩,⟨Z690,(R u63 (R u15 Z2421 15) 63),Z3829,(R Z6767 u68 68)⟩,⟨(R Z1259 u26 26),(R u127 Z2840 127),Z5188,(R Z7144 u74 74)⟩,⟨Z1796,(R u63 Z3140 63),Z5824,Z1796⟩⟩,⟨⟨Z267,(R u108 (R u106 Z2271 106) 108),Z3536,(R Z6539 u98 98)⟩,⟨(R u79 Z751 79),(R u49 Z2520 49),Z3886,(R (R Z6868 u68 68) u104 104)⟩,⟨Z1376,(R u118 (R u88 Z2898 88) 118),(R (R (R (R Z5268 u20 20) u36 36) u84 84) u102 102),(R Z7644 u98 98)⟩,⟨Z1896,(R u118 Z3214 118),(R Z5996 u68 68),Z1896⟩⟩,⟨⟨(R Z377 u24 24),Z2338,Z3642,Z6619⟩,⟨(R u96 (R u79 Z792 79) 96),(R u113 Z2632 113),(R Z4860 u36 36),(R Z6979 u70 70)⟩,⟨(R Z1494 u95 95),(R u113 Z2958 113),(R (R Z5305 u20 20) u84 84),(R Z1494 u95 95)⟩,⟨(R Z1948 u54 54),(R u127 Z3255 127),(R Z6072 u70 70),(R Z1948 u54 54)⟩⟩,⟨⟨Z579,Z2368,Z3735,Z6700⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R u118 (R u113 Z2731 113) 118),Z5050,(R (R Z7019 u70 70) u104 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u127 Z3057 127),(R Z5675 u102 102),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2039,(R u127 (R u96 Z3299 96) 127),(R (R Z6144 u74 74) u104 104),Z2039⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u20 20) u36 36),(R u108 (R u106 Z2165 106) 108),Z3420,Z6472⟩,⟨(R Z720 u74 74),(R u127 (R u79 Z2447 79) 127),Z3848,(R Z6792 u68 68)⟩,⟨(R u90 Z1268 90),(R u127 Z2850 127),(R (R (R Z5204 u20 20) u84 84) u86 86),(R Z7336 u104 104)⟩,⟨(R Z1812 u97 97),(R u127 Z3154 127),Z5858,(R Z1812 u97 97)⟩⟩,⟨⟨Z300,(R u108 (R u106 Z2279 106) 108),Z3578,(R Z6547 u98 98)⟩,⟨(R u15 Z759 15),(R u113 Z2534 113),(R Z4758 u36 36),(R (R (R Z6894 u70 70) u74 74) u104 104)⟩,⟨(R Z1392 u95 95),(R u49 Z2920 49),(R (R (R Z5274 u20 20) u36 36) u84 84),(R Z7670 u104 104)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u102 102),(R u118 Z3221 118),(R Z6016 u68 68),(R (R (R Z1922 u69 69) u97 97) u102 102)⟩⟩,⟨⟨(R u1 Z426 1),Z2345,Z3672,(R Z6639 u104 104)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u113 Z2636 113),(R Z4871 u102 102),(R Z6984 u70 70)⟩,⟨Z1500,(R u90 Z2995 90),(R (R Z5309 u20 20) u84 84),Z1500⟩,⟨Z1996,(R u63 Z3265 63),(R Z6088 u70 70),Z1996⟩⟩,⟨⟨(R u15 Z622 15),Z2377,Z3746,(R (R Z6716 u68 68) u70 70)⟩,⟨(R Z1153 u24 24),(R u118 Z2781 118),(R (R (R Z5063 u20 20) u36 36) u84 84),(R (R Z7075 u74 74) u104 104)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z3068,(R (R Z5755 u36 36) u102 102),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2046,Z3320,(R Z6168 u74 74),Z2046⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z2214 u44 44),Z3460,(R Z6496 u98 98)⟩,⟨(R u15 Z741 15),Z2478,Z3868,(R Z6815 u68 68)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2865,(R (R Z5218 u20 20) u84 84),Z7577⟩,⟨(R u108 Z1852 108),(R u127 Z3165 127),Z5942,(R u108 Z1852 108)⟩⟩,⟨⟨(R u15 Z315 15),(R u108 (R u106 Z2283 106) 108),Z3613,(R Z6560 u98 98)⟩,⟨(R u15 Z765 15),(R u49 Z2549 49),(R (R (R Z4775 u20 20) u84 84) u102 102),(R Z6935 u70 70)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R u49 Z2932 49),(R (R (R Z5280 u20 20) u84 84) u102 102),(R (R Z7734 u98 98) u104 104)⟩,⟨Z1928,(R u63 Z3238 63),(R Z6040 u70 70),Z1928⟩⟩,⟨⟨(R (R (R Z485 u2 2) u26 26) u42 42),Z2351,Z3691,(R Z6651 u104 104)⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R (R Z2671 u20 20) u36 36),Z4917,(R (R Z6993 u70 70) u98 98)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R u63 Z3024 63),(R (R Z5353 u36 36) u86 86),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2019,(R u63 Z3272 63),(R Z6100 u70 70),Z2019⟩⟩,⟨⟨(R u79 Z660 79),(R u106 Z2387 106),Z3761,(R (R (R Z6724 u68 68) u70 70) u104 104)⟩,⟨(R u88 Z1162 88),(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118),(R (R Z5071 u20 20) u84 84),(R Z7107 u74 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u108 Z3107 108),(R Z5765 u36 36),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2055 u36 36),Z3351,Z6272,(R Z2055 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11760 ok11760)
