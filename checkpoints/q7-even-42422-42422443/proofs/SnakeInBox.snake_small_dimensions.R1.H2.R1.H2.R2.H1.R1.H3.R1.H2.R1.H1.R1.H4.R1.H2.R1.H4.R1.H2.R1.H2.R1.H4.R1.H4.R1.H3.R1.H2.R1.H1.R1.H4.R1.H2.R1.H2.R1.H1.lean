import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s34023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 882796790993616934) (lf 57349)) (node (lf 85837127663781805736230924) (lf 963877534318641198) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 137451504287914) (lf 138549740404812) (lf 137451504287914) (lf 137451504287914)) (node (lf 1925315) (lf 1098986069003329604) (lf 1925315) (lf 1925315))) (node (node (lf 1188963496369373188) (lf 3359031) (lf 882803388063383602) (lf 1188963496369373188)) (node (lf 125906229502117) (lf 1080981571400237142) (lf 125906229502117) (lf 125906229502117)) (node (lf 15637995657) (lf 9297978767246163886132) (lf 15637995657) (lf 15637995657)) (node (lf 16846250187) (lf 6272631652368769122316) (lf 16846250187) (lf 16846250187))) (node (node (lf 26939175854089) (lf 3195235) (lf 9002956974950468698186) (lf 26939175854089)) (node (lf 33538124849165) (lf 79170474967056) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174948559) (lf 9150548944137946316878) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 9002956940865608237068) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268893319) (lf 107212584878104) (lf 10268893319) (lf 10268893319)) (node (lf 64325524299797) (lf 6715389547731715719196) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 891794096455729172) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 8117513229723985657876) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1204363) (lf 3195157) (lf 801734196187250730) (lf 1204363)) (node (lf 778273) (lf 123157383241780) (lf 778273) (lf 778273)) (node (lf 516151) (lf 7600842279266732589100) (lf 516151) (lf 516151)) (node (lf 15638241445) (lf 1098992666073096272) (lf 15638241445) (lf 15638241445))) (node (node (lf 5033385995) (lf 3260741) (lf 7748569360841078079544) (lf 5033385995)) (node (lf 127005875314855) (lf 1135043458626453624) (lf 127005875314855) (lf 127005875314855)) (node (lf 99739700883462732043010058) (lf 1117015864970772532) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 7674593209172499939340) (lf 1957999) (lf 1957999))) (node (node (lf 936836693155233928) (lf 3539313) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1071952929991475342) (lf 1135030261064368144) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102158438020455122562727954) (lf 1008926177660452950) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9298276040563618513076) (lf 7748380189865518874644) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10330428896601853558792) (lf 878300893853155356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1098979476296319124) (lf 9297969746852769595420) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725718605901) (lf 1044925280483532836) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658288700) (lf 882795691481890852) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 936849882931986480) (lf 4630814725)) (node (lf 1318945) (lf 981891933633462330) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 1080958476085723180) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 9002641686692668473352) (lf 16040911047) (lf 16040911047))) (node (node (lf 80999653353768227677749252) (lf 3457359) (lf 1098992666072973372) (lf 80999653353768227677749252)) (node (lf 128104447385737) (lf 774711504548495376) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 1135009369000869946) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 1098955282677366796) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816619602099) (lf 6641611576436974796824) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045637) (lf 74773166424072) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 1044916484390125588) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393353) (lf 1135014318951071772) (lf 12416393353) (lf 12416393353)) (node (lf 1107986675685179542) (lf 9150548916650155622428) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1135030266232520860) (lf 111057050353712) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 909407) (lf 909817289648865316) (lf 909407) (lf 909407)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 1098987168514752560) (lf 4764803079)) (node (lf 352291) (lf 963883583041880142) (lf 352291) (lf 352291)) (node (lf 14430101703) (lf 810743596075876398) (lf 14430101703) (lf 14430101703)) (node (lf 132506789388457) (lf 7748515291257270468616) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1140973579) (lf 3539285) (lf 8117513256112264724548) (lf 1140973579)) (node (lf 129205167038635) (lf 9297933711458680799248) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405532684431) (lf 15033073740) (lf 131405532684431) (lf 131405532684431)) (node (lf 7718199347) (lf 7305793435686459179020) (lf 7718199347) (lf 7718199347))) (node (node (lf 99516339626131) (lf 783715955024183312) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638579221) (lf 8043744270026546003992) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843415) (lf 76972189777932) (lf 1843415) (lf 1843415)) (node (lf 16712130745) (lf 1044916484390223892) (lf 16712130745) (lf 16712130745))) (node (node (lf 12550627467) (lf 878301994438541356) (lf 12550627467) (lf 12550627467)) (node (lf 16711622837) (lf 1080959579355742254) (lf 16711622837) (lf 16711622837)) (node (lf 9445746397716005126304) (lf 1044936275599810616) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249050865) (lf 7748569349845961801764) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 548869) (lf 3260681) (lf 7674728331454972461094) (lf 548869)) (node (lf 88521223348365) (lf 1080959579020197934) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064504365) (lf 136350717116500) (lf 33539064504365) (lf 33539064504365)) (node (lf 1597603) (lf 990900776048754758) (lf 1597603) (lf 1597603))) (node (node (lf 9731907719) (lf 3211577) (lf 7674728338052042227762) (lf 9731907719)) (node (lf 8412526037914533249156) (lf 123159933640794) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613961) (lf 123157382529076) (lf 1613961) (lf 1613961)) (node (lf 16175161517) (lf 738667308729532428) (lf 16175161517) (lf 16175161517))) (node (node (lf 44533509398537) (lf 3178857) (lf 9002956978249003581520) (lf 44533509398537)) (node (lf 11611185293) (lf 7896134284241535614992) (lf 11611185293) (lf 11611185293)) (node (lf 132505178595473) (lf 1117015866715603022) (lf 132505178595473) (lf 132505178595473)) (node (lf 112434676557187077582389332) (lf 6567779561946705330196) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159239) (lf 123156242300952) (lf 12282159239) (lf 12282159239)) (node (lf 101716973740197) (lf 1008900885000323100) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510733373595) (lf 990873288258060308) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 9003001981259928535060) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1597587) (lf 3375385) (lf 909820588183748650) (lf 1597587)) (node (lf 778263) (lf 878304194132918326) (lf 778263) (lf 778263)) (node (lf 2097336) (lf 6862999537914772619308) (lf 2097336) (lf 2097336)) (node (lf 16443547845) (lf 1098993765584724050) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3211591) (lf 909834881834975292) (lf 11476770955)) (node (lf 8486322024707362447522) (lf 6420151563962208682000) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410416439435) (lf 1008908583326662710) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 6789167508031340363788) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422724115) (lf 3252619) (lf 3422724115) (lf 3422724115)) (node (lf 62125695672337) (lf 1008892088638734360) (lf 62125695672337) (lf 62125695672337)) (node (lf 133605092909203) (lf 1080987070233444438) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982748852) (lf 7231889370199221420052) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 101715094462613) (lf 107212853313564) (lf 101715094462613) (lf 101715094462613)) (node (lf 1499191) (lf 1008908581581832220) (lf 1499191) (lf 1499191)) (node (lf 51132995575837) (lf 1098969576328912934) (lf 51132995575837) (lf 51132995575837)) (node (lf 139105067245789) (lf 1044925280483147812) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 120952453562416) (lf 13221568645)) (node (lf 10805813401) (lf 1080971125435793466) (lf 10805813401) (lf 10805813401)) (node (lf 11953940565911115702338) (lf 8043708252224643252268) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15503777959) (lf 7748299118475156291592) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049483) (lf 3211601) (lf 1099005860212703292) (lf 95118293049483)) (node (lf 1044928033423917192) (lf 92368641097744) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535523139655) (lf 1008923976758116410) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194345) (lf 7453313345080875483148) (lf 16175194345) (lf 16175194345))) (node (node (lf 46731190542357) (lf 3359103) (lf 46731190542357) (lf 46731190542357)) (node (lf 133603213615283) (lf 810731500911099928) (lf 133603213615283) (lf 133603213615283)) (node (lf 12544308438262509879316) (lf 936823495659749384) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2039929) (lf 7674647256766074994708) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 107214867333178) (lf 3959660571) (lf 3959660571)) (node (lf 66524279136309) (lf 1135030261869674524) (lf 66524279136309) (lf 66524279136309)) (node (lf 778331) (lf 120952655151152) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 1098968476816998436) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 1098989367538040880) (lf 10134560903)) (node (lf 1400995) (lf 1080977173353726030) (lf 1400995) (lf 1400995)) (node (lf 14430036103) (lf 9150404811357684154414) (lf 14430036103) (lf 14430036103)) (node (lf 16175145129) (lf 9002956938666584981512) (lf 16175145129) (lf 16175145129))) (node (node (lf 9731956875) (lf 3490135) (lf 9003002007648207601732) (lf 9731956875)) (node (lf 8633913990596238000266) (lf 9150368766067990708240) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125265038) (lf 123159664312396) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 8117450174931155845132) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626117) (lf 107212048072720) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325524299827) (lf 1080987066072694808) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761433) (lf 936825694683004940) (lf 1761433) (lf 1761433)) (node (lf 16712114409) (lf 8117450179329202356244) (lf 16712114409) (lf 16712114409))) (node (node (lf 1286173) (lf 927848737165393964) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 98967321477172) (lf 16711622825) (lf 16711622825)) (node (lf 876647) (lf 111057050353724) (lf 876647) (lf 876647)) (node (lf 17249018081) (lf 8117513238520078680100) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 7674755353052736733222) (lf 1106053)) (node (lf 720662262378037388) (lf 878301994975412276) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570860077) (lf 1135024765116842070) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258181) (lf 945866978798223434) (lf 7047258181) (lf 7047258181))) (node (node (lf 11342520453) (lf 3506491) (lf 9002947954557074407474) (lf 11342520453)) (node (lf 56628540203047) (lf 131956429054064) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077577) (lf 9298086853637220974644) (lf 15638077577) (lf 15638077577)) (node (lf 16980517037) (lf 7674584201973245181964) (lf 16980517037) (lf 16980517037))) (node (node (lf 79724190736521) (lf 3309929) (lf 9003056058540317540434) (lf 79724190736521)) (node (lf 61026184060971) (lf 1116971880478834704) (lf 61026184060971) (lf 61026184060971)) (node (lf 132506252353681) (lf 1080981565829988436) (lf 132506252353681) (lf 132506252353681)) (node (lf 139104933028083) (lf 7674584206371291693076) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1253401) (lf 1135014318682636312) (lf 1253401) (lf 1253401)) (node (lf 134702322573477) (lf 1008901984511967260) (lf 134702322573477) (lf 134702322573477)) (node (lf 8191345281055680184474) (lf 90164181827620) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 7674593222366639472676) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1409359877) (lf 3522841) (lf 1098971775351881770) (lf 1409359877)) (node (lf 1319063) (lf 123157517459510) (lf 1319063) (lf 1319063)) (node (lf 1597507) (lf 8043591158634331406380) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 1099005860212703327) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476885643) (lf 3342663) (lf 1098986069003108412) (lf 11476885643)) (node (lf 101716168335525) (lf 1008889889078575120) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053962173196812426) (lf 123157516812342) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194287) (lf 8117333081340843999244) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (node (lf 1369155862660497424) (lf 123156577845272) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1089988771729391762) (lf 1117015867520909402) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147447) (lf 801722100888240148) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520954912905) (lf 981891931620196380) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730989123407757334) (lf 123155771916316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839352759550854397980) (lf 936842187357421610) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 17249050845) (lf 7674647265562168016932) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 909834881834975280) (lf 11074183301)) (node (lf 10805780625) (lf 13086916684) (lf 10805780625) (lf 10805780625)) (node (lf 97926681115943859833552900) (lf 1135001672419541036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642341) (lf 8117306057544056471560) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 95118293049477) (lf 3162451) (lf 7674755369545411149892) (lf 95118293049477)) (node (lf 32438747504683) (lf 1134999474738790416) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929432590) (lf 113255335444556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248952529) (lf 882782497342455820) (lf 17248952529) (lf 17248952529))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6863008549520194945170) (lf 8855256894083166552088) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134471) (lf 1098953083654496264) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515448) (lf 7674674278363839266836) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6107389979) (lf 15033761955) (lf 6107389979) (lf 6107389979)) (node (lf 12416639157) (lf 927836092513239084) (lf 12416639157) (lf 12416639157)) (node (lf 1827035) (lf 909824987639660594) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 8117450188125295378468) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355835527) (lf 3326257) (lf 1098992666072973360) (lf 13355835527)) (node (lf 10773348923200854310916) (lf 15033720916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027382981) (lf 123156979941422) (lf 14027382981) (lf 14027382981)) (node (lf 8255266891) (lf 666609713886167052) (lf 8255266891) (lf 8255266891))) (node (node (lf 11745222795) (lf 3440987) (lf 8117513257211776352326) (lf 11745222795)) (node (lf 33538393350187) (lf 1008905282241593360) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535523155985) (lf 131956428636236) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315699) (lf 7748542315054057996300) (lf 16846315699) (lf 16846315699))) (node (node (lf 810731505810817156) (lf 1080971122617221136) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538930286629) (lf 774711505353801756) (lf 33538930286629) (lf 33538930286629)) (node (lf 2039961) (lf 1098955282677751820) (lf 2039961) (lf 2039961)) (node (lf 17249018041) (lf 7748524305053594992660) (lf 17249018041) (lf 17249018041))) (node (node (lf 33537050976269) (lf 123156845584428) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064487979) (lf 963870387090407478) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 127550328922172) (lf 1925349) (lf 1925349)) (node (lf 2105569) (lf 9003056033251550101540) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1597573) (lf 3440913) (lf 9003001991155533185062) (lf 1597573)) (node (lf 990878240020267148) (lf 927848737702264884) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723570810909) (lf 138553498861692) (lf 68723570810909) (lf 68723570810909)) (node (lf 6778560549) (lf 945870277333106768) (lf 6778560549) (lf 6778560549))) (node (node (lf 6198790635083801870468) (lf 3547567) (lf 1098979471933276216) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 138553498820732) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081294923) (lf 1008923976355463220) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957100675244) (lf 9002749775282748817420) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 114909770817677) (lf 3441009) (lf 114909770817677) (lf 114909770817677)) (node (lf 96218677297294) (lf 8855401004873196158992) (lf 96218677297294) (lf 96218677297294)) (node (lf 63228026200147) (lf 1135026961187029076) (lf 63228026200147) (lf 63228026200147)) (node (lf 139104933028021) (lf 747678905225494548) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 31337759285257) (lf 774708756574732316) (lf 31337759285257) (lf 31337759285257)) (node (lf 134702591025301) (lf 810733700471226396) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810525) (lf 909817291058266148) (lf 1810525) (lf 1810525)) (node (lf 70926889558077) (lf 7674611236765148987428) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 97860561813552) (lf 2483134469)) (node (lf 1269903) (lf 1135014320695902262) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 1008908582655574060) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 6567671468958578475016) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 3342667) (lf 945866977925742652) (lf 24740957921293)) (node (lf 128105521160359) (lf 6641530507245635469328) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132458688581) (lf 1117015865104990262) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911023) (lf 882782497342357516) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 63225610018867) (lf 7600833261072361553944) (lf 63225610018867) (lf 63225610018867)) (node (lf 51132995624981) (lf 1135043460572610680) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 909808493555744788) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876937) (lf 123158389817372) (lf 10268876937) (lf 10268876937)) (node (lf 135801968418983) (lf 1008919576698273820) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 1098971775352168490) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 7674674287159932289060) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1105927) (lf 3162407) (lf 1044942872669356080) (lf 1105927)) (node (lf 1843361) (lf 15033983052) (lf 1843361) (lf 1843361)) (node (lf 12027664488512300269574) (lf 1117015864433901612) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621361844068098148) (lf 882780298319200264) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 774704907479523466) (lf 3293523) (lf 7748569367438147846212) (lf 774704907479523466)) (node (lf 102816082665643) (lf 7600833256674315042832) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405666967695) (lf 1117005965339246668) (lf 131405666967695) (lf 131405666967695)) (node (lf 8255348851) (lf 945832893065166860) (lf 8255348851) (lf 8255348851))) (node (node (lf 83418980840616371454885892) (lf 878285499884830736) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8929061901273685835922) (lf 1134990677303197720) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430036119) (lf 765688908842614796) (lf 14430036119) (lf 14430036119)) (node (lf 136905775554793) (lf 909808493555843092) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550643867) (lf 783720904101576748) (lf 12550643867) (lf 12550643867)) (node (lf 16711622839) (lf 810743601713020974) (lf 16711622839) (lf 16711622839)) (node (lf 17248821469) (lf 882806688410271800) (lf 17248821469) (lf 17248821469)) (node (lf 8658067577) (lf 8117459195324550135844) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1122313) (lf 3277107) (lf 1099005860212703280) (lf 1122313)) (node (lf 95119098552453) (lf 138551552344148) (lf 95119098552453) (lf 95119098552453)) (node (lf 1712327) (lf 1135030263077634094) (lf 1712327) (lf 1712327)) (node (lf 1925323) (lf 7748299120674179547148) (lf 1925323) (lf 1925323))) (node (node (lf 13892968591) (lf 3277149) (lf 8117504252211544850506) (lf 13892968591)) (node (lf 33538124898317) (lf 9150404794865009737744) (lf 33538124898317) (lf 33538124898317)) (node (lf 1513254010252525584) (lf 963883575726997582) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 66528306159701) (lf 8117504218126684389388) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3691192343) (lf 783715955561054232) (lf 3691192343) (lf 3691192343)) (node (lf 64325255864357) (lf 92369446404124) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398278171) (lf 801722103908155412) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615707) (lf 9002920916466635718676) (lf 8389615707) (lf 8389615707))) (node (node (lf 85835946946058649289785356) (lf 837765199141748782) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 94905178124558541550600218) (lf 1135009371954053178) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 936856481008582724) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 936839987327270950) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 891803990382575654) (lf 90117)) (node (lf 86322065875085) (lf 981891932828155950) (lf 86322065875085) (lf 86322065875085)) (node (lf 137451504287898) (lf 123159128113230) (lf 137451504287898) (lf 137451504287898)) (node (lf 1925283) (lf 909835982755938374) (lf 1925283) (lf 1925283))) (node (node (lf 1188963496839159814) (lf 3424567) (lf 936846584397135922) (lf 1188963496839159814)) (node (lf 6641602578041397330052) (lf 1117010368419266646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712325) (lf 1008908583192444980) (lf 1712325) (lf 1712325)) (node (lf 16846250155) (lf 738667307924226060) (lf 16846250155) (lf 16846250155))) (node (node (lf 26939175837705) (lf 3228003) (lf 8560280153176907939914) (lf 26939175837705)) (node (lf 95119232770189) (lf 123154966609936) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448465) (lf 9298122896727891165262) (lf 14027448465) (lf 14027448465)) (node (lf 66528306045013) (lf 8560280119092047478796) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282175639) (lf 927848735823216664) (lf 12282175639) (lf 12282175639)) (node (lf 64324987297813) (lf 774704902915325980) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003542139091) (lf 909808494965243924) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 8560235087493820203028) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335435) (lf 3277077) (lf 828755793951522858) (lf 1335435)) (node (lf 221207) (lf 123158390014004) (lf 221207) (lf 221207)) (node (lf 516143) (lf 1008901985585709100) (lf 516143) (lf 516143)) (node (lf 2007269) (lf 990907373118521426) (lf 2007269) (lf 2007269))) (node (node (lf 5033517067) (lf 3293509) (lf 8117504242315940200504) (lf 5033517067)) (node (lf 100617059360903) (lf 5756068777307456864272) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291179273090748661770) (lf 1135030263480287284) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 8117315066942334484492) (lf 7584211023) (lf 7584211023))) (node (node (lf 936836693155217544) (lf 3178869) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 26941189365777) (lf 9150666003643397701648) (lf 26941189365777) (lf 26941189365777)) (node (lf 102158438020456222074355730) (lf 8855419057754612645974) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863540) (lf 8117315071340380995604) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10330428900450345598984) (lf 819744752848519196) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9002839869819446395028) (lf 819740899189112860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133398229021) (lf 1098968476817285156) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020102025499227422780) (lf 891802890870849572) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 107756703416368) (lf 9463472261)) (node (lf 2214830105) (lf 123157785894970) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 1116987273641558060) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 6051198663690790535176) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 3490127) (lf 1098993765584617532) (lf 81000834017446539126980612)) (node (lf 128105521160329) (lf 783718703803252752) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132727140365) (lf 1008919578711539770) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577380161132323209296) (lf 801717703512834060) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (node (lf 100617462112403) (lf 6715398552731947221016) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995510293) (lf 882780300131205128) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 1098959680723877908) (lf 16577781943) (lf 16577781943))) (node (node (lf 6789122479188201341064) (lf 95668787241006) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1107986125593821334) (lf 1008926173768138780) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138553297944732) (lf 114354578513968) (lf 138553297944732) (lf 138553297944732)) (node (lf 115457138689183988937637950) (lf 936838887815741476) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764852231) (lf 3326247) (lf 936859778536783920) (lf 4764852231)) (node (lf 417827) (lf 981897981551394894) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 1008905284254859310) (lf 15503843527) (lf 15503843527)) (node (lf 15638241449) (lf 8117450172732132589576) (lf 15638241449) (lf 15638241449))) (node (node (lf 3154255887) (lf 3408215) (lf 8560235113882099269700) (lf 3154255887)) (node (lf 6862972516324592599178) (lf 6715398548333900709904) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125297862) (lf 136347495596108) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 7453367388276404027404) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 878300893047848976) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864371) (lf 1008923974476415000) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711950551) (lf 882782499154460684) (lf 16711950551) (lf 16711950551)) (node (lf 141303956283625) (lf 1098959680723976212) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698111115) (lf 837764099630121004) (lf 14698111115) (lf 14698111115)) (node (lf 101716973658265) (lf 1116988376374771758) (lf 101716973658265) (lf 101716973658265)) (node (lf 843877) (lf 1098979471933562936) (lf 843877) (lf 843877)) (node (lf 17249050849) (lf 8117504231320823922724) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 90119) (lf 3293449) (lf 7748515307749944885286) (lf 90119)) (node (lf 121506840682645) (lf 1116988376039227438) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064504349) (lf 138549740404820) (lf 33539064504349) (lf 33539064504349)) (node (lf 8929278100447367282850) (lf 1044943972181205062) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11342520455) (lf 3277113) (lf 9002893911361545863218) (lf 11342520455)) (node (lf 8412526040113556504708) (lf 1080983768276009050) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15637979273) (lf 1080962874132234292) (lf 15637979273) (lf 15637979273)) (node (lf 16980467885) (lf 7231862344203410636812) (lf 16980467885) (lf 16980467885))) (node (node (lf 82208726765350394861289480) (lf 3211625) (lf 8560280156475442823248) (lf 82208726765350394861289480)) (node (lf 95119165653132) (lf 1008919575892967440) (lf 95119165653132) (lf 95119165653132)) (node (lf 16175079633) (lf 1135030265225117774) (lf 16175079633) (lf 16175079633)) (node (lf 112434676557187077582389300) (lf 6789140490831622602772) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429642887) (lf 123158389784600) (lf 14429642887) (lf 14429642887)) (node (lf 101716973740181) (lf 9150359765465805717532) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855819) (lf 1044916484390510612) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 9003056024455457079316) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 936842186350624810) (lf 7158066364012550996100)) (node (lf 778255) (lf 107214598144054) (lf 778255) (lf 778255)) (node (lf 17181376672) (lf 810742496027377708) (lf 17181376672) (lf 17181376672)) (node (lf 16443547813) (lf 1044956066809110620) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 3227975) (lf 936856480001851452) (lf 13624254603)) (node (lf 8486285992611741450374) (lf 6641512492847125954576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398212802) (lf 123157516746806) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194347) (lf 765688906493804556) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570207763) (lf 3375481) (lf 5570207763) (lf 5570207763)) (node (lf 1369121227842879504) (lf 774711505085366296) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 133605361344659) (lf 1117015867252473942) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147507) (lf 7453250299084138692628) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893333) (lf 927848736091652124) (lf 10268893333) (lf 10268893333)) (node (lf 31339772796967) (lf 927827290380402716) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 93464864096298) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599005) (lf 1098968476816900132) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 127550328635440) (lf 10000375941)) (node (lf 10805813393) (lf 1116999922454822970) (lf 10805813393) (lf 10805813393)) (node (lf 11953868503918561476612) (lf 1008919577772015660) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9076870068535266164902) (lf 8117233999950018412552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720901) (lf 3244369) (lf 7674737355146901635140) (lf 86321394720901)) (node (lf 1044936279962468488) (lf 123156577779728) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028331806795) (lf 1080987068354396218) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194321) (lf 7674674273965792755724) (lf 16175194321) (lf 16175194321))) (node (node (lf 29138736029701) (lf 3383707) (lf 29138736029701) (lf 29138736029701)) (node (lf 102816619585683) (lf 1008905282778464280) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 945830694914506760) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 8117369114535909539860) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107144219) (lf 13087604812) (lf 6107144219) (lf 6107144219)) (node (lf 66524279136281) (lf 783720904437121068) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 127550328922160) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 7453367401470543560740) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208302727) (lf 3178801) (lf 945870276460675120) (lf 11208302727)) (node (lf 1466531) (lf 1117005970372755534) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 1008908582789791790) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016041) (lf 9003001974662858768392) (lf 16712016041) (lf 16712016041))) (node (node (lf 9731956871) (lf 3539287) (lf 9003056050843736145988) (lf 9731956871)) (node (lf 8633913991695749628042) (lf 6715425569931664982032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 1117010363385823308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 9002893890470824935436) (lf 16577880275) (lf 16577880275))) (node (node (lf 6641530511650192507012) (lf 123156242235408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 29140480991253) (lf 1117015863091724312) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711868569) (lf 945832893937762316) (lf 16711868569) (lf 16711868569)) (node (lf 136905641238713) (lf 8560172037099036901396) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15944730714125) (lf 981891932693938220) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622809) (lf 123157383282740) (lf 16711622809) (lf 16711622809)) (node (lf 942183) (lf 114355585286204) (lf 942183) (lf 942183)) (node (lf 2105593) (lf 9002956954059747770404) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 8117504232420335550502) (lf 1138821)) (node (lf 8117288054694580748428) (lf 837768497676632116) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570860061) (lf 123159933419610) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 990902975072010314) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268844169) (lf 3522875) (lf 9003001997752602951730) (lf 10268844169)) (node (lf 10847144912193109418018) (lf 131956429316208) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1908873) (lf 123157382594612) (lf 1908873) (lf 1908873)) (node (lf 16980418733) (lf 7748371178268217606156) (lf 16980418733) (lf 16980418733))) (node (node (lf 114908697059469) (lf 3342697) (lf 9003056064037875679324) (lf 114908697059469)) (node (lf 96218744414351) (lf 1134986279256752144) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080987069898670224) (lf 1117010363385823316) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 136905641320629) (lf 7748371182666264117268) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13745439023113) (lf 92369916755996) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702322573461) (lf 9150368772665060474908) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675162) (lf 90166329311268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 765702099828031524) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2483101701) (lf 3244315) (lf 7674728333653995716650) (lf 2483101701)) (node (lf 1319055) (lf 123158390030390) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 1008905284120641580) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 5460866824533992112136) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624369291) (lf 3162443) (lf 990900775847247932) (lf 13624369291)) (node (lf 92919941079177) (lf 9150269686876188377104) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921925) (lf 1008923976489680950) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943823) (lf 8560054939110678544396) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013707411) (lf 3506553) (lf 12013707411) (lf 12013707411)) (node (lf 1369155862660481040) (lf 6420241640352802766872) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1089990970752647314) (lf 1135030266030424154) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986667575) (lf 81367887380500) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715631349909) (lf 123155771580444) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107957927) (lf 1116978477548535836) (lf 101717107957927) (lf 101717107957927)) (node (lf 105181121517887267174711324) (lf 945849386612178986) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16980549853) (lf 8117369123332002562084) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 936856480001851440) (lf 13221666949)) (node (lf 1319065) (lf 117660831105100) (lf 1319065) (lf 1319065)) (node (lf 125357547602052) (lf 1008923975818592300) (lf 125357547602052) (lf 125357547602052)) (node (lf 1621357445551800420) (lf 765686707470549000) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 6346382602072256233604) (lf 3195219) (lf 7748542345840383574084) (lf 6346382602072256233604)) (node (lf 58827831894059) (lf 6641602564839673528336) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405666967755) (lf 963883575726948428) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731804368) (lf 891789696731414540) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 83418980732527781374738436) (lf 3539327) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8929061901273753084066) (lf 1008908581313396760) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16577650899) (lf 666609717040283660) (lf 16577650899) (lf 16577650899)) (node (lf 13872496543863466164280) (lf 9002839851673342902292) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85232590957988797898440714) (lf 15033983144) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 101717107974313) (lf 94569274966060) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827031) (lf 936846585403932722) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 8560172045895129923620) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 990907372917112880) (lf 11208417415)) (node (lf 10773348927598900822020) (lf 15033983060) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630405) (lf 1116988373153251374) (lf 1630405) (lf 1630405)) (node (lf 7181262891) (lf 666609714691473420) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 3490139) (lf 9002956972751445442630) (lf 13892706443)) (node (lf 26941055131661) (lf 819734302656217104) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434513) (lf 136354475212876) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 8117477196528920117260) (lf 16309182643) (lf 16309182643))) (node (node (lf 810733704834072708) (lf 1116999919636250640) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33538930286613) (lf 783718704608559132) (lf 33538930286613) (lf 33538930286613)) (node (lf 136354475983000) (lf 738671709124853780) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712016057) (lf 9002902902068126203924) (lf 16712016057) (lf 16712016057))) (node (node (lf 51129237020685) (lf 1116987276527599660) (lf 51129237020685) (lf 51129237020685)) (node (lf 67623924949019) (lf 123157517500470) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990885) (lf 134148203995196) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 765703200144965670) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 93462515286058) (lf 1138823)) (node (lf 990879889489035404) (lf 107214463991860) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 68723570745373) (lf 1135043456814514296) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908965) (lf 990906273606893648) (lf 1908965) (lf 1908965))) (node (node (lf 1138699) (lf 3178821) (lf 7453367412465659838520) (lf 1138699)) (node (lf 96218610196615) (lf 138553499082876) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829174317131) (lf 1008926175378751540) (lf 58829174317131) (lf 58829174317131)) (node (lf 138554573144236) (lf 6272640659568023879692) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 720655664502898824) (lf 3457393) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 130853629149350) (lf 1008926172962832400) (lf 130853629149350) (lf 130853629149350)) (node (lf 102158438020456222141603906) (lf 131956428636244) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641205941) (lf 747678906030800916) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 31338296188937) (lf 774704902311346204) (lf 31338296188937) (lf 31338296188937)) (node (lf 134702322458773) (lf 8043591149838238384156) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133398294605) (lf 936838888822538276) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727329235005) (lf 8117333094534983532580) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 936846584397054000) (lf 4630618117)) (node (lf 1237135) (lf 107214866579514) (lf 1237135) (lf 1237135)) (node (lf 1614019) (lf 94563637755948) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 630578718649188360) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3359055) (lf 990902974870536252) (lf 42333143965709)) (node (lf 128104447402121) (lf 702640712344371216) (lf 128104447402121) (lf 128104447402121)) (node (lf 42336231399437) (lf 1135030263614505014) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040714415) (lf 909804095509233676) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 3244411) (lf 12013756563) (lf 12013756563)) (node (lf 92487031319406406334308386) (lf 774702704428941336) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327135158341) (lf 630578720997998600) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 936830091722620948) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416393365) (lf 1080953531236483100) (lf 12416393365) (lf 12416393365)) (node (lf 828762948696850582) (lf 123155771981852) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 139103322218653) (lf 6375833648) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007735) (lf 9002839860469435924516) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 1098986069003108400) (lf 1006706695)) (node (lf 1335331) (lf 131954482479180) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 1135030262943416364) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145191) (lf 936823494652952584) (lf 16175145191) (lf 16175145191))) (node (node (lf 774704907278172292) (lf 3342675) (lf 8117504248913009967172) (lf 774704907278172292)) (node (lf 96218878664843) (lf 1008900884195016720) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405532717255) (lf 1135020364117164108) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 990868890009960460) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980840616371656237060) (lf 107213659176976) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 7896134288639582126104) (lf 1482805) (lf 1482805)) (node (lf 16577650839) (lf 76972189679628) (lf 16577650839) (lf 16577650839)) (node (lf 16712130805) (lf 936830091722719252) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698127515) (lf 810742501865848876) (lf 14698127515) (lf 14698127515)) (node (lf 136901614297257) (lf 95668786528302) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101304993) (lf 891813887665029176) (lf 15101304993) (lf 15101304993)) (node (lf 8658067569) (lf 7674755351953225105444) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13745036271623) (lf 3326259) (lf 828760191998033970) (lf 13745036271623)) (node (lf 125905692598437) (lf 981902379597906006) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027382921) (lf 9150666020136072118318) (lf 14027382921) (lf 14027382921)) (node (lf 1925291) (lf 8117234002149041668108) (lf 1925291) (lf 1925291))) (node (node (lf 7600842263877932630150) (lf 3318163) (lf 8560226109981379395658) (lf 7600842263877932630150)) (node (lf 33538393350181) (lf 837748701165731856) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396716465226540220432) (lf 123159127425102) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 64329148440629) (lf 8560226075896518934540) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 5838675991) (lf 878301993096364056) (lf 5838675991) (lf 5838675991)) (node (lf 64325255864341) (lf 123156577878044) (lf 64325255864341) (lf 64325255864341)) (node (lf 104575551798932480008470554) (lf 828743701672427540) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615675) (lf 7748569341049868779540) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 878304193596047406) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 102816351084699) (lf 11274977356) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 945863680263340100) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 1044926379994775590) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 990883183661121574) (lf 155653)) (node (lf 121506572230805) (lf 123156980588590) (lf 121506572230805) (lf 121506572230805)) (node (lf 137451504222362) (lf 117659019165780) (lf 137451504222362) (lf 137451504222362)) (node (lf 1990851) (lf 936857580520210502) (lf 1990851) (lf 1990851))) (node (node (lf 1188963496839159812) (lf 3506487) (lf 990889780730888242) (lf 1188963496839159812)) (node (lf 8412526040113757855906) (lf 1135024766928781398) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027366537) (lf 8855274923874838855732) (lf 14027366537) (lf 14027366537)) (node (lf 15772246187) (lf 6567779557548658819084) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361882121) (lf 3309923) (lf 9003002010946742485066) (lf 44531361882121)) (node (lf 11611234469) (lf 1116971880478769168) (lf 11611234469) (lf 11611234469)) (node (lf 132506252353743) (lf 1008926177123582030) (lf 132506252353743) (lf 132506252353743)) (node (lf 66528305913909) (lf 9003001976861882023948) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159251) (lf 963859940656201752) (lf 12282159251) (lf 12282159251)) (node (lf 93091568025198314593337364) (lf 7600833263271384809500) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439131) (lf 936830092729516052) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 9002956945263654748180) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597579) (lf 3293461) (lf 882798990016872490) (lf 1597579)) (node (lf 221199) (lf 1080962877555081268) (lf 221199) (lf 221199)) (node (lf 17248493729) (lf 9150368781461153497132) (lf 17248493729) (lf 17248493729)) (node (lf 1876165) (lf 1044950569250971730) (lf 1876165) (lf 1876165))) (node (node (lf 9597722763) (lf 3342661) (lf 9002947957855609290808) (lf 9597722763)) (node (lf 127005875364007) (lf 756688309945827344) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 9298239976024551850036) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 9002758782482003574796) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 3277173) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 6346382606463792283672) (lf 62125695688749) (lf 62125695688749)) (node (lf 133605361377491) (lf 9150566962934502342742) (lf 133605361377491) (lf 133605361377491)) (node (lf 1117027414004498612) (lf 9002758786880050085908) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10330428900450345582600) (lf 878301993364799516) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1098977826827436180) (lf 1008906382558543900) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725718605853) (lf 882796792805621798) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025498824769596) (lf 936838887815643172) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 108856349261872) (lf 10000343173)) (node (lf 2214830097) (lf 123158390063162) (lf 2214830097) (lf 2214830097)) (node (lf 55531042086981) (lf 1135001672419475500) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781959) (lf 666607515668217864) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720907) (lf 3539279) (lf 1044956066809086012) (lf 86321394720907)) (node (lf 828755251310133384) (lf 810740301567524880) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 51132458639373) (lf 963872580610719802) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577380161132323209264) (lf 828739301277106188) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 46730922074131) (lf 3506557) (lf 46730922074131) (lf 46730922074131)) (node (lf 133602945179827) (lf 1008901984243531800) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045589) (lf 891787499385962504) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 6789203541226405904404) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 107214464679988) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 1080987066341130268) (lf 1515577) (lf 1515577)) (node (lf 138553499295900) (lf 114355585286192) (lf 138553499295900) (lf 138553499295900)) (node (lf 2105595) (lf 990882084149493796) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 945866977925742640) (lf 4765048839)) (node (lf 1351843) (lf 123159128072270) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 9297969756748374245422) (lf 13893165191) (lf 13893165191)) (node (lf 16712081641) (lf 9002893888271801679880) (lf 16712081641) (lf 16712081641))) (node (node (lf 5301739535) (lf 3424599) (lf 9002956971651933814852) (lf 5301739535)) (node (lf 8633913991695816810658) (lf 1008901983706660880) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8191291231262545068174) (lf 138546787287116) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 7674728317161321299980) (lf 16846332147) (lf 16846332147))) (node (node (lf 99516339658901) (lf 837759150552727568) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538661834789) (lf 9150548914451132366872) (lf 33538661834789) (lf 33538661834789)) (node (lf 15101255833) (lf 891789698409218060) (lf 15101255833) (lf 15101255833)) (node (lf 17249018101) (lf 7453367392674450538516) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698373275) (lf 878304193461829676) (lf 14698373275) (lf 14698373275)) (node (lf 136901614280873) (lf 1135002774884286510) (lf 136901614280873) (lf 136901614280873)) (node (lf 876645) (lf 107758515421244) (lf 876645) (lf 876645)) (node (lf 2105597) (lf 8560226089090658467876) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 155655) (lf 3326217) (lf 8117450189224807006246) (lf 155655)) (node (lf 121506840682637) (lf 1135002774548742190) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860085) (lf 123159664984150) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 1098987168514957382) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432581) (lf 3359035) (lf 8117477217419641045042) (lf 84122371432581)) (node (lf 1368103) (lf 1080983770423492698) (lf 1368103) (lf 1368103)) (node (lf 1908945) (lf 1135006070465986612) (lf 1908945) (lf 1908945)) (node (lf 16980517093) (lf 7305649320498383061004) (lf 16980517093) (lf 16980517093))) (node (node (lf 82209907356971112272592904) (lf 3228009) (lf 9003002014245277368400) (lf 82209907356971112272592904)) (node (lf 1433647) (lf 963849490866536464) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 981902372551442516) (lf 15101206673) (lf 15101206673)) (node (lf 112434528969722038816768052) (lf 738671706776043540) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429905047) (lf 1080953530968047640) (lf 14429905047) (lf 14429905047)) (node (lf 134702591025331) (lf 9297933718055750565916) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410684874907) (lf 1098959680724262932) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 747687701318516772) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1089541) (lf 3424537) (lf 990885382684377130) (lf 1089541)) (node (lf 86441664369572614215221262) (lf 927848737836482614) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 2097312) (lf 7600869300864496861228) (lf 2097312) (lf 2097312)) (node (lf 15369543845) (lf 1098999263142838335) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 3260743) (lf 990899676335603772) (lf 11476787339)) (node (lf 8486322021408760414342) (lf 6715299469142098378768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 981897982089117834) (lf 1008919578443104310) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194343) (lf 7231889365801174908940) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570453523) (lf 3408249) (lf 5570453523) (lf 5570453523)) (node (lf 1369155862660497452) (lf 783718704340123672) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1089990970954113218) (lf 1135030265761988694) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147495) (lf 8117333085738890510356) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715094462601) (lf 107212853379100) (lf 101715094462601) (lf 101715094462601)) (node (lf 93694038668630720082395158) (lf 85767544733724) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718491165) (lf 882798991828877354) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050869) (lf 6789203550022498926628) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 134148203708464) (lf 11074117765)) (node (lf 1319069) (lf 1135014320964337722) (lf 1319069) (lf 1319069)) (node (lf 11953940561512599404548) (lf 9150512896649229615148) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 9002677715489687502856) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743109) (lf 3293521) (lf 8117459212916736180292) (lf 95117487743109)) (node (lf 1044936279962452104) (lf 1080956279210246160) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 61028197556295) (lf 1117015865373425722) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248952553) (lf 8117396131735627300876) (lf 17248952553) (lf 17248952553))) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (node (lf 133603213631667) (lf 8855247886883911794712) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248672278) (lf 990866691188293640) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926621122665) (lf 9002812830075578630164) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959644179) (lf 13087604820) (lf 3959644179) (lf 3959644179)) (node (lf 66524279119897) (lf 810742502201393196) (lf 66524279119897) (lf 66524279119897)) (node (lf 778319) (lf 134148203995184) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 7674728330355460833316) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355786375) (lf 3211569) (lf 990906273405468720) (lf 13355786375)) (node (lf 1351717) (lf 1135020368882270286) (lf 1351717) (lf 1351717)) (node (lf 118211393151111) (lf 123156979875886) (lf 118211393151111) (lf 118211393151111)) (node (lf 9150666052579048063144) (lf 6051198665889813790732) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11745239183) (lf 3359067) (lf 8117504250012521594950) (lf 11745239183)) (node (lf 1417261) (lf 810727102864588816) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1135024762163740748) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 8117459182130410602508) (lf 16577880243) (lf 16577880243))) (node (node (lf 702645114753925252) (lf 123158389719056) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 64324987412517) (lf 1135030261601239064) (lf 64324987412517) (lf 64324987412517)) (node (lf 2040033) (lf 990868890211549196) (lf 2040033) (lf 2040033)) (node (lf 16712114361) (lf 9002893894868871446548) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537051025429) (lf 123156845396003) (lf 33537051025429) (lf 33537051025429)) (node (lf 9150418326558640242840) (lf 1080962877890625588) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 106994141370981130044981282) (lf 115455096930364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 8560280132286187012132) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 9002947947960004640806) (lf 1204357)) (node (lf 990879889489084564) (lf 878304193998700596) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 33538661785629) (lf 131956429095024) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852564549) (lf 1044946171204460618) (lf 7852564549) (lf 7852564549))) (node (node (lf 11342585993) (lf 3326269) (lf 882806686598266936) (lf 11342585993)) (node (lf 10847144907794593103878) (lf 136354475565176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044949476048404616) (lf 1080962874132299828) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 138554573144292) (lf 8117306059743079727116) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 88520417976457) (lf 3285391) (lf 88520417976457) (lf 88520417976457)) (node (lf 131403384971431) (lf 8043744265628499492880) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 1135024762163740756) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 8117306064141126238228) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759301641) (lf 107213659275292) (lf 31337759301641) (lf 31337759301641)) (node (lf 101716973625493) (lf 810733699934355484) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029609626) (lf 882795693293994020) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 6789167521225479897124) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 8117504234619358806058) (lf 4630585349)) (node (lf 1826977) (lf 1080971125167358006) (lf 1826977) (lf 1826977)) (node (lf 581699) (lf 819749695282135084) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 6051162634893771505672) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3195211) (lf 1098987168514752572) (lf 13624500363)) (node (lf 128104447402149) (lf 756690508969115664) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132727140427) (lf 1008926175512969270) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943791) (lf 9002776796880513089548) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 3539321) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 6641602569237720039448) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 1117024664016584816) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 882786895388868628) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805780629) (lf 123156242333724) (lf 10805780629) (lf 10805780629)) (node (lf 135802102669491) (lf 1134992876326453276) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218715) (lf 990885382885965866) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975708) (lf 9002812838871671652388) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 945863679390810160) (lf 13221798021)) (node (lf 1319057) (lf 119859854393420) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 1008926174841880620) (lf 1630279) (lf 1630279)) (node (lf 1621361843598311524) (lf 74770817613832) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 702640716170477700) (lf 3227987) (lf 8117477227315245695044) (lf 702640716170477700)) (node (lf 90068884478223274941366282) (lf 6715389541134645952528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912858300559) (lf 981897974504865868) (lf 114912858300559) (lf 114912858300559)) (node (lf 1990771) (lf 909804095509331980) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840616371656237074) (lf 117660831105059) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8929043885775664726162) (lf 83568521478168) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134423) (lf 738667311078342668) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259417144) (lf 882786895388966932) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537361555) (lf 136352529449080) (lf 10537361555) (lf 10537361555)) (node (lf 12416639145) (lf 123156846411820) (lf 12416639145) (lf 12416639145)) (node (lf 1827023) (lf 990889780932476978) (lf 1827023) (lf 1827023)) (node (lf 1153058960071049438) (lf 9002893903664964468772) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 13356032135) (lf 3195187) (lf 1098993765584617520) (lf 13356032135)) (node (lf 88255274414894044026257412) (lf 131954482479188) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15637995717) (lf 1080987067549089838) (lf 15637995717) (lf 15637995717)) (node (lf 1958123) (lf 7231790286609372577804) (lf 1958123) (lf 1958123))) (node (node (lf 11745222791) (lf 3178845) (lf 9003002008747719229510) (lf 11745222791)) (node (lf 33538124898341) (lf 1008906381753237520) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843418129) (lf 138553498501196) (lf 62127843418129) (lf 62127843418129)) (node (lf 9224480056519836713138) (lf 9002920912068589207564) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810733705035423876) (lf 878287699444989976) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 64325524332597) (lf 837761900137103388) (lf 64325524332597) (lf 64325524332597)) (node (lf 1794139) (lf 765693306889125908) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 7748542319452104507412) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51131384569877) (lf 810743601377476654) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665770) (lf 102265856360506) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876163) (lf 891820484734795844) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 882796790993518630) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 936842186350526506) (lf 1204359)) (node (lf 270363) (lf 963877534721294388) (lf 270363) (lf 270363)) (node (lf 11658900734477227950124) (lf 6641611587432091074604) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 16443580645) (lf 1044949469739343952) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885787659) (lf 3195205) (lf 7674728341350577111096) (lf 2885787659)) (node (lf 127005338443943) (lf 1117024659922944112) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979623499) (lf 9298140896832749518900) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554170441900) (lf 747674507984289804) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 7674566190327676371080) (lf 3482023) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 130853629149326) (lf 1080987065535823888) (lf 130853629149326) (lf 130853629149326)) (node (lf 102157552558725185994768402) (lf 136354475212884) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664461493) (lf 7231871355800711905300) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84626873552489231146975240) (lf 783715955829489692) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 828761849185206420) (lf 1008905283046899740) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725718605909) (lf 945846088077295652) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025499227619420) (lf 801730896981262372) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 990889780730806320) (lf 2483200005)) (node (lf 1826959) (lf 927848738104918074) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 963864884029259820) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 7231754255613330292744) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3408207) (lf 1098989367538040892) (lf 42334217707533)) (node (lf 101716168319113) (lf 1008892088101863440) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132458688525) (lf 9150666024534118629430) (lf 51132458688525) (lf 51132458688525)) (node (lf 8855513644349823500462) (lf 936825693676109836) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161240211) (lf 3375485) (lf 14161240211) (lf 14161240211)) (node (lf 92487031301390908245950482) (lf 1008900884731887640) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 666607518017028104) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 945837291111579668) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715631349897) (lf 1080971123422527516) (lf 101715631349897) (lf 101715631349897)) (node (lf 1107986675685277862) (lf 8043744272225569259548) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138553499295962) (lf 107758515421232) (lf 138553499295962) (lf 138553499295962)) (node (lf 1007711) (lf 882795691481989156) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1543577607) (lf 3227943) (lf 936857579513495600) (lf 1543577607)) (node (lf 303139) (lf 136352529055820) (lf 303139) (lf 303139)) (node (lf 12027736550504384708614) (lf 6715425586424339398702) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257833) (lf 990866690986704904) (lf 15638257833) (lf 15638257833))) (node (node (lf 774704907479523460) (lf 3391829) (lf 8560226106682844512324) (lf 774704907479523460)) (node (lf 129204361732267) (lf 8855211853688846254096) (lf 129204361732267) (lf 129204361732267)) (node (lf 113813078204559) (lf 117653516222540) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 1044912086343712780) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321931657363) (lf 774698303698001936) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538930286643) (lf 1008919576429838360) (lf 33538930286643) (lf 33538930286643)) (node (lf 118211661586583) (lf 801717705861644300) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554745) (lf 945837291111677972) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627475) (lf 878300894926897196) (lf 12550627475) (lf 12550627475)) (node (lf 12416622761) (lf 927837192024866862) (lf 12416622761) (lf 12416622761)) (node (lf 141302345474257) (lf 936849883938816056) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658034801) (lf 8117477209723059650596) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13745036271621) (lf 3375413) (lf 7674674294856513683506) (lf 13745036271621)) (node (lf 125906229469349) (lf 123159664943190) (lf 125906229469349) (lf 125906229469349)) (node (lf 1908935) (lf 1008906384169156660) (lf 1908935) (lf 1908935)) (node (lf 16040943819) (lf 9002677717688710758412) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 3514795) (lf 9002947967751213940810) (lf 1187857)) (node (lf 26941055082509) (lf 1008908580776525840) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271052884099088) (lf 8043744299713359953998) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 68727597867109) (lf 9002947933666353479692) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5838921751) (lf 878304192119652376) (lf 5838921751) (lf 5838921751)) (node (lf 33538661720085) (lf 1134999475544096796) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 81370236289044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 8117504222524730900500) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280076) (lf 107214061273134) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001260109995) (lf 15033761868) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 990899676537126980) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 1098969576328527910) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 286725) (lf 3227913) (lf 7453367402570055188518) (lf 286725)) (node (lf 121506572230797) (lf 123158389964846) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126002723126591642) (lf 15033761876) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990819) (lf 945864779774967878) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432583) (lf 3522871) (lf 1098976173398392882) (lf 84122371432583)) (node (lf 8412490009117514285188) (lf 123159933378650) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1908933) (lf 98961684267060) (lf 1908933) (lf 1908933)) (node (lf 16980517099) (lf 6789140486433576091660) (lf 16980517099) (lf 16980517099))) (node (node (lf 44533509398541) (lf 3342691) (lf 8117513262709334491216) (lf 44533509398541)) (node (lf 11611234445) (lf 1134986279256686608) (lf 11611234445) (lf 11611234445)) (node (lf 123709085573265) (lf 1080987069696573518) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727329169461) (lf 738671705970737172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642899) (lf 963877532842246168) (lf 14429642899) (lf 14429642899)) (node (lf 93091568007182266614972436) (lf 774704903452196892) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 138003542139083) (lf 945837291984273428) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 8560280123490093989908) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335443) (lf 3326229) (lf 891806189405831210) (lf 1335443)) (node (lf 778267) (lf 1135014320561684532) (lf 778267) (lf 778267)) (node (lf 1507488) (lf 9297942734051098345516) (lf 1507488) (lf 1507488)) (node (lf 1876133) (lf 1098993765584617535) (lf 1876133) (lf 1876133))) (node (node (lf 10403029131) (lf 3162439) (lf 891820483057057852) (lf 10403029131)) (node (lf 6715398561535624495238) (lf 6346364587667236257808) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 837769591886659638) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960527) (lf 765688905688498188) (lf 7449960527) (lf 7449960527))) (node (node (lf 1812111379) (lf 3309941) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688721) (lf 702645109854011416) (lf 62125695688721) (lf 62125695688721)) (node (lf 120410953375891) (lf 9298140915524447191126) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513980596) (lf 765693304540315668) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84122774184073) (lf 837759151358033948) (lf 84122774184073) (lf 84122774184073)) (node (lf 1098979476296204436) (lf 837755297698627612) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 68725718556749) (lf 990883183862710310) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980599029) (lf 990882084149395492) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 114354578489392) (lf 11074084997)) (node (lf 2214797329) (lf 1080966176089964602) (lf 2214797329) (lf 2214797329)) (node (lf 46734412128261) (lf 7896134299634698403884) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577781927) (lf 7231790284410349322248) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743115) (lf 3178833) (lf 1098999263142838332) (lf 95117487743115)) (node (lf 1044936279962468516) (lf 92368641032208) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1695823) (lf 123157785247802) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323012656) (lf 7231952416195958210572) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 29139004497941) (lf 3539325) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816485367955) (lf 9150368770466037219352) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135043605) (lf 909801897895477256) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 801722101559345172) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946378259) (lf 107214598897718) (lf 1946378259) (lf 1946378259)) (node (lf 31339772813337) (lf 1117015863360159772) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 115455096930352) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 1044925280483246116) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9597689991) (lf 3244331) (lf 990902974870536240) (lf 9597689991)) (node (lf 1368227) (lf 123159128334414) (lf 1368227) (lf 1368227)) (node (lf 15503909063) (lf 1008906383766503470) (lf 15503909063) (lf 15503909063)) (node (lf 136905372803241) (lf 8117504215927661133832) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5301985295) (lf 3473751) (lf 8560280149878373056580) (lf 5301985295)) (node (lf 8633859947400709554314) (lf 8855220860888101011472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092566125297806) (lf 981902372551442508) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 7748515293456293724172) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190661) (lf 107212048007184) (lf 99516071190661) (lf 99516071190661)) (node (lf 33538661834773) (lf 1008926173499703320) (lf 33538661834773) (lf 33538661834773)) (node (lf 2040023) (lf 909804096918732812) (lf 2040023) (lf 2040023)) (node (lf 141303956283577) (lf 7748515297854340235284) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8043618171440365453450) (lf 927836092177694764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416524441) (lf 98967321411636) (lf 12416524441) (lf 12416524441)) (node (lf 942181) (lf 108858027065404) (lf 942181) (lf 942181)) (node (lf 17249018097) (lf 9002947946860493013028) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 9002893904764476096550) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 1135014320159031342) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064438813) (lf 1117010366607327318) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852597349) (lf 936859779543466058) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731907717) (lf 3391803) (lf 8117504239017405317170) (lf 9731907717)) (node (lf 30239724199943) (lf 1135026965952036954) (lf 30239724199943) (lf 30239724199943)) (node (lf 1712265) (lf 1008919578308886580) (lf 1712265) (lf 1712265)) (node (lf 16175112365) (lf 7453223273088327909388) (lf 16175112365) (lf 16175112365))) (node (node (lf 82209907429036952849072140) (lf 3260777) (lf 9003002015344788996178) (lf 82209907429036952849072140)) (node (lf 26941189349415) (lf 123154966675472) (lf 26941189349415) (lf 26941189349415)) (node (lf 16174948497) (lf 123159664312404) (lf 16174948497) (lf 16174948497)) (node (lf 112434676543674628493180980) (lf 7231862348601457147924) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7896026202252887867526) (lf 1080971123154092056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99517816152213) (lf 783712102170083356) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675210) (lf 90166329212964) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 747687702123823140) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 872488965) (lf 3490073) (lf 1044928579018129450) (lf 872488965)) (node (lf 1319067) (lf 981891933365026870) (lf 1319067) (lf 1319067)) (node (lf 17181376672) (lf 810742496564248620) (lf 17181376672) (lf 17181376672)) (node (lf 1892455) (lf 1098999263142862940) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3293511) (lf 1044942872669356092) (lf 13624270987)) (node (lf 8486322024707295297670) (lf 684626313834856464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 963870381587464246) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194319) (lf 7674611223571009454092) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 92369177968664) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 981902380672499858) (lf 1080987070501879898) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 9002776801278559600660) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393367) (lf 963877533110681628) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855638) (lf 963856087936237596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492372788973043788) (lf 909820589593149482) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 141304224719069) (lf 801730897652367396) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 891820483057057840) (lf 13221601413)) (node (lf 15100813469) (lf 113262784528460) (lf 15100813469) (lf 15100813469)) (node (lf 11953940565910645915652) (lf 123156845723692) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642343) (lf 738665109706276872) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293082253) (lf 3342673) (lf 9002902928456405270596) (lf 95118293082253)) (node (lf 1400875) (lf 1116985076229275664) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 1135030263882940474) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175145169) (lf 9002839847275296391180) (lf 16175145169) (lf 16175145169))) (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (node (lf 133603213598867) (lf 1008906382290108440) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104422856248573974) (lf 1044909887320743944) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528306077753) (lf 828743699323617300) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107127819) (lf 117660831776854) (lf 6107127819) (lf 6107127819)) (node (lf 1405154423445291032) (lf 94569274900524) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1843423) (lf 882803389875388466) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 7748515306650433257508) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208351879) (lf 3244337) (lf 1044949469739221040) (lf 11208351879)) (node (lf 10773348927599370608674) (lf 117658683621460) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8486466157489704943750) (lf 1008919577906233390) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 6272559594774731063308) (lf 1925227) (lf 1925227))) (node (node (lf 13892722831) (lf 3391835) (lf 9002947965552190685254) (lf 13892722831)) (node (lf 26941055131685) (lf 810727103401459728) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434573) (lf 123159932780620) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315731) (lf 7674755338759085572108) (lf 16846315731) (lf 16846315731))) (node (node (lf 810733705035423890) (lf 1080953530431176720) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 64324987412501) (lf 9150666008041444212760) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843353) (lf 1044912086343999500) (lf 1843353) (lf 1843353)) (node (lf 141303956185273) (lf 7674737328758622568468) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537319477269) (lf 123156846370860) (lf 33537319477269) (lf 33537319477269)) (node (lf 1531963) (lf 100066833104950) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 120952655151164) (lf 1892581) (lf 1892581)) (node (lf 2105585) (lf 9003001990056021557284) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1335429) (lf 3408145) (lf 9002956955159259398182) (lf 1335429)) (node (lf 990879889489084556) (lf 107214463926324) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570810925) (lf 136354475606136) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564517) (lf 1098989367538212938) (lf 7852564517) (lf 7852564517))) (node (node (lf 11342651529) (lf 3350935) (lf 936849882932019256) (lf 11342651529)) (node (lf 10847144912192639614982) (lf 136354475827320) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 1135006070466052148) (lf 1663051) (lf 1663051)) (node (lf 1135039063198040236) (lf 8560027917512914272268) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 114908697043081) (lf 3375473) (lf 114908697043081) (lf 114908697043081)) (node (lf 131403384938639) (lf 1008923973939544080) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033618231379) (lf 123159932780628) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 9002749779680795328532) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 18143619751945) (lf 774704900767768604) (lf 18143619751945) (lf 18143619751945)) (node (lf 134702591025317) (lf 7600869292068403839004) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956382669815962) (lf 891802892548751396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084797) (lf 765702100633337892) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 9003001993354556440618) (lf 1409392645)) (node (lf 1269911) (lf 1116999922186387510) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 1008906383632285740) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 6272523563778688778248) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3244363) (lf 936859778536783932) (lf 1155085)) (node (lf 101716168335497) (lf 6346382602065745772560) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388921869) (lf 1080987068085960758) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 76969840869388) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 32439284441139) (lf 774702703892070424) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045651) (lf 1135039062526099568) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 891794094777827348) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715094446217) (lf 123155771842588) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669479) (lf 7896134290838605381660) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977949) (lf 1044928579018416170) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056887) (lf 828752495416639524) (lf 1056887) (lf 1056887)))) (node (node (node (lf 7231862348606289805445) (lf 3326245) (lf 990899676335603760) (lf 7231862348606289805445)) (node (lf 15100813457) (lf 15033720908) (lf 15100813457) (lf 15100813457)) (node (lf 12027736550504854511682) (lf 1080987067414872108) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1621361844068098150) (lf 936823494652854280) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 774698310208405636) (lf 3277139) (lf 9002920942854914785348) (lf 774698310208405636)) (node (lf 90068884532266470469812234) (lf 774698305845559312) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912858267791) (lf 123159127375948) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986913395) (lf 936825693676208140) (lf 7986913395) (lf 7986913395))) (node (node (lf 83418980840614172431630340) (lf 15033720899) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8929061900174174208146) (lf 123155503480856) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16577650887) (lf 747674510333100044) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710125199416) (lf 891794094777925652) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537361547) (lf 138551552704636) (lf 10537361547) (lf 10537361547)) (node (lf 12416639129) (lf 1080958479844114476) (lf 12416639129) (lf 12416639129)) (node (lf 15101305041) (lf 1098976173398679602) (lf 15101305041) (lf 15101305041)) (node (lf 2105473) (lf 7674737337554715590692) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7305658333200028598407) (lf 3227955) (lf 1098999263142838320) (lf 7305658333200028598407)) (node (lf 99517413531813) (lf 136352529055828) (lf 99517413531813) (lf 99517413531813)) (node (lf 13356277897) (lf 1117015864568119342) (lf 13356277897) (lf 13356277897)) (node (lf 2056427) (lf 7674512144379207122956) (lf 2056427) (lf 2056427))) (node (node (lf 13892706439) (lf 3244381) (lf 7748569370736682729546) (lf 13892706439)) (node (lf 24741897609229) (lf 8855256889685120040976) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513271052884099148) (lf 1135043453861691468) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 2007157) (lf 7748569336651822268428) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 107213659242520) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 92369446338588) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278219) (lf 81370236190740) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 8117477200926966628372) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569869) (lf 819750800632234030) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 123157785935930) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 909834883244310596) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 891803990382477350) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 3522833) (lf 990885382684278826) (lf 1597575)) (node (lf 270359) (lf 981891933230809140) (lf 270359) (lf 270359)) (node (lf 516155) (lf 783720898263105580) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 1098992666072973375) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033271307) (lf 3227973) (lf 7674755362948341383224) (lf 5033271307)) (node (lf 100616656707719) (lf 1135039060579942512) (lf 100616656707719) (lf 100616656707719)) (node (lf 99740291233317385855918146) (lf 1080987067951743028) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 138554573095084) (lf 7231871351402665394188) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 936836693155233932) (lf 3506545) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 130853629116558) (lf 1117015862554853392) (lf 130853629116558) (lf 130853629116558)) (node (lf 102158438002440724053245970) (lf 138553498501204) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 7674593213570546450452) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10330428900450345598996) (lf 810737553593761820) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1098979476296319140) (lf 8855247889082935050268) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 51133398294557) (lf 990882084351082532) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025499227619388) (lf 90163980402724) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 1098976173398310960) (lf 4630683653)) (node (lf 999887088542466190) (lf 963877535123947578) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1663171) (lf 123156845658156) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 8117197971152999383048) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 3440975) (lf 990906273405468732) (lf 42334217805837)) (node (lf 128105521160357) (lf 9150287701274697891856) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132727140421) (lf 123157785182266) (lf 51132727140421) (lf 51132727140421)) (node (lf 1974385) (lf 990868890009862156) (lf 1974385) (lf 1974385))) (node (node (lf 14161436819) (lf 3391869) (lf 14161436819) (lf 14161436819)) (node (lf 92487031319405306755432466) (lf 9150359763266782461976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158293) (lf 738665112055087112) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 990873288056373268) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416458905) (lf 1116999920441557020) (lf 12416458905) (lf 12416458905)) (node (lf 1107986675685277846) (lf 1008923974744850460) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123160135155868) (lf 108858027065392) (lf 123160135155868) (lf 123160135155868)) (node (lf 974943) (lf 891802890870947876) (lf 974943) (lf 974943)))) (node (node (node (lf 2617319431) (lf 3260711) (lf 1044943972181000240) (lf 2617319431)) (node (lf 319523) (lf 138551552344140) (lf 319523) (lf 319523)) (node (lf 98531217821735768159698950) (lf 810743595539005486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175145189) (lf 1098953083654209544) (lf 16175145189) (lf 16175145189))) (node (node (lf 1171471) (lf 3424597) (lf 9002947964452679057476) (lf 1171471)) (node (lf 102815948431499) (lf 9150359758868735950864) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717199) (lf 119852807913548) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255332403) (lf 1098955282677465100) (lf 8255332403) (lf 8255332403))) (node (node (lf 99516071190675) (lf 774698305241579536) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579237) (lf 123155503546392) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 828739303625916428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 990873288056471572) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698111123) (lf 819749701120606252) (lf 14698111123) (lf 14698111123)) (node (lf 12416622745) (lf 123156980629550) (lf 12416622745) (lf 12416622745)) (node (lf 15101206689) (lf 990893079467360312) (lf 15101206689) (lf 15101206689)) (node (lf 17249050873) (lf 9002920925262728740900) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1188959098322862084) (lf 3424565) (lf 9002839868166017318962) (lf 1188959098322862084)) (node (lf 99517413499013) (lf 123159665205334) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630345) (lf 8855256909476329340980) (lf 1630345) (lf 1630345)) (node (lf 16040943787) (lf 6125057699778824273932) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854093) (lf 3162467) (lf 8117513259410799607882) (lf 26939175854093)) (node (lf 33538393350157) (lf 8855274904083629555728) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101206735) (lf 1008923978100293710) (lf 15101206735) (lf 15101206735)) (node (lf 68727597867093) (lf 8117513225325939146764) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893331) (lf 89620398833688) (lf 10268893331) (lf 10268893331)) (node (lf 64325524299813) (lf 6641602571436743295004) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357895706) (lf 882786897200971796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114248065300118170422165562) (lf 9002947938064399990804) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 85837127663780156267462668) (lf 95668451049518) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 102816283967642) (lf 131952670539852) (lf 102816283967642) (lf 102816283967642)) (node (lf 1990891) (lf 1044942872669577284) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 8117369124431514189862) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p34023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17442c845958ba216522f0c43f2251173e2e785e0a41310f491652078c4e48228f8c44123e1476e13491da8c13182490351a38c56468a8e2c2652389493e12691b2a2ef09ac8bb513580a644d2926c4830245492e35886d2905b24c44165249854e0ab4321831ca48f0c6407a80ed0131210e421822ca48b00fc2275243a37e113a920c88511d323f447448839262220a91fc251024148f60ec8210a4771c3491cc44f1146249a80bc129241d3c7678e9016a46f094c21652358422076c2de52338c4a114a918c6870d1a182a917c1e3228d0c5e3ea8317047d48b603a864908dd48ae13587870f020d62914c0f501e200aa227c433089d44960c183bea0173cfc82481f11d7d3c860f091248a6311042984f1d9e3a3c842a3900a9e3b14fc29d8f1ca44f03b48a5522584ca011c8f985ef01b9488e29f90e0a1c7151c29f90e2907f226441f522183a21df428b857ca43f09440e1521d8f0e100290dc6ad0d56182a90cc183077524be498892ea42f033c10c52158c7e19b2909c06b008a02628dec62d237948467c490e90a7a443a907c433007e055c8df844e8a631bcc29850179e4a405c29e900ea1873d8c861853d2161483682d8f430a7a41d2298c13f0a61482e21f86850c154826026830901b93a8e7918ea303e24012903c5fd003e0ab2902c04700d60262901c5690a5921a644b8868a403015422951ff826a14ca8fec019003e02628fdd1ef23e547e6022816d23ef007404c51f583c210128f9c06b055947c62e885d30a5947be32386430fa90cf6131833ca3db09240e151eb888204d429851e98f0e100a8bec7e122f910ae3f2842aa3cf110429851e58c6a018432a808123c72444405c8fb1015433e86790d70992437a8f0c2530855477e3c38404a3bb076410b51db8d0a02d417451d98fb21c043d051d7849a109a8eac6110ca9474e18d91d18d721ad4305444b8866112a16bc261013a0b5a8e7c611089d473613282b1077e0aba8e5c4c3098212dc86a51c980a205aa8e3c26101460b5a451c8fb1145471631680550511470e3158720904b23ec4124283809a0a0a145c04d0515470621984c503e6456c8b891bf914a209e44b8826a37b015406e512f8c9244ba8ddc61b0c7e4642273c5cf0a0e03bc27351b98fe245e28dbc7f104b210b28dac0ed023d46ce3f2842ca363095421651a384ca0e6c8d151af8982041458151ada3221f7c3ea51ab84ae0a1a8d4c75f0ede1f528d3c0a305a921ce49b8872a34b09941ca91a380a20a228d0c25101de04721d7c421075d467e402889ca33b188406e519b806a1132038c43d00e203e42375199876644ba8cbc04d01b946560ed81d70959464e2e9869b0056075411f4837928220da8c8c7830f02182a8c7c255050f03b409040dd84ca0a1a06cc0d900260372155c2670555463605584aea25f099c897518b8fd60f6421751898c3a1dac3365187887a0954090807101de11ba091c255024545062ea80f92281461605584b0a307186c33c8698a3030954090517f809644e4015517d8d561f528bdc5d10f221f528bcc259085d45de379813f06a945d6076917384aa046a10dc6e30c161cdc3924219843208bc10d517186de151c0948158a2df184c139516d8c72019422e516b84e245a603f9167909e201649c8804a2cb0974426889b121209cc22787050ca9458e3c387d4a2c31fd444d515f85de09c28aec25d06fe0bd413a47fb8ff6249438741b18e8a06341df41a78362069c11f515b8c2a00fc2a38450a2b31b3436487d4a2af1bc43c88356a2ab14fc0958158a2a7185c1c18274a2a30564411c8530ec7245441147598eb21d8c3ea514f905e23f4499514d846608c418f87d10781452e358831ea29310840bc873107621d54440894b1255451e3c2859282eb1884142416f82ea00540b751458152034a0d9c43f228906a60d481b302d506a689c823f035205aa8a2c685016a12ba8a1c78f080144e6098812f047d216689c8858a2831aec273513f8baa1aec275512b84d60e4c89548638baa139a3ffc7ff10c544f643088af91f622ba459c4831d15229e49b88b28feb1fd44534007800e000431b8294a26f001c0028369226d44ee4539139926e242289ac43b2269219649b886491af1fec46b40098012000431a845a921719543fbc7f7121544de1f886dd067d21e63fd887891531fdc454485b9272216a89ac62908a521de49b885890cf21dc494886690370994145469f923a206a34dc187031600aa0c2c69f0be21a6a0c0c189030a00aa0bfc18102fe00aa899c78503b6164a898c61b0da544be03a82aca25b0934216491b911a252c49e48019002246c3634729871604cc1aa47238e5217cc391512b82661ba41aa512983ae076c258511fa23e44a483e8369214944a61ba835d2121447e841909706c64302138c25d04e141fe13385fb069a0aba7d6cfad223e41fa893cec31d120db476f511fa23e3f241af9086a24b1f1416f84049f5b3eb41ba835d06e23ed2891ca550a2e294a890c7c503b2100a88fc36306f23eba88ec441087e10ec85890bd2186431c25c857714a941fe88e8fada0fe0da41bf8faca0ff3eec1b2907ea23b3edc83d836d2131446e3e5911980de01cc11f5117809e114a88ac04b02e5390e88a8e43005e00cc7364e43a22a390c01c8e32a22b00c401b803d1c69) (ReplayFast.packedGroup 6 0x4c3641f87a0a617107c44687fd07ee05dc19a83bea613225c448530784721652982c7f711fd4c0e14c831f04760f02910c0f924414c06061881311494bfe3fb889ca557093c95552fd8fe2173a97dc0b505cd4be60279232a38301148e0802aa5ef118427152f5a3820262979c23902414bc623284e4a5df17440ed823ea5db4b5c97352eb81d2047a974c5f10bfe1c92973d2df03094b8616f92e0a5cb011c313881aa55f1194274527da536113a936c7e324d90b6693e82d9085a08bc11992aea5c708cc21652e1869600aa96fc7ef23614b76065919287f307241fc52db83aa075c01552d983ba08fa1fcc41307f14b5e12a91b2a5ab076c10b48458d3e211248bc8ef11791b1e48b86c6a5a707648ef52d19d7e3ae425c8ebaa59f0ad48d152cd8e7a1f52965c49925931aa426752c78f16100c962c6ed0fa94b0e12692c18fde10b295fd24f03094af6028881aa577195495cc7f7109d32868db8ca0a56f4adc26284bd20a14ade82b84bb20cd4ad63c78404a567038c352881ea5631f9491b527d85b21f143e48405047249f2957d27d0f9e1012956c1c907f31dec1fc52ab8fda173a954c67b05c94a9e17e8eaea54b1fbc36952a382c6057401552a18fe24a3a94fc319063e1ad4174529d834620664168818a537215c45252998efa12642bf529781ce134294ac7910b2d4a4e35892918cd21b4a947c25307ce10ba946c095231d4a2e347860aa5130334063802aa50f17142ca52859d223abc1778ebca507012c06a527f8f1649fa940c0eb024149fe0ee834f080d49f616c831ca4f702548d55279907220b40cf5277906e210a93ac7a3107f20fc4a35273812a048a938c4630c1549be03582aa890303bc27486d309020482936c24f0b76173a935c627050949a60ed8594a4cf1de42bf526588fe04828d0c0932341498e0f287910b29498623084e4a4bf05240fd525d81da0c7292dc04705114966076923aa4af415c2608ebea4ab02ac06d52538f0a1652924c1ab047d15f60e587790a2e15f291dc6b10639488635d831ca407235c45051fb8ef215f28e7c4bb1f994736126842ea383019c034823e801f003c42351bb8c3619b2490c22d1205207e08786c7103e24828d3c0d32337006c04c517d8c2a48ea8b8c61b242945be35786d2a2cb14ec79a515f81e20c628aec6b10635454e09f86f306ad452630a916492a711049014951a39a0aaa4a7c2672491253613391fa929700cc8b54949879645224a0c5c9244124fe01a91ce8f071e0c8be4453887e114a49dc267237524e6219919a926f00fc8e049318ce6469a494c7ed22f1247601e915291fb185c8ae48fb84ba45ba479c03f22e12266309915e85ab098416a44a5886e129222bc43508ad117621a845c876310841d8429784be0a5a149c25f05250a5612f8294894710dc25143ad88420eb21fac41f07e909ce12e827284df0974137427584ba09d219fc263067d0cee131833a889b10cc226444988661122228c43308a1147e21c851e88b310d422c445b886a116a22fc43508bd146e21c851a8a4710e4291451d887214722bdc5c90af515fe2e4857e899f1734267484191322102449c8991125221e44c888690632264418481f9132207a116c8fd045920f647e883c918723f4461489791fa23ca40ec8fd103920be47e882e912b225c44a4871912e21c242bc89710ad204e44b8812901b225c406487b912e21ea007c8fb001d233647d88cc902323ec40848d991f62362460c91d1181237e49888de90ff24c443f48e592622392492c941127d23be4a088ee91bb250446e488f9282223a480c94b12011ff64a587fc91db252c47648bb929622ea446c94b111922064a58880922b245449248f9922a23e2445c91511151dfe494877e83a724a40e948f7925223da465c929119522de49488b690df24a443748c992722322444c939111121b649c886c909724dc42547f3926e1fca468c93711a11f0e4a787c2920f254c3e14905929a1f0a481c9510f8524064a487c28eff24ec3bf45ed920617b247fc9010bd9212e47f85ec9093241c2f64847920a17b2116c84904592116423822c9083212c1164833908a08b23fec8410459074e41981d2801f1ff400747f98ff2003a3f9c7f3001d4946029912887ef107c1fb43f9883e0fe22bec5c90af915362e5854c8a9f172c2a744d18b9a1342250c4370941127e21b849e8a4310e42905233887648ca917c5d1245d48961599224a28f17448a35205856648128f9c26723e5445e21d9116a40310ec900520b84d2482a8ffc44123fd47861ef91e0a33319248cc428b84ca0a2a141c2650505471e33991c6a36b09548da5195887e46528c2c43f2309456e219915aa2af09ac8ab417584ca05d28c6c43f231945b621a916ca26716e4899428984ca0a22142c265050913ae2ea84ea85c709a417142e784d20b9a172c26905c948b621f91168b1f17442c751298876114a256c43f095912ae21f84aa8e5309ac39444e58baa1392271c5d509c513a62ea84e88a5b110429642ad84ce0ab2154c26705510abe13382ae85d309a4174435184d60d421aac26b06a914be220852e854f099c153455f8ba6157a1acc26b06b10d4e135835286af09ac1ab42eb84d20baa237c43d08dd12be21f84ae896310fc2584533888214ca2cbc5d10b2d164e2e885928b23)) (q (ReplayFast.packedGroup 6 0x4cc1ab54b780a648caa5ac8a711361132a59c67b0d2d52c6309803904e952be2bb9444a95b1ba4099839306ad52ae182940ea9530af492d54578c32515aa53c04710355296032863908b54f662f993d88ff71fec450540d8bde5032a51c615241d5286228929b28ad527e374835682a704ac9218152a93b1314228549b96da2d2c3808b6aa9332ca45b385a516d9503e028940ea92f0c3c14a47cb8f9608d421651c9826647228f8c6e723e15256313925aa9270e0c13954918c4e4af2a47c67909554b463c881e508094ade95b92d0a91b094c1f5842ea917099c13282c6a913140427451638fc2458aa43d2ff0ca5521609c91e6a907019414a5481920a223c1fb547f890e0b32a3ec37f060209d28aac38103e24552a3dc7850b1d51e62bb8cdea8ef19ec34c54758e82182aa39c61304e151c633c84aea8df1a14258546da57209c2a35c07b018151a63c287d4a8cf16f40ed85c4a8cb16f42e2946383b6165aa30c63500c2116aa2fc3b30559517631b9332a8b718d432a545987660d529aac74526a9515e02082749c7b00e40198e3ca8ab04b41b2833f288e09d299cc39326710cbe14a832f10de2172a29c04b02e6008406d545190b6213aa27c58123fd513619f88f308261c3aa25c02101ad512630b86dd04e60cf4a23c8731099511609686e10a414f469e88902a8871ecc3118726a88319e434e543f8eda1c92a1ec76d0e4548e691c870ea87717fc38f54398ffe2292a1bc5eb067950d643b8294a867066490754318036035aa17c015004203529c0c05f270150b6187832aa857017c040470d8e9e1c32a14c6352849509e42088eb26e150963608652a84718d432954218dce479a9f2d3e504e5507e2eb8214a83b010493e8270a83700d4227919f00fd506630a8379282f01049f55415861619ec1754847915e211aa09c035114a227440687f701020f2c8ea5411805e4fcaa07c62b0736206aa06c5f90d39502e40593f89067220c41954098bf21a52460c8c111cd501e311871f0bfe1a52a02c13306b1500e0bd813d2803453c0cf53ff8cf246329fec6230f661c7a9fdc5810a59405e2a39016a74b01049d28272a7f3018404053f78e9e32829fac03d03324e029f9c10300fd4fc62ff8720a7df1b9c8f553ed802200740b853a5909e1fdc9d253eba4fa09ca9f4c061033202029f3c09d01854f9642a88a308994f8e34280b505d54c169828654a7c34ae432953df8ce6128a9eec2b123494f6e8f393d9802a44a29ebc8d711594f5630992bb11f54f4e8b38080a7a31734073822ca79f236442a53cd8c9201d415753ab807a0ddc0cc93aaa79719e48c253c98036035230fc61f24a14f1e93e8274a78b18d422b53c38b0246129e0c547089d4efe3149116a77b2214417819ea7771b9c38f53b9827e1bcc1ac53b78cf21a529dac62706120a2a9d9c5d70b894ec637393af8c3a1c9288ac20f22294eb63d98722a757055c41188faa75318d422ec06108b94e9e01e8157104609ca9d2c63523a94e8e2a891eaa7431b84096851ea73f04d40b852418c52153a399c91510a5153e024912887631ccc0be83b12482153a9cec6e723fd4e6e023862b05114e6603582a6a72f107c3bd8900a72b4a6c138539384d2099c18d45298a52157a9c8c5170932166c87f52c58de24b129c7c77b0f454e367a890a507063ee29c5c0bb048a07f29c4c7ed04ae14442e75387863a0c7c16e829d0c154b2607392c8a4e3129c938538584a6109a9c1c0330c2e0de49c0c08122ce09ca9bfc05f006a02048cf844aa6fb07943c88592a6f703a4075802a811b0234043802aa6f307243bd83f6a5fb096497e53778e860f0a1d8c73302fa0ec29bac25526cb0fa49b253738f9244b2956c41b05a24ab29b8c17b0e5e15329b6c25526a64d7405b92d725da033c16c91b7085a109c3eb83df18324db4598536f8b5a49d29b6cb7b17ee090c93a85ad17f94dae19a86f707494da612a8426a6cf186422753658fd610ba93ac41324e94d8e96b8184868706040158343077d4d861a38402a2ff02a4134917ea6bf02a406d535d84aa0f74213535b8b4a167c68f5359891a0b329abc3cb02f21cc41d85355831a157a09ec72f0ea104e609e8139047d4d4e8ba848f23694d46008801b01b54d3e1ea8928a69b2c7c2788d08a697076411f53498b6e173a957c0f70d5e4aba9a3c1d908091e3e3e2878b0f1e44c430553458d7603e427453439f3e3adc17b901aa63f05f498f5341871e4af299fc0a9267b19ec173533b83b247a299cc6e90e494cde2dd824f23b9211612287db01764aca363c9010d8d20e60be8733045a22141d74101908a043a07fc1c9083e091408081f901fe040c419882d0339040641c8835105a1ff4080819ca66b188c390533380be0a5a990c6bb26414cc623c84eaa65f051c12181faa65b20bc442532ba4f20802989d31303f54ca65e385ad19e5455e3e69157077d397e8268edf0206397a443c17d110d241e0998350910f172c20f8733066e0ebc4438906a64f0c7c14d82a307d94c96914831ea647110421f8590a64303e418f531f8e660eba98ec01d02d54c6e383814f1f11231642088c4903320640ce53198f8a1f242ca93178472218a981c3d5085e1f1c3e49302a62b20fc0fe5313907a224293ac1c90ef649d40fe5311837605ba987c6110899) (q (ReplayFast.packedGroup 6 0x568a36fc3c5085117b61ee842887e731ec1f9959b2b410fce1f98c9f07e61aec63d8b1d1a0e4dcc2f684f119e117b61f98c7b163a1aec62b8bc5082a02e406c85131dad0fce63d83f315e20ca461943f38d761f2421686230c365694ace95a718f606443068241049a0fcc1948af9157a2c7c57a81470fba05e40cf95970e6205e455e81470c4e067c414882f110224cca8c875106da03642898b03017e3a421f9c6a118b230dc4f889ed18962b6c5c4814701ca13cc2e6873102f210841e687dd033e24640a588290c9e220445d87fd1202546426783f303961b7c2f64bf182f205ec5f855a798f61f24ad38b232b530f5421455a1ab42315aad3c61b0c4e569cad28c14ab4f0f5414c82c6ab4b31ecad1cacb06522f52a85d50b1fce3c441b78fb0a99b01849d494cd00fd1eee3cf87bb0ea1568658e832318e9567e1218147033d56763e487d107d21dd2574c32506522ba2acdd59b06520c9c611559b95ca0c9456d55998e0a4842acbc6c12ab320bc4999558ab2b12e47725593866a47a2ac8c1792a31563e2ca858f03be479aac6cf2f05de3c5a48cc7dd1231562e2da8594ab1318d49ea445180821142ac3c06123c6508aac2c73107961d52ac1c0ef0a0648faac0c4610d7955fe0f281dd0a6555f6019953100c245a28a7c1a3229e1d42abdc27110a221bc1965579831a0f02a41d24f0e454e563988179029531fe0208c7e997b18e4a414c7fa72a54ba63dc7c92361087663d81ff83fe08741004c7b8e021f6c5e5c83d128a1e9210fc03d04e106968db8c568343069410f81a096df15bc5ea4b5181762f3a5a6c701028e3d8a591cac317962f5a038d20900e20c6257ccaad06522d32575cc7b06462c8a556caf915d62aac1e48aac95d70f2c1e68aea95f32be465083c715652d365a88ca118fe0f2c5a64b5196de0f341e48b5096df32f41e38b6eaacf01cc1564be18156035a561cbe106520c94561485980ea0aaa3fcc0f12acd074e31b829510b2194a0a5c7010fb203942e682470ea224cc495882f118608b49cb8901033e068c267812701421de40a3814b00f6074c3fc4be1959a0c8c5f048878ef6221aabbc3372a3155d67b58f871f1555ce3ec87010ea124863988179124155c60358069078555bea1c9532aadb230c499556b90c222bc8b64bcb95820c9c5e555698212506aab3c0a9063107e60cf822303f1559631b8652aac704cc1aa5561a27205aaaafc23b0235478e8f1807e8eff095421745ed8ce21dfc2f6555d8a060482995c2432655556e08194d2970f05345c355598e621d528cfc03500fe467c49c49198d861d544978918aaaf1f24214555581da554e1258120aaa302a496b80d6aa9f0c3ca69554d8152035aa29c20f28a5552e1178239023555268db8512a9a700d402f829529a601faaa3c1172a8b010c06b554384960842003c6370ca6242448888771146001c22655418dba04a419f553fa90e1132a9ec389080554ee125811aaa7304a4a775537a36e2f52a9ac22f08595216480892b0ea145262199148a8ab1b84a2a54338c2250ca8f8d1f129094e1e8e893869073172c41c478f8f9e1e3a993c0f5264d4ace19392b28e1b183c38645b38a6a16ca9f5c04127d551261b69448a74b18449d253f586ee4fd2422c4f510894c6e2d5931aaa1b18eca8654a18c325282a73c03d29cd54ce3089244a2ab00dc8aa549d80765272965c0e725954a660e892988afb167c2be552f8c3254ba14fc189053d54c60199472a9131abca444e3d808238f2294c73d0a51468628191a0a6f3104c9bc5349849e4d2249fc433127d24c61308930923b097448e5513808e544a99fc307267d4abe28092aea2671f948f045d18ba244caa97c041089954b61178239023d40ae17d82ef205554ae3088938aa53013c92a55278b0212c2a35c437013e51ac3f95525a27205caa91c045037205c2a90c6112a3f0104139551d8c7618f43ea551b8dd20e3439255198e620ebaa8bc0a9014a0c72a8ac021002a046410680d4aa270b048ce551183b6164aa87c7d10f9e1bd490d550d8cea186c305429f853e0f027c3c5410a8e3e1aa85d50b06d60e0c848550b9efe0db47a4550987160852a57d2c506ad17562ea80ef047d261e133843d0c9246424c2c985130e182a2d9c4b90aee52bc2d988f711a9541e2e58d2aaa0b091c58f550398ee038c58f55018a2e167c7c054ff866e0e12a7ecf7d1fc60e0c88654fb8d66182aa7cc6e90e3d53de05985890961528602094a0a9eb02a4174548d8fd65232a79c2570a22047a9ecd3d90a5d53c63fa884b09365182a77c6dd067953b618380d6a9d70e341aa54e98dd21c828a8c03d22a209caa73c37704e553962778c02a87f18ac1cb943ea9c722bc42a53e980624fa2a70c13302e5537e3098377275600349fa54dd87661ca2a6dc613284a4ae413954d985664e6aa6bc2b123894fae2f193ea8e671ccc13954d58c560e4492d54d390ee200aa68c5ff0be61a72a67c0a905cd533640688b0a8f314d425c9478a9970ecc1a954258c265092a64c909298f1fd48b652ff86aa101a8ead2ff23a9531602f894aa9630c041bf94b0a98704cc0b554c18072184c17e8270a40318b490054bf89925292a5ec04523ee05c214ac63700be0a52a5dc67b05d1510e3748393288510e621c853b127d231646284cea973) (ReplayFast.packedGroup 6 0x17ec2ff86bc907f173494c877d17b907ee0fd883f23b10cce8db8332986f05e4398833898471f3c3e487b497a3465c06e804702452cf60f082e6866731ec19943af8476047a199c33318b103fe20580fe86671f2456d8bd508521f2489683d5186e1cc459e83dd18660f145c28c570d5e312c2e686b51846038c21182471712051c59e81790f9e1f24216822f17a222043fe8333075d30f63e495350d561f3c201840504d60d241738025243521b62d5886c866707241994c39833e4cb4a8c4c2f82920ce2613d559033d3096025816a984319d434b4c1f84ce09ac1de4be5a72e1dec2098be3927a1e825eec8ef12092f2e31d866c972716ac5c7d379082607249894b8598f62e125c6c6750d312e2e35b94fa970b46dc35a959a97030d242014b7f8fb21bfc3a84b71878a46e2570c18d15c24d5259fc019004a036a59cc25926c92cb6286927a95f30534382833895c31bcc1e14ad9809605b256ac47902452b4e3e487d107ca1c4c3ba4abf84d61104379860a956f1f24559c3e908512a9e1ea930305324532199c335066527c624682c893cf279c4f4860a868b0d141df47b788f249921a6c34d08051d5e927816e8ea71d5c3db87528d6b1ac435a899b80f61a624cbc0fb047d257e3828701181501ee3e4923700f5257667b87051919245e94c8917259524a62cb82370abd21b63d0883f03f51eee3dd8c7310331c1c65047bb8e021bfc63047a58b4e1c1c3d24661892e165a32fc7010f750fce09591508667100c61c407b87e64b7c03d407d8b7249a203dc3f30cbe01ec03e868d103246dc35787c90cc20ccc424c5ed15e119869a68b0486672b6c9618b03157a105459087d90e020cb4558407da36e01f403d865f2b2e2bc203ec07d07e6197c40c807b06662c7c9618ab306b62c1406c8abf017e051c5b84333a36e0cca19cd4010ea10cb605f814706590cce03d8ab107e64b0c03e807b07e62c0c55e80bf028e19843468b2080fb0fcc32f881900fa01ec35f87c9066621c456f83390bda2b4a19ccad70d5e2b644ae895f154e18341e68adb269e2b540bc8731067220a44958849249e55cc5704849954e0f34acf8ab6867305e41e6888111764d5ca8c92c905220ce424d884880fb01ec1f991b70d622b9203dc65f0f9217b403d832307e601f435886af236e0eb663684f118dd01f603d832307e61ac403e81c7a36e2d1203ec07b0646197c1f986b1075a071c650807d18c5071e96186b101b221b40e3814716e21ac440c8c76875b01ec19183f30d620eb48db8c62875b0fcc961807b06460fcc35880d9075a21b605e80b9171d0eb61f986b10d1a0eb48db8b90875b051c1d6866116e231e2330c4150fb21c0419643ad96e231b2196c5ad179607fa0e3c6b110322e4a03dc65f0f9217b419683f30cbe1984357807b0212041c311959d038e21b41d68b3909e22cda436cc2d09e230aa1d6c3f30d1a189431386230d5e18341d683f5a58603620e3c1c709e231321d6c3cd075a1c043828c50875b390474c8eeb1d9e0adc63f8ea509660c3c77a81b31d69052e440814a80f701ec8db8b3c80f70fcc961807a829722341d6830f07e901ee32f832d01b2108c1f986af0d4201ec5bf8997170a266c40c8b8b079a2e249a78b810d1a05e4398814b1719206633086232b3901ee1f9807b186630ac05d8af916e101ee330814700f6071c05d8b7118b256740b788190e2e316a40cc7950b5a21b20e3cc3f188601f61f4892880f7051c12380e30d5e0f345968b3f01762dc462589ed186e05e403d8819021901ee12380e300fa01ec0e349ed8f9256a20e3c9ed13e20f340a3860d0d4205e40e38bd19052067a0e3c73102f217341e68423110222ec3fe9357075e4b2426880a1038e18e419c849b001d2dc6285816f1ced2cfe3468c44965b0f340a3824708321f64380940315a202ec2d68bcb04012b4661f8561187921b62e28e7a865b197c1f986bf065a21b442787c90bda1abc3588c21183e13c460e86610d62183431186270c4a1a34365959d184e30943808fe721be01041384acf831a0f0a32fc3f30cbe1abc35886bf0c1a17bc31386250d1a1b2c5968acf2586036459f8ad116e246dc5654b7186462f745ed8b7309e202f420d8ed6967f0d6c5608bd1179e13c45e78ac101b22dc405d8ee51d423a4477d863727c2515a567c3f30d6254dc5678b3b958a0c8c5ec4acfaa6e0fcc35886cb0d1a189c31186af16761ac459f8323159e15b45654b3f97c615b45ef4b3b95a24b0c38080d916762a9455a814702de2e1a59dc32316e62f745ed80b909e23bf2568cbe506462b42596d26f10b21252595c0932b050fce1f98b258f9248da1f9c3f3164a46dc5b44b258f922c948f08b2507e61f2459d877f26da0f74595832516592cee59283f30f9217b4595832915492c963e491b116492cd60be854c964b2c941948c2f0f924a3c1f98b33a36e2ac2592c7c923621f24617928f07e6188c30d959d167e2cd431286270c1a2a9c1938b330d762ce42798b3d257e2c940b78b3b0e0a053c7bf8f171eda175c63f85a91f1130be3e491b1185d1fe63fc929e985f0fcc3e48c2f065248dc5524c2f87e61f2491b8b2a87e746dc1f94b879e2e0bf473e4af995f22e1c5bf4af9828e052461743f395f20fcc3e485ed1829565e1ee955695f30fcc63d87c90bda)))) (q (q (ReplayFast.packedGroup 6 0xf343578bb9136626dc350842907aa4e545d2410d9076039c63d863b043a1f2496595a90f92010c06a80a701521abc355918d0d2204340a387cf016e17b4100942f184a4f245c986cb250e170468c8f7d1e463cb418783aca5971f240738c7b279218ec21483d517260c241644d198f9e16642ca8c77a6b63464677483d8832333a40ac231085904363e780b70f9217b410082432792318c6478c8901c613c441e80790086043406a8815014e22ec9659287193520f63e495a90f9217b465187d90f9e1a8463e8b9302f20b249e883032a6a1012100c24315e22c8458181470fb21c0420c85ad03f6080458d883d250e25140f287a10ef62bf241dc0e718f6087434887c90bda32845e39505028e1f24ad48c7b2a0602dc10e86af19e64d3458f9329178e1f2407385ed194234e420c820110761a7c086807918ee342441a88bb259634c49e4863b29fe2e4c9688303059134662d685a30b523462995c7d924e93a962cd883e999713c4683421d8f924a3c3e4912d043932de1be8f7e843b02dc63d87c91d4a0874acb8429236e10b41e283d516d2090411795b12b42319e6338bc5196e051c0bc932b033e1ee441480ff1102332cac9959098cf1f741938b912656319aad8c7c9085a09048db8b6908520f1405b8af1163a2af457a87dd265705e40a387cf0f9230dc0cf86f710521ed444085992b220da4995421d843a31ec8db8b68aae724acab9421d98f63a94ad89597043a0f141e691b92b41087663d8ea52b62565ca178c25043a46dcad08bc51a6e051c380832d196e0f543918f52843b02dc8db83272b422e4463c8c6d028e16b410e55b198f61f2475285ed236e56c25c7c147171d56c605b8b69163a2af45908af1028e08742d68b02843b106410e55af8cea1a52752cea5236e34d2ad6c7312ae556ae33a95a78d26182aad2c2cd058e01ac5c955a38d22039aad0cc63064e327a31dc7c90c7610a2acfd42f1849567609f85328c7719a431d558d8e62319a5c2c22f0b9d18ee3e4912d08fa123431d8c7b0f921f441f38675236e10b435e82310466139421f93cb2ab254345c28572a803560c1939400ab072e44ac18c6288db11b403b41f98486051c0fc558398ce0cb463c4d3598ee0c9c69a555f96422ac45788af5065a2af20a5c7010295557641e81fe96d32d145b483271561556600b802301a94f2600893c8aaaf058410849298f9e1f444945097a14a3d441c0909697cb2ca45a78b5d16ae526c5b68b530e6217343ec8be4a9ff32e469c9329199a2e3e19b8b8e875f2e9463e8cbb075e32d20a5c1470ef6052aa7dc6230d2950065e28c9f1a6e0cb465b53d1973a318c6518c8f18fa4f4464143af84860eba9f0c0b125e54f46121842303921dec39885cd27a14ca69948d38a72f42441b28fe6a69f3f0c841836d21814cb609a816c97cb16b45f253138c8211ba981c0ef09c94bee259919e853f0a7c1a152f38cfe0baa964c02106ad4ab6118955ea38717bc8e1529f97260b2293dc40305d5470e2f886bc97271f3c3e987c9172540ae33e84ae991b1ba48e14c6b814e029411f4c65a49e0362073c7c9246e039a62ec67f05cd30f624a856908dd2e4e8f782ae82bf05fc0af802a970b14942af4b3386ae0f0a55bc22f25e5039e63d80e6923700840b646b5a0563f0c1788f98875f051c0fd41c784620eba073c33301ce071c1918b32838f1ad407381c69093246c9c740e78d6a039c8db884918ed241e3658ed69093039c19983231d490cb60a382430fb21c0461b40e7a36e0cb496b80e68f7711542af40e7956e1abc355832d06661eec19186b50f922c2c56585cd01ce212419983231596493c55e8415028e0d6c21187cf0f9210a421683d5045e2bd45c2927b15fa0b4419b8f27120e40825c2caf502f20f341ad8243080a47a417380b5066a45dc2cb9591163622140e5822c868b03bc04a955c865b1eec35a8b8525be0cb20fdc7790b4a072c0fd432d8d5e0ccc191842300f61f2435087d1164225b44b58b0b15961f6490d85cd065a44b41ee8c3d157a10bc57e8231255a1dec1a2888f15ea1cc4482432d96420ccc9b98af10e02105c3ec8abd065a2c0a5c2cb850d6a1f248d895a0970f0f743bf47bb8d6a1f243dd842907ba2f7a3ddc7bb170a1ad403d8c75140a281c63186ab0d5e1ab430583cd18de17345c38c6702f22e4c9278b9118c6051c19984150f9e1f2405c80ff18d610b411791e9080a0d3c17380a9002605ac7394b878d6a1f245c34b93a5ae2b925c3d5a917bd2dce1e58c5c8f771f248d887bb13f70f14aab47bb8d6a1f243dd89fb225a2e424fdcc7118f2323463347bb8d6a1f243dd95a9225a2dca3ddcb850d6a01ec3e487d103d2090c63a8c7102921eec61e83d1085e307c1188345077e486c19a89fb1726283a3ddc6b502de1c8c5c383d51ea61eec3828c64970f1c8c0b786b5066601ec1428b3b0e0a563499f8b86a4f719fc17252658cfe4bea8f0c1490b524caa8cbc17b0e5e45361e68af89d9f1ac45c64755a8021d52752d1b7163d32363ec8c8c99ef01ec6104c8d84860524639c6ff186d309e0bc8c2698b346dc4b64c518766542a55bc07b17190cce1998ab7066615b45ea4b258f661a720afc15f03850b161338265058921f696885be86672c94199414b82f253fc19b814b10f93136249812297bb) (ReplayFast.packedGroup 6 0x230c2bf8225844a133aa4dd4672a861712a40c1f303ee3ccaa35c6250d294d8605a93e326c200aaa01c31524bd50066098c190b4a2dea8fac5471a312116193884485bf0b7c8fa4be5841e2f92646c391191947261c791c8a7cb1e14ac553e18fca17b29efc3cb2b212b863a28ae0a52f1aa494b53d1806623ea03ec78500f921663a295788a53192442c4187830e14a29e3c02f28d523162e688c4a72b010c08b926d01b54d6e12b85cea69b131425f8ecaa63f1d3c838530b808e3f3a965c4bf096a414253aca81151a145c53a41ad835a08fa943cfa51a32414a93ec61b0d31497e0358642a45f1f3c3e8855f046e164a906c5af22d323dc44f516589723bba888c5a31a2d427e30c804127c93fc629f8ee69fd73a442598e8e9e27444429e8f8a984f01049e34ba5974a309c78b4ba58a76151c789483b974a20ec9064fcf8c4e037279ec4c3098a414a79ccc151e1f53945fe4e699cd23d0c2a08f349cd315142a1905a9cc323244074e498c2601845564e4781464f7a720c3f128a938e67de84bb1f8138ce91794709a6b09542154d2b8c4a2e3268cd4570c32010493e4cb98c2a3fc2647d457253654ba3e9c3a70fa60e7a637c01d0559190e32182aa98cf18dc9ea4c5d806a45f2007c06504be028c0074c399872391c724853b1c9930e661c85470a7a39a261cce650a7e3982613c53d1fd530962af857297cb012c9964ba5974a48325e3cf391e7e3cd4a3c8f3c974b14fc2a3905497231b6c3874b699f9e3c3c29f8fd4968b184ca624b3d8e3a1c5490d4ae580be2ab2558c31518b92ab6019916904e527ee00e853293db00fc2a3917c936f1bccace49078292090c482c3cb186d22f600b802301b522ee7c0853b1ed1223e13b827d0d31221e30c8c7e906f20dc2b9483ba2ca3cf241bc9290b7d1f4e099816c8f771c643ba46dfa43a2cf48f4467f846208ec08e467d8cfa12fc25a90a88cfb42ec25990ac8cc30d641d244d18d721c54ad543f783be4a1a1d7c4bb213d0cb632095808447518c2de421d8cfa134c255410d8f924a3c08642018fa619fc17593e1015a08fa0fdd51904460fda0fcc5f306b104363e4912d1076568c8db810c833b02ec93a414b84d20994185410d90761abc0868c7b01ce1f3c3e485ed02962dac5a58ab116522d745b6949b168a087412284190b9a108c0fc8429085a08bc20181fb078a06720fdc1070d1e53a476f41f996962db459484190f9e1f2435087d116a607243bd81f9169e0f54217930b045e08c449e83bf23b2454c2cc8593293107e63bd87d90e620cdc482888f26f1067621185cd169610643ec87cf0f921a84214842d07aa08bc1188b4f0e6206745b181f922ee100c5a981c90ef60cdca4041f98d421f442af84550ea255b494b419d969e2d2c3e786a1033a100c4438b52833b2d3c3e786a1066a45dc98f8839110a072c4618b670cc2133a0a5c7c90bda20ec357810d029608740fd819d03f20cb41e68201177213c45d8432d991e13c46444201907607e40a5810703f60434357821d033a1f242f684d109e232240a3841902de39ca0fcc10d1076052c357821d03f606743e481f91722108c10041f98f921b7c3e495a91076052c0fd810d0d5e08740ce87d901ce091c26887bb028e1c04a0184190f9217b435686ab065a0ebc65988bb136e22fc45e882d106e07e408181a0917728c4519852525151eee3ec87c90bda56a463184230b9a1f3c3e486a118fa05e49e8842d045e100c19a91772b222214461822d099e072c24b8597193513463e485ed191e0cb4ad48cac833b1abc5e38d0913f606742788cf2833b1f242f68ca1083256a43578d090b9a32840a382470f9e1f2465c817901fe3334216822f0462100c19a917709a220a40ce8103120d134635087d1110222ec98f84d10f7634aa0fdc7c90bda1abc69c8bc91a1617344f68ca3028e0f3412387cf0f9232ec0bc80ff199e10b41178403066a30e20a5c7c90bda20ec3578c7b0f9e2c7c5908af1157a0f340a38419048607ec58d89ed15ea052c0f292d103664a1a4dbc6a109a2133c22a8497125126ce032829690771f2489687c92b5220ea48cc5ab24bd052e5908afd157a2b940a58af0909321241fc483ba36e1f2436f883b1366039c48c827718f61f245b4842d048e08bc5d249b381ce246413b8c7b0f922ab44db8b69157a10b4121822f13652f16230855e936f31ec58f491998f61f2448c95a5078a17b42168241045e20ec4db8ba596d22f941938bc5174a56825f2cb912b42560c63380bb18d92e96a008ba518cd26de48c95a5078a1f242168241107608bc2f68c7b16d226ce57a817915e22af40a3955f033e20a44409591066a0cdc8f48afc9233043463d87c90c9a17b4214842d078a0b0c120822f107626cc4db8919020e042471a8e3b2b420dfc1b2837d1c8238e48958e3292332da4ad086a118ce24645e28ba5817633c248cc3272b1a24624dbcb69157a2c7457a8af1028e1f7461349b38c3656ba41dcc7b1a6a2c7a086c10d0f924a3a086c7c9225a043231dc5b724d1087607280e318dd04368db87c92b5204345b587c901ce17b410e86af0c7631ec3e786a127921a445c98be5085a08bc202830301520b241d6c04301a904368db821d0d5e31ec07386911076043455e8bc917722ec42788b9108461f24100c5ed173a)) (q (ReplayFast.packedGroup 6 0x229c46484a109f213dc04f80a301fa1afc6b78db7060e03642dc81848137026c28441a78b92172c68685611a2d026e30695cd0082577caea95b51026186cae6952f11361fd4452885700f217342e586c51b16026c02c806d08b2382a04dc60d0082577c7128135008a54bc45088f91136229c2fb85f50b9a17242e395e3005638ac04d84a11c2a02cc05785410b62069c0f4932c8d8b1f04110822b0f72247419486c5123e207408583011be1578e2fb85f50be617342e48045026a47fc01585810136128470a55d5897e5752aefc53b2bbd573630d95ccabab130425995d4abbf113c90195d2abab17c430d8d6f1c5638549e18e24aba717242e586db0a3557462e684f9113e1122ae6c6271b4138be021918509ba02ac2c4823f022a0352714c0ab0055378e105932c9b1b04d4a91480783722f92284cde3100e36342e485cb2b9a380401f84c1097e12cc6b88e2f1c2e19e48c680ab278638a4095853d0a3a235c450844f0c2218647188da3276a0c24903804d111e544c06b850901b5573624384891aa238c423995d11c1a22c43128061101a44a40278d712b970414ad24df38cf2549a6f1cde31be6572c7184de39be638c446387f5278a38346f184731c0137ceae98d510b9a37cc45588cb2b9a13e26f9d5d31aa2378c70085cd0b9637caae9cde31c02574c2458e30aba7574c46387f51bc638049e284771c194f162e685cb2789574eae584931c61572e2e695d49bc7577c6f188071b1a00fc2e685cb2b9654bc2268da30bc61844718847d09260afc7068d51240e115c6b888ab020a232c27c55cb8b9a172c44d889d0fea232427b95d31c6211f424995caabbf201c6c6803f0b9a578c71886112bbd578e4038d8d0b9a172c23e84931c1a354403084592bc322c440693e8abbf113444e88c92ba9577604f84a0abb7480caeb55d983e616c2aebc5c90b9604ac28e4df388ea37caaeac4f72ba71b046e655d18b9612242398d5127523832ae7c1350055572e6a88df39c1a375e030845898ff215ca984807900e52dc700490d91962432403c5cd0b96201c6d1861918fe35446eb8e0d00c211643fa889b1272130425f84b31ae238bc70b804b041e02ac8b54dd7900e368c63f8d511bae5734ada4dd7900e368c63f8d512b9636a403a843d04ce010430c84c1097e12cc6b88e2f1c2e012c10780ab27964954015858105da0c1c0998e291be636e47208dd6ab6b1734ada4c7f900e368c2e68dcd18fe35c426081072b6b54bc44f84f898ff37344038da30c321734ada952f1026227446484f9065231faadac0450b8e12fc2598e2f1c2e083c9e58679015646342c480d501de04540d3913902d94f9e27e930f91962142409c5cd2b69201e2e685c90b96099402888131ae2573c9878e310c22201c6a88dcd0d8213dc46388c90fea229c468889d089a000c00280090942383470b843d00da02ac0158135026638a46eb86e10a454c3e4098d710612544c4038d509027201c6a8803b098201442e68dcd020e13e440988c9058222749878e30902700ec26085cd09f2233c4098fcf05da0c149f38db8900f014401a85cd2b9a201c03f800b00be36a4ae88d71098213e446788c910262274061952b05da38c415a919caba300d4ae6880700fe017c6d485cd2b9e13e4464889d2a5638c415a9206ab9f014425f84b32b9d201e02885cd100e232c27c84c1097e12cc6b895cf9c5e385c184820f24a957360848dccab97373430c805f02122b94a62919f06b60bb417e84bf1ae2514c71755c98dc20cf2ae3c7e508515716182933cab87186413855a5805e01fa8b5c03301b6035417680fd22d5504e31b805f1136504c43b9332a9e70154316881aa72b496c2f7926e868b09541a2528b8e221c5c5c552598e761f528d5c689251544c63f692590a2253ccad291312356545c9ca867b0d3951be05a946eab831fb435785cf046613a2a25c0152895446688c82aeab6f1ac48a595b7063556fe9628352a6130ab41db87d494ef4c241fc4a1b943629e45508705144d286e40c8a770e02286a07ac0f5055903c600d80f1055a452a40cc6ff103156f637786eb0fa93fa639e87d50dde157a672c5410a763fa2671cce5190e1c0467155bba8e206cc078831cab73142c36954799dea3c1477594791e0156de07882e8ab6b54bc27b889f9196227aad9c6e50dc61f52ad8c787080d56ae3bc859d0f39569e0b081692451569692c830729e51cd639b87350c15568e13b83a6ab431a2cad3559d8cd24a92acbc7eb07c24732ac9c7e724621cd43888774aaa712a4275478388c24d12284c50901de554a295c7e10f061f543c2918489031abc28487e104961202042c52b0b2d020e0428001010553ce07694f2ab2319143ea495f8fe244b2383c95f0e0d075e0b1815d245208fc0eb92a298374e4c015922900d60c7a383cca118121c1c60d558d8306070aac5c03d04e6208e4118150a877188ca1d8696ab07414c83685431e753c4e78990ea9cd339a482b90770a8e3cfa82ac54320a956062f785f90d2d55e62ce86ff242155b682b90730a7a3cfaaafc2330472033caa1955702d24deaa82c6810955540e1ef91cca9ff49b458d54e98fce1b4a0adc6190a7a04ac9d3415582b600140aa54e58c3617e433b91a90cd91b0e119914a8aff126435187db0b421de4361891f112e) (q (ReplayFast.packedGroup 6 0x2eba48ec5c924da01f4677490d8c1e17342e48d67093e22d445388a91136247227ec60f0b9a172446388c90fea229c44e93c5089a24e48ad8449005a000c01d85410a76128427e86990c76201c467d2550156463424080d6900f359423f8d3a8c77359c7098e111a8e201c6c144fd8bfe19e47088e032746360a252c5090c1e026c2e685c90d3a061433785ff0cf21afc27b88c711921fd4453889d278a127c8ad84491c06360c29d93a31c210306326809b094a358c0608dbd09fa2b4417f8de489fb36f427684b71bee19e434c869d0fc21b4c6f282ff066503062528d63018237d49e288ab119636f4273c5cd0d82041c27e40c1894a358c284860f0136173423f8d43020a36f43609249121a13f46ca874f119e03046ec880d1afe4f74ad2805f1b491296284860f094a0bb41848d951bca36f41bf86c127ce09bc8c28d42894b193404d850909da139c31d86990d3a1f84252916f0b9a17248c6807d1a09129635f864d0b9a13b406c80fd09fa231c46788a710ae492c99f8dad014637dc92a8043009a012c6a18d951c5e35fa051c5cd0b92028c33984a48c7717342e4866f0cee19e433d8df71b5a028c25288b5115223249e28df50c76036407e891e8c7751d403e863aa8eb17342e485cb1a421184682463b8b9a37949a3863b08c2312c6858411198518ee2e58cc918a6104469644e7813614242e685c90b9613b4a3a866f0bf219dc33a86790cf637dc6d680a3094a22d445493c51bea139c936863b034e15842b68d270dfe3492273c0d926a2139c2b0846ea8eb17342e485cb0d321a7493680d9271215842da8cfd27961abc2734e618d321a7435787e10f0a1f5439e9474818300dc2e682ed060a36f46d68de50d82041c04e81f109fa398406054b181fa13f2a29c5f90d3124362e6810909fa243432c53eb88e635129f3c5cd02124f9ca98530f803a05b294ec13302e135f642687f5278a11cc6b2409b8c4a142404d8d7ca493173436094c1020e4f9a6becd7d1bc9480e1ad93d099cb173436082fb19ca13f26bec6271b2a0dfc6be8d430c3637fc3068dbd05f609bc8c2c84d0fea4f1423f8df49afb35f46dbc1091b7935f630d8dff0c4e36549e88855119a173448fc91f09f93396987826e95a3172c5684cd585da036248fc6c11b79204ea7193c482171584670409b8a12026c08585f30be2183427686271026130425f84b31b3e384c6b68041231a577c7118899274636242a3838327d6536c6e44899808238249a293c5267e22c46da885711323722409c6270c1a205c44d87f5278a204a40bd52f089215046cf48138c4e205c6cb88130d8236fa40bc60d0c4e36dc40b891f19ca3674ae992030891247e02088132bbe1b046e348178a2a183431385f30b9a33542a88939114a227442b88c909f203f4084891f1bda479c6be8541102e512a48fcd55123e38be1c193d09bdb172c66e4db78c1a173401d95df089a227446484f9020a041c6e38cd58aa2172c23f8cdd0a823532085c09b0a1217cc306810b19aa130401d95df089a226c3fa88a7278a20743138d9d1b2e36642c085510a593356085809b0a12183466a8db70a76577cae9802d006a00fc46988d7115222849e284490966189c2fb85f50be2171c69f8d731b2e3664036820f01564634015812f1c5d36de284809b021633542f985f10c1a17342e486271b3a4f0c6cc84b31afa365c9e288ab0fea22dc44d84a1000611326bec5cb274615446b9854719b933563138d54923b4f148ad84490a76247a085c09b0a1217cc2f8860d0082577c66a94b10966042c1bf83831b6e176e6f493c31bd9042e085869305da52c4259860d0082577c2f985f10b9a515c613884d10aa151c3fa88cd278a247c6e5820f0b8a176c48e80fd09fa1b04a29491d8096171c06a942f014a029c924816c821752c4259860d0082577c2f89185030a1afc6be95b501b207a41078dcb070601042e68221045208ac2a3844f27d6229444e94db104e215c464891d29ce4f4427e929d021556d630680412bbe17cc2f88d6b1ace549c2c080210a6535f635f860d0082577c2f985cd01fa13f446388cf11921fd442b889d278a113c2a3891f0c1a01046be8272a8a756d46e04d7d86b60dfca298d7ca30b52c425980410c1a17348c280fd2b9a1b0427e88cf1192233442b889d122223ec22787050cb1573630680412bbe17cc6e095cd1ad635842c0837f23fe51bc6a98d590a8e0bd468c55cd8c1a0104aef85f12b6b4f0c6e351858c1a0104aef85f3230a359c70880d9289616e429951858c1a0104aef85f30be246146b58d610b020dfc8ff946f1aa6356417a8547184d46169e191850ba20362a58c59909da56d440980fd0d7e1b04a5888178c1a010422688a510ae1ef4110822b0f72172c17686932a62515c085837f102e24943d18cf50ac233b2a58c185296203646ad54b18b9216e49368cee99ab183402095df09821134ada889b114a041c3fa88a710ae4f14a58881d1b8217342e485cb1bda379c2c08cd508c2339a40ec5cd0b92577204dc5090136186c40e4db79ad636dc6a94dcb9b064f0c6c34db7a89e359a48fcd6b1aa64e8c6b2491d8a8e0e0c0aa481d8c1a353c40e8e2b097e1504ae881091b95207630680352bbe38942f986c523fe362c2a381a68d8b17342e485811c2a12cc49c889b113a) (ReplayFast.packedGroup 6 0x12946b78e252ba6398446d82ed0612215c6d08df106fe515a252c09b087e19e453881a30a12338426082d30c2a16042cc84970b8e12946b5863b1cc1129621f867903460b4c2c385092ba6234449186db013629c41478ce10c2a171c8ac86951a361e543d884f50e1254743ea8b0f2bbe1d248dd86bb021a025401a8d4085a7142404d80030cf2068c2c38581087e17342e384af231a129401184c11ade35ac147853b22b21a542da8cfa834715840d14291802e009c0b6425b8026246a0d1c5810a12096c0d182910949068e284809b000616040d184530cf210fc25482d288a749442438e250a7e362a169c4610006026c28485cd0b92172c6ff8dfb1bea124c36d853f1a8635fc0308459116222b440688d70a4604b46e7826b051e157c34d804b2b96358a148c679087e000c04d85cd09da12bc8c68a651a0e004c27a8453161637fc249847d051e19fc2af425b8346161c33c80030136142427685690ace13dc2c485870b0210fc3dc85cb08c24d549a294890476157c39e87412416182c00b825b04d62a544ab8989140a28c422984070e061be44a48dad1bea290c148916d05a6211a27bc003013612bc00984531bfe10fc2e685c714ca0a3c8ac41a38b0215840d1428f8c7a1cf430541a38ace173467d80030136142411082290f7213b468e856908c22d7c9aa9345196231c44a4958507960a3c499892b105e22040cf81a32a320dbc27b91172402121c6d08d6f0c2e041455644f78b9637ec6fa95d327ae45b2273c5cd19f512962e68cd70b6a158c6688cdb0dfe3362250c5510b02549c2ff852c80ab17242e58d0c8007015400141a79716138c27480ab01ee00aa085c6770cf2163a060c6790c15015604d850900aa44a490092f9296e153c0168473034e042c29f85450181069e6a98d3b1aca35544098e2e818311cc04d91290026153ca5b92f9240214242e680c1034e34fc6cb8105278a13e446588aa834f52dc04d854f225200b4239810b0a1217341c181a7278a4fac717810510aa233427c41a7a49222c442b93d11a81042e2e58d3d1b020414a6640c18942129425b93c5249222c442b84e71b12361c6f98d8280ab026c28480c12252004c016804f00a6012402a810b08e6069cae984a10c6a4f1445887f5101a215c48484a5284a139c6a98d3d020a018403f44e79c5e3502252cd551b3a367c25b8df31b3112867048d651c0e12dc6f98e02834f236c469885711524f149f58d811c5e365a060c09b22521424027805300920154060810b0986355469d8d7d1c5d03066a984c30215000e00180c08217042c6f640038a12183c252800309ce128426084bf034e0c2405584f70c76151c307800309ce0c2405584f70cf2463417686452786176c6e58d9d1b8e012c107837f01aa03f4672464589da37246cf86c127ce226423f8d4c8c770c2417686451b3e18ec6f74645861219e417693c30bb6367431dc37f184d13de30785cd0a76577cae9802d008200fc4698d9f1b1e35cc464820f0d8252c406a41a78006139c33c860f1ada069c6b5853b2bbe574c01a864511a5069e2c095270026008405780b30b8e069c29785470aaa354c11f81b51bc51286284800309ce19e42e684a1006a010401d863b0612356c36084f7118e1fd49e288068c77183c2e68d8f1aaa1b0427b88c9113a112440b853b27863672250c5090c1e1734226889b114a22743fa885711924f1427c84f70d8212846ad8dbf020a11fc6a044a186120c1c6dd8d8f11fa36aa001c60f0b9a12cc31d8309060e000c226889b113a229c46480a309ee1b046d54003896617342e48003008212846c788b50d82232427b463b8c1e12cc29585cd0b9218ec22689390006128445a8645900e22a49e2463b8b9a227446484f70d82356a295c03b296a2072273c60f0a56359c260803b09ce227c226452b85da0c242958d991bd212fc2a0837f2941139e2738dc08a570bb430780b7061236646f48dc100820dfc36093e72bbe34642a3863a894b1424307809b0b8e13b425284c1097e12cc27e852b1c2619142ff86770cea19ec6d78de90dd6233c4868e110a8e1ec46c187d50aa647aa486cdaf0bfe183c3758e11119e151c6c1820f17ca47ac2b285c4919f183c6d786eb1c22233c486844f11361fd429893c50aa2380a486c041007e366446cd3411b05233e6d78dd122860fc42e58cc70ac23312375c53b2bbe574c020803f11b636646c1887b268244dc6e846458c1e171c34c869d0fc21e546f486450daa1bacade92c51c2223646e846eb8d624cfc6e0891d1b5d191634c85cd0c8a1ac435786ad267e279c6e082f11b5d191634e86990fc21934369452b8c1e171c21f86792796463434c869d0d5e1f844678017005a013402595df0a56398437593c32b7a367c305864511311bae2e58e231b0e16d42a38d0e89fb171c6b38d6d0cf21a6434e87e10f2a1eac6b0890d09fa1bac3ea86b124ca356c6ac891d85e20cca375c6d50dd61bb46b58d5d11b314ec1b495d30e1e2364493490d8fc2171c2e586ad0faa19143a0890d09d202bc25895270b6a35ac29d8d0e921b17342e584ab0b6a33fa27ec43f2416182c6ac802304ca09aca938d551aba35ac02082f51c81129604d85090b9a172c2768ad1094a13f427c84f701fa1afc34c8b8d0cde17fc33c891d01b2243405c8bab25ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2be40a48c9b1786304c1ee91cc818310fc31180c08a13188c00144dd83be00aa0d1c23909ba165a001c5cd0b92172c27681a30b12000c6908d050a121544384c4e309ca153e3e492e28a1313b40d185890b9a17240018d050b963484a3a845389c613943e8809b8476157a001c1a30006142427684530136153c27184e50f9e1b1611c85968137114c0d184ed0d8a138c27681a308a61b1498184410b12026c35787090a4a2e2c548896b09ea295a384c5cb100e34a2362c7090006142423e847308fe37fc6a786150a821b1471548078b9613b49818789962e13d467447558f0a165a37cc4e309ca1f3c98346458b1e16443e7931688a71c242c485090b9a172c67f84531a161bfc2b38d0889fb079494a44538b9a16242e58cff0e12068c001809b0a1201f43c28cd709fa165c22981df0ad217345dc8b5d0c8a05246fb8d7f096e05b40258d6289fb17342c485090006068c38484fd19ae01f45dc85cb19fe15a437c8b5d0c8a05246fb8d7f096e2f946b144fd8b9a01f45dc87850b9633fc2ca822f0ad2172c2e68cff16ba05242b38d0909fa0f1421547098b12068c04d84ed0e1217342e48cfb14e2345c53984610c7624a42928b8a8e131624375c5cb1a1d16262b68561000614242e485cb09da15bc2c48d2500aa2d8437f8d2724da1f8c5de814909fa0f148bc45898ac2068c28485cb09da19fc2c486ea8cff1f8c33f45898346162437c86fd0e0737dc25f8e128dfb12cc25a8dfc8df3068c001809b0e0516262b785610346000c04d85090b1216d437c86450dfa1c0e88b84871ade12dc70a46fd8346000c04d84ed1bfe11f427186af2b5d1be628485890346172c68a8d130dfa1c0c23986f88e0713b427193030d5e2c3427a8d108df3000c284847d08fe153c6ff86c51a9d1bae6758ced0dfe337233fc5b5170a4f92322c4bf0a76130425985471c26359c6c18be51c2118ee27188630aa211ac11c81a70b2d158e49484e2834f1e243c6860a834719142b081a3000614240d38e2b0ac637fc25f854119c1158e0d3800301361c240d18003034e38ac04d850909863384894854500a6362a0d3c487013610fc322863b03461424276867f034e1bac2e68cd70b9233bc2548a570c8a068c21f809b0a12171c27685510a4e16342928ce11716158c2a084e91b1235b411980ef235e47046a641a78b9a335c2e48cef14ae1bac2a885270a4a33840d385630a82012c6c446eb99c214ec2a08e228cff14240d1863b1bfa17246778de50f3633d43c286f88c7719140d1809b0a12171c31d84bf098619fc243867927961bac2a9858b22b21a5437cc7e50f691bae0559471279619e421f85c71bf614dcae988d1124629c473083091b2a379430b85370f360dfc5c8467f890e358a31dc4870346191421f809b0a1237f42608d6d0cf24f2c8c686eb279619e428486150346191424b809b0b8e13b471185530b1619fc8ac804b0d3236242a3863a8dd7171c29d95d314e2236c730885706120c1c6f78d9f1b6a010447e467f8cf246349e5843f0aa2149c2929345034e4cfc1338a051b6a369c1878dc88c8b068c21f8003013614242e485cb09da19fc37c8ce91a4229f425384a91a1e1bac38193450eaa121c40386451b1237f471184c10a62163409a8d6d267e012c01592af1b6a37542e586952b6233241f88dee900f172c68784bf098616a42d385371ac62efc6968dfb267e4b4c2988dad1bca33241f88dce8eab000c04d8e2b097e130c6ff8709a45a35ba381c47d08e638ac25f8dfe8df313b40d192fc8dd715142b184871c5519fe0d185090b9a17242e58cfd19fe19fc6808cf90dfe340c3f187850f6919fe2e585cd0ada33fa322c53b090e37f22b1c5470a8a37f227ec7bf044208a43dc875489ef03bc27441a38346000c04d850909da13dc2c085630b1213f433486450b963012322c5810ac619a433285cb181a172c2da85db0dfe30422edc5cb181d16262e685cb19fe15b42da8cf91a021bfc68144fd89da142404d800309ee16042b18493090e153c24b85cd0b96129c9a284fd1bf6352c7038615006a018422c88b10fea215c44d844d098235ac8c1933f0612176c6d988fd1b3913f62768509000613dc2c0854f0136158c24984870b92172c36d84fd0b1222c4456880d11ae574c291853b000a00346a18db700fd13f66fa84fd1a8916262e685cb08ae11642f1800100c2577c6a145638a9e17342e58e0b1c4a16242448dff0c2a14ecaef95d30002158a2c4ce250a9e382c2e685cb092a353c22980612ba6158e9eb84588a9f11cc23f847d1a9e37fc71284fd806a13e630a95de89ef068c28485c90b96339c69080550ada349437f8d2709ee348c27a92d7162913de0d185cb0b92142402a8d210ada349437f8d270e06339c2cc84970006026c27684f708e611f46ff86912796130427e44f78b9617242e68cfd291202bc252c6790961068e33c81a3095612c405785c909da158423094890b7e33bc2de8d2f09ea4b5ca7f42d38fa2136c2af428f878a0f2c0d88cb48347158416984a90a12026c0018679034616242c38581094a151c29d8d871c4a10fc2e384f71ad6130452b828f22b21a543d8951d0faa182c26d81870abe08c48e092d7235e352a27bc20f0096171496b80d4894b0b4c284809b000619e40d18581087e171c6708a710982) (ReplayFast.packedGroup 6 0x1bdc3df85cd044208a43dc85cb0b6e15842b6856f176e33e45ad83391a01047602a85cd0b9633fc2b385cb0b9a015467f811d1772142400187bf044208a43dc8d0919f60d0c37b86e90ad22d741478c2e83c7078c26e4465808638a21a1c5cb0b9a33fc2b3871f0e4a4f84601411d8b9a01542e48d05023a16e468585990a12172c67f80030dee1efc3de87b90ace15a468494f916ba1e744a1892f0ea20a3e1e283cb036232b208ec11d0a12445c001811d226a086208ec00300aa17342e48d050e72076c2848a6714ca172c67f85c70686335c1478741042e092c58584f51a0e159c90d811d28d21c7a1a1c00300aa17342e48d050e72076c1a14345a2d216c21a1c5090b9a01545338a650b9234140018cd70dfa0a3c2fc918d0e050a3e0d380c10b29068e3fa8456833b4c543d0411d8fce1f8438f4055800601543b2811d033a1f842e8419d800601543b2811d27fa067402a800309da4c6431187ad276d06760ce8749023a01543e480030f7e172411082290f72172c276828f1a42118427480f301ee0d0c3f2871e833b01540ce85c90b9634843f48d24833b158402a80030b921d94698411d80aa1fc40ce85c909da01543e387c900061b9c2e5811d1a4106761a2828f00aa13b43e287c900061b9c0d1937d2a22164c117823909d208843dc85cb0f5a11843db8d0f1a5a2efc6648b170b5206721a2c28f00aa13b43e287c900061b9c0d18593047213a42e5846119d10a3e3f880548347015400187af09da1f143e486e7034612a430386050b960a3c26f8ce90b8a0d1427487ef1a5213d43b28723162e15cc12591a1012611941ef80cb02bd137e2ec8054868b03bc14780550b9633a458b84f50fde34a20d1c4e30346218a147c05500061b9c3e487c709da0476230809b09d1015600184ed068a1384373805508c2114a02ac055051e172468b84a90006138437386070c0a176c1a28055051e13b467085890d5e137c1698d1b0462062c34d84f5161e023c08e92dd25ae1712270c34500aa0a3c27686450ac629c42848b8b0c76129c305874109c222622b1c441087e10f42b1464580aa0a3c2e48d168bb7172402a85db051e345a2edc34509da176c32285510df1176e1a285db0472137c27087cd0aa6164a2edc34509da176c3e7846109d1176e2e38003068a176c276889900aa0a3c53880c08bb71b9c2c9823705a656ca1a2c055051e1baa14fc3d9239901562b0828f0b96337402a8d1109ea2c341a28c0480ab000c35785cb051e15842e48d0d00aa16d42e395b30c4615b438f40558ac20a3c02a84ed26b60a3c2ed829f1bd9176e2e58b0c853f13b42e7822f26460a3c11980030b8e172c27a8a6f1a221abcae086232b6649c4431428f853e0a3c00184ed0f664bf214fc003053e1d24284871f0dc61b942e385db0d5e1f522edd40700050ce60a48b7106710a3e14f874900060a3c2ed47398dca1b9ca8845db8b8e501c35795b30ba3188c38f428f851e0a7c3a4800309da1ecc2e485cb1a421e1453e8a7f0b8e176c31184a719d217445df85a91bde1ce49be8cc90816326489985728e73172c37393ef0e4a36240a4913316c517463c2862303b6174437393ef0c162e2c10a82332b2213a22edd58f0dce19121e9c1e50f22100a14fc29f051e172c1e98b630ae2541a1e9c5cb053e0a3c001950707a62efc12692c123621e2469445898b8e56ca1e9c5cb14fa29fc2e48d210dee1ef411382210f72162464c871b0e321c4c6968b8b100e104c20d8cc918a60f4c96845898b9605240f481910dee1ef411382210f720d6c0b785891a5a106440345898b9629f453f85c91a42171c3c2928b24b21f54659875d078e35ea14fc28f000613b414f43d385c21cd48bd429f8ade17242e5856d1a4a2d949a48ceb178216a40a4829f0b6a173c6c4822f27de451a14fc7230bda176a147c29f051e15842e485671a610a3e27687b9045208842e487bf00060a3c07980f7053e158423083430ad2000c37b87bf0b92088411487b916ce16243a493550dce26dc39281b107a6304a1a1ca8715121bdc314861d092a15a403c8b67229e0f2c1e683c5196a326c609874501220d0a14fc28f053e13842a9829f051e138439c87cd0b8e000cad9823927fa164a270c23b0b8e13b43ea84610abe162c271429f8fa20a3c11d84e10abe149c00186e7088203dc07980ef0ac21acc35b800309da0a7c357850917162a4427a896a853f295c305802b0c52187424a809117f90a3e00186f70f7e1ef411082290f7213b444c828f0ac2231c2b4856708c21394274843f094e12a43e88a5716ae33cc46586e70c1618a430e849500f2453c1e283cb079a2ff46558c8901220a7a465d355245e32ac2cc83cb186e1d440a4892d176224942e8879d19e9231e4638561051e13b444c846109ca522427488cb152213d496b896a9197000c46582d3119b1b9c06048cb8f0a000c11b85550f66164a463c0030ace1184a449406916b17dc303871e90272b2c27a8c14900f16ac9868918851f13b4930881300061bdc3df85c9044208a43dc84ed087e15842b4856708c2201c5438d3116ce13a44db8b8b0c52187424a8079051e453a44fc61d0e3d226635b846b09d1205e102816c9027000c37b87bf0b92088411487b90dce201e2b085690ace11845b38d3126aa162665a83cb0672)) (q (ReplayFast.packedGroup 6 0x16ce17492e32475079e0f385b292b73fbc1b5909292b31fac6d345b392b6255c4ad8aa712da16cc4b489730c0a00a42fa843b003211042b791b907ba258c39281712b3116ce4b489730c0a00a42fa843b003210fc220896d0ade46e44ac83dd12ce258c392817106aa169c2d4814d0e0a3d347c28f6d0b663de20f3c1e71397493c6d94921952e1f74549442b849a10aa419ca9f149a29b45478aa1132228e435187dd083e07442e680e50efa091c49041e7804a006406a81e68f2726949aa89ae8d871f14216423d804a18043e7878705d20c720f3c8331be210ec21f89cb0f2629740f391b70a26290c4dc80bb1dde565477c41e78fca007c2fe8691143e079c73889492582517c36141e78052007c01286010bfa56dc17481e7055a48ec119823d047610bc1db8316943f1a4401286010f0e287a52ec43f088251ea3c9c5f50c021a7431d87ef0d620b64302801f0c0217f49608949045e08cc11a932322961e4c9844a4389e2299a4e5c9cb106720cc5538605005217d401286010d321a749f083551ce2287e1748a1b948648ea419c833143e46dc55380290c0a0b641ac85f50876006421f84410c764b043f78949045e08cc11a85ed07d24c8c0d4914b0e420adc1588a1b223a51e47018d6103ee39045d04a1fa36e1a445494833954e37c476482d90d7e20cc31d40ff944e0cdc4e08029003226440b58179028e0f1c07f8f3090671afc95895c727c21f941f4842d236e09041178513264626e45228029003e009400c841f0392287c5278a2b100e285c52e85cd01ca0cdc4194a1f887610fc27a8d030176102c7778a190932287a764c6bf1d8f17d430086989ce31f94a9a91e89c830b6421f84411c8217b43e2858f1cc326e42d28a889c832a9c4dc85a5151229145198a232646232c1179365152d38a64dc85ab14e5380e7828e6b020641da6dfcdbf01a937ce2db8de28dd710ec21e84950ae21baa6f8c6bb087a10fc07c84ea9bdf1abc2714ded8a164bf26f1c1db2645372e2d3859b151d37268db8a729b7f142c9554dbba3d21e1c1c987b49b6f03e489f4db5a24244b26d9c24d1b574b0431d4da787b210a25f1c3d90e760efc118918a8afb1de42be87d90dfe23b45f14d878dde14b26bed12f264135ee124934a9ac335841bf8ab29ac3358478b83691e1135861b383811f6935663ea858b1a59351e3d887ab0fa9350620988489a5b56f42994d299a363052693c3d72431349666c925a9a47437c7bf853d22112f9e5fd8c0117ce4c6c5bb4d1b95960c9c5ef4d178cea19dc3ea499798d6265a663ccc7085934562f794089a271864a0e4c2f8d6230ba688c31325b252ea686c7c7085d341e8e8860b0cf60c72681c67d217e42ac2628ed69a0319d433d925c8e2f4c84815871699f317c49f84cf782c20e9238bc1b306351c4638887170c1533b6119831c84af095c08f4c69878e31a2675d3210365339e3e2840499cb18ac1cd872699c70e640b74cdd898200ec2264cdba84a4ae4a604bff872e0af49cd4bdb97fe2f6c1938ac6836f01140db817099b30f7c9c24cd187ee1702664c31f229633da602c67b18092d8e2ff8b62998f08cc18f4cc589e2300a65cc03f089932ce07780e9095d32c636e833e800f18440034c718076184431b953e986f039c34e8c2f8fc21b4a613c0c904b53046358810c981f0c342944c0d8f8e1f443694c05a9760b94056831e9783545c60d4bbd8c32505a5d7c7b3276d2eae3d994fa970b1fbc92548c18d5e4c4a2bfc4ef0afd153633d830729e9133e397817b09e61a8c07284cf1182153219ec6dd06c60cf20aad24302a92b3e3a28ace970340fc1b58f4296cb4754a954b6385ba474a06ec62b01b92d86340858709612d6e05784d509592c56a058854961f131ca304b0d8dce16042994ad186da0dfc1c18f4695672acc1b5837d210d2ace7b183651e991c1e1ad8706952b431c2a390ac906705e441993de95230f9c9c24a87848a02ec95941fd8392104c0fe4a7d8be217fc3934a6f8a8252722e9c5d3259929968a58a4384664b02518d2c506b1279e0b78e689313188c34c49818c2e51f24bfc0452b9d25ae2108179108125763f583e10851255e3f58ab292931fbc21449278f162e02491c413271d247e1b78faa923b56048dd491b8fd646c248cc7eb08592436308941a91fb1fac89648efa49e4b0c0c248e3a36e2d7a467c5f30d29232e20681fa853f1fac14f48c799c620644ae4899a0b63b042609070911b26dc9aa4807930225fc01547e9825a57223dfc12d288e57223c4c789239e3f6a3c4c4b709823f2a39cd4e329491cce3e6855e875f0ebc7638ecb09663b221d7c3af213a12dc84d43af89820eba381c61119711bf630d86950df317e42f8866c8dd717f42fa866c8c8b180c2fb86948c7718042fa86948bb74b6c10845d1a90239c40fa8eb6867b18dc1d58655121221dc4398297001a0cf22e3c051233916261828fce84c3098404e87f28ac74c0449c45098c2e1ccc5c844e18f663b6a26fc12b0a7e1b6c29044dd8c4a4eda16ac5e910ca0b52254c6132a624ae4a2d41fb87920cdc398877b2ae6220444681fa868716744a04339846210ba147c8ef11c508a635c87d4823b092c067821680ab486c36940038b9a000c02a85c9023a172c2b08cfc8007000c27692fd0239000e08e80550006) (q (ReplayFast.packedGroup 6 0x26b453947a18fb210ec21f84410dfe441488790e90f4212ec29e955d128926463aa81e91432170c54d8a79151e07a40148019088215bc0b6899102925404511c5611509287e2b78990943b28742d685a914f1287652f85ab14a126b63aa89ac943346dc0f48755087a11042e28a0126461f343e282370abe285e91b85728f87290c4b647558f861d5411791b2942b15845294a0389fe293a4e7c43b087e110486a90ff0a7a3dda4e2c43d087e1a8435184e313551f0e8db87c2937f3b944e78ef692fb1f7421e8441106a240c4b1c72f0e62258c52949218d4620fa3e1c7c31511225e07f8a028f871f0c52c8a730b3603fc50388970c12299c48b89c5137d225e07f8a0714b2166c27689170a02299a400c51716691f0e96b8a59152628545338df11242107c4e48a890b921df444b8a0712fa25b43e1832709ea200250ac92115261a8c50a8a88930b10f4220872f0e62261250ac41f1392225c7528a729423124c0904a01887e11042cb94670b1d278689d945a93af10f421f84411eea3dec2648f7093ab15940b649cf8a763bf24e6c43f08824e424e5c25325811ff621e84410e5e1ff24e4d1b7152d271e3e2912c938b13b43048a42937f4b7c4b648c3878a1fbc8e64897887a11043978731143d0896461889709de126411292669367172c2e48a7a935b09646d549a5845e339a4d0c43d088228b49aa8a60931713f452647fd8e621ff23c9c43d08821cbc3988792930b29ec9aa8a2e93071b84433497d8d461a945338df1140d25ee0fe869492ef12ec85e497581fe28024b9c4f5150d25ae014801f004a006440349478c32547a39dc73b077921d61d587e910ea216c4194867825a0fc419f8867238d11263fd8448926b07641ff492386e2515a449c5cb0b92148a14bc3a9052d224627e85c2910b1b3c34c48358d4a1a8c4fe8df1149d20ce31c89b28ffb28e49aa8a848eab10fc22087548a0f1abc21f843d0a0d182621e843f1bdd141e28084e283fb10f421f86af0a0a138a0cec507260503fe07f89cb033a07f22dac6b1226107f6014801926da07f42da816b236e288c4dc8255085a4db430285f50fd61c848db82d90c122a6c54b8b4d1315182620c840b149916d6302936d005207f416c835701da007c2fe85b315220ab463d831e87f3398454d41fd967e4d4a0ced2d701fd05f62da8a5c81ff03fc0be819d07f207f4304895f144518261d48c591be210fc220895f1d8e0b64927912d0f8a1faca31860913ae2a444194609952e232c522441795a22aca0fec99518b20fe44de819d134207f41e283e907ce26fc4ba87310fba091c0bc8af913590fe68db92c313710a7e1f48948847b1fbc2f6419d833a26541ee81fda37226e20f3c7eb085106768db91d707ba274a0bec0ff03ce05f40ce8aa707a2475c4ca419d934a475c1ee89c682fb05f40ce81fd23ad07fe1db82ac83fb07f455383d712ed07f64bd83e7138d06764d28aa7132905f60be819d154e493c4ca419da49e26920becc590c0a17d40be81fd03fe1d24390819d0e0208f455389a513c2105c961904d065228d211ec9c70fb2091c21e844126aa273c8cb89cc83ff07fc55389a5146e08d6126936483ff26544ea829f138d07f65088aa7138905f60be8aa7138a0b640be8aa71392181401482d906ae05f45f18aa713aa18142fa802905b20d5c62c817d17c61c8400c8aa7051206448fe843d08824d540ce83cd0b3210343bd87d90e0247644a1892f03fa04f44d741fd9f92397c1078ab282fb26944af8a3281ff079c11a80ff02f9067651c8aa713ad05f68db8a33154e274a07fc17d047a0b6462c8df101fe46dc54d8a450b3237c45338413039205e421083a9048a007c2fe85cd01ca25ac3fe822d128e20d444881fd07f202dc167830b04ee0ab49c7915d0fb62a4a07fc0290c0a0ea41ac819103d206745368a4d0b9a03fa0cec179048a16640ce8a150832051c1e3927903fe02ec51d41fb82f2108493b932e833b05e421082450b3207242098b8f1432173407287fd106a4e2c50b417d847a0b6462c8df102fa03945368a3d13063364a46819d1432232c535417d847a0b6462c859902fa18240cec2450b3218140148cd9291a0d5c0fd85b3146e28e45088a290fb21c043bd8413033a02ec51545b384a60f5c0c18d0d077d07ee014843f088207140e581c9148228a42cb83d70306455a0becdf103f60b6421f844102fa07140e581c9148225f42cb87c5246d07ee2e585cd14ce260c2b28a6082fb0b6412285b3126a182466c948d110a05f44918973291a46dc2098a9703f6288a442c935084208b444288911126248e5268a1514960f24ad648939126289c55083c92aed224e4a39379066e32843ec89228b6710841d482d9048a181400f85f50c0217f421e8441112621040bb817d0b660ab44b98a1d12fa26141fc855f059e1f4418d4a1d99b252342b48a1d147e232c5414973932215a454245b38b6618268db898a8b6710f422092a1251e29fc3e3855e847b17d4300869c846b25cc76389490fca181401480250c0208d455393e106aa39c42d942358fca10b43588233046a08f48a587d5076e18224b9c69103d2009400c80d512e6079a50fca3326aa29fa4b9c7e5085a08bc8db8c591be210fc220851314b2290c05d8eef0f56165c4b4ca6709322a224b1d3551455) (ReplayFast.packedGroup 6 0x110422287250a0e10c486990d70a7e1c147b291150d223b8c854857d13b910c607f86911b9206742fa8605088a1c9428385110932003c21f84410861111624c819d1b92003c21f8441088a141c24e8519086310c44f2449d887610fc22082ed0a22434c86b853f1eca127477190a90afb10ec21f82ff20a11446176843f0882144488085471eea1274778906505fe42e2288c2ed087e14ec29e8f79093a3bd483482ff2179141e21d843f0882435487f853b220911160ce8dc9001e17d421d843f08821ecc86a90ff139e11142239339073642347ee90bb28aa0bec833443189fa10c224ec20f167d12660ce8dc9087e15ec24e849908ae141c3d990f88a0f142c07f4499887610fc22084990bae435429d90fe893310ec21f8441093112762bd819d01fe372430285f5087610fc220871f08ae142c24cd0d10a7643da22bc43f21fa175c882419d81fe372400789c90c0a00a42fa80250876006421f8441033a15ec24c84fd02fa37cc38f8a4d0dfe115c06a851121be442429e828f1efd12660ce857b01fe07f46e489c90c0a17d42be871f09321bfc22b8025003212749c48dbe893b10ec22085c30bae083c69144578876141c2eb849d08ad1266547849914d915f607f819d1b9218142be85bb0c7617f434893fd093226c42ec89ea8c7716ec07f802500321a4406d45fd81fe07f42dd89ab1b92181434893fd13d2176605f85d708ad15f66f680fe8af703fc2cc8dec827b166409e8a5d083d0676007843f0882067427e8a448a331a4407f4507a1d212ec782419d81fe141c4b440ff81fe06745494311887e110488084b3221106760ce831124da18ea188c0ff062213fc534431181fe110421f800f149213f454684990a3206746e480ff088210fc0078a4909fa2a342cd90ff0b7618ea0cecdc901fe110421f800f149213f4546859b139226f40e58a93033a29a424c856114ea2a042bd88f111ca15bc9b8898e833b03fc5498441087e003c52484fd1b920c4421f843d03390c464de80250876006421f844101aa25c405d83110afa29d47738ef10966175c77b457d887a10fc22085d708a50c46546859b062214662b08a74893b12ec86f4457887611044df441f943a169c3bb89c0862310ec21f844121fe438425d8efe81ff372400786050bea180421d843f088203fc20f863b0622297495b8a410b360d0cab6906720e61a642a68725267214641769049203e0d6c433903c8623107c07f8dc9087611043d9883b0622003c0be8a44883f03fc31d841f088210fc27e91b70863493c2df441f888210fc27e8dc90c0a17d420f871f1b960d0a20fc43f08764adc6e486050bea1804220841f0e4a10c4ab68699060e4ce490e4431888210fc27e859b0b5204f44d887e3049e07646dd8214883f1e1c220843f09fa1ed43f1813d068710ec220907720e614ec82b43118052006492785bf051f15bc0b640ffa36e18ec07f8a0725ae0c9c4b6413d8b362a22007cdc9051e1a9430285f50eaa1c7c1f789c90052007c0128601086210ec2fe843d087e110437f85a7027a0d6407f82eb055e003c4d6875503a316f42e289c71401003e882910f21d243d4849903720321b840968445088e18e4339800e827b0a3c35285a713921bfc30285f50eaa1c7c014843b003211040e8813d1bc648440b6856f0f4104f61a181d1087a11049aa86a513921f643bd857d083e0c446f989af0b9604f448086a10bae17644e289bd0da619a44ca431183a210f422093550eaa00a42e2831114010d0e0e8843d08824d544e4857d005210fc3c98df328c60c462b987c50ef9074621e844126aa0ea414786a50b4e272437f87d90ef618142fa87550e3e0c44397872b0e5a26144aa81d1068616f422b880124cd115e2fa8601093225ec4d04343886210ec21e843f220a43a487a8499093a11144238456862310f4220935513660a3c35285a713921bfc3ec877b0c0a17d43aa871f07de107c300843b087e0d0c88290e90976111422394790f3a153434e8695061224f481b82ed0d7e41dc7f78901062255ea1a1c43d08824d5435289c9051e1d542de863b13661f643bd841f03fa0d0c5318a7b027a24043548896827b1bfc3ec892b16e204f21a1c5a70dfe1f6420f834314c220fc35489748687169c3bd8342851f272435287d90ef610f42208a590ffa37cc5288a550dfe1674147935514a60d0e1a1880191da24f43ce428f94a21a9452c87fd139237cc52a8a2b0e620a3c52985650b921f643bd841f12d60f2c5bf892b120220d49618a5a8ffb15f44d447a18afa26e23bec1832a060f5c8ab428f90020a3c1a146a58eaa297c3aa843d08821a949aa8a850afa27044e48a790eee1e8454789410a2e2a6c47888e526e2287a3bbc5991bc6372a352c57d0eaa270453c8a9b1be6297c6e587550afa270454d8df3151e272420f8a790eee28e43528a6d14be1ff494c88f111ca1df2490c41f0fba2482352c5c90ffa10f421f84411be207f45078a9f0d4a1f7448188e910022a1427f84528f431d542be89c11be62a6a352c6a90d4a29b40fe8a9e8efb20045114777887e11043bb877d28c62a3a2bec1e90c0a17d43aa871f139200a421d80190882287450c85c31322104c3d08a5514a22964abc857d02da159452947a19322104c3bd875503d228642e18a1d0c0a17d438f89c90f42)))) (q (q (ReplayFast.packedGroup 6 0x282c2188cd913ea0cdc1e4907a885f101c4fc843b085e101c4fc826b04ca10f44fa839f073a10fc5068413133a565c45a443f885644cc148443d880e27e4205840d133a10ac50643a384d6099437b83a31f5a0e7c4fa43a38746101c4fc89c307ba10ee4fa840b081a10f4506441fa5ae4b7c32243a3883e27d41d18a0d0e02282c21d841f13ea1bdc13582651f590e8e1d1843da49e267220fc3a3133a565c50589ff0dfe493c50643a38dee09ac13283a3083e27d2217c3dd13850e8e1d1897903d2009c132801706b6051c0b58f0d04d62b421d1c3a3141a1f94129842f08630f9c4e1442386de3eba1d1c1e90dee09ac0138265002e108c2188979074605ac1f0839e87471bdc20389f9074610ee1f489c2874709ac13282670e760e8c4fb89f5078e0cdc0a38f4488635234211c6f714161c044fa826b04ca107e4e183dd073d101e135826907f30ffc11786c308010fae135826515663f220bdc1e502f502361f583df0e45021e007825107f2021c046928925d50fe60078123247e03ac944433b829205345ca41cd8e6205e44168883125e067c9ef875102864daa0cdc6bb2055065636e86390c2a00d4219805f04be0d8c1d5883310c2217c42d88af1016228c43c88ff294a4fe403f844d29de0cec353849b09e203940cd8195039a231215dc63f057647ca1a1c40307fe1a0ca6743118eb61d943ea428f8d961b44ad942458c3218447d441fd8e6e192a0a9c03f02a507460e892cb20ce12cc82b41d1a0c641b425c9052833b1744805417d9dae42fc0f98f5a82f709ac1348791080d052eaac814a827b165c2c887850b8903fe30d869481bf185422740298fd617b2007c00f12ae003c2b689d2804b1f7c3dd401f9f4a4e948294019914e391a007c4450ac204f407f800f24da067406f8a4f0ade03fc4d48a510052007c0128019100e05b40a489d681bf04f400781fd01fe49b44d481cb033a294c0be89b3139200a400f8025003210f421f8df1260613944fe896701be108c122856f100e05eca13400f801e067607f819d14a1003e09e80ff001e009400c8a3b0a1a07444d4933729da4b4a0e8c5d701fe29440fe859f03d200a400f8025003211042b7880702da05247c0413d81fe297c0fe84451b92272437f87d903a2173409e86050bea1c7c07f843d088216743bc95ab08ae0a3c188893d099a258c48043119c5a175c70f428f887a43d42eb90ee83a3074422241fd81fe003c21f8441147613f452a41d181fe280c07f843d087e11040e88453149d07466e480ff139207446e4813d0c0a17d438f80ff088244240cec19d224504f607f8a5103fa10c407f89c903a207f409e86050bea1c7c147834308820c448874343801e10fc22083f91c52262a188c4ed027a07f420f86050bea1c7c18884c9051e00a421d8019088214d4908816d14ce10f421d8441242206e421f8df10c12138c375810d06850a3e30285f50e3e00a421d80190882126424e8535051e484224ec029003211048878543051e3e1224cc029003211042a0853b0a8e0a3c7c04311887a110418885410a7643c2188c43d088212720fec13d083e13b430285f50e3e10f421f844103fa0c44222824f0b9e1f24271849909921276879853521e9126607f8a4e888b03fc52c41fd833a107c00184ed0c0a17d438f80ff139210f421f844114be16f452a87d90dfe1de40fe851714a64d5422985651456293c4b584210e620f2c265948483fb000c27680ff139210f421f844121e6389c2648a4f03fa114c2b78a5b14a625ac4be88e926e104f607f800f087e110409e80ff1392074427686050bea1c7c07f843b087a10fc22090cf21ca111428b8a4f08a6294a222c0ff14a910c607f800f087e11044488a3a883f18142fa871f01fe272421d843f083e074486b441f81fe003c21f8441027a18142fa871f088210fc188910101fe107c52a85171429107e30285f50e3e10fc1888441220214d42de8506862303fc4e481d18dfe297a0cec0ff001e10fc220813d89fa28ea07fc00f1392181401485f50876006421e843f0882372407f813d09da18240ce871f03a2107c27e8df3149a28f437f90cf09660c442b7853d02da3de220fc19d1b9203fc09e86050bea1c7c20f81d10862170c3f6912c886313b4012843b003210fc8e5850727124aac25980d51dd107466e4819d083e18142fa871f027a003c4e4843b087e110452284fd0b7a2a6c28386ff096643a20cec0ff027a13b4304800f004a180421f84410fc206740e88a4509fa16fc96987c3049610c406782e7249603b450844318fc213b401286010d220b9c626924a83a3067409e8dc90c0a10fc22081d1086213042228ef127fa14ec77a44458c760672218c43f0876074422090d3027a13b4936819d1b921814014801927fa435c29f828f1ec9074609e84ed24da05f40ce80ff0c12372430280290876006421e8441096612dc31d8ee11dce4ff42648eeb14c614fc28b8e7513aa29820cec19d027a13b407f80250876006421f91cb03a249b49c480d51de612cc77441d181fe04f4276860914ba06746e4800f005217d400c8a451512299c4b489cd139e141c53f93390ad24cec0b6419d9b9216642cd857b14ba2a2209ecdc9093204f424c819d1b9218142fa84310e3e07442834431833a03fc6e489c90c0a00a42fa843b087e) (ReplayFast.packedGroup 6 0x52ba0ebc7cb03ad26063e58c6a92ff1f2cade497d8f9656ca4bdc7cb223125e63e594e492eb1f2c92c49718f9654924b7c7cb2a3925b63e5916292d71f2c96249698f964d2a34dc7cb0d3504e63e5813892cf1f2c96343178f960c5a4a6c7cb129925963e591a88c031f2c30047598f961d624b1c7cb22b106a63e581a892c31f2c89c47d58f961f5211fc7cb047d1206055848128e1049e09381eb02b125561078ce2917b1b6c45e494380664f524a0c0332701240630a8900927b17ec39241cf839e0ce249dd56f106524d6019942a925f0084174492d80224c72495c7692671247e0228097298524061b7901691ff0f2c9fc416b808a05aa478c38b07660fb20aac03f02a911464a3861925361142476c5ff0be61a62472c6250d3110de21b825d0c26194ca78890891232244651470198321c0460b41bd802250c20d6c013003602c404c81bd03591c6e02192f48e271c6c38985d891bb1fbcade48018c422002462c9e12751147e095853d0a3d22f630c80410a7648e245ad2d106b1225e8bb84fc91232e742d28c9a91071abc280929090f340ec838836d1f49219e7a18f3106da3c1a42fc0b50d0a0b9a12cc50304b1216e3e591ee8847108c7e4484781ee00aa0bfc0c5019605fa41fc0d1019217d241cc4f3159520d605494ec905b184c019880780c204248f1942890030afc8d2476b8c3a1b9c3b583990e491206055804f01ae54a431286790d3a120434c47fd800200340ab47e380824f4c4a34521825614823e1c7d10f921dd232cd56b1065195e32c85e30cad1eee32095908f4344f465e47538ea6152446e892c801f003c9b0479f801e341a388c00f0e211e76007932489a3003c2684793801e2d8a3c7c00f12fd119600784648efb003cad041a7801e069a0f1c00f03c5176e00785da80ab003c02a4779801e306a3bbc00f25b51d56007955e8ea3003cac94735801e1cd239dc00f2b4d075e00781d68e5f003c8d5472d801e2cf2395c00f25c1057e007815e8e07003c5c546eb801e543a361c00f2a191aa6007937a8d4b003c9c346a1801e4a8a34dc00f22fd197e00791d08c77003c3c7460b801e4a22304c00f2461181e007921a8c0b003c8e94603801e24ea300c00f235917f600791928437003c10d45f7801e46420c0c00f030105fe007817e8beb003c34d402b801e00aa2ecc00f0c1508962d086a30fb61de411289450f3917465748aea8b9f173c17792a68b9f3e641798e908b77003c0478bc1023d167648f8f9c8afb1f3c369452b897614aa2bdc0412b85159601c89808a33185453745178c321c0a288c61329cd077e1599394810b077c042450780063612266c0031b89132e0018df8893b000c6a4449b8006387224cc0031c35115e0018dd288a7000c6ee4445800636c2220c0031b3510f60018d688877000c707443180063862217c0031c4110860018e04883f003c18680292451103e3ec865e881301048a443eb85e250b21cec6e723e10ce62108838852316a488841d583aa555a038d22100e109660778862829716e408e40d39d4e0bd4741402789ea02f440f4017804e493c00b402384620f0a00bd1b7087627bc148814b004e0994011801704b20bd417c92d701a63a0a12cc8bd04b10a460a589ef05e20bbc148414b804e0ce496b814b13dd0ce619c82ed04d609a4013921d0052008c00b841f01a6259421883231d4d0ce613482650672103c7cb82ed073a22f419b439d84d20ce4207901a86730ce4176826b04d2009c90e839d081234d41ee8992873b00a496f89bb064a09a480d433985da008c00b80d3136a103c12c42918052099413382691f3e3e5c1878f8e83f7000c6f541c58cd20b22013c41f087a1104013864506724b0c21789a3038a277a013c02704ca09ac0fd839f052222d20fdc02703f6009c303826b04ca17dc7d681e70e4107ee8dc8a20804f10f422083e707ba0fa42fb86070e42009c35f864482f7051c786402783f6009c0bd896e83f72894961842f133e276c0e2c41b073905ee01480e304d609a4013898d153a091c4658a4702f624d41ff8a8b137607142e485a5083207ea013c26b004e099400b92c3085e05ac6b083eb073a1c044f9433984d6099c1ea8338888346dc54c443f849a4b5221ed1b713a110c64d380b912c910be3f7912d02950e761768023002e4b0c06982588523565c135826507c25234148839c881310bc20489e3082a269a204c40908162662217c9db1426103c4cf440784ca099c24789f0877b40ec1f8901c805300a413382692726153c18c43bb9f623ee41b08f1084b309941348259066e0e8e74482f31f2d0cde17782fd1d5509661328269268507368638fc506da4212014c02904b22812014c02923662832014c3bb13ee10bc1d1840713f2181c13585f70f2a00a44fa83370e4e421a014c42f077a267412692c114121f6c1d1840713f21dec3cf8943086225e420f8961048e00a41dd89f704ca565c0e68a0a80530eec4fb843112f20f1c1e589f5141600a44e143bd83d20ef44ec843b84ca09a420f955906150ef61dd89f7138610bc20389f904d6099413483bd13ea0cdc7d7902105de40e21dec2ed04d609942fb860307ba0e744a4843f0d2d0eee1dd83d513850eee135826706730ef41dd87c7067110c613582670862349c4fb4431a91a10bc20389f904d6)) (q (ReplayFast.packedGroup 6 0x1ad40738e4f254a042457382d115fe036496981848d6b010c15b8be11f1e3f04187817b1f7a11dc7df87a1297d05ee259800680c70b8c7e3801905da3a241798f9710be4cf433d80130036008405882e500c61afc961817b126e27941ea86b513fd24de17682e305e63e5c99e80ad003206b47278103156a02fc563417ba582094c96182e300320bb47e192a5020e1f3c073840307c20fa4a618b3b156a05ec55246b5890a0adc7de8e3918e23e3a0d4c611290e3372031c2ed05c63a241798f970cf60b9499e80b1015a008400d80131b22364c00c8ac313ca0f741ea82ef2b020abc2f986230c4a0b241aa8fc91f7a3ebc6da81a91e1a123c23f89371f86018c7df42ef85da19ec172933d00422b0c4f294b285c70b8c24682e3140619a400c82b90586280499f82ef05f61ad4729810913b5280e00c82e314020bb44fa825525be4b5c21695810ede46ea500c2fb05da0cdc99e867b0c36008405882e5105a52cc4f292d7158527961ee83e907aa039c4e2482d8c36005c32d87ef0d922772171c2ed05c620b434bc69711df23bc06c482d85da006441683e901ce0f541ee82fb066e4cf433d801b00420b944e289e513ff0b244fed40d055d279624782e2938b1f944df8e70905b0b8c00c882d138a0bb434b89f4938b0bf417d82ed066e3b7471d933d015a27148b98b22938b0bb417d833705fa19ec172933d003600cc30986bf0d96265c74e863700be074e0e986530646478a4cbc2ab0c8e25b4a06482d905a045c4f8482d85f60bb419b933d015a06b434bc50f26c50b8e00c89e507aa271417182c9279a4cfc17782fb0d6a40bc729882d204d0b8e4e282ed003227941f480e7002e010c04a82b701161a5c42f80a9228a11fc171802b1b6a09343bb84e3026e265a34bc04305de0bec17686b5205e3fcc5f0863720521a5ca1249c5803227941ea82fd05f60bb419b8ed71dba217c76a89c5059238ec9e6882d1da5271615b8e9d0c6e2714a1249e5803227944fa89f9a5be27de96b89e093eb0bb41fa8ac293e3010c1768ac325824b0c12991a693cb0bf417d82ed066e3b5c76e933d003602b408f81ad158638ec952882d01ce1abc3568ed30ace11ba08fc255023d276e17782fb05da1ad47298ff30066017c03f8803101a1fd445289db204a460c23a9029297e409a4edd52f0966460c81449d987664f3234bc90912221fd445194bf204e11dc34b9024938b242448887f5114652fc76984771da21a5e259952e8bf32f7436144f78c7e005c99e867b0c36006c05882e50bb241fc3c5840280334da400c434b86f63f2200cc9d700320bb427b834b0032276c4e282ed1f8e252421495c70fd652cc2e886230e9e3f221a5c9d700320bb41a584f705990d2e4eb801905da0d2c27bc6630cd2571ca59434b93ae022c04882fd0032276c4e282ed058e0d2c76e867b129210a4ae387eb0d2e1744311874f1dbd0d2ea6780a90bf20d2c171401993b2279404a82cd091a0bb44ec89e5012a0b3433580e713e2276c72780fd1f2e0bcc7448fc308fa3efc27b806127fe3f042648019090e3ef200cc03500fe200c259801893cb27c44ed8f9705e6279474449f3891e3f0a4f8c9f1091a276c17789d913e219ac4f980951ca60bb407383370d6a11f424390250c3203f427b902727fe018497d902893e7279419b49f193b60cdc4ec82cd05da02544f149dba6d2276a4f7c85b055d27ae4c080d693d3184425984c9001211324edc2ff05e20bec4ed8e8113cb0bb44f1d1d701b1276e9b489da93c30bb40c249df90b617621a6c0170f9e01ec303834d1725276e4a489da93bb259c2ec49db8cf64cfc17f82fb138a0bb421495c70fd61a5c2e8861b0c463a5c3a78e988697005c01582af03ba0d2c1a149d9a6d2275e4a48ac2938b271417d82f105fe3e5499f8e8693ab04cc01549c59f6e0bbc17e9023267e3b122cec9c50b39274e4e989d51556053c55149d58292053455c49d3955e2bbc0a38aba93a30ddc7d249cf99422dcc5a049cd9f4a3af41809046831f04dc0c749c986ee0dec7f349c587062e024e1c617007a524a2e7d285016e173c7d282f7203927061c18f5a937f25ac1aa49bd834e16524ddcb3b179926e64dc837706be3d224dccf5106d641f2424c4b9097e150487e478d8c364eda362ceb920a612dc828427d84fa09dc34e4423882e108c78644a7894e1e3436284ea908718943cf47a380e601bc11f45e1847246542f086b309d11dee30793c083d704fc379945880c7130430a803b0dba10d4094854722b624041b788f311362284121917d03d621cc48a9539067e1c3c0bc877b0fb21e8c424892504c2018c42149b58db6147a4d9c4ef189526c630a924491e7151c47991bf01bd26be010817092e325c4101823e935b4fbc37385670e4922ee45d89ad1f0a15047b349ad8a6a14dc7b648bb91763e224d5c7870f6918ee31f82bb0d9a18ec2ec873f0fa926a607c9488934f093491e49a3870647d2340c4af095a1a042c9469b82321a6a46ec1e5080a100c0d98abf09f91f2e3e588dc8e371f2c38d47bb8f961eea0d6c7cb03590a3e3e5828e86231f2c18849a18f9656fa4cfc7cb2ac126763e58d10932f1f2c4cb49998f96345a4cac7cb1ab1264e3e58d2c93231f2c6bd498f8f96351a4c6c7cb146108a63e5822893171f2c7f449858f96) (q (ReplayFast.packedGroup 6 0xb8e0bd834d00323a2433d801705da3f1c1718e4f020600bc1988fbd0c4a0cdc34c86bf07ca3f24307958708e23efa198ce4f02063f1c1da83311f7d0ed63088443005e018403f919f100638e43fa8b0f03650cc6186833108f23f0a198c61102061b0466e88a510e20cc2171c17b069a19ec00c82ed05c63ef424283378c4a0bee34c8c2f0d390b8e0bd8fc7069a3a244f986110d82041c2608cdd113a232427d84c708fe093e0d98414831f074c19494d282f7006400b82ed066e19ec0bd86b1031e1534127861b0d9a0bec8a5823905c50bee36786cd0c361534358867b002e18fc31d85d912ce2adc0ec80d8849f0cdc0c780a90a9a05ec33d82fb00320c3417683fb2a8e0f8c1dc922722960364a25954d047208cc016804b042a09cc1279001215e39648588f55052a51444e1424f85da19ec8a582390466085412782738c462c92127d14b04720bec176824f09c21b44358823912ce1afc33d801704e60d6c1da841706aa1a742ec874312d90ed636886b10472259c11986bf0d1a10dc1fe87d506aa1d141da958d12ea15ca139c61904e6213c3fb84792846194c31b900287c7143c27b43b985da005c19b867b02f60fec0c783e505f60ee485790b10d7e143caa6804b07c63d521f2c62307461a721f1c6131386213c3fb942307c50ee61768337031e0fec0bd86d10a9a0064358867b002e0ee434e83a312da1e1c3da86470bb225ac4b3933b03ca03642da85be87730bec1768337031e188c1f2954d0772012c270d0c91ec20bf62a382fc87cb05ec28783fa8773188c0bd868d0be617bc19b801905f60bb40c780a907f6551c368854d0d621afc06c944b2a9a0764008804b049e14042a693ff0771093e127941e8773010430c843707fa1f541dc82ad06aa0b341ad83e504e62ef43a3884f0aa61fdc23c84fd284616f445e44378082186420184170f2209cc5de884f0fee16f423c942311790fee00c8b8502f50bf61c18bbc857742641c18f4e84af19f44ce418f803205ec532801902f61ac419b867b05fa0bec00b82ed031e186c366863f0bb225f44b5897f1dbe449c76c869d0f2a180c4b1873f057638ec01985090a7614fc768861f1ce5063e17d82fd1dba00640bd8257185e0bec17e848f1c76005c19b867b02f60e8c17d82fd1dbe05ec35f83370a0206cc76a818f09063b421d1c68d0fc20a3c3d389de831f00cc30982fd05f6063a14dc6250d39095e17d82fd1dba00640bd86b1254a184c0bd86bf066e19ec17e82fb05da140434e81b30c46189476a8edf1da201042478e3b031f11e4769863528460e8c4888913086e228c42b93670df64f420bdc01902f603b419b867b05da063c4cd831e831f0cdc33d82ed24fa0cdc00c831502f603b407e867b05f60bb412b854d0b760254596829905360b34946818502321a6434d88ed0c4618940c790af1cb242c47aa83831c920f8e23c90a6831f13841fd823f026e51641ad83e3177a063c2ad85550f4113868f4933b082e07945de957f0b7e1384861434f869e17622ddc33704ae00640bd82ed0d2e16ec8c749bb938243024ced0bf097242da2ddc0a90a9a0c540768017008604542dd81dd133a060409b956723d2560212bc17b05fa0bec00c8edd1376048c04a8256937700640bd80ed01fa0cdc33d82fd05f60bb434c86231dbe123c71d811b049611e47698e4906b60e0c1bc8e7326223b1212bc0ed1dae095c091847f268a3ce24cbc7350c0124de3d6897c917b42cc2a090b4905b13ac2894807884e571c1198cc882f70bbc0bd47a1a186263c270c547117505ee19b867b05da49f419b867b05fa0bec17684e102f60bec17e8edd066e19ec17686990c463b7c2478e3b08f23b4c31a84090fea5184263954882f70bec17e83370cf600641768ed702f613864728ed082f73b74360830d09c24c8474e817b03663b52270cedd0cf60c543d084b3097e06144768ed51db613843ca898f2b8e02d48ed95271dbe0edc7388ed9117a0e0c3948e728f430104360830d074654bc31a88a51da621c4198810908fe38ea19bc3371436006227bc04f01ad0cde00c82ed066e34044cd925c866f0bec19b82ef85da1ad2171c9670bb218f44b6869c80c7186c17694770699006600c92df13ee0066176806300321994073866905c60bbc4fa834c85df4b04117867b09ee20b4602401980c62b0c17680190cc60b8c177834d18ca278220acfc109923efa1d1c6112a7d018e4fc8062869b0e8c17882ff1d010b467e382ff1d2d018e171801905da018c17882ff05a223bc740933d0cf6006c01082e5091e0d341ea82c913ca27f21a6c06305fe0b8c17682d111de3a5c1788e81091e38d433d82e5267a006c59186bf0d96265c73f88b303a7017c31b80350c22074a168c01905a20bb43d089f485a30d3403182ff05c600641768e911c6a042416882c916464b0c9528ab501ce10541f089ba85a30bb403182ff05e20b8c740933d00360d3400c82d115860bbc1ea85ef055d0d3603182e300320bb41a689f10f430fa407392a50d6b31940c2434d85fe0bc41768e81267a19ec01080ad05ca06b44f283e901ce4a940c242d19d2e3a047488e35267a19ec00d802101620b941a686d30f8a100c83f83b30e5253ac9e68e431d323a34307880680c70b8c00c82ed1f8e018c99f8f970d2e3f0c36089f507d2) (ReplayFast.packedGroup 6 0x150c45d450f9176151c90845098cee1e2c2ec41ad802206b227dc5d30e821762270c4670c95128e5898aef16222bcc4658afa88b71fb4adc44378e9e231220bc04d2a99105629e85471e01104609c91e687f739d473e853b1cf10f8e3139476876b1d0c39f85d883c7069c0f1859484531f7c18680290eba08a438843b192fa1c9219ec7470fa90c4e602831a85ff19ec2ec41a1829a0682179c7610ee21f52178c0ad01f50b461248210850b1a743c085d8831f1cd43ba407b835606d411f401980320bb4142926b00320a14189818f05da467402880132a260b448de807b2b8a0cf496f894925861b3c1cb82f107620ed402f82f31dbe3b447398ed70c2a0f8a179c01905da0a148de82f3020640c48128ab50c2a02fc8cf42f185e20bfc74d8eb51c6e3abc7568e6f0c2a017c1f1c5472ad10cf6591936925ae0f8448e418f86260b4400c82ed050a46f403d8fcf2616004c0c7431385da006403d880707120f84073831f0636331c11c831318090b46142920700310a16168828523ad0cc63a7860f06790a16168807b00320bb415f82bd07ba53cc19886271036004c142818fab8a063a142c627050a0c7c8a58b8c86630f9400c43259332263c34e43238ab2125217dd54b2a850b4617d86690cd6006415f936900f60bb4073842704660c7c2e8823108521f1c1e08a91236e3354168801905da0bec15f86692b8e0cc217dc07b00320bb41fd832305f64b9416542fb85da0064a79807b07aa0fa415e80e7064a063e17d83b507620f8c179902f031e4092192c627103600540098c052b8a271466387ef06610c8e1fd89f9152246dc03d83dd27c217b44a484270f8e1f243f5823104660f0418f85d108220b46168832506460ca463a441180320bb41984325963a0c9455483cb15c50fee17680d900324da41f2c3dd27690f8e76e818f1da10bee17882ff1d363acc71b818f1d59074e17d8ed6831f063c19281d2876b3fcc1798e9c8763394c1798e3a869b1d1c4cc43378562475a189c7c508050bee08381031cb50a1600b82390466084439d949080f701ec00c82ed05f60c4c4eb86271f9e0a1400883d1054d0c4e17d801905da0c4c4a486b1258208cc3138fcf063a0a14009867b071252ec738869c8627006417683132b8e109c21482330f920c74198c62729650c4e00c82ed0c4e3f3c142801100260e241f083d101ce0ab4ac087e51ce210b4a5d8cec83ff191c0ff42fb80320ac4176894905df571c0c242d185a20bc417f8ea885c73ca479684b91e550b4676282f320450a662a88257827a16fa0efc67d04ae42aa03dc01905da01ec31082b5091a2f4203dc07b0a1e27da03dc01905da01ec14c81df244a0f449b4429980320bb4168829923790b4600c807b092a0a64294407b81da047c0768019002e0bb402682d10566489408a8bd10be201eca8b877924ba0604a7a81dd047d0b4600c801705da555417194f30c5a46f4168925d01ce2b4c32f42e385da125432482e324ba01c42b380e685c75554168c2ed003201349af429985624da20d6c01d0ef100660d682ed00320fd496f81ac849f00d402f8298835b27dc177801882f71544904406393923c4200cc1ad0032018c0bd834d0cf6005c176850f0d32186c168824f1d120bec2478e34849f05ec1768063035a143c1a6867b0d32186c168862501fa0bfc7de824f1c9e0ed423c8fbe849f123c0d6c063236a0062032c3470055018e0bd834d0cf60bb4127861b110a05ec03282ff049e018c2438e8a80c705ec03282ff049e186c1a6867b0032005c0d68e35006a018c35886cd0cb6176436a897d12fe25ac74c8e931d0a185429d812d06d2037c44d88a110e6245465884110e1d0a6603f919f1006178ca1a41ad82f6093c30d834d0cf6006400b82ed00c61ac436686690cb60b8c31d85d923e60c4c03582e912d61cfc00981ad224a0262031c17b00c6093e03282ff02f60d3400c80171d2e093c14c8e3505f70bfc45982ff061a0bec0c78e7e85f7184417f867b05da0c5423c8e8d05f61afc36883e528463a644888331114625fc49f853b1d250bee0308635006a1844176869911da188c74c83310ca60ca4a0d94cd0a8e0bea198c035121224443fa88a3275224fc3bd82fb8a9614ec73691eb1d250a66247824f82f6019417f8e91049e38d474b86c1069a19ec00c82ed05f60cc414c8e8b03a639fa17dc33709290a660bd834d00320c5403282ff1d22093c71a81091d2e1b0433d845506623a2c17d8783254a0a345668b19059a0a641e283b115ed0cc6176833685f7482433d82ed0ac2159c58e8c2f05f606cc3118feb1d322c1458086ff160d093e0bd806505fe0d3433d801905da0cdc745817b069a006403282ff1d2e11fc74693451d221844a14890912221fd445189e903663a3a032c17b00ca186c1a6867b05da0064127869905c7186c00b86b122961b34adb865b04722772032c17b049e3e3c00c8e89069a19ec1768fc7061a0b8c1988fbf197a0194430880b091e5044727433188e211ec7de955b1c9d0b8e7e386371f861b040d483371f79093e0bd834d0cf60bb4171861b110a05ec1988e4f07c605ec7e18e89005e040c1a680191f7e4d14030807f10061fd4453824f0bd206cc7e08415013e12dc251424f9f7e093c22d43e388fa0b8a1dcc61b0ede1b3490a43318926)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf840fc8693249e1f944a687cf09a2197c1d287b50de620da0fcca1f0d2a07e41d248b58666061459187e5129a33b421647a1a9c645b2325c3e1145e039c325804717fe46dc247847f0d8a189c33c93b725ae1f945008099095e129403480670f0a13a43da87d114911a1634282eb07a651ba325ca2f0926123c23f86c50cf2294451786c50cf20f440738017140212bc2528a4d273222d41768a4f236e50541c6838b0692269c3d086930c961df245aca1d14020f4447681850d324cf49278623116a47e41d24a5387a639c46da85c094a332cc08f4a4f86161b140d980b528de29341e99414949b35f49a24a3ba17e3be486d8f7d221a28ec8474a4b89f615ca503ca071d4212ec8084537a1b214dc86f49738fba25ca524d4710cf2549c4c782d385a615ca523d22123b636da522d05320e2290e29d906a94830ccc3bc8b22807300e401e8e7489e72c0c66b84f319e128fea3783d327c528f6354811e947707c409347658eb61d944cc94fa947336dc2894a27808e0c145134a37861619ec07f476792f249f2389c7670e2528b65169046946b46e45fe464b8e0613a432582330f8e10b241ccc151072300a4a6c7e5129a331a519c65f063d28c63f292e2945f46dc5fe49d780322f3a4a6c7e5140225344eb87e5143a484c9cc9403129a0b644c687a7074928b675e8f3b03e22892515d2d70d2928a6875854521cd289e9029246944b414c81d9071024e3cea511c0d3170528862f79452943f2ffc0c294fb0cf60c2a467c5ff119d287600a91f6943719eca354a15a8ee034a073c48f01cd27961d9896b141923ce82d906909763b02421c61314251f663ec88431fa212f47454843897212ec74a47d99d1e3f2c2628fdc8f3f0ccc952479d802e210a0a9c53d02a51e4e3ec8a148bb7005c3cf4249802e176a0ebc24903ad12d627684b483430f340d0477b807e1dea2fcc6c90bf1049e01f88f2806f00dc093478ba7261e72268c01709a11ace2f887928d4b005c3524605802e1812195c0190655105e3c589e482cf1f740b343038606105a253c6b3094d0ee615c83b893571f944d54a1980824d9a459c091011622ca2b1c68d0d0e005c2ec4329806a158a013c329004d28561e58c7294270064abd432f80320cba4bcc67512f11cae135872a9423450429440e78e364b7c50095450912124c38d92df14024a94357902b01ce0ccc2b68a0e8667006419940e7a36e4b7c5008493254a1abc815871b01ce283e3628bfc940f402480384b71d3d1c6e96f8a01140e010c96180d4840f0834103871a941b1a3c00b872f0c0e192a505c96718312826804901513da3c7a503c69125be280424984890afa4b0c95286af205646dc960822f0b8a16542d18bfc940b02ec8f047a18b8a2814734840388062eea362c7a10d8a418c25d8ebc8b47168c2e94a0591323cfc82b89a31f4d280e1be837f1ea52806009919a93ff010ca18809893fb00ac170c1dd05c127e682d8fa107063cd24fbc063271927d686090ab0a8e3d6a4f9c37f06d23eca350c3bf183e0602168c0170d420b422e9c4b521f23be425d90da896b12d42e9454d8a72153487249f180360aaa152c2a5229527a66998d0b18f2245c66747ed96962dac5a987ed16d90b8600b82e1080927961a4840093c3262c39749df802e1aa20f0c02103c24bfa3bac7e70ee9271600994148b5b06cc18544038b5216b468f434f96522db45a5931b16bd0b86170834f08051d469e682c88df709e4164450fa422143c91188ba8ccf526c90b45d38ba62712304d4fd17d5174e8e586fa831f1a343f086090bee174a012c6670ea2522c0c782c7004a0b2a3a8c7e10ea21b4a0c7c7e10d1a1a1c1d1818e804b009497247518d5a005c3a842a18fc2099c15044fb89f61f522cec1430b3927767d88fe11fb63e644c18fc281970314065802a93b7160c2de49d78f0e52ea4e7c6e7228d27363c287d48e6f05840b4c169005500963a8873700492726567852926a9271686d91cb1dd11d7674a82f91f350bd618082f51d611c4e3ae871285ef40b476d82f71f89021601594710109270642f92d1291d232601094708f131e244648e8a933b0e9491e83588e27266438944b5898612d425f8ee28b3f33bc670859f1761266e2d18bfc92eb16a45bd45a39826168c5bd471f92fa1c7a4b3c5ad16f51d063a0864a89c31d0427048c98f123faa45ed34d2146130476644498a2e1122172c68305c922ce00b802a82bf09440af921e85430a84403488592fa25ac1d2487180322732069c01910e2034c18082f91f25034e00c80d290e300649a148078d0e1a342fb85e88fdb232c5a747a18d8a13042598eba8e8b051c5d8406380c627241bc8f7e8e8705e49de93568e7f08c44c5473b8c361a721e4c9cf07920f3463443c987922d1a388c96f23111c3e044928082cf1f6469b415f82ce057a0adc19902b51bee2598ef287930f245a1469b8bea08fa34bc623051e1c9a06dc98101b519f64bf91e68c771abc2dd457d8f8a15f2125c7a3054d084e12582128c5b216c4bd461f8232044c11f46038c26562a2f4c3b50fa916d618d831d00de16d22f1c06f055906b600d81ac8b7716ec24a45d180ae00aa2ddc567262500a6358830d00521f9c39a87d48b6b216c156455b8a86151c81b45598ab23f442a28fd48ab3150c2a38fee8a9b) (ReplayFast.packedGroup 6 0x259c2e249bb8e06138a4b3d23504312466841836b1eb522f61bf8cb6917726ec7e145d389ea332a25acba516d101b625a85d300da29720fcc1f918ce281a44cc99901fd223686d8c8f1fc50a461488bba906f323c7f0853b1fcd1d5673984b71eb11ce6883903521f2260c847414f829e0534593460b86fe0d9484544239ac2108a103c2071dd207d473a420783ee07c47b440998f5a1e9c2f440898d764c4a036c4c522c9019e8a0920880c7124c036806700c6045448c406d80ce018c02180990fd644b49e440678912019a034c54b298d019e034806707da4da4034806707da018c0218a0123ae0352033c063040e019c04481150222005c305813900da1c6e8db85728e1322342b9406780d2018c0218099002e28040c08a1d00ce4f22380d04706fa3e92033c067049a493c961912d12d21f1cab888cf06ad081e976870080d3081c03180690222045404492df002e4b5c4b0860b0309081e03180690222045404492df240e081c00b860b026e0e9496b94068bc317d423f855e840f4bb4034406d88fe4d52034c48f00c6010c04c806900da4f220d6c4e10bed01b60318a01143a010c04c806d0e3646dc89687c9035a34a2036c0430f3e2902034c48f00c6010c04c93c9236e018c021809900ce01a4036824d040e08fc2f081d117f91c064ff80628a9b25840b8450f8a1e22ec2a2854c8c9f21bc195457f97362e845cb8b9f0afe2e520e5cc9b19462e7464181cb14ee47ea2d1cc0b16f2168c5fa421f80322f320ffc613257609c20e3c0191a2504de09d8137047d018e2478062834718dc7fb416b86fa0dac81c40e78c6a068c44d40638912018c33c8a5101cd047e00c888681cf287450081ff078a018c33c81c7292a047c23f883701ce51c49a288b523ae571c0b594fb13ed07fe031867914a2018c33c81c7292a047c41b80e703fe22f452441ff892628040e39495023e11fc00c883700c6039c10f84a528e2131c384934503fe193c86e90cb1f9a3b9480487392981193ea3884c70cf2193c7f28e911fae3e44308803b098a52947f187f52a4e2eac44d8ba5089d193ea3884c70af6344c42687f50c9e1c0426285431ced1c0680994a521d9193ea3884c70cf2549c5d58f1d294a3dbc4d190ee843f047c03180e717b611fc500934528e1047e10f811f01d21d54327421f906e087c82090531d7a071ca4a8fa50c32124c23f906f20ba293c31a8855109e228c3fb952f0caa3cf43a4874f20da4eb444c421f906e039c23f905d20a6071ca4a8fa50c32018c33c8a01095e12c42638709268a3cec0ff8ff9294a22c442b8701043d22f600c909d1f7222f45d58d13214a151c29d8f511b1a42822cad5750b2a28a241bc8370eaa295451741ff80d607fc937925f1a2a20e63f289cc906f018c41b811f01d251c241bc063140251c2384c0450e1201b404c478997ba25f23bfd1890fca1e9c4b7475581de047a384ca1d008a05ac04c806726e613a2380c2ed10be034a327d47100c50ebe734858110750a4e79b906107024112112c5810a5d023e0a38f3e80c7039c2448063011e28bc11291b90efe34d43e2864523ae1d52112c0e7091228bc0e3949508fe018c981808f011246dc96b818517d60a4c2e98c03182a246c1124293823e03a48da891b061650541f685c50e5636d2031c489038e20e41499495078a28740e383af0c9e571c3c483c52372071c8eb816b106e018ca4f89b88c9f46e45f543af878a28d2149c489052646e41d78bfc852746dc0e3949508fe1c2441c8a1d0912039c5078019038e2ff45f58c1517aa300c5658d1b064e0b645fb82930eda0f64a5e8a588527124c50780190f1207e430981c7182e193c14985d3044a493c5bd840b03bd089660c870112ce089421f8c1285270fb41d487892a4600e4138884d10ee0a4c50383b314b61ecca854a5d9dca12f48684a5b87da1c8c6284a5986a2542a52ad1b701ce204a41cd1b701ce11fc3848838949f1444a5e8f3a949b1d2432a4a0fa36e12245074a49803242744438fb8947f0da41bf8fb0947b184ca3641f9a1ba07e487d49d193a23cea3bcc7791f51289e53e94fa943f414c7d2907113463cea4d3c0170c01253639592c9282922d65f68ac5064e2f62433cf111fce27b47e6420189ca138c9a2823304760802416d4770c091f6e79d838320e11be637c927c8ef33d041c190788b3b167443341c78912071a01cc0410071168e3ed8d408b2b55d47c3854322250a063ef87b4838f071c8dc95c701ce061421493690f92280450e882d0b2a19e49db94fb05020e9c02287791a51165623f81c701ce571c5178427046608bc21487c90f8a4da48eb91b909d6144c2e285950b4520b60e380e7145e109c1199369140210a43e491b9105a51c4247847f09d120b6362847b1059192e85f8ef903e23df22eac717147d071e0e391b7072a011c132864b145e039c31385d50112095496b91b104924edc3e2848f0eab28f42e283f70b45175698591b701ce289c69441f989763bea0e3c48f145e039c0fc936d04aa4b5ca9681c7023e061432285d501d21d5418591b7282a06cc41b41f9891e192c23f80e7140246dc0fc9471268a34a20fcc0e70c9607e48db8d28906f171493185a283f3192c50e8a0103f201143bc87c9225a47e20fcc3d101ce22d416c830b0cf646dc50e801708fe)) (q (ReplayFast.packedGroup 6 0x1f94216822f0d26005c1ee83d507d24f34164830523be26845578572951741b477c81031ccd29de2118bea940b0f5494f49739942318c5ce8c9f191225cc57845ed8bda144c01c87e5085a08bc927868b0d26005c1e2847904ae1f3c38186b709a6308c2df8597157e1494738857312b20fa44cecbeb16f62fdc6038b3117fa2b2c2058bf11409095e3f2842d046608c400b8aab04ae15cc4ac83e9132e26740fe42578fca29e42af89951072095a2f6d24f0fca00e44ae85ed14bb29dc5fe499d85520a9c323801b1072129212bc021094900e63f2842d046608bc9278039060e488418c851327fe125457480668073095c3f2842d046608bc927868b0d26005c0b7899d092a29742778039060a0c7418c87cf24122ae45454039892a1a4c00b82ed061606cc1518ae90ae6019c3a48a330daa00e2574c46705322a1a52ec7830d76118c4cb8572933b1f943458693002e144c35d847915de20e43b08a790ae5095e1e887e50bda25742168233045e493c3458693002e2674289849515d215cc66383190aa2308c0d98256933b1f9499086bb225e2bbc2b98a7910710fee61c810307f525de4bb90b083ab345452e406780ce12520b4c30b133a075416d816895e706cc8af4aefa44251bc6db4aebaada14e482a492d925a0aba568cad11ca128e668a8513155603dc155486788f228e20fccd150a262aac07b82ae8073390c43381f900712ba63498987241228fc8cc8a8a95cf233c68a8623018256bc27547139a2a1c4ca034ae39e7216a42c84ad9a85e06ec56c4a3f8f4e1eb438a8a3e95a708e4555416b86ce05ac7ce459f8f5a1e24392459b8b36167a568cfd9299a3fb2566cf271eaa3d84722954f1e352a9695b8aa4958f189c1328d15276e17144de4ac5a19a55f47314ac38b06149c55dc2f30ae51e062a88530810b1e0461180850b7d041675b9043208e13040824ab98562466255ac1bb00a24a72559c1bb253913ce2798f4907024242279c36706d23dfa277c4ef09e52abe0d68a8a93eb27d486090831eb60dbc5774105820a2a92555d3310a252aa6554925720d92aa679e8eb9097e3af2546d43928b90f6e15783db055504763138051072a05bc0b8811d026a2a342de4aa585da3adc8258e552036410c04e861106512a8e11c823304212a868028e5d215a40b4aa790c4953f107c18e4a9d9f4e221c82b4a998c4e4692057c0af28e1248620c8a9886db1cc44904297852e0dfc68990ea852f38f41bf837d1a2651cc1b68e651eda403c42687290c6e017c43b829694fb29f47ea4a9b86ce3c4254cc40d16e92a5e5da840d174d174e42384ea89df174c58584ef16392a5620c840b198126760ea899c908f03cc4234a93a1b6344c7f14a8f854652e4105460b98462a1c41c846309c613a407984a486db344c305836c94ef29dc5bd460b9a26182a53bcacb182a2f7c4b98c168fb3344c3ec47419c66523a235c46b0e81232629691e71192563a51fc85b0ef917f6a7b85fc92ef25dc76f420b947e4d3a102c20b040a08fa4d7c013135d277678e8a7718722d1425a49b7936e27746898982951b34549db841494fb29f474c4a8b8aae154423386f50ef92a264b791ba85230a443ec85ab06fa344c7b44a87802e1a4c2fb87b486db3ef4840836d21612a162b0855f08f2282429b4a838a2e185c30990ea936f3f0c68c90aa835b1f3c0d645ab9f8a344c85645a9936e16ac2d48c00936f2df42d38b768ddf12f426290a88b3f0a442cf43ffa5a226dc1ff4401973a16a464443ff88020ffc377957e93e72a547af488da1ce3c0c25d91028b37167c2cd85a917851646883910d0a76436a20bc1db0b210c8600b841707fe197c19044038806338241bc011261d14de44688370a6d07364f981cc9503302c2098bf494ff39cc25d8f58930740cc84490d11306436253ec4bb1fbd25e64bc80fe94f72f242068ba8947f28fc9cb49f393e63fbc1b2909294f31f343e884fa908b325c6308b99192a2bbc4228c86917b22f46444a09894a16fc03648bb982e2b2c5988bf318321e4e12387928073219c5048039191e319c86e42a3854622ea4fbcb9f194a104c64248bd93ee327a151c8bd1fce0e0478841d78546060c0eb91ec93d708244f54a779e26438c7c1853b1ed524be5148ebe8d071a0c1fe892f131910560d3859687f70fec20a8ff11dd529d656d80bb171102e658180b9176129ce9dc8791136d29be01f80351c89074e0e98107021238ea082ceb7208e041472a4a6d81a62f5250ec557143929ae05d932a932b154c4ca4a698206398a2fec4d5047d135e41f80c901a200ac09f855f09ae54542fe4a6787a616f2514ca2916ee02e4563446d831611b2532cfa514c72ef482945d5816a175252dca5b28452986107928288db03dc2364a5f815e12c252ac6790b8a01b220dcb7b08363062111c55304450b7e52a8bfc80cb0b7c0328400846f0b7c2008347080a00ac11b823900ed29769e482aa94b731fc48949819302035252cc39f280a0e9a52accc5159529460288fce949f293c05f80bd1575293e5d680b91601292610780d8948304dc1aa4a358a1606120bfc01702fd204e4098bfc945302fc05e8ab4943b1f543dd874694231874336432184720c82507c96115b1281e508920894031c0c12c42bb85763eda4ffc13706ad27de27a8af0939b) (q (ReplayFast.packedGroup 6 0xf741e8802b25ae34549b688cf04aa0bb439480f9019e0844039c121092a461c07785511e7201ca108c0cf019a044c4b0816c81f346c43e2830b22e6552c33d80ad24f500ae176802b25620f7c1eb8a9104a648dc68a88cf144e1f1407c8509102606ec5f58423054629048bb85130472135427e84050b7a0c1c8ee8be70a1e0a4207cc02b246e1f1495883df144e233c1298a9107ae0d4c0dd856901f208442e288cf042e4edc3138a76842f563c296850f19262fec211830900d903e62b492b1119e0d4c91b87c504a62a44a4680f90423259c1848a7681f3144c46783530b8a03e49db84d50c4e1044211850f192503e62e288cf06a6563c4a9859b0a1e128c6498b7917f6108c05d830909b639ea015c02b002e03e43898a2681f300ac00b82ed249e1ecc3d387ad085a08bc07c84950f761db42b9877d08c2154438a84ef228e05bc2cd8f7d21b6441c4e9853d15160c2454940f980561eb4216823304621e9c3458623002e144c3b68479007217ec35b885b1466095a01cc77d0dce1b8c612402b80723454467802b01f20c2431383050d2a4edc33b821105c20fe496892b5268e0e248e483550b8255fc1ea806d0a1e2fea108c03901f2189c9db8695061200ac24a82171532084423085510aae13bc4cc842512ce2734085806d0a1e166c5458b00842f00e407c86272b5e00ac34a867705e64edc1828309092a233c00b83dd07aa0ac413c83530c0a0844230855108d2155c2778999084a0c8ca3187770b7a085a191c16f12e613cc4cb4211807203e431395af0d2a19dc55d41e395da322c1938c5e83b32a5454b40f98056125401c82ed01f20b640b4881303b20c8c230855108d201cc896824d12d23c8407d41d983b244b43f5857283b3204c21f8beb02de0a8a0b4c3d50ea103e607c83d507a200ac01c88cf1026063207cc02b092a00e446782ed01f244bc409818d06b610fc230855108d201cc896824d0f9205a46948a45250d05a600b831b060e05a2039c5c515c601ca0c6ca8f17d503e601584950072233c17683dd07d20b241a993cd0ae61e0c2a884ef151e03e489687c50f9256eca3185bd031a01b40ef8307130626dc4248590831b14dc64340f982de1714287807388062a4a015c03900e600ac1e883d901f2189c1828695276e56bc0c68ad32569063668a8513060a4884313828900220aac00a88cf06ae2b3c2b940f980560f641e880730a2600e44678d1501f20b640f1818d08c24d541ff830703b22b3c2368beb0e561c1c02b9311049a25a426a8bfd1a5223ca0fcc3c510fe237c1c383850a920a5a0ecc3b305560f4c4fd40f980560f440398513007234540ec912d049a1f1c3e481e3031a11849aa9153078603e415585ed1472103c88d40f981f24bbc57741e3947600aa0ecc02b07b201cc28981d9264229720ecc073007234540ec82ab03aa006ca0a41d980560f641e88513002e488435d9327060e0b6c2b9846126aa2bbc0b785270ba103460e6817703c500ae03985130072233c68a84a50ace00ac1848627060a2a649db95af24422aac5518a5c8057159c1f68513002e00ac16c82a908da29748968db503b209343e3838b2a12135c108402b88f2144c00b81f9225a09343e387c906d24c8423685ed0192034441f802b0abe04fc67b45ed861650549f180ad15550da615482ad0f46076c57741f986d220dc12d82ad250607e2252c0730a2600e44678d1505da10fc1f687710ec244b44cc85c526221a5431385ed084645dc1a983550a1e4df4010942f19c2129414845ed97d239a428788b523ce31bc990443f92ba15ca093d00d20323ffc7918ea3024d0da61d2835900420074a1782ad03f34c84a0a4177820605da0f1ce631a3239420bbce95038e3ba2039c51309da00e44678d1505da0f741ea83e90c1211840bb81f90b8a4c440f1850905920abc00d801d00e64f241aa85ed07a6108c3e88533150a21120fcc51308c2345400b912d049a1f1c3e4836912ce0c2441f82c90abe07e44bd840f8b1a4f2a1b4c51308c2233c68a8017135e0da42af883f0bea09e42f64369a3fe04d40ed817112f61bea0f1c8cf06a6144c68a80170b8a4c444b984230612189c1588279276e11b40f1859b0d7a067e26d8e031ebe0da47a541778a26233c1e282d9244203e49908aef06a60c14183828d0c8244b41268967087e1f5c0a1820502ee1a1435e87ed048e067c414882b105e22044928933081e34e468e8cf3199a10343d2440fa6ae32ec654840d081d1af658f8b2115ea232c57e468599422bc46498c7d16961e4c6514641a622108c0b3c16715e114261828627002e14241fc82e106a917b64678d1505920c2c15781f9016a00741aa868489b7380c1c0836f2109059e6448ca102ce2d2c5ce8c831946090c05d936e88c7204c196c2a317d500e62f6924f08c6308c01c84950d160cb432086930d7a136c30487870f9e1f94216822f078a2ba44ac85bf0b2e2afc738899c932f04140e989f48f0f493c4ae8a5c8c130fa42b944638bda125401c87e5249e1a2c3498017155e14a40d68af714760fb43c38761132e0c24acf898f1072118c2cd84ef0c1128ee1ec85728f0f005c1f68761132e0bcc988898f107217ec23187870b360d4c2778a3a95b32b641d241ad835a13ea57bc95d00722abc574d24f14b92abe2f684950072) (ReplayFast.packedGroup 6 0x6cc1838aa319121f14668806c80d302d44678201266a00ac0e080630122022c15b82bd012a005c0bb91b7046e01a4185959f019244b43c787c70bc215ca034c02b0382018c04582b7057a123c04a82ed060e175427182f109de01a410581e3036e01b211bd1b7063e1e2c663823b026a1f1c6124201805607040fec3dd00c506de0b781b7025e081208ec09111660b6c08e41df95e6066a0c3c1fd134d02d605a8141805607041f48062816b46dc0158095046e05dc17681c1091e018c15b808b2366493c11980b5060e077c12b84e5021a13bc03440b582ee08dc01581c100c6022c04882bd091e025400b87cf0d260bb405a802b0382018c0bb8237056e005c349865f028215ca05ac10d00d213bc35b830b016a139410082e1108d05060488141030e0b6c4594237a36e08da034c1c100c60adc15e90531ff241747d2857b109a01a42b942378056070403182b7002e1a2c34987e5035b06b42b941df802e50bc23241818382018a04ac0950126018a0bbc47f005501de68a817680af181493f811c807309dc164402ba36e00ac30d803900ae01dc9db88cf1a2a03fc0678017060e0c243268a01123625e41ee83d507ce33e42468ab7256a17141a989bd02de166c2118ca1191215fc64181df082606044fb4077807200ac11b807700ae0c1c015803901fe19dc9a3861b2b5e4edc4678017061202dc896897912ca1f5c1dc83dd19f21acc246847d137613bc5478af11696327c6318247256501de01c802b00ee08de1f3897880ef00e40158077046e015c01c82530055095e18c854f0635094e00b830901fe233ca1789792b3e289c1ea82b906aa1acc2118972846f00e411b802a84931184277423787ba25e210bc89706a50846118855e840f4f8c1004057807200ac3b980570df901de3b7875f1131015e01582bf146e00e6015861b2562493c96b87e5085a08bc118805706120c1ca1791df0ee600e403b917123762f2c10383ed130a4dda103d42f07a2263456c40398ee61f94216822f060e477c96b924f285e0c24119823125620f741ea82b92b3e0d4418c897308461ecc01c40578fca00ac30d805700ee1dcc8dd8bcb0c7a25bc2468839131e182c10341f783ea07dc73b4207aa0a02160368bfc80ef1e9c38840578fca10b411892b100560f741f482b9057e015c01cc0170cba11f401c8a8680af0c2c3f2842d046608c400b924f25621a2c30d87b30f5625bc3be816f091a11f402b8077010a02d427285f9149502d600b93e3016a27f2042c0570616005c3f2924f198e4c8416d808483f3411c838837f1f49072e5048ce0834324641be83651e9100ae8db802a83033244640836d193905de1ea897b059105362a3905280b3053402c8f62828318140c3811c826f3df454589d2824f1004649411d883e0c6207cc24d049103462798f5b21820dbc84140cd953a05dc73188871ca1031e2b98b7b0aa2143c54040739176301a016cacb11760342015c02b25ae46c43e2802d00e6033c1ef8a271522233c59581bb0ad2171446480ac80e700ac96b802d07be289c54883d7119e34548b9954b026e03ac07482d100e6189c54c8289002a15a42e291e7015b143c6034073a2e603a4077947101d6552c168917515220f5c1ef92d701fa0bb407c941522ee1ca42e289dd26fa2f9c1488be8805b00ac8d887c50f8e4b5c4678d15123601cc513802d0612189c182917522e64ab4aa593b701d6101406380ad07da0a241558015166502b617d91b10f8a552c202812309da005c50092ad22e645d496b80fd07aa0ac413c83530d52050466883f70a2a0334056949900b2047455287451599047695b8acd12ee1bbc1b78ec2819b322495b8891024e318c18781ca818f00b401583092a964b5c00b811c80b3016441e8a7a815b02b45508aa4815b076453d841913d10166206840b179100b600b802b25ae01cc51391b10f8a1f1c4678255123600b402c83ed015a0c1c06380cd030206841e181f925a2101411c87b70e1107e64ff8c1517d6044c0778f0f0545068601592d7144e0ecc53b40ad8616015c8ba917301f219ec05680eb0e560baa02cc02d00564b5c0398a2723621f244678d15123603f41ea82c9026e0c1c06380cd019e49740b482af092a016400e835507f2108c6448ca105da15cc9d9854b192610042ca89f313ee19440d08447158a3f420d0cad104e245ac56288551cd6392c451877a826f09548ba954b12f500b6039802b005a033c0b7402d8056246c03992d71a2a233c09b83ed144e46c43e3825505da0c2c8ba917302464ab407c867b01d603bc276833511e252e434a8cb30e5618340168479028615cc0b7854b0abe477428a859917fa0f145f5870703f229f44bb88bf04e2213460b8b3117be300c3fa9297052e152447088310ea64ea40d04137a3621f241ea82c92ac603e418380cf24ba24b207cd17501f101ce01592d71236501c1ee83d100564b5c68a936d055246c43e280fd002e01cc1848627060a0e2454c827f22e60bec9db86a919a20fdc2cd81270b362ff495b8c07111a27cc09b820716f504de09b85470ab6553c73541379c96553c171407387ba0f4401592d71a2a4db415491b10f8a233c12a82ed04220e9410b8307019e01cc0668017022604dc1ac8479046d085e9b680170616015c8b9867b015a1aa41a382ea8423)))) (q (q (ReplayFast.packedGroup 6 0x4f450f417781ce0e94015818306b6061424784790a261f9489680d90ae6075435d8aef148e36dc1a38995036e00640bb83fb158106de06c83af17a6293c0db8eb883ab00ac0c2818315d106de5de8e8283371a0c3ea40d181a230fa0c6c7b10f5628744c741838056039c0b3d3e10309039e01581852562039a07ac02b05dd039e073806f02dd039e01580e725620612073d1b70056039c93580f517d504f65148ebc81eb108c04580f507da0ea41d993211646204c151857308f2152c1498659027706dc7fe40e780de00ac0c280e70276189ca3b95c7056246dc12b8972827746dc073802b030a1f9403780d9144223b40b3842d046625cc619879d003222f409d813d19260d5409f883a827b39c451691db10cd04ee0698c3281cf00ac0c287e500de2884476801701ce189c34c85f70cf226643da81670e8e10b48db822f0b7e154c20a40e7805601bc06c8a2111da0614211808b07aa0d541a99177002a008409d89ab23be48cca3b867b05ce183430d91b70b7e04f40cd81b30e2e20e426382b70e8e390c2a5846101ce00640bb83fb15b505de00c8c4e81cf27e43bc883b0526039c22741678fca56a207ac51303c50356675885e81a32b6c27a8c56819352e4ab18183132102d617a82f680df4afc015c02b00d2480403781670055029e1de90468057475c015408b8116029615580a506963c32052c37506e63c5a045c2bb14063eec1c08f0a80df493c01540658f8e29e2015c08b236e01bc68a88cf00ca189c05291c5292a00ac21382330bb62972052c06f00ca189c04591b7002e02941e880f514b90296032806f0c4e109c1198d15119e176c04591b714b90196045806f119e46dc03280b500d2189426e86952b5e19dc33d830b285e013c06a8177014e0294431840509de063205ac065011601bc4678d15236e2fac52e842704664e1417682d90f3a2cc460b83cd05b624845fc840b16f9019603788cf002e02d403480c907a218941d286950cee19ec185942f2792013c0328358816b02d40458cd900de233c68a91b7084e10a41d3839f04621f1c3e280d103aa0d040a1807283ab2964a0a89f1078103461d388cf002e4f2418381d5009601941e08a5880df46dc03795c6816b022c66c8063236e005c05a806900de0f4431280f4816b0b6421384292b8e08cc3e4831d059e0c1c60b8c15159602d42d48402816b171470185a30dfe3062045d1b7011601a4064806f07ba0f543128d15119e1a5433b867b052e08dca6b8257090611cc05a80d112e508de8db808b00de059e03486250d2a19ec97c830a81172a448db84270852571c11782330f9209dc0b3808b04f60c2434a93b7158e0b842e28aab09de08dc4b99097055252641e69328855344341ba90be846f4724a5b911f14aa3222045c16704ee571c46784290f8a1f1c3eb8427046208bc1208a91236e0bb404580b7285e567c183840504f20b4c1ab8fad077e22f45788c9f046e4acc1e4408b919e3454154830b0122022c33d80ff058e0abc4a683be82cf09dcae388cf08521f242138233152246dc16c8aa7063a0d4c1828fad02cd09deae38a9104ed0b86ad793b71556218a16dcfb7213242543828d1285a7121c24482cc85570ddc1b883791ec509de13b95a30fa6012c02282a9946e0b3214bc35505c20d4a148ceed1e063a542548e3e84ff3de425b8e7c84f3123c9ac42379ea242947dc89a3213901be034920100de204c0378237019201a4241832c84a711c42898aef0d7620e2093d2b107d901be11b87e5019201a41f383d5236608c4119812709da22f4277842322ee094c239848700de0b4c274425385b21aec4d0412787aa0f9c11b87e50d16032400b80690c4a120c244848705460b2497c8127225215cc1858137002229e43d5898f062a27ba11bd1b700d208dc90083d100d21f9454385fb1356189410a9128846f0f743f2868b0192005c03486250f5608dc90083a50a622afc27d86b914b908de3f283df0d16005c034862508e615cc53c88150abd085600a80530cc1082e8868fe3202642fc8858e670c1e0dfc4a04201a68e21f20fbc95b1f1101be244847300de0b220f1c4ef0545077e0e5904681eb1a5468a88cf0d6603d42ed41cba0e21e6c836406f89c613940378b92836f3c641c18f8c82fb07dc0be4177802e11c42e9851282830e2c559411d890e01a2064d4b700d300ac03482c3030102d600b88cf276e26ec277408f9506145c7ea860f1fa501a605a80690cea53ec015818100560af4064806907d2043408e80b5012a1f24896809707ba123c1768a1f02824bf44f388bd1776238c201808e828346dc2e2411d80d20f7401580970f9203e6896816e819300ac0c080b500d20f541ee82d9119e0d4c35d802b056e077c04a87c9225a0474a178177057a025c1f4848f2622032497e806d09de542c64440c9a36e15cc2de8527125101a60a0802b0382018c05a88cf012a080403480c907aa45dc1aa8353004204ec07c8307285e271c20240f9a36e233c99a81c100c60244045848f01f21714287937d03950326048808b057a1ca448f8133297222cc39580c9061501a605a88cf04024cd401581c100c6024404582b7057a123c04a801700d2108c8db81b712e61ddc07c80c9225a093445987c7042a07042b985bd158617820dbd1b726420c6c18f878b198e) (ReplayFast.packedGroup 6 0xf74391405980c600b4565806d019a1f6411b4029805250f400a4029802a005c014865b0d9a1b244be872e805306048db92c3005100b663b8bb1179216845e14029802a0e341cb835b0d12188c1768017258225741e883df0fde08bc01692a500aa1abc35686e7005210542e2899b05be42fc8368739060e01ca016c0150c461b2c38f4029a31a16b200ac01500521a440154029805225240168059018e07f40dc81c1074d031e014802d00b21a24347827d05b502b62b987cb01e900b602c802d060a46dc0e98029005a0054344805904fa02b4960824115962ff45058b7b17ee30645358c16815b4b0c014402d80b200b41d283a700521a24347801505da005c96092c307ba0f441ef91b70fde08c42b98065020a0d2437980ad018d0416347868900ca1cbc303846709f629cc2af40c78ae617149dc855f0a1e100c06385aa815b11cc2af402d80524b04118822f0fde01648db894907be0f441ee92c30d1e005400b88370ae607ac01682d9124e0a9c397860709c100b601492c3129201641ef825b25061fbc00a91b70b8a0e2c1e283d107ba52dc0a1868905da50543588cc7015a0a340db8bfd0b5200b495b40ad84b605dc4d484ae80db4adc54e40598052016414b81bf2581016602c80290d1e04140568289002600549609201240e46dc96185c502de08c43f78063002e15cc0f592a5092a1abc815855100da143c670405980521b3c3658297002a04140568305240e46dc96185c502de005c347868907da0ed43f7806308f227941fc8beb1596067c99484030e0a016415540ad852e005408291b700524b0c9608231002e0fb40f185c502de1fbc031868f0ae607ac9528055015a1ac489484730022190c57041eb8cb611f436489e0815b12542a880ac83c700a436786cb052e005408291b7258605bc00b868f0d120fb41da87ef08f2279453b41d9a54a1ac40b44105a36e00a433482970d1e07aca549201002e005418282b104de12542be8c0d061215cc23385510e5e1bd417392a525824b0c608822f0b8a04142028aa903b2078a137c6890d1e1b44365850b08f215cc03292c10e7e28320f5c0290cd20a5c00a82ed002e07ac606826f09120adc23f8a0d236e30342b992a525824b0c3578c11046217142af89e70a4a100ca4781d1153909be8db8017002a00a414b81eb0cd21a3c2b9826f2252004495286b1140909be33482c90afa303413b84950e5e154437a8b8513b107ae33486890d1e1afc17686d10d96120c2858479091e023c2b982c900ca4b04961823102de4ecc2af898b03d61cbc211862f0646324c2ca86531226215c137831e852f2524014429188b6158446040e782e24e7c073417d935e4e7c2f040298056005600a81e70d2201a41f491b709064804a5b895d08c500563a482ed002e255c196868f0d1219943f385710ada018c00a92f9296e4804894848308e60c2c00980550afa1b4c2fd80290d5e4bcc14b82df0b7a0bc410c9400802b255c196868f0cca15c4031895d11fa05f41448011002a0a4431d92a485231f9c2b685c50ae205bc2b386cb0cfa02b20bec32d0cca15b447e85c512ba15c40b7895700c60a4495286af0b760b7c9e4817c8523257419686890d1e005c3f386650ae223f40b7895912ae15b439a86cb08f21f54148942f137e29da148c5c500c61d24176834108060a445fe8acb01762de21a0c16f0a1e29cc53b432d92ae079c03492f912ba471450d830a8647324c65185a719110c7e2ac8f14863b1cd43ba417d843205f45bd43198c461c9410d859f0ae61b9c5e242ff9016003404042f794fe3d5217ac765280d0bc68768e671fc612a488542998d0e0a62175c267147d0b9e1c58ab485c704c440b42e1a5be28aa0a5c1db02950096348802485b7349403142cf81ee4bc215dc6b708d50abe13589d484d309a417f42ab82de0d3a154c0cf0ccd003e134800e85471f84403429984ce0e8a14bc79111b90a4e025897084f7186c32e85d884ef197424a86490591074e1fc83890852269421340739596074c545807303ea2dea05ac0b50eba0bda124c31f062608e48f4423794d23ba210acfa5213e414a100c0190402427c82183011d7108067cf8fa11f563e9c7ce879b0a821b74224406f88fe01ba0f1c19d1cd22e620c1c42322ee20ec4718bbb028e3d0c799837f1e0d05f60be864a81eb1cf437a855f0f8a2052073c12f0abd01be23e82cc8057039c0158185226646dc07a94b70056060c37c8a5100de039c0c28573257e036412d91f9092a05dc100821503c6173c4d594ba842b23b4a5b92bf23f212549d180d914a20d6c11b806d042908dea5b92bf23f212540c287e52a6a0a6210ac53718750806124857283c723b49d180d90b7e096c2b9817709fa1184a5d84ef0b9d05de12d857308c251c2037d1b708f200ac0c180f50a2601bc0c280e72b8e0e2c0bb8a5c83ab305c5f983cb166106de4718bef159230241238742831b19ec36f92a882ef2bbc1e98a4681eb46dc01581830df203d40738a2111da061400b81770c4e46f49858699171a17dc33c81b7092a1f941e8818d0f6906de5188aaa82ef00ac07a80e7144223b40c2801702ee1894a3b85f70fca0f443da9233040208520bbc0e70056060c37c80f5030a05dc3f283d1225a10b403180d9046612548978813027a2c8c199831e827b)) (q (ReplayFast.packedGroup 6 0x1f84441868d002a005c9d6806505925244145881b0022004c148931328e21544362883b19c1019635889d900ea074a02cc01b005a1f8434686870cd2005c22d805907ce06b202cc085003619a401687e10da6116c02a8883002a0f9c14c82a1056213b434686870fc2005c2b98065031e493c4d58839053a03642cd89a1039a016495480b4810b006c334802d0fc2116c3468687002e021491b81ac810b1f843d5885b031e285a02ccc2d185630746188917185101561ee801a8093036402589ea805b005c00d801529a201243f783dd013200b2024c7ef0cd2125402a862703b100b6016801b0fde220c00a94d107ba4cd41f383d50cd228d42b98059059201247348c930b3a532ca2c819f28964adc6704059946a534499a862705161a7433b86791332154c41d808502164adc66f88c700b1021611193b2805b006c33480150666116c1ee83d500320f9c9528c5b0fde534499a802d011e0b246198573187e313c40c85a7010a02668969310810b503435f80850aa612d461c850f00664ecca338a13049a0c344bd408586661fbc3ea80850a1e29cc0fb40858fde012689693b2805b006c33480150666116c00c87ef29a20f7499a83d5281a189c95e869d13321d1c2a98c4f0092143a00dc01b0ee600b202cd06920ee15dc83a402d80361db400d8571005a02643ab801b07b215b40168099002a493c9358beb03c2060a016c01b0ee2026407c801b005a1dc42b6801500b2061495283331cd2301a02cd12d0b8900b600d8059002a0264016856d0ec20212056c62f0bb102163ef83d9249e05bc04289ab015a279c60340ada4d60ccc10f89a108450216935898f0b7e23b4289833309a62fac10b859c80b305dc016c01b002a005c3f385670d960264935802d0d0e1a3439a8601064a11e4179896d030e17ec3c294cb1b0e4b0c0b784230a1e2fa2016c0990a02142c00d8567002a1f9c3b089990d961f54a68940d24d60f6402c80f12b760214174819b14a61e44896852d01b205bc287802c80b30f643b087e70d961f54935912d01b217141a080f51382016204cc3e10035021691d85e30635006e042801b2562018a00dc01b2562021200dc0ad003600540828085015a02641cc8756813302b400d8623002a0264063c8ed0e49026604c8495015a02143d687a70036188c00a80170e2a1eec2ec82690cea049c63280c6824f2c8c1e885b4815b006c015408582ee006e04c80170036188c04286b10d92181c3748181092a049c29480ad13960fb2093c01b010a005433a8623002e1cb434e40ad8fa22b3c1e181891181021600d8099002a005c04281270c46534439040858036026404287e10e2a1b4c32d8562810b021404c92a48037060400a80ad24d606fc04c80170036049c35783330ac2493c16f80d9262204f200dc015015a49ac04c81b70d5e1ac419986c9092a230400d81bd20564cf406986c5179d06de05681bf0132005c093c7e10da6196c1518126815b06040df81b70cb61b242b1847d0fc24ac48db896b0159078600c8bd4836f06fc34687e10132005400b84950da61abc0f0924f036d07867e783890022074a0dfc1e1002a49ac0df86cd225a46dc39d80d90cf629b20f0c1bf010b078404c80150ac21b3439d8679225a012406c808483c306fc366865b002a1ceca6883d10699074e3758551118106fe00a94d101321fbc00a8017254a44b402a86af0c4e06de06c91b705be21c45ea419f8cf206cc25594710f2207820bbc015030904163bf891c8133005404c80d9020a4afa09bc6230e3d041604c801507e9031e00a88ed1442005c01586230f660304a1f9477033a086495b8a228133026406387e5085a46dc0158233002a23b43118015002e28845c680c11555031e24680990a16140436581050d1a1a1c3f08015002e4b044e58233036e031c1f682a3076a17a4152832512da20e4172948f01a64adc5e740c7836e4b0411989cb091a026428585010d96041434686870fc2005400b835b07a2067c06981b3037e04dc1c58177018d06fe3658299071a39c460241378d1a1a1c3f08015002e04dc0d641b78032067e285801517a905de3d58a4a826f1f841d288850ac6191c42d819b245600744a741058d1a1a1c3f08015002e3f3c93583890022004c1e883df1ce24b04a5d8233129e06b204cc015030a142c04c4059a4c600b602c802d003224ba07ad2a914d9026696180150131031e95b820081332f5400c8a2908363ada024d2c30b8900e6838944f148500a62e585cd19fd008e2b88062802b00a4ae38029256200a400a869100d2031c00b8023002e00540148039226a031c3d687a70d221ecc311924f236e10b411782330d4a1b9c371893725f244a42c982530d7601242cd84ef026d008e3d3868b04521a4403487ad0c4603d404c83b52a3601cc18a8023085903d63d3868b04521eb41f682eb09a2331a063c029256200a4ae380150eda031a066cfa5208e0df479d40398d16188c1758715225209ec0488038818f031c0148691002a1eb4345801727c203d2063c017002a00a434580c7019a1a443d683d101eb46dc21682310631033634880690c460fb41c68e7125f2271489440c78052571c0148691240201a2036c5710e4500a603680150052289a039d2f924020c2a036c029002a2574a034029929200543b680150052) (q (ReplayFast.packedGroup 6 0x10c5f0423b83c63d0a11bc48d1efd08d625991831ef108761768309060a0ad47a18e7d1e5e3c947b18103013a02620d5c6790b02549c10e80210a66264c2f987b10da24eda04dc92928c613ac3e6809a82bb057427d41278432049a07dca611492012c1078217184d039e18480d901ce0e548eb40e786060c2407381ab0091039e11b820906120a0c11d8235236e10b43e3804b135e15349f6857301f61184073423b866e095a11bc30901b104563e387cd0fa20682088c1150222283a118c38f00a218ac94e8571267108be61f8adb09e2312a114c09500ed088e33c88e4843f1ecc13994d1281a19d49fe86230622086e33b8284842f013c0da81ab130108462a389b08417013c96f816f0856289a100c39502dd07f6241819e83ef00644a5415b86ee056a0f5c5110332459c04141e5a8b6508ca3093a9099e4fe20b4c169061a210a0f1c019147a50920f0c04503724cb20eec0fd002a1ad20ecc2cd03a701dc01641cd8c26296a04cc05f07d60c3c04c82d510d5070e0278014837f4b7c00a4183830601a20dec2bd00ed06de96f848700b106be00c9536835b057cae341a3a5be0fd20d0c7d506224ba410d40c98dd20e4c064929c833b11cc271419b8f5e1ea438c896f0cd903be077823e831f0b1c031417d825e187a0b0c76d2a35049e069819d01d9045e1d083a502be481c08b8076803f41044e8801e80af189c02b8ecf0625015e02b80510c4e005c093894902c20c841d094b30e2a197c124416180ae049c4a480510c4e05841c883490c0a52cc1fe8281005505860b083491059058619083a10f6652ca093c627071205f419040578c4e015c33d81270d621a62093c62700ae19ec7e7878b03ba049c8f4827c81af013406b955102c1035e0268627031e545c0c292df01ad063e3588c2082c3013431392d728963b3c54f411b8d9e49f2012c3e9004903b68db8b8881d719e44c440e9809e49cc0cd40c5802e063c12a804f00c610b43f581a3018a03a407580ed0d520abc0b081350341031612a811b018a080c34d41a384aa10b43f591b7009e15ca0d0c9c907d9067e027819b80c6048a0c7d2df00a602320c6c06903090626a41816e830f01d423780150a06048a0c0c36f2a8105f6182817d030246f40c1d2df00a9060618283e282fb0c14313947705620afc33d830525be452cadb823902fa05fe0af857d2a7905f696f830529e601520b2c69100d1058e6db84eb047208cc11d87330c59057e241805482bb0aec0d3411d8faa0edc4f74105819e4d8a03bc07725be4d8c96f811c8133525c187864f10b901de04c8105156e09548c78076827b1894034413ba0de3e9472b8e4920b9049e0108347297501de96f92d700ed04862cc8218820b0f9406d40ef8aaa104206dc1230133120c049d2df011b01a49b1404f8126013a043d33b14cd013e0278251011a021c0b2816302ba048c0bf80da811b013c128808702ca02340bf809881b7277c149409982260a4a046c04f2a76552c07480eb05a1021e043804f019e4b7c95f408785f6013e9c28a910ad215bc049804f04a2064496f80db0906121c00b83df07ae4b5c8c7808d230246c48e285c516561c3c55b80870f8a03bc15383f70b360262077c0e919661a042f885ff27b5036e02792df00d1023696b808c809f024c2b89369027a09440d7804f009a036a027ca9116de09440938ab7050e06bc0dd8a91027a036c027815f07be0f5c125856f00320414128812101de03ac96f80fd1e7230f47d28e571ff204ec3ed8ae482bf2a4496f86f8824f15bc0938a9117a9049e2b7813d035e187c12883d707be4b7c548811303764d4406d804f0ad22cac0938a210559049e00c8c0702be16fca33858503ca1f9441d87f9024d057e0af897517f9057e734839d2ad904f62b7813d25be34d40c2413d84a2046c076813d01d24cf209ec3df027a49ac536813d84a2046c07680eb01d2048c956954b091a101c1f381c302be09e41658051257a0abc2f785b312f504ee2f7893c824f1c8c3c487250f5217bc8e1833c82170634a5940f993720eea078c37b27ed031e30a87fa81333ce41054097987e26cc62b408f83423ec454d8fc2810b013414440658b1a12b202ac0590132006c016801508fe159c2b08055010a188ca1d87250f5a1b8c032408580b202642b3802a80b3026400d802d01220b0c04b801700b23034078810b02fa0b0c15e81050d7e152c15b847f0ace158404780f9010a188c39187250fc201963738064810b031c020813b010a242448887f5114645b422790610a8e3cda085c01b005a0b0c15e80f1020a0adc04c86bf0a960d6c23f808e820b09147d0861320b1023e07c80c7128e213442787f50fee023c82f916d1ff5031e0638fa881f3413c7fa916d115e2444a11905881eb1e844a340f1803600b41618059002a1e7a063cfa31f1a5324a11401fa0de007c82e409980360fa400d802d012e1c6a047c6532846068a042c13b2aca1de202cc48f005b006c1f48015005a01643118055018d01961f3842d042215ca02cc02b005b00b41f4801a805b006c01687e111061a34334801500aa01643e78c110d961254032808505925244145881b155200440098291262651c42a8858f178e2bac6704085803619a402c86cb092a1ac4158816880cb006c33480590d9612546088055005a) (ReplayFast.packedGroup 6 0x33c5bb414f809e4b5c48d9369236e047c1ee8bfc823f07a40b7811f118e1c8c004411f83d2047c5aa814f1691047e0a38149190d045e2859290821702348e241098dce50fa081c1bb273d022e099911480af0ad490a400b857e05d2003c00b000e015c04a806fa5f2048a02bc00700163d6c0378f3300ae12247224057802a00640848ad6800f002c7ad806f1e663d5408f8f0d0c4e022c00a81031c8a544c98594a71ec20acc02b86c11e3618dc003830f03523c9c99f8e728207022c00a8f5500de3ccc08f8f0d0c4e002c7ad801902122b0408186690cba0ad478d805f049e0c3c8cf830d1e4e185408582690dd20022081c08b002a3ccc00c800b1eb604241998f610d824a940e6408b81264da2005c4831eaa024c9b4806f1e66006400a89e31ce6123c7228103001612347b0406f8116005407e92df012a39140378e73027a048c0178627022e3d5c030807f101a244c241848d1eaa024c17b8f61098a3d3c9db861102ce092c004411781160054037809515a901be045801501fa0254722830904de3ccc7868019088615ec30c809310a207dca62886f00c23c6c7ab806f181e0caa045c017035607f42418f550126123424784791ec239145378f570116087c7af84b91eb24ffc28080ea811718447a7800901161d3c1259589118a2444786854b11464ed449f81170a7614c47ae41fd83563d6c0fe8f59096609be97c8f5483fb06ac33c84811eaa024c25f8f5f278609cc7ae80090a76022c5de8f0d009a481c9da8be125be223a045c35b276a022a0d5cf33066639cc0d58f5b03fa13042618f551ebe088c03c8487181a263a0d5c1ab09060bda0d5c679090609bc7228f3302363d8473981030032005c7aa8093098a3d3c7af8273001206ac3a78f0d0c4e1a6418e92df15bd09be2478e731e660ccc7ad81fd098219e47aa86250916088ca748c3683573d544438d1305ee14ec0d58f5c84db025423b805484c341bc820907101e23cea12bd06f0c6a417212ac7b305e908761c1821c84a71b9c9d142518aa25082126c6f329b9092e3a7945a82ff06640bf4175811a05d2124c08d037606263b68188845b15441164245807e151c063423b80c218e4a4b422d844a008425041c983924e3c93a8d41128a098402d822c846f151c30a81290dba51320cfc309033d024e0498054818f031c06f419f833e005211ad2df0d3102361ee808c83fb1d547ad408d811a015400a91bc811b4b7c046920703f908be2399344812f025c96f822e8453085c12d916a843b00f44e193a705fe21520f3c5dd0f5e17120bec04b041e079c0b6813102fa50ba0f3c20f0096085a0f1c6112845035e18480d6816703ccaa94065816601920eec83501874b7c06141ad932a19f20d1c64515cd05fe1bd94a282cf1ecc7af413da5be030c185413982be1b4a02cc6ab25be016400a829a81ff28a40768b511581006e00d896f0c3619e434c8a8901fe01a4249801502462adc16293cb0bb2273c3da401ba5be19a400d894881874b5c061818481b701a49b440c3a6d24b5c33d813d0d2902960db87668133005404a924c80f31894a20402da78616042ff8b5b0a66545409c400980f23dfc04c8f8b001200b478b8f430032005407e809502fe393203cc0991f1602c403c800900d23d4c7b6802d1e2e010430c8f43003209c442787f70d8250a47b980a5074e01bc5f6409980f23db40168f17008218647a1801904e2215440584931c9a12347bf810900fe018423e8f728013002411b8009005a3c5c7a1801900f23db40588235110d00260048f8b013200b478b8f43003202c472682cd030a2f5c3608f7f034603f40d640999e8606bc114807900a900b604c802d013b4ed41ee9206805b01e404c824501b600b204cc2451c9a189c7a180190162059c0618e7d0206077410e83051e5e3d8c04e80991e4a079c90a41dd81620bba061c0b10185059e1228e4d1e8601e47b68627003202c47c58167061239f4081800b09763de4ae393b682cf3e2c1228e4d1e86189c00c80791eda02c40b38e7d02060774005c6110015059e05893b502ce481a0eec4bb0d3219e47bc41a39f1605feabe81e280f3121c03c84891c9901e67a18f8b00f239f40d1817f08e63dca0e6c01515b9068e05881dc82ff0064058957d1e2e030e90393b50612059a03ccf8b003202dc0178103039a068c7bc809f0186203c402807908e201fc0308f7280f3006403c80b11efe048c0bf86c115b9073605b81a304fe120c7bf41a3816e02c4111848302ff01e40b4c1230029002e8cf800b065102c60588e7d020f06fc0d140b1837e08ec72692df020e05a478b8f430032040c56080b1056205fc368842882ff1e7c7a140b1a5be3d0c00c8ac10c4e3e2c11d8e4d0d7e3c94165805f0c6e0cbc186830f1e5e57149548013016205fc40d4169847639340838f8b04da00bc96f86bf1e86006408181cd15823dcc0b482cc820f4b7c33486cf1e863dfc00c8107158108ee96f80150011078e23c8f7280133d0c12589090fea124c7c5823b1eda11dc7b98635090a3dfc04a82451e2e336c0f18e7d00121324124424b89263e2c11d8f6d08ee3dcc31a84851efe091478b94251e8508ee2498f8b048a3c5c020848f08fe3dfc7b98635047509261208f78848b011c1228fcf057a02544a481e70055091604a80148483))))) (q (q (q (ReplayFast.packedGroup 6 0x354c21e85cb03ee359c33c8139042e1e9c3d68741002e134c2f484fb126e1f540d08caf2256030432383991aba355c1d58d5e842f000431180991aa610f49db86970da20e6421441398002188c2e685cb04aa175c3d986cb0d9e1b4453885bd19f604e468741f78002188c21e85cd0b96125c25c8d6d04aa175c3d994650d961b3c3688a710b7a33ec68786770271026621e8099042e35b41278d6503ee358c2a1826e842f10f410b84831ac5085e10b853d1ad610f400082718bae1b9c3d982f527fa276c3658310842f10f40fb8d63042e34ec1278d65092235bc137c1ab2a65085e10b8d65049f11e421e421783ee358c21e81670fea226ca99809883ef120c21e41b78012356a0bcc4791be905d62478d3e829f362c0738da0820f11e470440a9815602a4083411b8fea059a05ac035007e34f204cc48d1add01de025820f042e2f92039c5cb19d100060a78073013209bc03b861502f202d4000803b0a5608f427c8e110cf2460c34c8e250c4e367423c8e070c6a4f143fa8408800317342e58d6b0a7613e4ae98001006a234c69d88a908f611646b240b5829e01cc04c826f00ee02d40bc86150b96046c02a8d5f091a11e42478d6f1aca10dc69d411b8b9a1434281824f189502d60a7809904de01dc03981790c2a17342e481b70cf208f40c286990f2a189c0fb811b018614342818d051896160405a411b8cf2123c23c88ed0236172c02a827109fe05d42c08e2b1c12353421b8dde84e3144c05785610bbe104211ec5cd25be06a4280850b19ae02f458541b7829e09bc03b86150a5601cc04c8179036e08f40d441b7829e09bc03b86150a5600ec04c81851bd206dc06f889b114a219442b85651b32189c34c94770cde36bc17c82d7249e0fc40768dd103e223620dbc099029e09bc03b88ed0a8e360c8f5856725da00aa0bcc43d007613e421886150a5610ec33c81bf093605e428381b70a8212642c0944f045a12ac52f948911d906fe93e873b0cb61f842b186c912fd05e601d84f908621854295843b0422151c44d87f5036e126c249847d02f106de01d81b7037e10843ca822d03ee1262137c14f0906121c24484730936127421093c51162215ca5b85071c5e480422041079b5a028c6fb40778996053c2e685cb091a11e42478dff1bea350c30784371bb2057c03b850d020d096600484cc849f00646ad423d803237020fec0091aed06fe01d867903fa126434e94d10c4e110411e81b7084213340df8853298108f62a3853b0a0e513c21841bf91ae574c0df41fd83ee1e6c0fd41f78b92146426285412419036e19980190b9a172c34c869d0da2005c06d878509f6311c2828c5281b717342e48c490a0a315204cc0db00e602620e6c0e9002906fe1168430834f185406f917d113a17ac485415d887a126426284ca827313ec0ae8587034e160c3248138837b123c6a141ad8d961b440d640db802a4b7c06d41b781be06ae8b093c482f310840b3849c80e706ac0398014820f140c6014073835605e4083807301b506ae083818525ae23ba0bcc14f02c6030c18380a909ee07741818dbd1b1e012c17e8d7682c7030c18380a909ee01548dc80c3060e4cfc00c85cd0b96312c629878301b206a495f414f885e053c2478d50829f10bc0b181ab1c6205e46d193c51162215c0a79530835712342174179885e373400c81790353173496f850b0a02005462541798c4e05e400a81a90cf20b820d4c3091ae237340048e170976480470041799b9a0064313842f0b9a0ccc34c867902f209642868c4a82f3189ca3b8db91b9a1a6433c8e170032028c45c886912620c3c6d4830d030a002459182b1249e46e406c8a751ae105d63e085c9044208ac3dc8cef18aa2c6c0138d2e82cf17342e58dd682c711e4706414f803237320a3c019008217342e5806104e2538c22c413d8a06005209cd35502c5047e9ec852c822f00f44118274821b025403b9368820b4f440198b14818b0e4ca7040b18cf6030c00a869c804b096c9414009803228bc004810d004a30d40588c41018a2cdc082817907d20f749278c43185603b439887dd0486453461d4105801200640868a2f020a0f746154105803200241ad810501da04f48964105823e04341f48a2e804b04341ea8a2e801328bc0128aa705b2031400a936d001204149ba92d7023e2e8c5d98ba711962ed2004c015145e07a40678008820b0054012936d020904369b491b90032005461f40c5952228ba058c9490fde009435892df036e04e2012c0c5004a275c3488025021a3002012c10d018a272c3f78019022e053c1998c45004a493c9f080ed1856051c6158c430d1a30ec0b78705076202c20a7c1bf0189045e08680c5139600645ac8691166d043608b810d0ada2ff208bc14f021a03144e592c306b61e5408f8b76821b031414f80c5021a053c1ad92c31762272c3ca811e821b03143f78b39021a045a0a7c0c5145e08f4082d1b71911031606291b719e1031606291b718d903160628327236e2c0a062c019018a04144eb92d7009e4dd408f8b87027b1fc461f4105818a041402792d712364da409e808d023d0316082800913ae2ddc96b895f23ae031415440098012053c8eb81bd0279053e00c91b7187d04160a78167020a00269ba804f164e2eb45d992d7176a1bfc9ae816f0e460cec004416793ae) (ReplayFast.packedGroup 6 0x1272032c48f0926126a017c08f00fa175c017403b802a03aa017c0b300ca00bc01d85c9010e1314058814b011e01cc23c8d808163019401784c500e6023c05880b9017712346c540b980ca00bc262803b0b92052a043c0731b1202cc047802f010e38ac1378106816700bc00080b30a8614f471186e702ba38240438e2b278a188c458880d10ae02e46a693e91bbe1db408487252406367a05cc48f011d02ce039802f00ca3624262815d1b0202c40438d8a816300bc3088065007606ac2264087891a023a03ec5c900fa021c5e185cd1a0a023c0328503017a33ba043c08700fa023c03280010b9a172c05880b314ae33a466b8503017230fc05d86e70b0617140f385530faa1a4c38140bb8b9633a42e68cd708c215a45ab93551956000437b87b90ace33844838cf28167019405880bf010e023c05980ef000102ce032802f097601cc6c181f11bd102c603e808f0b9a2ee40588503157902c6043800101fa02bc03e85cd17721404047408780fa023c032808725be14042e68bb919ae02ec5854087810e0bb42e680b119ae021c17680b1011e019403e8503017102c600080eb042d021e0478087009e140c03e8073005e01942e68bb919ae2d7427384c502923622043c07d00ca005453a8c3e80fb01cc10c81210b9a1724682807d010e16e4047806502ca0002043c08f0b9a172468281db00e60194109813880fb173404780650002335c10b823d04a901ce01780650002173408d81f700e612ec10b94430c461ecc6e885c5010e37a403e8cc301620fc46d7407d823601cc090821680e7000403981f303ee046c2e68cd714ae03cc059925300fa03dc37391eb0e061c742b4816e81ef08e42e68cd700021b9c9d184ea816707dc0f9811b01e6498c65f8ce10286000437b87bd044e08843dc8cf5026e000403986e701e607dc52b85cd19ae47ac0f9811b24d21f3c0d184eb016603dc39b85670e45068e000825300e503ce0fb8a570b9a335c00080730dce47ac0f9811b011e160c12785c501e608142ae86230346181c27540f381ee03cc26c873706221c8a127c7b3000101ce0f981f70236050c04780010b9a01cc66b8ce1049e09dc3d48597047211e449484ea84ef050c08d81f703e6338412785cd19ae01cc04785c508f2026a127c4fd197e000437b87bd044e08843dc947b082e33d409bc137176107ce2e481f70b9a341408d808f0a0614040f98cee842f00bc03284bb098a384a0fbc11b011e17342e584ff0a1614340f9856119a507ce0178065000212ec26280af1c2506de00086f70b9a08843dc85690ace2d744828d08827b04f407541a98c461eb436886948237023c08d806482cb19e411e94fa82bb11e40474137882621b2090c001011e03b62808503015d032606480c4811f023c0ae8430811f03b409b801700021ecc31185070dce4e7409093bb0b06023c24d415d81da04dc0fd80010a0e510c22b802f00ca17242e5812d0dc2148c46d887b10ae05749d683990736114c22083011245057600087690eda126c229835d067e54841f884452956110209bc02f0886057412c40ed800203b421886e7026e126c0b281a18ed24ff20b2c065005e00ec22185c902ba12642a1814b83e616c447c88a1089504de0768431005e110c03285c90c2204840ae84990a8607cc1a2949c824300bc308800100ca0484295843a824319e4a938021161903b6032802f0002188c07687b304b212ec21d93b70cf24b7c00a827281db00bc29e95d711aa23dc22180650b920574aec8498817b02ec58d408f8d861d62017c001011e03b42818501005e02be3d98176805f02bc090808f00ca00bc10c80bc81db03b4032808f026e04e611e8512826f0194017808f015e048405e85c901da173468281db2a8503b62b08120817b35fc2b085cd017a04dc5dc40bd817a04dc5d840bd8a0604dc55e80bd027a03b209bc1f11bc9048604780650b96048409b8bbf0052140c67480bb162d04de2e685cb0a1a13fc5db8cd301762c22090c08f0b9a17242e58121026e13fc2db8cfc826f17242e58d21005216e4281850102ed0486057802f024237f2057c483011f00bc26580012482127431485070006480424384730882126c2108613278a018445893f510ae114c9e8876d2a36023a017c001015e019423c802e81df188c0d48bae805f000401791351be900be000802f015f44d4265402f81de02bc01784911a8500be057802f00c2059c458880d27e636f2077c0af1bfe4f1445588b701de37dc08dc0010c4619e411e82f50d3204f400a84ab095e013c0a5825a81df000440e80a3097a36b46fe86230f6602c2057d135000102669e281671a9d019600080991aa6019489a8d62815b1b84096889280cb06dc03280010c4602646a9843d088e02bc24682f51ade1b2c368828f0d2e005c09b8ce506b61d243ad8d5527aa266405640af80ca000431180991aa6110c21e87b30f4e1eb46b68017097214d46b38d6b0cf223349f7939d026a13ec35b858d035a2e3405784af00f60594215825a80cb000431180991aa610f42e6813927de1b9c2a981a10f661e9c3d6811b1ada1f5400b84b90e06359c0578cfb00ca177c07741a18132354c00093ef0ace4eea08dc1390132354c00093ef0aa235942e487950f66493c6b681e10b5e34ec08d88f4827306dc00086230132)) (q (ReplayFast.packedGroup 6 0x37d2000c00d000a000c6cb8e0b084201f401780010012009c6c0804b02fa0e647048103000d009e00680050006365c705807d004e381c0148e090a862ef41be8de680530004373800900371db49fe4009800a000c705842100fa00bc00080091c1205f40144009800a000c6ed8e0b00fa00346cb80091b02150ca6f40098002002401793ef0aaa006c00a8048801300140018e0b00fa00346cb80079c0e14d4004400380fa003401684790882126c22984730996000c00384310a6a2ef41b881fa800f11cc265800104a6094428381250a864eaa001c479093601f423984cb001a1104309802d08a6000c017800100e610c42a8825304a214c4283812501f206640f5958b01fa001a039c0270a0e021c1af8947279e02b2016c02d08e611e4265402d80fa003400084790882126c3b6802d0a0e009c21886e70aa214c422b836b177a150c9fe8498805b01f423c849b001a110401780010376094c0048955086214d424c400d800a0034039817909950036132802f00020034184821e8053360401382711c0d003603e808b005200b4002807f001a041a03fc45303f6126403f8506811700b4017800101ce0e6c105407f8c2201fa006c07d005218440168005001a11e46c08de71bb601fe0cc83730a8607d40aa4029800a00a203ec00500fa351423c849c80fb001423f848f0841019633c823517c100b604e802e8053382c23c849a804f14f4aed893e803704d4025804f265a005c101820901961aa40c5823e801b00bc025800101ce503c1cd804f0232044c067899e8013184401a844f113a1fdc44d88d1005e02dc00187c10b92088411587b90b96071c6e3851d0a3600342f5941b103e194a003c1e9285d001600d8073000a001c6fd8dc70012367430c8147091e352a004c005000e371c00d80091c2200bc000862b0cf20c2406d400984ca00140038dc700e637ec01780010612002410f84b91c45001e0398007003601f46a1816711621ffc45588b700e60004373802f1b7a058c6d6823b014636946fb8267279619e4060858b0352216a003c01b091e001c000802706b600b404c8d4f1162203442b8029128e37840848da0805b123400d402980c200d4017807f27d2251c07e814e804f001c01480010dce00bc392876d0ed2378404c8d4f116200d440693f927d206446c5804b273d001e01480010dce184431a93c50fea242403e8065000e0d6c9e288b110ae009ca908d3e804f001c1ad93c50fea226c45888570002006c49f93d1004e35cc2a182711b3d009e1ad93c51162215c9e88007005a000400d802f02fa04d46cf84b91b324ffc0d6813c800f0d6c9e287f51212226c4588895101a18440168029000200bc3e0822104561ee42e5810907360e4403e80b50116113c030808f000e35e4462874900fe078c9dd80fd004e1e54181841d07e235d2047d3c511622034000801b27d2150c1388dde8117000400d8d3d04de150c1388d4c80fb123c00d402d80520004373801b005a184431a93c50fea226c4848cb900fa022c1cd81fc81170004032ca4d0e4900b6000801b005e019445587f5116e226ca97802d091a36840a78d8b009a013c1cd939e805b17342e4803f1972112c2f28543093e1234017802d1c2901f63fa889b2a5e24e40ba402d805a38aa014c6230001006e000862300e6132c00d80950002096401484990087005c00a821e8053025401784b908760054120401b8002001421886e700e6115424e849502ce1da445593bb116e00043b493fd0f5a1e9c4b7801b04d210ec0518444800b01cc0028029008635fa014c0292bae234c454800500f900a600284cb0002010c014812b0a7237f42eb8de50116373c374808f0136123c03e8d43116222b4018885711ae224c2f380a91b2a50fc1c88dd903322d2a054c0ab04e9026e002804300520004265802f0a7237f46f2808b1b9e1ba404785d7025617342e58191009e026c6ca80ab015e00f413a8117109a07a43fa88a711a202a444983ad0bd6350c030845e815f132c00086131bfe1b3c05740ab8002005c176821e8137000437485cb0c560e44392856b1931023e000837d06e63654a1f8dd88117001405688d3115201f603e84ca80870014265851508aa00bc0be8043015a234c454807d82ce06f2021c143000217242e58dcf225604cca56935500864df42b78d2080e74be40174043805e0004014804b02e20e4c89a8dce805300bc00093bf1afd001600285350a7a14540148073015900a622a802f0f82088411587b9008600d40b3806111621fd440688571136242403e952b011635e46c4826b005201346b9953103c6009c03f40298a0e175c22a802f0b9a00a49aa809b0156023c0db8cac8157000437b85c904421ee465a85690ace2d9c4828d308137141c2eb80010f661712047c4a7041a026c2fe80ab0be900a628385d7000203b4014408b805e00042e685c90b96012c043817d1baa09ac8958133295a03249aa937d108e33f2043c02f0002115c24c8393011501f6017800100fa012c043817d041e031422b4087800238ac6ea861d125501f605d85068087023c043802f008600040dc848f00fa115a047c02f093a34f40be8d4c810f123c283407d87264a72002c00511361fd403240058b92172c039851d0a3600142f3844e80e7234c4548065a78a01940b38099091a) (q (ReplayFast.packedGroup 6 0x63c035804520de3e94020904115521b14171847f0cf2095c01c81e102de096c83580ef28e22d8429d934520e2003c185827280733e94461887104aa4c7c0ff401f888600147d29041059a013c00f8ebd02462aa43628071249e21c468988c304aa233c01c401f80be41042218005009e41bc7d28067003e1252033ce570c3241047fc8949282624fc033924f041e41b42a082f520e1019e025822880bf41040278e5700be01847fc801f20b9013e7d2909f06e2411a00fc2cd225e14a41338443000a019c00f804f03ae03ec75e8071839a03fa033caa903a2012c9ff81dd2441007e2218005059a41bc7d280412082007c0918067249e230c0bb4067888644bc00f86c5045a41ac0918ebd0c9205bc07f80ef030e14ec0d8944320e1007e9b480fa800b410479d89d1003d000e02f906f1002410401a806720e20e6c895903b07560014430880b010206443b480030e45019e02f906f1002410401a80df1136229443b880d0102019c1d583c7079640ec8be838f0daa558a033c00520dd00767fc90531cae00d41d480df113621dc002c83308fa4172000d0531cae00d432684331b86125400e893f00ce226c45288a110e623444138915000a3cec03886f700f6166403a903b144a04a436e836f013624040c08237048a1d340c98243000101d649f88a5101a226c4688877078a00d42198335157201d47fc906b04be03b402f82950256137c4da890d0fe602040718247039d01ee3268495003a019c8298e57127e226c46880051e7601c4452880d10ee0f1401a906d00f60cd455c80751ff241ac076805f052a137c4da890d0102038c2bc8247067101ee8368f3b20a640ec36e836f016a091203ac08d22ee2ae41d4945d1ff101c68299071021241ac3b6808d0c2250fc36a851f0a964eb4084906b20da01c40c8815303ea411a038c76d25fa15ca002c01d00ce06ec100924f000901760918054803b193424a826520a6017479d8051003a41c42a0853b20da41ac010806d811a040a010c551026a14bc2c282250f0240ec838864d20820cc47fc817b108e01ec431816d0f8616dc2b9401d80a209941cd91a304a618ac118806d022a41ac1248021003a04c409786a10a6a0b2c9e6906d00e2493c4c387af02de06d418b40718e4e1c8c372856701120c4202ec64d092a395c82985470a7a41c4835810904a2410409f903b010601741d58ff880cf414c72b8035208224fc4528827101a019c79d8199010202e43fe40678c9a12548208e5720a624fca098ff90c9201d444d88d1006a03bc132805101e641c4a0782530c5641ac118811520764e84a22854b0aea01b4010812f12a201c403382dd096101b60b98171249e01b2079c74f034e0dd482340f180463cec09995228047410407880b7004503be82980ef1e760d6c3088bbd1f4a023482080f320e20e4481d8129241e50cc0c88e5700c6019401ec03d1ff103ce3a781a681df0d6c8298611089e2ef44508fa5122a0e3c1cd903b20e21b74046870d208103b6546893e81d7042483580eb20da14e4315808d0286411c10c816117320d9c81d40eb8eda02349d640e99d7a07c482340db8e022ef206cd07120d6124c82980d901b63e941c1853d1779036e8298621011a0afc0428ebd042222944139155208d0366829906b0a7a04ac72b817f2081007e7d29053128e215400f80c9a082202c7d281431cae0b3403e8a6503324fa449a958320ba3fe42a8822d140d007e7d29053019241c40a1801f0e92298cac1853d20d6032e37393fc803f050c23f801e8193414c060c54714c902f681d8361078a395c0188199017a0b347d280c120a6251c42a880b08fa03169fc905c81830f14a3f80bd807a3fe415a9201010502ee9f4809d88e64172041d06f1cae0664018903b06c204a40a190530c2250cc480853d2b0641c483586e700ba0ea4041905d23ca1d249fe408382f615449e693fb2281017681d83610252066482380311b86016c0a8882111120f3a02dc19900620d840f781ed03e2016c404888b079d016e040808300b60174016403da0760d8409483ab007a395c018819900be02744018080807b40ec1d5812901763e9401e944920e249041d5836120a6251c05e884c81770b04837903b01760cc483840bb8c9a0f1414682cb058e02fc81d83ab2482414c49d80ba817f18ac1598ff9057a4104160924120a614f483580bf0e92571c9dd40bfa0a641bc308903b075618dc05e89090ca902f643b8833017711fc82e40b785820af44ab80b681730dcc82340b782860984ae38c8c816b1e6c8234065812a4812002c00525be03a497c818c809b013403240b386b602c6ae3872280f3005403c40af802a088c69584e2804f23a401340ad87b604743d6802a8157493c0bb40a9802a0362051d345040d027643b8873286e4cca04dc6dd06de27b204ccf3b1cae41c4837905d033200c430791e4811f13b4952408b8a6221648bb40878c1e087203fc05107363394927817280fb410472b8f3b20a6056c8354073802e181a024c9490335000600081c8805f0004363402d80020402014c0011081009e0008902801b410479d82571cae4174af0845c800f06ec003400986e20d741b98fa5207608c479d400783720b32002d4b700a9000e215816e8003000423e8001000a12342104001800a000c21080010906) (ReplayFast.packedGroup 6 0x1c2c3cc879727a2213c3fb89430cae18c4319802e808f1d2438d4041801e395c8378fa527a2213c3fb8855101621343fa86130066097400485151b86417412b813b086a516ca309423109607943a5874d0d4e19c4017401d80120144036906f234641c4307800b0012003c72b90410042417400e843700e240ea010d07100a20994837800908e6414c2a0802120d900768d1907106c61b74131906f0e9e003c3078051001204d472b905d04ae10d421b824b260a152c48789150e16411c0e5822520c61624339901c8017002c79d801d296e00f6837800f00022994031805f03f1007600e800b1e76121c014904120a63e94032941920e100a60cf85c6803b002c79d848720a600243b5880100d63e92005c00f1cae00740cc9041005200f4046800b0c4202140b4403d80523e9424380db20a500de31f86e7113e158c5084029801e395c00e81992082065c0c980090a2a370c83780671f4a00f4020876320ba095c03a804727a204ec4a1884d0fea4ea4a30937101ca239c475869f005200dc08740478286011c3ed4075801e1252033c10b00010106020903b1f4a0dac2398a6480831e04004401d8012003c72b8031003a1d8c0208fa5028601d43ed8157025240ec033853080eb01040a180750c52033453240758012010400e8763001e395c018804502ae0494a1080678ad22cba020c01d0ec6003c72b80310012010437381090c56019c8e287250ed2018a033c35b0722055c094903a8083003c72b803120e2050c0348067114a2034000804120dd01c62a5853080d341c400784730216121c820906f0e9e026200ec01d007b2284429800f1cae3e94034907100e218a402293d1007901c650c905280d33e9442989c2803b2284404800f1cae00c400e907100ce11cc085905d27d24102033c0df20a50076450880900121b9c084801d00ce0684031406780120424820800f0176395a00ec00f1cae00c4903920120a62aa42254003803a000a004d06b001e395c00490710db6019c7d280330c2e01a479d87db025614fc038884d10aa214c4688825122a14840ac8b910aea07a42d287950b8641b2038c0691e76019c7d28009138641c2034c00f1cae019c7d2800900d241bc03881f927a101c6034906f001241c4835800f1cae215445194b70872414a035c1f9177901a60338fa5001241c4835848720a614ec0348879177901a6835800920e2121c829853b00ce01d431f807b00e209ac24386c50c3619e42ec86ed0de2258c8c1878d00d21e54035407b890e414c7d2807b20e101d6838848720a614ec7d2807500f7012c0a09419208101d624390531f4a01c43628d1305da03542e74071a0a63e940fc845080cf019c79d800f240241ac004907120a614ec000906f1002410403880e7276a481c18480d7156e030c1c782b50686007481d80a71ff20eac6534071801241c40338f3b001e480483590530a76000483788012082411c1ba86211cae00d436d812308fa417406f8c5d11362294439880d11fe1fa481d8015268101ae83590710db6003c72b9053006a14ec823904106ea031a033c00900ce121c06c4067801e00e6837920100010026835803900ce01ac0048f3b0a7a48048294009a26a003c8208009000241ba004c23120764b3c7fc847d20ba21d4004904680d7019c820803920d6003c72b8fa500ea3cec03584870ed2187482993390c3214d481d906d06be04b43708947109a21cc19f83ef014e11f4027905d014601840d98aad0d8a03f407d406b801e395c7d28033208241bc002905300a618a4239905d00d64ce481d835f11f65624038810480eb003c72b8fa50066019c8208143033201f4243906f0a22215440593f90139019e01c906b001e395c02f8f3b006214f409590530c52121c88b816120de411c75e806701d221c481d816b1f4a54c413186030c26213442a945510220fbc05393c720c606cc11793e280cf03a407540398072019c79d407187961efa035c00f1cae00cc3a485712b120d6c1af929d2075019e89a806580be414c031876900ca2ef47d2839b016101963b4805f0165018e829800f20de0004002405f8376007a01cc03906b6017c3b493af0dd240ec1b3904680bf050c007906f008e000406640478c524804022c1431f4a27441b5904102c240ea01cd06b0256003c72b8031007241040cc815710422014022906f28664fe404e9052808b003c020c47d007f031472b4039a0d6008c8298039007b121c83740398046414c9008fa50c260fcc9df80e88047003c2218bbd1f4a0004046906f057e2fa2007c00f0046070403182bd1f4a12248298039019a2ef201cc48920a6008c0078f3b0a8e14f4ac1907120d600963b680ca80471224820800f1e76414c249906f004640ec01290710e9e026a012d041001e3cec011849320a60014023906f004a00e403181c301b900e6829803f017e03ba012c62b008e0a24a6c803c8047003c79d849320a60014011907129aa0e4405b4023a0a6003c79d849320de001401f80230a8e03ba007c095037212248298493001e41c400f80050736475c0b7401f87320622007c1b9092641bc007806300ca0af47fc9041066240ec1c780f0801f124c244905300aa0016820804f2082003c002924f118606140678014800b003c00f8443000a06e40888024801f007c22180050372)))) (q (q (ReplayFast.packedGroup 5 0x3cec001800b20e20334532801b0039002e8298fa507060302001c005001e0afc01c40018016480400580031e7600140078e5720a6560c000906f0c420ad415f8ff9208206649bf8aa903a20c24026400b800600140078e570046410416689d10cd211f4243800b00c24172011c003005a414cac180cd004500b6019907100063cec836862902c2011481d9047025207d42438fa51e7641bc3098473005a4542019c03300063cec7d289c3109e1fdc42687f50c2e0e0c8368545001e395c01880090a2a370c01d905d090e41bc0208087004f56249d4946128461b6436b874d26e21a8c013403b88e600ce0018f3b1f4a0e0c836854514c5000e83680050012003c0018033000e0b34164801f049a41c481d88790dba010423990530a8200f2019c00320de002409a800f000211cc82e802f20e2183c019853123ce40ec36a803720821d3c1258363121e24540ef870a806f01440364033801200bc838860f001e0004239905d00a2395c2a58569086e4e7c0469040805f04d401740298dba0102001c0050cd2002409a906d0cd6198c0148057000641c4017c6e700fd000e7fc848720a619340078e570a82000a014c00f1cae11f482e8061000a19ac24386690012002c1ad93b103f1002e8298fa50c3241b40078e57042a2ef455681d10a8203f401d9070800b0024005800508fa121c8298033005241b42a0907123461da49f793b1006e3e942a5835b005e3fe2014c033001201dc002803300523e940078009090e011c8388123039a01548208379042a1b1433c81be808f1b9c3b4861d00be4ec4024889e8067001424390530016002479d95830a8e41c437381a0805f417407a9052800b002c0028f3b005e00cc00d90710a8e11cc829401b801e395c8378fa51e7600242a8853120760dac9e888550dce11cc064801b2b0500ce017906f001e11cc000402f800a002c016802f1e76002c8388069029900be017800b000a00b40078e5720ba3cec01880091b8604243159041001a06649f4854b101250842988763024a40ec0a8904703e23af402d91170756020c7fc402f80160014016800f20de0d6c8e28000805b3cec066801da0de3e94309825d001e395c82e8061086a00c400485151b864f4409d8105109a21544278247028a064c3fa880b0fee1fcc0f280e10142027c0164005a0de00240078e57026a00747d28033005e4104002905308e641740239071284218a44d685530aaa15842b4856707260efc0ea404786f21d3cac4402f801e00bc025805300b900be02f9071037641bc00e8fa50c26003c0048e571b86040c0a0835b208e40ec9e886dd10a624540208551008e) (ReplayFast.packedGroup 4 0x120c0374009811a53ca003c30b024d00160c287e50666331c00281af0572001c1f483330056057c95240078fca06bc199897d0c4610b46638233053a176a002c10d035d000e0d78001800a000400386690006095483840038006001c2439053001a003c00580050036410402786691cae41740308fa5001200049c1819117ca1b143c686792a4e493c12d401b801e001c24381d30009001e006800b00060024002800f000e0b34164801f049a41c40fc8029207500360058005001e11cc23e81d88017000c0048037005e4804005847d004200f2005d20120a60024001802f20e200dc8208005001e395c6e1905d00160ad47fc819520760e3c045400ba0ba00240008003005e41c490090530c2a003c72b8035006e410409a906f04ae1d3c21b8b6523ca152c0c8822517ca1b12001c00b00123cec002800f0006410405e85310aa241742a58e57033200c401f8803001a1fd415a916d1ff1002e0078e5700123cec0028003208202f4298855120ba01840cc8fa513a2002c3f190528017001416980039e760024000800b00060094838400380063e940078e570062002428a8dc30706185c4e1884d109e1fd43fb848720de11cc82e8041004e0412005cf3b00063e94829800b0e02251c42a88a300360844838401b8ee6002406580008017)) (q (ReplayFast.packedGroup 3 0x1f84343912924a2220c0088013012212bc0e2800f25224a4c199801b15622e4c1d980050ac219fc08f86eb0086001a002c0d3012d00068db800b002a003c00c800500010066049800b002a00241118625001e005c8db800309de06145108d2b043602bc167914108ea09b405682c8800746dc0058019002a000a00dc6cb0001000e0498483000500660058015014a006c00c8093001613b416f86af249e01e40ce401b8032002c05540198016024c05486250216005400c801b0d5e0b7a00dc00b002a024c08586250152023c00cca1501a1003e2418092800b0064002959b0349003600a800ba6d24b5c97380950306) (q (ReplayFast.packedGroup 1 0xe4a4800181261894002924f001a534400080030cd2003c03992a4800b00340018001000a003c02c959c800b024c004800125be02a431280170006) (ReplayFast.packedGroup 0 0xc006800105dd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34023 : (runProg 6 (evenMask 217) (s34023,get4 s34023 0) p34023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h48 h88 h94 h96 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,(R Z7343 u94 94),(R u1 Z3 1)⟩,⟨Z697,Z4348,Z697,Z697⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5284 u20 20) u102 102),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2535 113),Z6567,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3572,(R Z7578 u94 94),(R (R Z165 u20 20) u36 36)⟩,⟨Z908,Z4684,Z908,Z908⟩,⟨(R u100 Z1854 100),Z5520,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2743 113),Z6902,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z359,Z3767,Z7807,Z359⟩,⟨Z1093,(R (R Z4869 u102 102) u106 106),Z1093,Z1093⟩,⟨(R u100 Z2062 100),Z5826,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2978,Z7026,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z543 79),(R Z4088 u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1307,Z5075,Z1307,Z1307⟩,⟨Z2326,Z6135,Z2326,Z2326⟩,⟨(R u127 Z3151 127),Z7159,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,(R Z7412 u94 94),(R u65 Z28 65)⟩,⟨(R u15 Z730 15),(R Z4406 u48 48),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5319,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2571 113),Z6651,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3637,Z7667,(R u1 Z212 1)⟩,⟨Z952,Z4732,Z952,Z952⟩,⟨Z1893,(R Z5582 u48 48),Z1893,Z1893⟩,⟨Z2806,Z6925,Z2806,Z2806⟩⟩,⟨⟨(R Z404 u88 88),Z3832,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1181 u95 95),(R Z4900 u48 48),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2108,(R Z5853 u48 48),Z2108,Z2108⟩,⟨Z3013,Z7062,Z3013,Z3013⟩⟩,⟨⟨(R Z589 u44 44),Z4136,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1337 u94 94),Z5114,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2356,Z6223,Z2356,Z2356⟩,⟨Z3200,(R Z7205 u88 88),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,(R Z7505 u88 88),(R u1 Z45 1)⟩,⟨Z758,Z4496,Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5387 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6730,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z268,Z3684,(R Z7717 u94 94),Z268⟩,⟨Z1012,(R Z4768 u20 20),Z1012,Z1012⟩,⟨Z1937,(R Z5679 u102 102),Z1937,Z1937⟩,⟨Z2878,(R Z6958 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z455,Z3875,Z455,Z455⟩,⟨Z1262,Z4952,Z1262,Z1262⟩,⟨Z2153,(R Z5975 u88 88),Z2153,Z2153⟩,⟨(R u127 Z3061 127),(R Z7092 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4188,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1392 u95 95),Z5181,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2398 u102 102),(R Z6371 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3244 63),(R Z7240 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,(R Z7538 u88 88),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4628,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1796 100),(R Z5424 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2686,Z6842,Z2686,Z2686⟩⟩,⟨⟨(R u15 Z302 15),Z3715,Z7755,(R u15 Z302 15)⟩,⟨Z1058,Z4798,Z1058,Z1058⟩,⟨Z2022,(R (R (R Z5798 u48 48) u102 102) u106 106),Z2022,Z2022⟩,⟨(R u49 Z2932 49),Z6992,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z491,Z3990,Z491,Z491⟩,⟨Z1291,Z5042,Z1291,Z1291⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6059 u94 94),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u108 Z3107 108),(R Z7125 u94 94),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4264,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u96 Z1433 96),(R Z5219 u20 20),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2504,Z6483,Z2504,Z2504⟩,⟨(R u127 Z3292 127),Z7272,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3355,Z7355,(R u1 Z7 1)⟩,⟨Z708,Z4358,Z708,Z708⟩,⟨Z1505,(R (R Z5296 u20 20) u106 106),Z1505,Z1505⟩,⟨(R u113 Z2539 113),Z6587,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3582,Z7590,(R u100 Z174 100)⟩,⟨Z914,(R Z4696 u48 48),Z914,Z914⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5555 u48 48) u102 102),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u118 Z2783 118),(R Z6906 u94 94),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z372,Z3793,Z7822,Z372⟩,⟨(R u118 Z1121 118),Z4877,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2066,(R Z5833 u48 48),Z2066,Z2066⟩,⟨Z2986,Z7040,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z555 79),(R Z4106 u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1316,(R Z5084 u48 48),Z1316,Z1316⟩,⟨Z2330,Z6155,Z2330,Z2330⟩,⟨(R u127 Z3162 127),Z7169,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3432,(R Z7436 u94 94),(R u65 Z32 65)⟩,⟨(R u15 Z737 15),Z4424,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),Z5328,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2575 113),Z6671,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,(R Z7689 u94 94),(R u65 Z226 65)⟩,⟨Z965,Z4736,Z965,Z965⟩,⟨Z1912,(R Z5594 u48 48),Z1912,Z1912⟩,⟨(R u63 Z2826 63),Z6934,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3854,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1198,(R Z4917 u48 48),Z1198,Z1198⟩,⟨Z2125,(R Z5857 u48 48),Z2125,Z2125⟩,⟨(R Z3017 u106 106),Z7072,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z594,(R Z4156 u102 102),Z594,Z594⟩,⟨Z1341,(R Z5134 u48 48),Z1341,Z1341⟩,⟨Z2366,Z6291,Z2366,Z2366⟩,⟨Z3209,(R Z7212 u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,(R (R Z7518 u88 88) u94 94),(R u65 Z65 65)⟩,⟨(R u79 Z785 79),Z4504,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1733 u36 36),Z5392,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2636 113),Z6742,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z281,Z3690,(R Z7731 u94 94),Z281⟩,⟨(R Z1019 u88 88),(R (R Z4777 u20 20) u106 106),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z1978,(R Z5694 u48 48),Z1978,Z1978⟩,⟨(R u118 Z2886 118),Z6974,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z472,Z3880,Z472,Z472⟩,⟨Z1268,(R Z4970 u102 102),Z1268,Z1268⟩,⟨(R Z2159 u44 44),Z6003,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3071,Z7100,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),(R Z4208 u20 20),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1398,(R Z5189 u48 48),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6387 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7247 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R Z7545 u88 88),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4640,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1800 100),Z5441,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2692 100),Z6873,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u79 Z328 79),Z3722,Z7765,(R u79 Z328 79)⟩,⟨Z1074,Z4811,Z1074,Z1074⟩,⟨Z2028,(R (R Z5803 u48 48) u102 102),Z2028,Z2028⟩,⟨(R u113 Z2947 113),Z6997,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z502,(R Z4024 u106 106),Z502,Z502⟩,⟨Z1295,(R Z5051 u48 48),Z1295,Z1295⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6075,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u108 Z3111 108),Z7133,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z671,Z4284,Z671,Z671⟩,⟨(R u96 Z1438 96),(R (R Z5228 u20 20) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u49 Z2514 49),(R Z6503 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3296 127),Z7279,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,Z7370,(R u65 Z19 65)⟩,⟨(R Z718 u94 94),Z4372,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1509,(R Z5302 u20 20),Z1509,Z1509⟩,⟨(R u49 Z2544 49),Z6607,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3595,Z7617,(R u100 Z183 100)⟩,⟨Z935,(R Z4710 u48 48),Z935,Z935⟩,⟨(R u100 Z1863 100),Z5565,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u118 Z2794 118),Z6910,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨Z380,Z3799,Z7841,Z380⟩,⟨Z1133,(R Z4887 u106 106),Z1133,Z1133⟩,⟨Z2076,(R Z5840 u106 106),Z2076,Z2076⟩,⟨Z2992,Z7046,Z2992,Z2992⟩⟩,⟨⟨Z565,Z4120,Z565,Z565⟩,⟨Z1323,(R Z5098 u48 48),Z1323,Z1323⟩,⟨Z2343,(R Z6189 u94 94),Z2343,Z2343⟩,⟨(R u127 Z3166 127),Z7181,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3439,(R Z7443 u94 94),(R u1 Z37 1)⟩,⟨(R u79 Z743 79),(R Z4454 u48 48),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1659,Z5335,Z1659,Z1659⟩,⟨(R u49 Z2595 49),Z6707,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3651,(R Z7696 u94 94),(R u65 Z237 65)⟩,⟨Z998,(R Z4747 u48 48),Z998,Z998⟩,⟨(R Z1922 u102 102),(R (R Z5634 u48 48) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2841 127),Z6942,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3861,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z4933 u20 20) u48 48),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2133 u106 106),(R Z5864 u48 48),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3025 63),(R Z7082 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z602,Z4172,Z602,Z602⟩,⟨Z1366,(R (R Z5161 u48 48) u102 102),Z1366,Z1366⟩,⟨(R Z2370 u48 48),Z6323,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u118 Z3217 118),Z7220,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R Z7523 u88 88),(R u65 Z69 65)⟩,⟨(R u79 Z789 79),(R (R Z4596 u102 102) u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1737,(R Z5402 u106 106),Z1737,Z1737⟩,⟨Z2658,Z6760,Z2658,Z2658⟩⟩,⟨⟨Z290,Z3697,Z7741,Z290⟩,⟨Z1025,(R Z4783 u20 20),Z1025,Z1025⟩,⟨Z2002,(R (R Z5789 u102 102) u106 106),Z2002,Z2002⟩,⟨(R u118 Z2899 118),(R Z6982 u94 94),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨Z480,Z3885,Z480,Z480⟩,⟨Z1282,Z4988,Z1282,Z1282⟩,⟨(R u108 Z2217 108),Z6027,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3094 u44 44),Z7111,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4238 u20 20) u48 48),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 Z1421 96),(R Z5200 u20 20),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6419,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),Z7253,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3551,(R Z7551 u88 88),(R u65 Z127 65)⟩,⟨(R Z887 u20 20),(R (R Z4658 u48 48) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1845 100),(R (R Z5490 u48 48) u106 106),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2717 49),(R Z6887 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3737,Z7783,(R u79 Z340 79)⟩,⟨Z1078,(R Z4822 u48 48),Z1078,Z1078⟩,⟨Z2034,(R (R Z5811 u48 48) u102 102),Z2034,Z2034⟩,⟨(R u113 Z2956 113),Z7010,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4040,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1299,(R Z5057 u20 20),Z1299,Z1299⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6099,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3116 108),Z7139,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z688,(R Z4299 u48 48),Z688,Z688⟩,⟨Z1452,(R Z5241 u20 20),Z1452,Z1452⟩,⟨(R u113 Z2526 113),(R Z6523 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7291,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3394,Z7394,(R u65 Z23 65)⟩,⟨(R Z722 u94 94),Z4392,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1519,(R (R Z5309 u20 20) u48 48),Z1519,Z1519⟩,⟨(R u49 Z2551 49),Z6631,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z188,Z3620,(R Z7642 u94 94),Z188⟩,⟨Z948,(R Z4718 u48 48),Z948,Z948⟩,⟨Z1873,(R Z5573 u48 48),Z1873,Z1873⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6916,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨Z394,Z3828,Z394,Z394⟩,⟨(R (R Z1176 u88 88) u95 95),Z4891,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2089,(R Z5846 u106 106),Z2089,Z2089⟩,⟨Z3004,(R Z7054 u88 88),Z3004,Z3004⟩⟩,⟨⟨Z579,Z4126,Z579,Z579⟩,⟨Z1330,(R Z5108 u106 106),Z1330,Z1330⟩,⟨Z2348,Z6203,Z2348,Z2348⟩,⟨Z3190,Z7195,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,(R (R Z7490 u88 88) u94 94),(R u1 Z41 1)⟩,⟨(R u79 Z748 79),Z4468,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5359 u48 48),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6718,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z261,Z3670,(R Z7706 u94 94),Z261⟩,⟨Z1005,Z4754,Z1005,Z1005⟩,⟨Z1929,(R Z5648 u48 48),Z1929,Z1929⟩,⟨(R u127 Z2850 127),(R Z6949 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1239,Z4944,Z1239,Z1239⟩,⟨Z2143,(R Z5871 u48 48),Z2143,Z2143⟩,⟨(R u127 Z3050 127),(R Z7087 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4176 u48 48),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1382,(R Z5168 u48 48),Z1382,Z1382⟩,⟨Z2384,Z6347,Z2384,Z2384⟩,⟨(R u63 Z3235 63),Z7231,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z88,Z3498,(R Z7528 u88 88),Z88⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z4608 u48 48) u102 102),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1787 u36 36),(R Z5413 u48 48),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6829 u94 94),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R Z297 u102 102),Z3704,Z7748,(R Z297 u102 102)⟩,⟨Z1051,Z4791,Z1051,Z1051⟩,⟨Z2013,(R Z5794 u102 102),Z2013,Z2013⟩,⟨(R u49 Z2917 49),(R Z6986 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z484,Z3976,Z484,Z484⟩,⟨Z1287,(R Z5028 u102 102),Z1287,Z1287⟩,⟨(R u108 Z2224 108),Z6043,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3099,(R Z7120 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z647 79),Z4254,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 Z1427 96),(R Z5208 u20 20),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u108 Z2492 108),Z6455,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3265 63),Z7261,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z141,Z3559,(R Z7565 u88 88),Z141⟩,⟨Z902,(R Z4672 u106 106),Z902,Z902⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5505 u48 48),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6895,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u79 Z346 79),Z3746,Z7799,(R u79 Z346 79)⟩,⟨Z1084,Z4836,Z1084,Z1084⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z5817 u106 106),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z2968,Z7018,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z518 15),Z4062,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1303,(R (R Z5066 u20 20) u106 106),Z1303,Z1303⟩,⟨Z2302,Z6119,Z2302,Z2302⟩,⟨(R u63 Z3127 63),Z7151,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z692,Z4322,Z692,Z692⟩,⟨Z1471,(R Z5257 u20 20),Z1471,Z1471⟩,⟨(R u113 Z2530 113),Z6543,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,(R Z7313 u88 88),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z7344 u94 94),(R u1 Z4 1)⟩,⟨Z702,Z4352,Z702,Z702⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5288 u20 20) u48 48),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2536 113),Z6571,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3575,(R Z7581 u94 94),(R (R Z166 u20 20) u36 36)⟩,⟨Z911,Z4688,Z911,Z911⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5528 u48 48),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u113 Z2744 113),(R Z6903 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z365,Z3769,Z7812,Z365⟩,⟨Z1108,(R (R Z4872 u48 48) u102 102),Z1108,Z1108⟩,⟨(R u100 Z2063 100),Z5827,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2979,Z7031,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z544 79),Z4092,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1308,(R Z5079 u102 102),Z1308,Z1308⟩,⟨Z2327,Z6139,Z2327,Z2327⟩,⟨(R u127 Z3152 127),Z7160,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,(R Z7423 u94 94),(R u65 Z29 65)⟩,⟨(R u15 Z731 15),(R Z4408 u48 48),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5323 u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6659,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u1 Z213 1),Z3639,Z7669,(R u1 Z213 1)⟩,⟨Z960,Z4733,Z960,Z960⟩,⟨Z1894,(R Z5583 u48 48),Z1894,Z1894⟩,⟨(R u63 Z2814 63),Z6928,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z405 u88 88),Z3842,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1185,Z4901,Z1185,Z1185⟩,⟨Z2109,Z5854,Z2109,Z2109⟩,⟨(R Z3014 u106 106),Z7064,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z590 u44 44),Z4138,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1338,(R Z5118 u102 102),Z1338,Z1338⟩,⟨Z2357,Z6231,Z2357,Z2357⟩,⟨(R Z3201 u54 54),(R Z7206 u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,(R (R Z7512 u88 88) u94 94),(R u65 Z62 65)⟩,⟨(R u15 Z759 15),(R Z4498 u48 48),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,(R Z5388 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6731,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z270,Z3686,(R Z7722 u94 94),Z270⟩,⟨Z1016,(R Z4769 u20 20),Z1016,Z1016⟩,⟨Z1939,(R Z5683 u48 48),Z1939,Z1939⟩,⟨(R Z2880 u54 54),(R Z6960 u94 94),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z459,Z3876,Z459,Z459⟩,⟨Z1264,Z4953,Z1264,Z1264⟩,⟨Z2154,Z5991,Z2154,Z2154⟩,⟨(R u127 Z3062 127),(R Z7094 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z612,(R Z4194 u20 20),Z612,Z612⟩,⟨(R Z1393 u95 95),(R Z5183 u48 48),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6373 u88 88),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3247 63),(R Z7241 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3506,(R Z7539 u88 88),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4632,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1797 100),(R Z5427 u48 48),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2689 100),Z6844,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3718,Z7756,(R u15 Z308 15)⟩,⟨Z1070,Z4800,Z1070,Z1070⟩,⟨Z2024,(R (R Z5800 u102 102) u106 106),Z2024,Z2024⟩,⟨(R u113 Z2940 113),Z6993,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z496,Z3996,Z496,Z496⟩,⟨Z1292,(R Z5043 u48 48),Z1292,Z1292⟩,⟨(R u108 Z2274 108),Z6063,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3108,(R Z7127 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z659 79),Z4266,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1434,(R Z5220 u20 20),Z1434,Z1434⟩,⟨(R u49 Z2509 49),Z6491,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3293 127),Z7274,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3357,Z7356,(R u1 Z8 1)⟩,⟨Z710,Z4362,Z710,Z710⟩,⟨Z1506,(R (R Z5297 u20 20) u106 106),Z1506,Z1506⟩,⟨(R u113 Z2540 113),Z6591,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3585,Z7596,(R u100 Z177 100)⟩,⟨Z915,Z4698,Z915,Z915⟩,⟨(R u100 Z1860 100),(R Z5556 u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u118 Z2788 118),Z6907,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z374,Z3794,Z7827,Z374⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4879 u48 48),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u100 Z2073 100),(R Z5834 u48 48),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2987,Z7041,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z556 79),(R Z4108 u48 48),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1317,Z5086,Z1317,Z1317⟩,⟨Z2338,Z6159,Z2338,Z2338⟩,⟨(R u127 Z3163 127),Z7171,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3433,(R Z7437 u94 94),(R u65 Z34 65)⟩,⟨(R u15 Z739 15),(R Z4436 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5331 u102 102),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2576 113),Z6691,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,(R Z7690 u94 94),(R u65 Z227 65)⟩,⟨Z966,Z4737,Z966,Z966⟩,⟨(R Z1918 u102 102),(R (R Z5621 u48 48) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6935 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3858,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z4921 u20 20),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2128,(R Z5858 u48 48),Z2128,Z2128⟩,⟨(R u63 Z3019 63),Z7074,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4160,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1343,(R Z5157 u102 102),Z1343,Z1343⟩,⟨Z2367,(R Z6295 u88 88),Z2367,Z2367⟩,⟨(R u118 Z3211 118),(R Z7214 u88 88),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,(R (R Z7519 u88 88) u94 94),(R u65 Z66 65)⟩,⟨(R u79 Z786 79),Z4508,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1734 u36 36),(R Z5393 u48 48),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2645,Z6744,Z2645,Z2645⟩⟩,⟨⟨Z284,Z3691,Z7734,Z284⟩,⟨(R Z1021 u88 88),(R (R Z4780 u20 20) u48 48),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1980,(R Z5702 u48 48),Z1980,Z1980⟩,⟨(R u118 Z2888 118),Z6975,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨Z473,Z3881,Z473,Z473⟩,⟨Z1273,(R Z4975 u48 48),Z1273,Z1273⟩,⟨Z2189,Z6007,Z2189,Z2189⟩,⟨Z3073,Z7103,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4220 u20 20) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1404,(R Z5193 u20 20),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6391 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),Z7249,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,(R Z7546 u88 88),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4644,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,(R Z5450 u48 48),Z1808,Z1808⟩,⟨(R u100 Z2693 100),Z6880,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u79 Z331 79),Z3724,Z7767,(R u79 Z331 79)⟩,⟨Z1075,Z4813,Z1075,Z1075⟩,⟨Z2029,(R Z5805 u102 102),Z2029,Z2029⟩,⟨(R u113 Z2952 113),Z7000,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z506,(R Z4034 u48 48),Z506,Z506⟩,⟨Z1296,(R Z5052 u48 48),Z1296,Z1296⟩,⟨(R u108 Z2278 108),Z6079,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3112,Z7134,Z3112,Z3112⟩⟩,⟨⟨Z676,Z4296,Z676,Z676⟩,⟨(R u96 Z1439 96),(R (R Z5231 u20 20) u48 48),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u49 Z2515 49),(R Z6507 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7282,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,Z7379,(R u65 Z20 65)⟩,⟨Z719,Z4374,Z719,Z719⟩,⟨Z1510,(R (R Z5303 u20 20) u48 48),Z1510,Z1510⟩,⟨(R u49 Z2545 49),Z6615,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3596,Z7629,(R u100 Z185 100)⟩,⟨(R Z939 u20 20),(R Z4712 u48 48),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5568 u48 48) u106 106),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u118 Z2797 118),Z6911,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z383,Z3800,Z7850,Z383⟩,⟨Z1167,(R Z4888 u106 106),Z1167,Z1167⟩,⟨(R Z2080 u102 102),(R Z5841 u106 106),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2995,Z7047,Z2995,Z2995⟩⟩,⟨⟨Z567,(R Z4122 u20 20),Z567,Z567⟩,⟨Z1324,Z5100,Z1324,Z1324⟩,⟨Z2344,(R Z6191 u94 94),Z2344,Z2344⟩,⟨Z3175,(R Z7188 u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3445,Z7446,(R u1 Z38 1)⟩,⟨(R u79 Z744 79),(R Z4456 u48 48),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5336 u48 48),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2596 49),Z6713,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3661,(R Z7701 u94 94),(R u65 Z238 65)⟩,⟨Z999,Z4749,Z999,Z999⟩,⟨Z1925,(R Z5639 u48 48),Z1925,Z1925⟩,⟨(R u127 Z2846 127),Z6943,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3863,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1208 u20 20) u32 32),Z4937,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2134 u106 106),(R Z5865 u48 48),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3037 63),(R (R Z7084 u88 88) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z603,(R Z4173 u48 48),Z603,Z603⟩,⟨Z1369,(R Z5163 u102 102),Z1369,Z1369⟩,⟨Z2373,Z6327,Z2373,Z2373⟩,⟨(R u118 Z3220 118),Z7223,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,(R Z7524 u88 88),(R u65 Z70 65)⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4600 u102 102),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5404 u48 48),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6782 u94 94),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨Z294,Z3699,Z7742,Z294⟩,⟨Z1038,Z4785,Z1038,Z1038⟩,⟨Z2006,(R Z5790 u102 102),Z2006,Z2006⟩,⟨(R Z2910 u88 88),(R Z6983 u94 94),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z481,Z3886,Z481,Z481⟩,⟨Z1283,(R Z4998 u48 48),Z1283,Z1283⟩,⟨(R u108 Z2218 108),Z6031,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3095 u44 44),Z7117,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z643,(R (R Z4240 u20 20) u48 48),Z643,Z643⟩,⟨Z1422,(R (R Z5201 u20 20) u106 106),Z1422,Z1422⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6423,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),Z7254,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,(R Z7553 u88 88),(R u65 Z128 65)⟩,⟨(R Z888 u20 20),(R (R Z4660 u48 48) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5492 u106 106),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2719 49),(R Z6890 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3739,Z7786,(R u79 Z341 79)⟩,⟨Z1079,(R Z4831 u106 106),Z1079,Z1079⟩,⟨Z2040,(R (R Z5812 u48 48) u102 102),Z2040,Z2040⟩,⟨(R u113 Z2958 113),Z7012,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z510 u106 106),Z4044,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1300,(R Z5058 u20 20),Z1300,Z1300⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6103,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u108 Z3117 108),Z7144,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z689,Z4306,Z689,Z689⟩,⟨Z1466,(R (R Z5243 u20 20) u48 48),Z1466,Z1466⟩,⟨(R u113 Z2527 113),(R Z6531 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R Z7296 u94 94),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,(R (R Z7400 u88 88) u94 94),(R u65 Z24 65)⟩,⟨(R Z723 u94 94),(R Z4396 u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1520,(R Z5312 u20 20),Z1520,Z1520⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6639,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨Z194,Z3632,Z7644,Z194⟩,⟨Z949,(R Z4720 u48 48),Z949,Z949⟩,⟨Z1874,(R Z5577 u48 48),Z1874,Z1874⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6917,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨(R Z400 u88 88),Z3829,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4894 u48 48),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2104,(R (R Z5847 u48 48) u106 106),Z2104,Z2104⟩,⟨Z3006,(R Z7057 u94 94),Z3006,Z3006⟩⟩,⟨⟨Z582,Z4127,Z582,Z582⟩,⟨Z1334,Z5110,Z1334,Z1334⟩,⟨Z2353,Z6207,Z2353,Z2353⟩,⟨Z3196,Z7198,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,(R Z7494 u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z751 79),(R Z4480 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5383 u102 102) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6720 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z262,Z3680,(R Z7708 u94 94),Z262⟩,⟨Z1006,(R Z4761 u106 106),Z1006,Z1006⟩,⟨Z1931,(R Z5649 u48 48),Z1931,Z1931⟩,⟨(R u127 Z2852 127),(R Z6951 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3869,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1257,(R Z4945 u106 106),Z1257,Z1257⟩,⟨Z2144,Z5955,Z2144,Z2144⟩,⟨(R u127 Z3051 127),(R Z7088 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4178,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1388 u95 95),(R (R Z5174 u48 48) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2390,(R (R Z6359 u88 88) u94 94),Z2390,Z2390⟩,⟨(R u63 Z3237 63),Z7237,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,(R Z7530 u88 88),(R u1 Z89 1)⟩,⟨Z811,(R Z4612 u102 102),Z811,Z811⟩,⟨(R Z1788 u36 36),(R Z5414 u48 48),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2679 100),(R Z6832 u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R Z298 u102 102),Z3706,Z7750,(R Z298 u102 102)⟩,⟨Z1052,(R Z4795 u48 48),Z1052,Z1052⟩,⟨Z2015,(R Z5795 u102 102),Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R Z6988 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z485,(R Z3984 u20 20),Z485,Z485⟩,⟨Z1288,Z5030,Z1288,Z1288⟩,⟨(R u108 Z2225 108),(R Z6047 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3100 108),(R Z7121 u94 94),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4258,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1429,(R (R Z5213 u20 20) u102 102),Z1429,Z1429⟩,⟨(R u108 Z2493 108),Z6459,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3266 63),Z7265,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z146,Z3561,(R Z7567 u94 94),Z146⟩,⟨Z903,Z4676,Z903,Z903⟩,⟨(R u100 Z1851 100),Z5506,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6897,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z349,Z3756,Z7800,Z349⟩,⟨Z1087,(R Z4842 u106 106),Z1087,Z1087⟩,⟨(R Z2053 u36 36),(R (R Z5819 u48 48) u106 106),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2975,Z7019,Z2975,Z2975⟩⟩,⟨⟨(R u15 Z519 15),Z4072,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1304,(R (R Z5069 u20 20) u48 48),Z1304,Z1304⟩,⟨Z2317,Z6123,Z2317,Z2317⟩,⟨(R u63 Z3128 63),Z7152,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,Z4324,Z694,Z694⟩,⟨Z1490,(R (R (R Z5278 u20 20) u102 102) u106 106),Z1490,Z1490⟩,⟨(R u113 Z2531 113),Z6547,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R Z7317 u88 88),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R Z7349 u94 94),(R u1 Z5 1)⟩,⟨Z704,(R Z4354 u48 48),Z704,Z704⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5292 u20 20) u106 106),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2537 113),Z6575,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3578,(R Z7584 u94 94),(R (R Z167 u20 20) u36 36)⟩,⟨Z912,Z4692,Z912,Z912⟩,⟨(R u100 Z1857 100),Z5529,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2745 113),Z6904,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z366,Z3773,Z7814,Z366⟩,⟨(R u118 Z1109 118),(R Z4874 u102 102),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2064,(R Z5828 u48 48),Z2064,Z2064⟩,⟨Z2981,Z7033,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z550 79),Z4098,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1311,Z5080,Z1311,Z1311⟩,⟨Z2328,Z6143,Z2328,Z2328⟩,⟨(R u127 Z3153 127),Z7162,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3418,(R Z7434 u94 94),(R u65 Z30 65)⟩,⟨(R u15 Z732 15),Z4410,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u96 Z1651 96),Z5325,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6663,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,Z7672,(R u65 Z221 65)⟩,⟨Z961,(R Z4734 u20 20),Z961,Z961⟩,⟨Z1897,Z5585,Z1897,Z1897⟩,⟨(R u63 Z2815 63),Z6931,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z406,Z3847,Z406,Z406⟩,⟨Z1186,Z4905,Z1186,Z1186⟩,⟨Z2121,Z5855,Z2121,Z2121⟩,⟨(R Z3015 u106 106),Z7067,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R Z591 u44 44),Z4140,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1339 u94 94),(R Z5123 u48 48),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2358,Z6255,Z2358,Z2358⟩,⟨(R Z3203 u54 54),(R Z7208 u88 88),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R (R Z7513 u88 88) u94 94),(R u65 Z63 65)⟩,⟨(R u15 Z760 15),(R Z4500 u48 48),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1729,(R Z5389 u102 102),Z1729,Z1729⟩,⟨(R u113 Z2634 113),(R Z6737 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z275,Z3688,(R Z7727 u94 94),Z275⟩,⟨(R Z1017 u88 88),(R Z4770 u20 20),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1942,(R Z5687 u106 106),Z1942,Z1942⟩,⟨(R Z2881 u54 54),(R Z6971 u94 94),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z463,Z3878,Z463,Z463⟩,⟨Z1265,(R Z4962 u48 48),Z1265,Z1265⟩,⟨Z2155,Z5995,Z2155,Z2155⟩,⟨(R u127 Z3063 127),Z7095,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,(R Z4200 u20 20),Z618,Z618⟩,⟨Z1394,(R Z5187 u48 48),Z1394,Z1394⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6375 u88 88),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3248 127),(R Z7244 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R Z7540 u88 88),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4634 u48 48),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1798 100),Z5430,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2690 100),Z6847,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3719,Z7758,(R u15 Z309 15)⟩,⟨Z1071,(R Z4809 u48 48),Z1071,Z1071⟩,⟨Z2025,(R (R Z5801 u102 102) u106 106),Z2025,Z2025⟩,⟨(R u113 Z2943 113),Z6994,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z497,Z4002,Z497,Z497⟩,⟨Z1293,Z5045,Z1293,Z1293⟩,⟨(R u108 Z2275 108),Z6067,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3109 108),Z7129,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4268,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1435,(R Z5221 u20 20),Z1435,Z1435⟩,⟨(R u49 Z2510 49),(R Z6495 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7275,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3359,Z7358,(R u1 Z9 1)⟩,⟨Z712,Z4366,Z712,Z712⟩,⟨Z1507,(R (R Z5299 u20 20) u48 48),Z1507,Z1507⟩,⟨Z2541,Z6599,Z2541,Z2541⟩⟩,⟨⟨Z178,Z3589,Z7608,Z178⟩,⟨Z917,Z4700,Z917,Z917⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5558 u102 102),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u118 Z2790 118),Z6908,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z375,Z3795,Z7829,Z375⟩,⟨Z1129,(R Z4883 u106 106),Z1129,Z1129⟩,⟨(R u100 Z2074 100),(R Z5838 u106 106),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2989,(R Z7042 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z557 79),Z4110,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1318,Z5087,Z1318,Z1318⟩,⟨Z2339,Z6167,Z2339,Z2339⟩,⟨(R u127 Z3164 127),(R Z7174 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z35,Z3434,(R Z7440 u94 94),Z35⟩,⟨(R u15 Z741 15),Z4440,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z5332,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2577 113),Z6697,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,(R Z7693 u94 94),(R u65 Z232 65)⟩,⟨Z967,Z4738,Z967,Z967⟩,⟨(R Z1919 u102 102),(R Z5628 u48 48),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2837 127),Z6936,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3859,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z4922 u20 20),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R Z2130 u106 106),(R Z5859 u48 48),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3023 63),Z7078,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z599,(R Z4164 u106 106),Z599,Z599⟩,⟨Z1362,(R (R Z5158 u102 102) u106 106),Z1362,Z1362⟩,⟨Z2368,Z6311,Z2368,Z2368⟩,⟨(R u118 Z3214 118),Z7215,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R (R Z7521 u88 88) u94 94),(R u65 Z67 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4512,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1735 u36 36),Z5395,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2647,Z6747,Z2647,Z2647⟩⟩,⟨⟨Z285,Z3694,Z7737,Z285⟩,⟨(R Z1022 u88 88),(R Z4781 u20 20),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z1989,(R Z5703 u48 48),Z1989,Z1989⟩,⟨(R u118 Z2896 118),Z6978,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z475,Z3882,Z475,Z475⟩,⟨Z1274,Z4976,Z1274,Z1274⟩,⟨(R Z2212 u44 44),Z6015,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3082,Z7106,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4228 u20 20) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1410,(R Z5194 u20 20),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6399 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z7250,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,(R Z7548 u88 88),(R u65 Z118 65)⟩,⟨Z864,Z4648,Z864,Z864⟩,⟨Z1809,(R (R Z5477 u48 48) u102 102),Z1809,Z1809⟩,⟨Z2695,Z6884,Z2695,Z2695⟩⟩,⟨⟨(R u79 Z334 79),Z3733,Z7778,(R u79 Z334 79)⟩,⟨Z1076,(R Z4817 u102 102),Z1076,Z1076⟩,⟨Z2030,(R Z5806 u102 102),Z2030,Z2030⟩,⟨(R u113 Z2953 113),Z7005,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4036 u48 48),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1297,(R Z5053 u48 48),Z1297,Z1297⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6087,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 Z3113 108),Z7136,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z677,(R Z4297 u48 48),Z677,Z677⟩,⟨Z1444,(R Z5232 u20 20),Z1444,Z1444⟩,⟨(R u49 Z2524 49),(R Z6511 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),Z7287,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,Z7382,(R u65 Z21 65)⟩,⟨(R Z720 u94 94),Z4376,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1517,(R (R Z5307 u20 20) u48 48),Z1517,Z1517⟩,⟨(R u49 Z2549 49),Z6619,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3604,(R Z7633 u94 94),(R u100 Z186 100)⟩,⟨(R Z940 u20 20),(R Z4714 u48 48),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1867 100),(R Z5569 u106 106),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6913,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z390,Z3823,Z390,Z390⟩,⟨Z1168,Z4889,Z1168,Z1168⟩,⟨Z2083,(R Z5842 u106 106),Z2083,Z2083⟩,⟨Z2998,Z7049,Z2998,Z2998⟩⟩,⟨⟨Z573,(R Z4124 u20 20),Z573,Z573⟩,⟨Z1328,(R Z5106 u102 102),Z1328,Z1328⟩,⟨Z2345,Z6195,Z2345,Z2345⟩,⟨Z3177,Z7190,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,Z7470,(R u1 Z39 1)⟩,⟨(R u79 Z746 79),Z4460,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5343 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6714,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3663,(R Z7704 u94 94),(R u65 Z239 65)⟩,⟨Z1000,(R Z4751 u20 20),Z1000,Z1000⟩,⟨Z1926,(R Z5643 u48 48),Z1926,Z1926⟩,⟨(R u127 Z2847 127),Z6945,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3864,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1235,Z4938,Z1235,Z1235⟩,⟨Z2141,(R Z5869 u48 48),Z2141,Z2141⟩,⟨(R u127 Z3045 127),(R Z7085 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4174 u48 48),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1371,(R Z5164 u102 102),Z1371,Z1371⟩,⟨Z2377,Z6335,Z2377,Z2377⟩,⟨(R Z3226 u94 94),Z7226,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R Z7525 u88 88),(R u65 Z71 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4604 u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1765,(R Z5408 u48 48),Z1765,Z1765⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6795 u88 88) u94 94),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R Z295 u102 102),Z3701,Z7744,(R Z295 u102 102)⟩,⟨Z1046,Z4786,Z1046,Z1046⟩,⟨Z2007,(R Z5791 u102 102),Z2007,Z2007⟩,⟨Z2912,(R Z6984 u94 94),Z2912,Z2912⟩⟩,⟨⟨Z482,Z3950,Z482,Z482⟩,⟨Z1285,(R (R Z5022 u102 102) u106 106),Z1285,Z1285⟩,⟨(R u108 Z2219 108),Z6035,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3096 u44 44),(R Z7118 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4248 u20 20),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 Z1425 96),(R (R Z5204 u20 20) u48 48),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6435,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7256,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3555,(R Z7556 u88 88),(R u65 Z130 65)⟩,⟨Z889,(R Z4664 u106 106),Z889,Z889⟩,⟨(R u100 Z1847 100),(R Z5503 u48 48),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6891,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3742,Z7793,(R u79 Z343 79)⟩,⟨Z1081,(R Z4834 u48 48),Z1081,Z1081⟩,⟨Z2046,(R (R Z5813 u48 48) u102 102),Z2046,Z2046⟩,⟨Z2961,Z7015,Z2961,Z2961⟩⟩,⟨⟨(R Z511 u106 106),Z4052,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1301,(R Z5061 u20 20),Z1301,Z1301⟩,⟨Z2295,Z6111,Z2295,Z2295⟩,⟨Z3119,Z7146,Z3119,Z3119⟩⟩,⟨⟨Z690,Z4314,Z690,Z690⟩,⟨Z1469,(R (R Z5251 u20 20) u106 106),Z1469,Z1469⟩,⟨(R u113 Z2528 113),Z6535,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,(R Z7310 u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,(R Z7404 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z726 15),Z4400,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1522 u32 32),Z5313,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2569 113),Z6643,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3633,Z7645,(R u1 Z200 1)⟩,⟨Z950,Z4722,Z950,Z950⟩,⟨Z1879,Z5580,Z1879,Z1879⟩,⟨(R u118 (R Z2804 u102 102) 118),(R Z6921 u94 94),(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨Z401,Z3830,Z401,Z401⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4898 u48 48),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2105,(R (R Z5848 u48 48) u106 106),Z2105,Z2105⟩,⟨Z3009,Z7058,Z3009,Z3009⟩⟩,⟨⟨Z586,Z4130,Z586,Z586⟩,⟨(R Z1335 u94 94),(R Z5111 u48 48),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2354,Z6211,Z2354,Z2354⟩,⟨(R Z3198 u54 54),(R Z7202 u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R Z7497 u88 88),(R u1 Z43 1)⟩,⟨(R u79 Z755 79),Z4484,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5384 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z6721,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z263,Z3682,(R Z7711 u94 94),Z263⟩,⟨Z1010,(R Z4764 u48 48),Z1010,Z1010⟩,⟨Z1933,Z5650,Z1933,Z1933⟩,⟨Z2855,(R Z6952 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z450 65),Z3873,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1259,(R Z4948 u48 48),Z1259,Z1259⟩,⟨Z2145,Z5959,Z2145,Z2145⟩,⟨(R u127 Z3056 127),(R Z7089 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z608,Z4180,Z608,Z608⟩,⟨(R Z1389 u95 95),Z5178,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6363 u88 88),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3239 63),(R Z7238 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3501,(R Z7532 u88 88),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4616 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1789 u36 36),Z5418,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2683 100),(R Z6835 u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R Z299 u102 102),Z3708,Z7751,(R Z299 u102 102)⟩,⟨Z1053,Z4796,Z1053,Z1053⟩,⟨Z2016,(R (R Z5796 u102 102) u106 106),Z2016,Z2016⟩,⟨(R u49 Z2921 49),(R Z6989 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z486,Z3985,Z486,Z486⟩,⟨Z1289,(R Z5032 u48 48),Z1289,Z1289⟩,⟨Z2230,Z6051,Z2230,Z2230⟩,⟨Z3101,(R Z7122 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z656 79),Z4260,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1431 96),(R Z5214 u20 20),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2494,Z6467,Z2494,Z2494⟩,⟨(R u63 Z3269 63),Z7268,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z152,Z3563,Z7571,Z152⟩,⟨Z905,(R Z4678 u48 48),Z905,Z905⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5517 u48 48),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2738 113),Z6900,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z353,Z3763,Z7802,Z353⟩,⟨Z1088,(R Z4845 u48 48),Z1088,Z1088⟩,⟨(R (R Z2055 u36 36) u48 48),Z5823,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z2976,Z7021,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z531 15),Z4076,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1305,(R Z5072 u20 20),Z1305,Z1305⟩,⟨Z2318,(R Z6127 u94 94),Z2318,Z2318⟩,⟨(R u63 Z3140 63),Z7154,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z695,(R Z4336 u102 102),Z695,Z695⟩,⟨Z1491,(R (R (R Z5281 u20 20) u48 48) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2532 113),Z6555,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R Z7319 u88 88),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,Z7354,(R u1 Z6 1)⟩,⟨Z706,(R Z4356 u48 48),Z706,Z706⟩,⟨(R Z1499 u95 95),(R (R (R Z5294 u20 20) u48 48) u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2538 113),Z6579,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z172,Z3579,(R Z7587 u94 94),Z172⟩,⟨Z913,(R Z4694 u48 48),Z913,Z913⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5552 u102 102) u106 106),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u118 Z2781 118),Z6905,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z369,Z3774,Z7819,Z369⟩,⟨(R u118 Z1112 118),(R Z4875 u102 102),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2065,(R Z5832 u48 48),Z2065,Z2065⟩,⟨Z2984,(R Z7039 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z551 79),Z4100,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1312,(R Z5081 u106 106),Z1312,Z1312⟩,⟨Z2329,Z6147,Z2329,Z2329⟩,⟨(R u127 Z3154 127),Z7167,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3420,(R Z7435 u94 94),(R u65 Z31 65)⟩,⟨(R u15 Z734 15),Z4420,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),Z5326,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6669,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u65 Z225 65),Z3642,(R Z7688 u94 94),(R u65 Z225 65)⟩,⟨Z964,Z4735,Z964,Z964⟩,⟨Z1911,(R Z5591 u106 106),Z1911,Z1911⟩,⟨(R u63 Z2820 63),(R Z6932 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3848,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1192,(R Z4912 u102 102),Z1192,Z1192⟩,⟨Z2122,Z5856,Z2122,Z2122⟩,⟨(R Z3016 u106 106),(R Z7071 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z593,Z4142,Z593,Z593⟩,⟨(R Z1340 u94 94),(R Z5129 u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2365,Z6279,Z2365,Z2365⟩,⟨(R u118 Z3208 118),(R Z7211 u88 88),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,(R (R Z7515 u88 88) u94 94),(R u65 Z64 65)⟩,⟨(R u15 Z763 15),Z4502,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1730,Z5391,Z1730,Z1730⟩,⟨(R u113 Z2635 113),Z6738,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z276,Z3689,(R Z7729 u94 94),Z276⟩,⟨(R Z1018 u88 88),(R (R Z4775 u20 20) u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1977,(R (R Z5689 u48 48) u106 106),Z1977,Z1977⟩,⟨(R Z2883 u54 54),Z6972,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z471,Z3879,Z471,Z471⟩,⟨Z1267,Z4964,Z1267,Z1267⟩,⟨Z2156,Z5999,Z2156,Z2156⟩,⟨Z3068,(R Z7096 u94 94),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z619 15),(R Z4204 u20 20),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1397,(R Z5188 u48 48),Z1397,Z1397⟩,⟨Z2401,(R Z6379 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3249 127),(R Z7245 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3521,(R Z7542 u88 88),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4636 u48 48),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1799 100),(R Z5439 u48 48),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2691,Z6865,Z2691,Z2691⟩⟩,⟨⟨(R u15 Z320 15),Z3721,Z7763,(R u15 Z320 15)⟩,⟨Z1072,Z4810,Z1072,Z1072⟩,⟨Z2027,(R Z5802 u102 102),Z2027,Z2027⟩,⟨(R u113 Z2946 113),Z6995,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z499,(R Z4016 u102 102),Z499,Z499⟩,⟨Z1294,(R Z5047 u48 48),Z1294,Z1294⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6071,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3110,Z7131,Z3110,Z3110⟩⟩,⟨⟨Z669,Z4282,Z669,Z669⟩,⟨(R u96 Z1437 96),(R (R Z5226 u20 20) u102 102),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨(R u49 Z2511 49),(R Z6499 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3295 127),Z7277,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z7361,(R u1 Z18 1)⟩,⟨Z715,Z4368,Z715,Z715⟩,⟨Z1508,(R Z5301 u20 20),Z1508,Z1508⟩,⟨(R u49 Z2543 49),Z6603,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3591,Z7614,(R u100 Z180 100)⟩,⟨Z934,Z4708,Z934,Z934⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5562 u48 48),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u118 Z2792 118),Z6909,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨Z377,Z3797,Z7839,Z377⟩,⟨Z1130,(R (R Z4885 u48 48) u106 106),Z1130,Z1130⟩,⟨(R u100 Z2075 100),(R (R Z5839 u48 48) u106 106),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2990,Z7043,Z2990,Z2990⟩⟩,⟨⟨Z562,Z4112,Z562,Z562⟩,⟨Z1322,(R Z5093 u102 102),Z1322,Z1322⟩,⟨Z2342,(R Z6179 u88 88),Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R Z7177 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,(R Z7441 u94 94),(R u1 Z36 1)⟩,⟨(R u79 Z742 79),Z4452,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5333 u106 106),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨Z2594,Z6699,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R Z7694 u94 94),(R u65 Z233 65)⟩,⟨Z969,(R Z4744 u106 106),Z969,Z969⟩,⟨(R Z1920 u102 102),(R Z5632 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2840 127),Z6939,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1205 u20 20),(R (R Z4930 u20 20) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2131 u106 106),(R Z5863 u48 48),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3024 63),Z7081,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4168,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1364,(R Z5159 u102 102),Z1364,Z1364⟩,⟨(R Z2369 u48 48),Z6319,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3215,(R Z7216 u94 94),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,(R Z7522 u88 88),(R u65 Z68 65)⟩,⟨(R u79 Z788 79),(R Z4592 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1736 u36 36),(R (R Z5399 u48 48) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2652,(R Z6753 u94 94),Z2652,Z2652⟩⟩,⟨⟨Z287,Z3696,Z7740,Z287⟩,⟨Z1023,(R Z4782 u20 20),Z1023,Z1023⟩,⟨Z2001,(R Z5704 u48 48),Z2001,Z2001⟩,⟨(R u118 Z2897 118),Z6981,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨Z478,Z3884,Z478,Z478⟩,⟨Z1280,(R Z4987 u48 48),Z1280,Z1280⟩,⟨(R Z2214 u44 44),Z6019,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3086,(R Z7107 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z633 15),(R Z4232 u20 20),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z5199 u20 20) u102 102),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6411,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),Z7251,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3547,(R Z7549 u88 88),(R u65 Z126 65)⟩,⟨(R Z886 u20 20),(R Z4650 u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1817,(R Z5484 u48 48),Z1817,Z1817⟩,⟨Z2700,Z6886,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z335 79),Z3735,Z7781,(R u79 Z335 79)⟩,⟨Z1077,(R Z4819 u106 106),Z1077,Z1077⟩,⟨Z2033,(R (R Z5807 u48 48) u102 102),Z2033,Z2033⟩,⟨(R u113 Z2955 113),Z7009,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z508 u106 106),Z4038,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1298,Z5054,Z1298,Z1298⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6091,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3115,Z7138,Z3115,Z3115⟩⟩,⟨⟨Z683,(R Z4298 u48 48),Z683,Z683⟩,⟨Z1447,(R (R Z5240 u20 20) u106 106),Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z6519 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7289,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3393,Z7387,(R u65 Z22 65)⟩,⟨(R Z721 u94 94),(R Z4388 u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1518,(R (R Z5308 u20 20) u48 48),Z1518,Z1518⟩,⟨(R u49 Z2550 49),Z6627,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3613,(R Z7636 u94 94),(R u100 Z187 100)⟩,⟨(R Z941 u20 20),(R Z4716 u48 48),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1871,(R Z5571 u106 106),Z1871,Z1871⟩,⟨(R u118 Z2801 118),Z6914,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨Z392,Z3826,Z392,Z392⟩,⟨Z1174,(R Z4890 u48 48),Z1174,Z1174⟩,⟨Z2084,(R (R Z5843 u48 48) u106 106),Z2084,Z2084⟩,⟨Z3002,Z7052,Z3002,Z3002⟩⟩,⟨⟨Z576,Z4125,Z576,Z576⟩,⟨Z1329,Z5107,Z1329,Z1329⟩,⟨Z2347,Z6199,Z2347,Z2347⟩,⟨Z3184,(R Z7191 u94 94),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,Z7485,(R u1 Z40 1)⟩,⟨(R u79 Z747 79),Z4464,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5348 u48 48),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z6716,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z247,Z3665,(R Z7705 u94 94),Z247⟩,⟨Z1004,Z4752,Z1004,Z1004⟩,⟨Z1928,(R Z5647 u48 48),Z1928,Z1928⟩,⟨(R u127 Z2849 127),(R (R Z6948 u88 88) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1236,(R Z4943 u102 102),Z1236,Z1236⟩,⟨Z2142,(R Z5870 u48 48),Z2142,Z2142⟩,⟨(R u127 Z3049 127),(R Z7086 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z605,(R Z4175 u48 48),Z605,Z605⟩,⟨Z1376,Z5166,Z1376,Z1376⟩,⟨Z2378,Z6339,Z2378,Z2378⟩,⟨(R u63 Z3233 63),(R Z7227 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z87,Z3496,(R Z7527 u88 88),Z87⟩,⟨(R u79 Z793 79),(R (R Z4606 u48 48) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1786 u36 36),(R Z5412 u48 48),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6799 u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R Z296 u102 102),Z3703,Z7747,(R Z296 u102 102)⟩,⟨Z1048,(R Z4790 u102 102),Z1048,Z1048⟩,⟨Z2010,(R (R Z5792 u48 48) u102 102),Z2010,Z2010⟩,⟨(R u49 Z2914 49),(R Z6985 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z483,(R Z3959 u48 48),Z483,Z483⟩,⟨Z1286,(R (R Z5025 u48 48) u102 102),Z1286,Z1286⟩,⟨(R u108 Z2223 108),Z6039,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3097 u44 44),(R Z7119 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4252 u20 20),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u96 Z1426 96),(R Z5205 u20 20),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u108 Z2491 108),Z6447,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3264,Z7258,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z139,Z3557,(R Z7563 u88 88),Z139⟩,⟨Z901,(R Z4668 u106 106),Z901,Z901⟩,⟨(R u100 Z1848 100),(R Z5504 u48 48),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6894,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3745,Z7797,(R u79 Z344 79)⟩,⟨Z1082,Z4835,Z1082,Z1082⟩,⟨(R (R Z2051 u36 36) u48 48),(R Z5816 u102 102),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z2965,Z7016,Z2965,Z2965⟩⟩,⟨⟨Z512,(R Z4056 u20 20),Z512,Z512⟩,⟨Z1302,(R (R Z5064 u20 20) u102 102),Z1302,Z1302⟩,⟨Z2300,(R Z6115 u88 88),Z2300,Z2300⟩,⟨Z3124,Z7148,Z3124,Z3124⟩⟩,⟨⟨Z691,Z4318,Z691,Z691⟩,⟨Z1470,(R (R Z5254 u20 20) u48 48),Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z6539,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R Z7311 u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3399,(R Z7407 u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z727 15),Z4404,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5318 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),Z6649,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3635,Z7660,(R u1 Z201 1)⟩,⟨Z951,Z4728,Z951,Z951⟩,⟨Z1892,(R Z5581 u48 48),Z1892,Z1892⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6922,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨(R Z403 u88 88),Z3831,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4899 u48 48),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2107,(R (R Z5849 u48 48) u106 106),Z2107,Z2107⟩,⟨(R Z3012 u106 106),Z7061,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z588 u44 44),Z4134,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1336 u94 94),Z5112,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2355,Z6219,Z2355,Z2355⟩,⟨(R Z3199 u54 54),(R (R Z7204 u88 88) u94 94),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R Z7500 u88 88),(R u1 Z44 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z4492,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5386 u48 48) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6727,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z267,Z3683,(R Z7714 u94 94),Z267⟩,⟨Z1011,Z4766,Z1011,Z1011⟩,⟨Z1935,(R (R Z5676 u48 48) u102 102),Z1935,Z1935⟩,⟨Z2859,(R Z6955 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z452 65),Z3874,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1260,Z4950,Z1260,Z1260⟩,⟨Z2146,Z5963,Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R Z7091 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4184,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1390 u95 95),(R Z5179 u48 48),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6367 u88 88),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3242 63),(R Z7239 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3503,(R Z7536 u88 88),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4620 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1791,(R Z5422 u102 102),Z1791,Z1791⟩,⟨(R u100 Z2685 100),(R Z6838 u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z300,Z3710,Z7753,Z300⟩,⟨Z1057,Z4797,Z1057,Z1057⟩,⟨Z2019,(R (R Z5797 u102 102) u106 106),Z2019,Z2019⟩,⟨(R u49 Z2930 49),(R Z6991 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z488,Z3987,Z488,Z488⟩,⟨Z1290,(R (R Z5038 u48 48) u106 106),Z1290,Z1290⟩,⟨Z2241,Z6055,Z2241,Z2241⟩,⟨Z3106,(R Z7124 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z657 79),Z4262,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 Z1432 96),(R (R Z5218 u20 20) u48 48),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u108 Z2498 108),Z6479,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3291 127),Z7271,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3566,Z7577,(R (R Z164 u20 20) u36 36)⟩,⟨Z907,(R Z4680 u48 48),Z907,Z907⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5518,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2739 113),Z6901,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z356,Z3765,Z7804,Z356⟩,⟨Z1090,Z4846,Z1090,Z1090⟩,⟨(R u100 Z2061 100),(R Z5824 u48 48),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2977,Z7023,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z539 79),(R Z4086 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1306,Z5074,Z1306,Z1306⟩,⟨Z2319,Z6131,Z2319,Z2319⟩,⟨Z3149,Z7157,Z3149,Z3149⟩⟩,⟨⟨Z696,(R Z4342 u106 106),Z696,Z696⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5282 u20 20) u102 102),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2534 113),Z6559,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3328,Z7328,Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34023 ok34023)
