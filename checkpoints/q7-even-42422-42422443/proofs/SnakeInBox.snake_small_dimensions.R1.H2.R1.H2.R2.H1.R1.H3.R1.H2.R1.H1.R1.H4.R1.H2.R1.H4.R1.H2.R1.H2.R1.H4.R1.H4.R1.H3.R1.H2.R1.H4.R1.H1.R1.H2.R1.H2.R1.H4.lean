import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s33851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 846766895805202468) (lf 57349)) (node (lf 85837127663780156267462668) (lf 918841538044854318) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 136902151184537) (lf 900819985864507432) (lf 136902151184537) (lf 136902151184537)) (node (lf 8191345281055680184474) (lf 1004413779926663224) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 40134926016521) (lf 3342661) (lf 828760193877082162) (lf 40134926016521)) (node (lf 1351843) (lf 1117010368419266646) (lf 1351843) (lf 1351843)) (node (lf 9445602264933595545760) (lf 119854284357676) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2031846) (lf 6567779555349635563528) (lf 2031846) (lf 2031846))) (node (node (lf 9731956871) (lf 3187075) (lf 8117513251714218213436) (lf 9731956871)) (node (lf 61026049810447) (lf 819738698689347608) (lf 61026049810447) (lf 61026049810447)) (node (lf 120410416455883) (lf 927847083871420480) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712114357) (lf 738667310608580620) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838675991) (lf 810737553593761820) (lf 5838675991) (lf 5838675991)) (node (lf 103916265447573) (lf 981870486713860124) (lf 103916265447573) (lf 103916265447573)) (node (lf 12470512451469747699730) (lf 1099000914021089292) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 909375) (lf 9002812830075578630164) (lf 909375) (lf 909375)))) (node (node (node (lf 1597575) (lf 3309861) (lf 909817290051633188) (lf 1597575)) (node (lf 8117414157133615939732) (lf 981883685752750132) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001394393259) (lf 1117002666804314152) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832738461) (lf 1004411581708681284) (lf 14832738461) (lf 14832738461))) (node (node (lf 900803498022609030) (lf 3457359) (lf 97862441107506) (lf 900803498022609030)) (node (lf 98967120789636) (lf 810727101253877776) (lf 98967120789636) (lf 98967120789636)) (node (lf 13758963909) (lf 9150422829054728552500) (lf 13758963909) (lf 13758963909)) (node (lf 15772246187) (lf 765686708812726280) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389081661512728584) (lf 107212047745040) (lf 945863679793578052) (lf 10035389081661512728584)) (node (lf 12886327440) (lf 963853888912719896) (lf 12886327440) (lf 12886327440)) (node (lf 42336231399437) (lf 1117002666804641864) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 828739303156154380) (lf 2039929) (lf 2039929))) (node (node (lf 48929945329673) (lf 1116999920441557020) (lf 48929945329673) (lf 48929945329673)) (node (lf 30239992635415) (lf 7527082315773431414812) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443482261) (lf 1004393987374891044) (lf 16443482261) (lf 16443482261)) (node (lf 9445859000902036996286) (lf 8117414150532183326740) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 7231925408891845099558) (lf 4630683653)) (node (lf 1826977) (lf 102265521045562) (lf 1826977) (lf 1826977)) (node (lf 35738221977629) (lf 837768490630152236) (lf 35738221977629) (lf 35738221977629)) (node (lf 827427) (lf 122609103208522) (lf 827427) (lf 827427))) (node (node (lf 1155085) (lf 3473755) (lf 891813886658396216) (lf 1155085)) (node (lf 31338833174565) (lf 810727105280507920) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023060679) (lf 918833287546896436) (lf 127008023060679) (lf 127008023060679)) (node (lf 1657395039200723024) (lf 846751502642413576) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10134659219) (lf 734172511369134104) (lf 990902974870650954) (lf 10134659219)) (node (lf 1482805) (lf 7084369463003828371480) (lf 1482805) (lf 1482805)) (node (lf 14832738445) (lf 122608700391487) (lf 14832738445) (lf 14832738445)) (node (lf 16712114361) (lf 7748524300655548481548) (lf 16712114361) (lf 16712114361))) (node (node (lf 101715631349897) (lf 113262784528424) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651826838) (lf 7896107269240841109532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557713690646) (lf 1004406082137194534) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3285391) (lf 6272640672762163413028) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3440955) (lf 9002812842170206535722) (lf 4765048839)) (node (lf 4362346521) (lf 963880284506996808) (lf 4362346521) (lf 4362346521)) (node (lf 516143) (lf 927847081589604396) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 6272523563778688778248) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787525) (lf 3375473) (lf 882808886963765308) (lf 112709673787525)) (node (lf 129204361715851) (lf 8043744265628499492880) (lf 129204361715851) (lf 129204361715851)) (node (lf 48933166948361) (lf 7600977392753112088630) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007157) (lf 6051198665889813790732) (lf 2007157) (lf 2007157))) (node (node (lf 10182836931263069331460) (lf 900827138058944536) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 64325255864341) (lf 9150485864056349065240) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436465229) (lf 1004423672310235144) (lf 5436465229) (lf 5436465229)) (node (lf 2056413) (lf 7305649324896429572116) (lf 2056413) (lf 2056413))) (node (node (lf 14698111123) (lf 112163272884268) (lf 14698111123) (lf 14698111123)) (node (lf 31339638497305) (lf 117653515894824) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120901657) (lf 1099000916034355242) (lf 8120901657) (lf 8120901657)) (node (lf 3408145) (lf 7305712384087305895972) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 548869) (lf 3490077) (lf 7453367401470543560740) (lf 548869)) (node (lf 121506572230805) (lf 1116988376039227438) (lf 121506572230805) (lf 121506572230805)) (node (lf 1116998273120780440) (lf 100063074762792) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1810525) (lf 122607895248952) (lf 1810525) (lf 1810525))) (node (node (lf 79791760605869319544422404) (lf 3293511) (lf 846774591849726002) (lf 79791760605869319544422404)) (node (lf 1351717) (lf 136352529055856) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 7896017207143898185774) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 7453223270889304653832) (lf 1925227) (lf 1925227))) (node (node (lf 13892706443) (lf 3359103) (lf 7453376426261984362564) (lf 13892706443)) (node (lf 11745452199) (lf 927825091356852248) (lf 11745452199) (lf 11745452199)) (node (lf 120410282221707) (lf 7600977402648716738632) (lf 120410282221707) (lf 120410282221707)) (node (lf 8121147447) (lf 6789167508031340363788) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893319) (lf 864780749122306076) (lf 10268893319) (lf 10268893319)) (node (lf 134702591025301) (lf 837755296490553372) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 1004400583371014164) (lf 14430134419) (lf 14430134419)) (node (lf 2105583) (lf 7453313349478921994260) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3309863) (lf 945846087204864036) (lf 1335443)) (node (lf 270363) (lf 1116999922052169780) (lf 270363) (lf 270363)) (node (lf 9224227824150620029098) (lf 112157702848552) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241853521) (lf 1004418178778546244) (lf 6241853521) (lf 6241853521))) (node (node (lf 5033271307) (lf 3227987) (lf 990889780731117618) (lf 5033271307)) (node (lf 30239321546759) (lf 963849490866176016) (lf 30239321546759) (lf 30239321546759)) (node (lf 918844288368394372) (lf 7896071253637961613364) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584211023) (lf 7231925392399170682888) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940489) (lf 878301992559493136) (lf 9003002007648207601732) (lf 9731940489)) (node (lf 30240126951443) (lf 6715398552731947221016) (lf 30240126951443) (lf 30240126951443)) (node (lf 51132727140365) (lf 9150512914241415659596) (lf 51132727140365) (lf 51132727140365)) (node (lf 66528305946681) (lf 7305757406889440149516) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84626873552489231146975240) (lf 98966985670696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 93696104730989123407757334) (lf 7527091322972686172188) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134155184259220) (lf 1004406082002976804) (lf 134155184259220) (lf 134155184259220)) (node (lf 8658034753) (lf 882786896731209748) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 828753596807315494) (lf 11074084997)) (node (lf 1826971) (lf 918841539252813888) (lf 1826971) (lf 1826971)) (node (lf 106115557187741) (lf 963869282075574316) (lf 106115557187741) (lf 106115557187741)) (node (lf 876579) (lf 14965997648) (lf 876579) (lf 876579))) (node (node (lf 42334217707533) (lf 3318163) (lf 8117477220718175928376) (lf 42334217707533)) (node (lf 1333096278779019300) (lf 7600959357463881646096) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 8486430125394151096454) (lf 927840486801653812) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852679219) (lf 882780299124572168) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 89620398571544) (lf 1098993765584617552) (lf 12013723795)) (node (lf 64325255864371) (lf 819738702581776408) (lf 64325255864371) (lf 64325255864371)) (node (lf 61028331806791) (lf 1004384089891045384) (lf 61028331806791) (lf 61028331806791)) (node (lf 8255135803) (lf 8117477196528920117260) (lf 8255135803) (lf 8255135803))) (node (node (lf 828746454143238280) (lf 13087146024) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772813353) (lf 8043699236229295472668) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553951430) (lf 1004418176765280294) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3350935) (lf 747687704002871332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 828755795830571050) (lf 13355786375)) (node (lf 532513) (lf 963882483530252364) (lf 532513) (lf 532513)) (node (lf 1564847) (lf 918844280247222316) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 7453115184498247565320) (lf 6912794663) (lf 6912794663))) (node (node (lf 7526974222789667537028) (lf 3506545) (lf 891816086218522684) (lf 7526974222789667537028)) (node (lf 1053944578863022218) (lf 702645107706527768) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 110514274869385) (lf 7600923351756606799930) (lf 110514274869385) (lf 110514274869385)) (node (lf 13724918087124272316468) (lf 666609716033650700) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10537312403) (lf 963859940656201752) (lf 10537312403) (lf 10537312403)) (node (lf 64324987297813) (lf 918817894384107544) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465169) (lf 1004393985764278284) (lf 5436465169) (lf 5436465169)) (node (lf 2105533) (lf 9002749779680795328532) (lf 2105533) (lf 2105533))) (node (node (lf 8043618171440365453450) (lf 117660831105068) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524816023593) (lf 819754091852234792) (lf 66524816023593) (lf 66524816023593)) (node (lf 67626206978131) (lf 1004410480989077554) (lf 67626206978131) (lf 67626206978131)) (node (lf 3522833) (lf 8117369123332002562084) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 8117450188125295378468) (lf 1106053)) (node (lf 121506840682645) (lf 864790095440904244) (lf 121506840682645) (lf 121506840682645)) (node (lf 67624059232299) (lf 927847081589604392) (lf 67624059232299) (lf 67624059232299)) (node (lf 1567303803656044572) (lf 1004411581171810364) (lf 1567303803656044572) (lf 1567303803656044572))) (node (node (lf 110511187370119) (lf 3195211) (lf 882803388868755506) (lf 110511187370119)) (node (lf 88253503491431971867082756) (lf 7379382255796850196496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663171) (lf 7084369478396991160372) (lf 1663171) (lf 1663171)) (node (lf 1958123) (lf 9002749773083725561864) (lf 1958123) (lf 1958123))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 9002902928456405270596) (lf 7600842263877932630150)) (node (lf 16040452263) (lf 783709901133545496) (lf 16040452263) (lf 16040452263)) (node (lf 8634004080183119200394) (lf 7896134315027861192776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712130775) (lf 7748398199865981878284) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642899) (lf 918820090991370268) (lf 14429642899) (lf 14429642899)) (node (lf 134702322458773) (lf 927827290380140572) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832787653) (lf 1004411578487455764) (lf 14832787653) (lf 14832787653)) (node (lf 2056431) (lf 8117396136133673811988) (lf 2056431) (lf 2056431)))) (node (node (node (lf 872488965) (lf 3457321) (lf 945846087607533604) (lf 872488965)) (node (lf 221207) (lf 900827140072210486) (lf 221207) (lf 221207)) (node (lf 1548349) (lf 981902372551442472) (lf 1548349) (lf 1548349)) (node (lf 1585337443753328720) (lf 1004413780866187334) (lf 1585337443753328720) (lf 1585337443753328720))) (node (node (lf 11476770955) (lf 3359063) (lf 846777890384609336) (lf 11476770955)) (node (lf 88859811120682653817520134) (lf 918813493921415184) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687883271) (lf 7600959377255090946100) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943791) (lf 9002812823478508863496) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 918841536031588368) (lf 9002956972751445442630) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 7084360455804573614104) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 13758980293) (lf 981896876469731404) (lf 13758980293) (lf 13758980293)) (node (lf 13872496543863466033208) (lf 8117414146134136815628) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 84628054252200188107210760) (lf 102265520603176) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101717107859607) (lf 837755300114546716) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 122606553006116) (lf 1761367) (lf 1761367)) (node (lf 2105593) (lf 7748542319452104507412) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13221601413) (lf 3309875) (lf 8117414160427787976742) (lf 13221601413)) (node (lf 1564815) (lf 981890282822516800) (lf 1564815) (lf 1564815)) (node (lf 106115557138589) (lf 927841584031383596) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892547) (lf 1004423677276291154) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017446539126980612) (lf 3473761) (lf 1098979471933440056) (lf 81000834017446539126980612)) (node (lf 32438747504683) (lf 7600977371862391160848) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120453701) (lf 9150548929844295155764) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443662547) (lf 891787498379329544) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 810737553325326360) (lf 1098993765584666706) (lf 14161436819)) (node (lf 29140480991253) (lf 7379562404179991855128) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920481182758518798) (lf 1004403881100640264) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2056411) (lf 1098955282677628940) (lf 2056411) (lf 2056411))) (node (node (lf 3959660571) (lf 98966985670700) (lf 3959660571) (lf 3959660571)) (node (lf 35737953558553) (lf 8043744272225569259548) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 1004400584847409194) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260681) (lf 7231889378995314442276) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 846770193803214890) (lf 13355901063)) (node (lf 10805780625) (lf 963883583041880142) (lf 10805780625) (lf 10805780625)) (node (lf 96718788228421268288241696) (lf 927853678659469356) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892519) (lf 6051198663690790535176) (lf 1892519) (lf 1892519))) (node (node (lf 918820095555379332) (lf 3309941) (lf 7748542341442337062972) (lf 918820095555379332)) (node (lf 33538124898317) (lf 7379400274593406222360) (lf 33538124898317) (lf 33538124898317)) (node (lf 1663051) (lf 7600959383852160712768) (lf 1663051) (lf 1663051)) (node (lf 1675405039932047412) (lf 6125057699778824273932) (lf 1675405039932047412) (lf 1675405039932047412))) (node (node (lf 12147957909) (lf 107212585173016) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740181) (lf 9150512885654113337368) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448785) (lf 1004406080392364044) (lf 5436448785) (lf 5436448785)) (node (lf 1810621) (lf 6789167512429386874900) (lf 1810621) (lf 1810621))) (node (node (lf 33537050976269) (lf 13087146028) (lf 33537050976269) (lf 33537050976269)) (node (lf 101717107974297) (lf 918833285130780712) (lf 101717107974297) (lf 101717107974297)) (node (lf 12765696388745191374874) (lf 1004418177570586674) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3277077) (lf 7305739405685070168100) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 7748524313849688014884) (lf 1597573)) (node (lf 121508719730837) (lf 927848737702264884) (lf 121508719730837) (lf 121508719730837)) (node (lf 94905178124558541550600218) (lf 918844280247222312) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853149) (lf 1004418178241675324) (lf 14832853149) (lf 14832853149))) (node (node (lf 110511187435657) (lf 3391821) (lf 7748524321546269409330) (lf 110511187435657)) (node (lf 88255274414894044026257412) (lf 702640709660016656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953832472922519257092) (lf 7896026217641687826484) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040943819) (lf 6789167505832317108232) (lf 16040943819) (lf 16040943819))) (node (node (lf 44532435656717) (lf 878285499884830736) (lf 8117477227315245695044) (lf 44532435656717)) (node (lf 12886327440) (lf 864774695634173976) (lf 12886327440) (lf 12886327440)) (node (lf 44535388921925) (lf 8043744296414825070664) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781975) (lf 6936804511016068513804) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026202252887867526) (lf 963877533110681628) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857884217955877012) (lf 1116978477548273692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14161584277) (lf 122605479329812) (lf 14161584277) (lf 14161584277)) (node (lf 2023647) (lf 7453331363877431509012) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3244331) (lf 1098968476817227812) (lf 1409392645)) (node (lf 1319067) (lf 1116999922186387510) (lf 1319067) (lf 1319067)) (node (lf 33539064504365) (lf 819750793317302316) (lf 33539064504365) (lf 33539064504365)) (node (lf 1585337443484827680) (lf 1004423676470984774) (lf 1585337443484827680) (lf 1585337443484827680))) (node (node (lf 11476885643) (lf 3277145) (lf 7453367412465659838520) (lf 11476885643)) (node (lf 819750800901554310) (lf 7379508356586416799760) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 9150485879449511854132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1076488969238724782) (lf 8117396129536604045320) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5570224147) (lf 981891930814890000) (lf 990902974870585418) (lf 5570224147)) (node (lf 8929061901273753084066) (lf 7896017195049270280216) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 13758980237) (lf 1117005965339525198) (lf 13758980237) (lf 13758980237)) (node (lf 136905775554745) (lf 7748515293456293724172) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101715094462601) (lf 109962102112296) (lf 101715094462601) (lf 101715094462601)) (node (lf 135801968418983) (lf 864776897878818844) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 1099000915631702052) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 1098959680724140052) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3473719) (lf 91265371340838) (lf 1105927)) (node (lf 2214830097) (lf 1116999922857476160) (lf 2214830097) (lf 2214830097)) (node (lf 864795044787683484) (lf 900822184887795756) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1925283) (lf 134155384815704) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720907) (lf 3162467) (lf 9003002001051137835064) (lf 86321394720907)) (node (lf 90068884532266470469812234) (lf 7896134284241535614992) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535120453641) (lf 7527136373262611120182) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846315731) (lf 990866690986868744) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182728842672787832836) (lf 878301993096364056) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538930286613) (lf 7527172385566955733016) (lf 33538930286613) (lf 33538930286613)) (node (lf 999912930287337614) (lf 1004413776705437704) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846250203) (lf 9003001976861882023948) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 105564055535660) (lf 10537361547) (lf 10537361547)) (node (lf 66524279136281) (lf 105557411594280) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426882121) (lf 122606955659306) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244301) (lf 9002776810074652622884) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541129293831) (lf 3195205) (lf 990885382684540970) (lf 22541129293831)) (node (lf 303139) (lf 981902379597906006) (lf 303139) (lf 303139)) (node (lf 12953559201) (lf 113257214492716) (lf 12953559201) (lf 12953559201)) (node (lf 16577781927) (lf 666607517547266056) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301723147) (lf 3424633) (lf 103359999246396) (lf 5301723147)) (node (lf 1351112876580175884) (lf 702645112269930520) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 50033081278475) (lf 7896125303430559924288) (lf 50033081278475) (lf 50033081278475)) (node (lf 2007283) (lf 7305649320498383061004) (lf 2007283) (lf 2007283))) (node (node (lf 12147925125) (lf 107212853018652) (lf 12147925125) (lf 12147925125)) (node (lf 99517816152213) (lf 85764860084252) (lf 99517816152213) (lf 99517816152213)) (node (lf 7583965201) (lf 122604942393356) (lf 7583965201) (lf 7583965201)) (node (lf 1056879) (lf 7305712375291212873748) (lf 1056879) (lf 1056879))) (node (node (lf 85835946946058649289785356) (lf 878300895061114926) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 136901614297241) (lf 98963563118632) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733439131) (lf 1099000916571226162) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408153) (lf 8117396144929766834212) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 90117) (lf 3391773) (lf 8117414159328276348964) (lf 90117)) (node (lf 85837127663781805736230924) (lf 963865988708352046) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 864792845495992472) (lf 918834384642424872) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9224371956933029675162) (lf 122607895183416) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 40134926082057) (lf 3162439) (lf 8117396152626348228658) (lf 40134926082057)) (node (lf 1368227) (lf 119857707090010) (lf 1368227) (lf 1368227)) (node (lf 1597507) (lf 136347495825452) (lf 1597507) (lf 1597507)) (node (lf 1884360) (lf 6789140484234552836104) (lf 1884360) (lf 1884360))) (node (node (lf 11745239183) (lf 3219847) (lf 990895278289256508) (lf 11745239183)) (node (lf 11142328850567594852390) (lf 864774695634141208) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 129206509478091) (lf 9150512907644345892928) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007221) (lf 8117306059743079727116) (lf 2007221) (lf 2007221))) (node (node (lf 3691175955) (lf 878300893853155356) (lf 3691175955) (lf 3691175955)) (node (lf 134702859493557) (lf 783712100156801052) (lf 134702859493557) (lf 134702859493557)) (node (lf 12470512453668770955282) (lf 1004392886789505044) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 14093889000144529899582) (lf 6936804515414115024916) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 1204363) (lf 3326245) (lf 7748542328248197529636) (lf 1204363)) (node (lf 8117414157133615939724) (lf 98966986162228) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 102816351084699) (lf 927853678659469352) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 1004413780731969604) (lf 1827035) (lf 1827035))) (node (node (lf 900803498022609028) (lf 3490127) (lf 1098976173398556722) (lf 900803498022609028)) (node (lf 1368103) (lf 900799095143464976) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 7379562419573154644020) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925325) (lf 765686709349597192) (lf 1925325) (lf 1925325))) (node (node (lf 10035389081661512712200) (lf 878297594512916496) (lf 9002956971651933814852) (lf 10035389081661512712200)) (node (lf 1573008) (lf 83570400264216) (lf 1573008) (lf 1573008)) (node (lf 51132458688525) (lf 7896134317226884448332) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528440393785) (lf 8117396131735627300876) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 48932092846101) (lf 10939105320) (lf 48932092846101) (lf 48932092846101)) (node (lf 65424633258023) (lf 7896017197248293535772) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443285653) (lf 1004396186398179364) (lf 16443285653) (lf 16443285653)) (node (lf 2105473) (lf 9002857866071852417044) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630814725) (lf 3506477) (lf 9002812839971183280166) (lf 4630814725)) (node (lf 1269911) (lf 107214866874426) (lf 1269911) (lf 1269911)) (node (lf 35738221912093) (lf 864790088797028396) (lf 35738221912093) (lf 35738221912093)) (node (lf 876647) (lf 1004423676739420234) (lf 876647) (lf 876647))) (node (node (lf 24740957888523) (lf 3490139) (lf 891813887195267128) (lf 24740957888523)) (node (lf 22542605918217) (lf 9150395787665754980368) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 9150503893848021368884) (lf 118210990497927) (lf 118210990497927)) (node (lf 202318730371152) (lf 8117414143935113560072) (lf 202318730371152) (lf 202318730371152))) (node (node (lf 10403094675) (lf 878287699444989976) (lf 1098989367538155594) (lf 10403094675)) (node (lf 33538930286643) (lf 7379517368183718068248) (lf 33538930286643) (lf 33538930286643)) (node (lf 990904631520952460) (lf 122609103093823) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17249018041) (lf 9002902897670079692812) (lf 17249018041) (lf 17249018041))) (node (node (lf 6789122479188201341064) (lf 117658683621416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653868811560468630) (lf 900805694897848348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 1004410480183771174) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293443) (lf 6789149506826970382372) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 6936804527508742930474) (lf 9597689991)) (node (lf 270361) (lf 109962102440008) (lf 270361) (lf 270361)) (node (lf 1581247) (lf 963875879145439276) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 6789032397843495747592) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479126669) (lf 3441009) (lf 7453376421863937851452) (lf 112710479126669)) (node (lf 837765199679471754) (lf 963849492611383312) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48933703852041) (lf 918834387058524214) (lf 48933703852041) (lf 48933703852041)) (node (lf 66528306159669) (lf 6789068428839538032652) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 99516071190675) (lf 918823944382414872) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538661720085) (lf 7600977376260437671960) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436465225) (lf 1099000913752653832) (lf 5436465225) (lf 5436465225)) (node (lf 2056381) (lf 738671708118220820) (lf 2056381) (lf 2056381))) (node (node (lf 12550627467) (lf 113260637044780) (lf 12550627467) (lf 12550627467)) (node (lf 66524279119913) (lf 7516553256) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426767385) (lf 1004403883919212594) (lf 66526426767385) (lf 66526426767385)) (node (lf 3440913) (lf 7453286336677250744356) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 90119) (lf 3522845) (lf 882795692287361060) (lf 90119)) (node (lf 103914386186381) (lf 1116999921649516590) (lf 103914386186381) (lf 103914386186381)) (node (lf 1116998273120764056) (lf 1116992771199516712) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 6241869901) (lf 1004423675531460664) (lf 6241869901) (lf 6241869901))) (node (node (lf 79791760605869320014209028) (lf 3342663) (lf 846774592386596914) (lf 79791760605869320014209028)) (node (lf 29140078370853) (lf 684626310882066448) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 9150395804158429397038) (lf 680003) (lf 680003)) (node (lf 7449960523) (lf 738665111048454152) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745222791) (lf 3383707) (lf 891820483728162884) (lf 11745222791)) (node (lf 11745452175) (lf 963853888912687128) (lf 11745452175) (lf 11745452175)) (node (lf 120410416439435) (lf 7896125307828606435400) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986667575) (lf 7231889365801174908940) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282175639) (lf 878307490923020316) (lf 12282175639) (lf 12282175639)) (node (lf 103915996881045) (lf 864776894657429532) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309248211) (lf 1004403881905946644) (lf 16309248211) (lf 16309248211)) (node (lf 2105567) (lf 828743700665794580) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3326247) (lf 90165859713060) (lf 1597587)) (node (lf 270359) (lf 837769597188259894) (lf 270359) (lf 270359)) (node (lf 9224227824150620029082) (lf 1117004865827602472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241853473) (lf 122608700555332) (lf 6241853473) (lf 6241853473))) (node (node (lf 5033517067) (lf 3277139) (lf 1098976173398622258) (lf 5033517067)) (node (lf 56628540153895) (lf 79172353720336) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630279) (lf 864790092018352180) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 801715505831755784) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715085) (lf 837759150552727568) (lf 9002920943954426413126) (lf 10805715085)) (node (lf 32439284424723) (lf 7527055291976643887128) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132458639373) (lf 8043744298613848326220) (lf 51132458639373) (lf 51132458639373)) (node (lf 13872528070710259515480) (lf 846753701128798220) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 84628054144109948558278664) (lf 107214463729704) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 101717107957927) (lf 7379535384781250838556) (lf 101717107957927) (lf 101717107957927)) (node (lf 134154513055892) (lf 1004410480049553444) (lf 134154513055892) (lf 134154513055892)) (node (lf 1056881) (lf 9002893894868871446548) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13221568645) (lf 3506479) (lf 8117396146029278461990) (lf 13221568645)) (node (lf 1237135) (lf 927847087293972544) (lf 1237135) (lf 1237135)) (node (lf 12953559227) (lf 98963563118636) (lf 12953559227) (lf 12953559227)) (node (lf 106994141370981130044981282) (lf 122610311200848) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217805837) (lf 3375457) (lf 945857082321141816) (lf 42334217805837)) (node (lf 1333096278779019272) (lf 7896107262643771342864) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8486466154191170060422) (lf 9150512901047276126260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7718199347) (lf 882780299661443080) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161207443) (lf 107212584615960) (lf 120952453791824) (lf 14161207443)) (node (lf 33538661834789) (lf 9150404799263056248856) (lf 33538661834789) (lf 33538661834789)) (node (lf 43435743043599) (lf 1004392885984198664) (lf 43435743043599) (lf 43435743043599)) (node (lf 13946292525157864652858) (lf 945832893065330700) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 828750302635278472) (lf 136350381572136) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 31339772813337) (lf 918820093407363100) (lf 31339772813337) (lf 31339772813337)) (node (lf 999917328870719638) (lf 122606687289382) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3482023) (lf 8117315080136474017828) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 8117396148228301717546) (lf 11208351879)) (node (lf 10805813401) (lf 981896882039767116) (lf 10805813401) (lf 10805813401)) (node (lf 1581121) (lf 927851479636181036) (lf 1581121) (lf 1581121)) (node (lf 1958119) (lf 630578719991365640) (lf 1958119) (lf 1958119))) (node (node (lf 918813498284261508) (lf 3539313) (lf 8117459208518689669180) (lf 918813498284261508)) (node (lf 8633913991695749628042) (lf 6641530511643681980440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490512009) (lf 864793390553235514) (lf 13490512009) (lf 13490512009)) (node (lf 1675405039932162100) (lf 7748299120674179547148) (lf 1675405039932162100) (lf 1675405039932162100))) (node (node (lf 12147925139) (lf 963877532842246168) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593222676) (lf 9150503878454858579992) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62127843434513) (lf 1004396184787566604) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007261) (lf 6789149498030877360148) (lf 2007261) (lf 2007261))) (node (node (lf 1286173) (lf 119857706909740) (lf 1286173) (lf 1286173)) (node (lf 66524816023577) (lf 837768490630152232) (lf 66524816023577) (lf 66524816023577)) (node (lf 67626206978123) (lf 1004411580500721714) (lf 67626206978123) (lf 67626206978123)) (node (lf 3391763) (lf 9002812838871671652388) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 9002893903664964468772) (lf 1138821)) (node (lf 103914654638221) (lf 900827139937992756) (lf 103914654638221) (lf 103914654638221)) (node (lf 67623924949035) (lf 963875879145439272) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853197) (lf 1004413780195098684) (lf 14832853197) (lf 14832853197))) (node (node (lf 84122371432581) (lf 3260747) (lf 882803389405626418) (lf 84122371432581)) (node (lf 88255274414894044227608610) (lf 7526956208386795044880) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1728707) (lf 7379517383576880857140) (lf 1728707) (lf 1728707)) (node (lf 2056427) (lf 747672310303211528) (lf 2056427) (lf 2056427))) (node (node (lf 1187857) (lf 3539327) (lf 909834882237677636) (lf 1187857)) (node (lf 131403384971407) (lf 810731499300421656) (lf 131403384971407) (lf 131403384971407)) (node (lf 8634058123378647646346) (lf 8043708267617806041160) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712130743) (lf 765688908372852748) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159239) (lf 918841536836894748) (lf 12282159239) (lf 12282159239)) (node (lf 9002857885867424759972) (lf 963856087935975452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443482323) (lf 1004413777510744084) (lf 16443482323) (lf 16443482323)) (node (lf 2056415) (lf 9002839851673342902292) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3522857) (lf 8117513238520078680100) (lf 1409359877)) (node (lf 221199) (lf 963877534855512118) (lf 221199) (lf 221199)) (node (lf 35738222026805) (lf 117655261069352) (lf 35738222026805) (lf 35738222026805)) (node (lf 1585317652275527712) (lf 122608834707526) (lf 1585317652275527712) (lf 1585317652275527712))) (node (node (lf 13624254603) (lf 3424599) (lf 846777890921480248) (lf 13624254603)) (node (lf 88859811120685952352403462) (lf 927820693310373904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848834) (lf 7896107282434980642868) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911055) (lf 6936804508817045258248) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 927831143100301328) (lf 9003002008747719229510) (lf 1543675923)) (node (lf 102816619602099) (lf 7379508360984463310872) (lf 102816619602099) (lf 102816619602099)) (node (lf 112713566560397) (lf 9150566957436944203852) (lf 112713566560397) (lf 112713566560397)) (node (lf 13872528070710259286072) (lf 7305793435686459179020) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 84628054252200188107194376) (lf 107214866432040) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 135802102669479) (lf 7379562406379015110684) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 1004418176631062564) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105537) (lf 909808494495481876) (lf 2105537) (lf 2105537)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 882796791798988838) (lf 11074183301)) (node (lf 1826959) (lf 981891934036115520) (lf 1826959) (lf 1826959)) (node (lf 12953559221) (lf 963870381587218476) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 1098993765584617535) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017453136398098442) (lf 3490145) (lf 945857082723811384) (lf 81000834017453136398098442)) (node (lf 32438613270539) (lf 7896125277042280857616) (lf 32438613270539) (lf 32438613270539)) (node (lf 48933166964805) (lf 981883682330198068) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443662515) (lf 891787498916200456) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 810731500307120152) (lf 1098999263142838360) (lf 1220629)) (node (lf 64324987412517) (lf 7527136356769936703512) (lf 64324987412517) (lf 64324987412517)) (node (lf 131405532717255) (lf 1004406080123928584) (lf 131405532717255) (lf 131405532717255)) (node (lf 2056379) (lf 9002956940865608237068) (lf 2056379) (lf 2056379))) (node (node (lf 6107144219) (lf 107214463729708) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023607) (lf 9150548916650155622428) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973401673) (lf 1004410480452206634) (lf 5973401673) (lf 5973401673)) (node (lf 3293449) (lf 765702101975515172) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 846770194340085802) (lf 13356032135)) (node (lf 12953329817) (lf 113260637323342) (lf 12953329817) (lf 12953329817)) (node (lf 11806492703664705601568) (lf 963882476215304236) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911047) (lf 6272559592575707807752) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3342709) (lf 909830484728037436) (lf 1171471)) (node (lf 33538124849165) (lf 7526974227183351070744) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033081294923) (lf 7896107289032050409536) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712114419) (lf 6789140486433576091660) (lf 16712114419) (lf 16712114419))) (node (node (lf 99516339626117) (lf 1116982327987077144) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025331) (lf 8043744270026546003992) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965257) (lf 1004410478438940684) (lf 7583965257) (lf 7583965257)) (node (lf 1153058959936684220) (lf 6936741465019331723284) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 51129237020685) (lf 136350381572140) (lf 51129237020685) (lf 51129237020685)) (node (lf 136901614297269) (lf 927840484519739432) (lf 136901614297269) (lf 136901614297269)) (node (lf 12765696388745191309338) (lf 122607492595762) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3293461) (lf 828752496758816804) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 891802892078989348) (lf 1138823)) (node (lf 121508719730829) (lf 963869287243235380) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399648939) (lf 927851479636181032) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810637) (lf 122608163684412) (lf 1810637) (lf 1810637))) (node (node (lf 684626317392527492) (lf 3359055) (lf 9002902918560800620594) (lf 684626317392527492)) (node (lf 12080947362) (lf 7526974222785304559632) (lf 12080947362) (lf 12080947362)) (node (lf 97926681079912863791333380) (lf 819754095744565300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943787) (lf 6936741458422261956616) (lf 16040943787) (lf 16040943787))) (node (node (lf 82209907356971112272592904) (lf 878287698908119056) (lf 107758045757508) (lf 82209907356971112272592904)) (node (lf 1573038) (lf 900803493190008856) (lf 1573038) (lf 1573038)) (node (lf 51132727140427) (lf 963880278936961096) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577781943) (lf 7231952416195958210572) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 89620667564060) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 7527055294175667142684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443400341) (lf 1004423673115541524) (lf 16443400341) (lf 16443400341)) (node (lf 2023615) (lf 846758099175309332) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 9003001990056021557284) (lf 2483134469)) (node (lf 1319063) (lf 864793393975787578) (lf 1319063) (lf 1319063)) (node (lf 33539064504349) (lf 963865983540641836) (lf 33539064504349) (lf 33539064504349)) (node (lf 843877) (lf 1099000917913403462) (lf 843877) (lf 843877))) (node (node (lf 13624369291) (lf 3342681) (lf 882806687403638840) (lf 13624369291)) (node (lf 1035927981531652258) (lf 7527082309176361648144) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118211393167559) (lf 7600977391653600460852) (lf 118211393167559) (lf 118211393167559)) (node (lf 202318730371182) (lf 9002839845076273135624) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 5570256915) (lf 89619862257680) (lf 1098989367538090058) (lf 5570256915)) (node (lf 8929043885775664726162) (lf 810731503327019032) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832738501) (lf 981902374027870294) (lf 14832738501) (lf 14832738501)) (node (lf 16712130745) (lf 882782498684698636) (lf 16712130745) (lf 16712130745))) (node (node (lf 88520954912905) (lf 109964249595944) (lf 88520954912905) (lf 88520954912905)) (node (lf 7010591510958326464662) (lf 9150449837458353291292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003847) (lf 1004396186532397094) (lf 65426781003847) (lf 65426781003847)) (node (lf 3219847) (lf 945837291514511380) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 1098969576328790054) (lf 1543577607)) (node (lf 4362346525) (lf 918844288233209928) (lf 4362346525) (lf 4362346525)) (node (lf 532543) (lf 927843783054671916) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 1099000919389798492) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787531) (lf 3260771) (lf 7305793462074738245692) (lf 112709673787531)) (node (lf 90068884532267569981440010) (lf 8043708236831480463376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166964745) (lf 7896071254737473241142) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846315699) (lf 1098953083654373384) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182836931263069331474) (lf 837759151089598488) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 64325524332597) (lf 7600959361861928157208) (lf 64325524332597) (lf 64325524332597)) (node (lf 1071978770998050958) (lf 122604673957896) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846250171) (lf 6567779561946705330196) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 109962102112300) (lf 12550643867) (lf 12550643867)) (node (lf 35737953542185) (lf 109955994976296) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526426882073) (lf 1004418177033715754) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293453) (lf 6789203550022498926628) (lf 3293453) (lf 3293453)))) (node (node (node (lf 22541129293829) (lf 3227973) (lf 990885382684606506) (lf 22541129293829)) (node (lf 319523) (lf 117658683834454) (lf 319523) (lf 319523)) (node (lf 17248559293) (lf 1117005965339246636) (lf 17248559293) (lf 17248559293)) (node (lf 15503777959) (lf 9002677715489687502856) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301723143) (lf 3449251) (lf 990895278289190972) (lf 5301723143)) (node (lf 1433647) (lf 9150287705672744402968) (lf 1433647) (lf 1433647)) (node (lf 99739700883462732043010058) (lf 8043699256020504772672) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16443662517) (lf 7453223273088327909388) (lf 16443662517) (lf 16443662517))) (node (node (lf 6641530511650192507012) (lf 89620667007004) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322573477) (lf 819740897712603164) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 1004418175020449804) (lf 1728595) (lf 1728595)) (node (lf 1007727) (lf 801722102901522452) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 819750800632234030) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115288703129) (lf 1116991671687872552) (lf 106115288703129) (lf 106115288703129)) (node (lf 120410684874907) (lf 1004406083345154104) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424537) (lf 9002839860469435924516) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155653) (lf 3440925) (lf 9002857874867945439268) (lf 155653)) (node (lf 86322065875085) (lf 963877534318641198) (lf 86322065875085) (lf 86322065875085)) (node (lf 1116998273120780468) (lf 927841584031383592) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9224371956933029609626) (lf 1004418177973239864) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 79791760533807327459983364) (lf 3211591) (lf 9002839868166017318962) (lf 79791760533807327459983364)) (node (lf 1400995) (lf 119859854573658) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 7379508373079091216430) (lf 565315) (lf 565315)) (node (lf 16644882632) (lf 7231862342004387381256) (lf 16644882632) (lf 16644882632))) (node (node (lf 13892722831) (lf 3309947) (lf 1098981670956761148) (lf 13892722831)) (node (lf 11142328850567594852366) (lf 900803493189976088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 113813212455051) (lf 9150548936441364922432) (lf 113813212455051) (lf 113813212455051)) (node (lf 2023543) (lf 9002749775282748817420) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 819744752848519196) (lf 5838921751) (lf 5838921751)) (node (lf 101716973625493) (lf 810733698323677212) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698602707) (lf 1004393986301149204) (lf 14698602707) (lf 14698602707)) (node (lf 2105595) (lf 7231952420594004721684) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335435) (lf 3162407) (lf 909817290588504100) (lf 1335435)) (node (lf 8117414155484147122316) (lf 107214464221236) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138001260044443) (lf 963882476215304232) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 107757508788287) (lf 1827031) (lf 1827031))) (node (node (lf 1138699) (lf 3539279) (lf 945853784188928050) (lf 1138699)) (node (lf 30239724216359) (lf 918813493921382416) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490495621) (lf 7527136372163099492404) (lf 13490495621) (lf 13490495621)) (node (lf 1917132) (lf 8117333079141820743688) (lf 1917132) (lf 1917132))) (node (node (lf 9731956877) (lf 810737552788455440) (lf 990899676335767620) (lf 9731956877)) (node (lf 1466419) (lf 1116976278525018136) (lf 1466419) (lf 1466419)) (node (lf 51132727140421) (lf 8043708269816829296716) (lf 51132727140421) (lf 51132727140421)) (node (lf 70926621122649) (lf 9002839847275296391180) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 48930482233353) (lf 13086588968) (lf 48930482233353) (lf 48930482233353)) (node (lf 93696104730989123407855654) (lf 810733702350274588) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134155184259268) (lf 1004400584444756004) (lf 134155184259268) (lf 134155184259268)) (node (lf 8658034801) (lf 7305793440084505690132) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9463472261) (lf 3522861) (lf 6936804525309719674918) (lf 9463472261)) (node (lf 1269903) (lf 1116994973108994106) (lf 1269903) (lf 1269903)) (node (lf 33538661785629) (lf 900818886352863276) (lf 33538661785629) (lf 33538661785629)) (node (lf 942183) (lf 1099000918181838922) (lf 942183) (lf 942183))) (node (node (lf 24740957921293) (lf 3244381) (lf 9002902921859335503928) (lf 24740957921293)) (node (lf 31338833174537) (lf 9150449830861283524624) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466157489772093634) (lf 7896134304032744914996) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990771) (lf 7305793433487435923464) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 89620398538776) (lf 115454627168336) (lf 12013707411)) (node (lf 31339638579237) (lf 7527091320773662916632) (lf 31339638579237) (lf 31339638579237)) (node (lf 1695823) (lf 122610311200831) (lf 1695823) (lf 1695823)) (node (lf 1153058410315284664) (lf 909804095912099852) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 720660063086346376) (lf 119857706909736) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1515577) (lf 7600977378459460927516) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1004411579695415334) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 6936723459416915230756) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 7231952432688632627242) (lf 10134560903)) (node (lf 4362346513) (lf 1117002671837872200) (lf 4362346513) (lf 4362346513)) (node (lf 1564859) (lf 105560632983596) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 6936606350433440595976) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093893) (lf 3457393) (lf 891816085681651772) (lf 112710479093893)) (node (lf 1053944579064422562) (lf 9150548910053085855760) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12101460473106039095304) (lf 9150548930943806783542) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 66528306044981) (lf 6936642381429482881036) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10268876947) (lf 918841536568459288) (lf 10268876947) (lf 10268876947)) (node (lf 64325524299813) (lf 7896125281440327368728) (lf 64325524299813) (lf 64325524299813)) (node (lf 62127843434569) (lf 1004384090159480844) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105589) (lf 7748371182666264117268) (lf 2105589) (lf 2105589))) (node (node (lf 14698111115) (lf 113262784528428) (lf 14698111115) (lf 14698111115)) (node (lf 66524279119897) (lf 136347495268392) (lf 66524279119897) (lf 66524279119897)) (node (lf 12691900403601495359512) (lf 860290894866645042) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3457297) (lf 801730898994544676) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155655) (lf 3359007) (lf 7748515306650433257508) (lf 155655)) (node (lf 88521223348365) (lf 819754099167117364) (lf 88521223348365) (lf 88521223348365)) (node (lf 1531963) (lf 900825483422728232) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 1099000916973879352) (lf 6241869853) (lf 6241869853))) (node (node (lf 84122371432583) (lf 3424585) (lf 8117414167024857743410) (lf 84122371432583)) (node (lf 24741763391493) (lf 6641512492847125954576) (lf 24741763391493) (lf 24741763391493)) (node (lf 1614019) (lf 7896026214343152943150) (lf 1614019) (lf 1614019)) (node (lf 8255266891) (lf 738665111585325064) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892706439) (lf 3408255) (lf 7748524331441874059332) (lf 13892706439)) (node (lf 16040452267) (lf 83570400231448) (lf 16040452267) (lf 16040452267)) (node (lf 8634058124478226456770) (lf 918844282663174216) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16712130803) (lf 7305676342096147333132) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429659287) (lf 918820090991108124) (lf 14429659287) (lf 14429659287)) (node (lf 134702859460773) (lf 900805692213264412) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698569875) (lf 1004406080929234964) (lf 14698569875) (lf 14698569875)) (node (lf 2105535) (lf 7748461254658811691028) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3375401) (lf 990882084149657636) (lf 7158066364012550996100)) (node (lf 270351) (lf 864791194952532022) (lf 270351) (lf 270351)) (node (lf 9224227824150619963546) (lf 963883575726948392) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241787937) (lf 1004423676336767044) (lf 6241787937) (lf 6241787937))) (node (node (lf 9597722763) (lf 3293523) (lf 9003001997752602951730) (lf 9597722763)) (node (lf 88858040197222780681601030) (lf 810727101253910544) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 9150449850652492824628) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449731119) (lf 801715506368626696) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715081) (lf 878304191582781456) (lf 108857557385286) (lf 10805715081)) (node (lf 63225878470707) (lf 6715425574329711493144) (lf 63225878470707) (lf 63225878470707)) (node (lf 12249052440094493458444) (lf 963882477960216652) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13872528070710259515448) (lf 7748479264659274694668) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 84628054252200188107210772) (lf 100066497314856) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101717107957911) (lf 7527109337371195686940) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269451923604) (lf 1004411579561197604) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8657969217) (lf 7453376399873705295892) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 846767994779959334) (lf 10000375941)) (node (lf 1564823) (lf 927848738507571264) (lf 1564823) (lf 1564823)) (node (lf 12685107381) (lf 1116991671687872556) (lf 12685107381) (lf 12685107381)) (node (lf 1925351) (lf 134155384815696) (lf 1925351) (lf 1925351))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 101160975990840) (lf 80999653353768227677749252)) (node (lf 1333096278779002888) (lf 8043681215233716191248) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 8486466157489704943750) (lf 8043744285419708792884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577896691) (lf 8117450172732132589576) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013756563) (lf 783715955561054232) (lf 134148203937872) (lf 12013756563)) (node (lf 33538661834773) (lf 7527109335172172431384) (lf 33538661834773) (lf 33538661834773)) (node (lf 12322920481182758551622) (lf 1004393985495842824) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056435) (lf 76971720179724) (lf 2056435) (lf 2056435))) (node (node (lf 828750302635262088) (lf 95668450738220) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 66524279136309) (lf 9150503880653881835548) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553951382) (lf 1004423674323501094) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178761) (lf 6789167521225479897124) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 9002839863767970807850) (lf 13355835527)) (node (lf 10805813393) (lf 112163273179212) (lf 10805813393) (lf 10805813393)) (node (lf 11806208975238779568160) (lf 963880277192015916) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 2023655) (lf 630578720528236552) (lf 2023655) (lf 2023655))) (node (node (lf 918820095555379338) (lf 3178869) (lf 9002902924058358759484) (lf 918820095555379338)) (node (lf 33538124898341) (lf 6715317487938654404632) (lf 33538124898341) (lf 33538124898341)) (node (lf 13490495625) (lf 8043699252721969889338) (lf 13490495625) (lf 13490495625)) (node (lf 13724918087124272316468) (lf 666609716570521612) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10537345173) (lf 981891931351760920) (lf 10537345173) (lf 10537345173)) (node (lf 103916265447603) (lf 7896134288639582126104) (lf 103916265447603) (lf 103916265447603)) (node (lf 5436448841) (lf 1004400582834143244) (lf 5436448841) (lf 5436448841)) (node (lf 2007229) (lf 6936723450620822208532) (lf 2007229) (lf 2007229))) (node (node (lf 33537051025421) (lf 119859854393388) (lf 33537051025421) (lf 33537051025421)) (node (lf 66524279021593) (lf 864790088797028392) (lf 66524279021593) (lf 66524279021593)) (node (lf 67626206978075) (lf 1004413779524010034) (lf 67626206978075) (lf 67626206978075)) (node (lf 3178773) (lf 6936804524210208047140) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 7453376408669798318116) (lf 1204357)) (node (lf 103914386137229) (lf 918841538447507508) (lf 103914386137229) (lf 103914386137229)) (node (lf 94902964506261946789871642) (lf 105560632983592) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810651) (lf 105015977574460) (lf 1810651) (lf 1810651))) (node (node (lf 110510650499205) (lf 3293515) (lf 8117450195821876772914) (lf 110510650499205)) (node (lf 88255274378863047984037892) (lf 7895891089861657165840) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 7527091336166825705524) (lf 1613893) (lf 1613893)) (node (lf 1925323) (lf 747672310840082440) (lf 1925323) (lf 1925323))) (node (node (lf 44531361898509) (lf 13086588963) (lf 7748542345840383574084) (lf 44531361898509)) (node (lf 8781505959233624260750) (lf 819738698689380376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8634058124478159274122) (lf 927851481917931592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880279) (lf 8117333081340843999244) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 927831143905607708) (lf 14429642887) (lf 14429642887)) (node (lf 9002857885867424759956) (lf 981870486713892892) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832787605) (lf 122605479264276) (lf 14832787605) (lf 14832787605)) (node (lf 2056383) (lf 7231970434992514236436) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 9002956954059747770404) (lf 2483101701)) (node (lf 188431) (lf 100066497790006) (lf 188431) (lf 188431)) (node (lf 35738222026797) (lf 1117010363385823272) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585337443753328672) (lf 1004418178912763974) (lf 1585337443753328672) (lf 1585337443753328672))) (node (node (lf 11476787339) (lf 3490135) (lf 8117414170323392626744) (lf 11476787339)) (node (lf 100617059360903) (lf 963849490866208784) (lf 100617059360903) (lf 100617059360903)) (node (lf 98530627489893313900199942) (lf 8043681235024925491252) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911023) (lf 828737103596027912) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 927848735286345744) (lf 945866977925791818) (lf 3422724115)) (node (lf 133602945179827) (lf 7527082313574408159256) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832738507) (lf 963883577471844430) (lf 14832738507) (lf 14832738507)) (node (lf 13872528070710125068344) (lf 7453367388276404027404) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 84122774184073) (lf 105564055535656) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669463) (lf 7527136358968959959068) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587159) (lf 122606553071652) (lf 48934106587159) (lf 48934106587159)) (node (lf 17249018049) (lf 9002920916466635718676) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 882796792335859750) (lf 13221666949)) (node (lf 8191210140627507527822) (lf 105564055928896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12953559197) (lf 100063074762796) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 1099000918718709842) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 990893079266000952) (lf 81000834017453136196747268)) (node (lf 58827831877675) (lf 8043699229632225706000) (lf 58827831877675) (lf 58827831877675)) (node (lf 40136939708425) (lf 9150566944242804670516) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577880275) (lf 8117477194329896861704) (lf 16577880275) (lf 16577880275))) (node (node (lf 29138736029715) (lf 878300893584719896) (lf 29138736029715) (lf 29138736029715)) (node (lf 64324987412501) (lf 7896071238244798824472) (lf 64324987412501) (lf 64324987412501)) (node (lf 113813078204559) (lf 1004410478170505224) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315739) (lf 990868890010189836) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 100066497314860) (lf 6107389979) (lf 6107389979)) (node (lf 31339772715033) (lf 98959536521256) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901719) (lf 1004411579963850794) (lf 8120901719) (lf 8120901719)) (node (lf 3326217) (lf 765702102512386084) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 8117414162626811232298) (lf 7305658333200028598407)) (node (lf 12953329809) (lf 113262784806990) (lf 12953329809) (lf 12953329809)) (node (lf 11806492703664705568800) (lf 981896874993221676) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911015) (lf 6789068426640514777096) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154255887) (lf 3252619) (lf 8117477222917199183932) (lf 3154255887)) (node (lf 11068316684945203691532) (lf 7600761203478323494936) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 50032947060747) (lf 900825486107148352) (lf 50032947060747) (lf 50032947060747)) (node (lf 16712114419) (lf 6936714439023520940044) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537312389) (lf 1116999920173121560) (lf 10537312389) (lf 10537312389)) (node (lf 103915996995749) (lf 963853890657894424) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436416017) (lf 1004411577950584844) (lf 5436416017) (lf 5436416017)) (node (lf 1056891) (lf 9002776801278559600660) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569877) (lf 136352529055788) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115288719513) (lf 963869282075574312) (lf 106115288719513) (lf 106115288719513)) (node (lf 12765696388194831515674) (lf 1004423675128807474) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326229) (lf 7748461263454904713252) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 8117459195324550135844) (lf 1204359)) (node (lf 6936696433977169445004) (lf 963869282075697204) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399648923) (lf 963880277192015912) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832738461) (lf 1004423675799896124) (lf 14832738461) (lf 14832738461))) (node (node (lf 900799099506311300) (lf 3408207) (lf 909824987169898546) (lf 900799099506311300)) (node (lf 11074289796) (lf 7600761199080276983824) (lf 11074289796) (lf 11074289796)) (node (lf 11953940559313576148996) (lf 9150404814656219037748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846250187) (lf 7231889363602151653384) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035389073414974177288) (lf 89619861667856) (lf 990899676335702084) (lf 10035389073414974177288)) (node (lf 1425552) (lf 918817891967926296) (lf 1425552) (lf 1425552)) (node (lf 44535388921869) (lf 9150548940839411433544) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577650871) (lf 7453313345080875483148) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346069) (lf 107212853608476) (lf 48929945346069) (lf 48929945346069)) (node (lf 1499191) (lf 6862999529118679597084) (lf 1499191) (lf 1499191)) (node (lf 16443482309) (lf 1098983322371915796) (lf 16443482309) (lf 16443482309)) (node (lf 1958111) (lf 7748479269057321205780) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 6936741474914936373286) (lf 4630618117)) (node (lf 1319055) (lf 878307492936286266) (lf 1319055) (lf 1319055)) (node (lf 33539064438813) (lf 95665028186156) (lf 33539064438813) (lf 33539064438813)) (node (lf 876645) (lf 122609103142986) (lf 876645) (lf 876645))) (node (node (lf 13624500363) (lf 3359067) (lf 882806687940509752) (lf 13624500363)) (node (lf 1035923583015338118) (lf 7600869285471334072336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007486189767) (lf 7896125296833490157620) (lf 127007486189767) (lf 127007486189767)) (node (lf 202317723713616) (lf 7305757404690416893960) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5570453523) (lf 107212048302096) (lf 945866978328461386) (lf 5570453523)) (node (lf 8929061900174174208146) (lf 9150395792063801491480) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121509793800333) (lf 9150566962934502342742) (lf 121509793800333) (lf 121509793800333)) (node (lf 17249018101) (lf 8117450174931155845132) (lf 17249018101) (lf 17249018101))) (node (node (lf 101715631349909) (lf 112161125400616) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651925158) (lf 7527172387765978988572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419557713788998) (lf 1004400584578973734) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3227907) (lf 990873288056700948) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 9003001991155533185062) (lf 2617319431)) (node (lf 270365) (lf 927851485340483656) (lf 270365) (lf 270365)) (node (lf 516155) (lf 102262098051116) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 5460866824533992112136) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093899) (lf 3309923) (lf 882808886426894396) (lf 112710479093899)) (node (lf 102816082649227) (lf 927820695592353808) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933703852101) (lf 9150449851752004452406) (lf 48933703852101) (lf 48933703852101)) (node (lf 16309182643) (lf 1098953083654438920) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182836929063844724740) (lf 864780748853870616) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 7896107267041817853976) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071978770998018190) (lf 1004418174752014344) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846119099) (lf 6789140490831622602772) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 109964249595948) (lf 14698127515) (lf 14698127515)) (node (lf 35737953542169) (lf 112155286667304) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120901705) (lf 122606955724842) (lf 8120901705) (lf 8120901705)) (node (lf 3326221) (lf 6936777502612443775012) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541666230281) (lf 3260741) (lf 6936804531906789441586) (lf 22541666230281)) (node (lf 352291) (lf 117660831318102) (lf 352291) (lf 352291)) (node (lf 12953526433) (lf 117655261069356) (lf 12953526433) (lf 12953526433)) (node (lf 16711999689) (lf 6125057697579801018376) (lf 16711999689) (lf 16711999689))) (node (node (lf 5301985295) (lf 3506553) (lf 1098981670956695612) (lf 5301985295)) (node (lf 25841409253391) (lf 83565836828696) (lf 25841409253391) (lf 25841409253391)) (node (lf 99740291179273090748661770) (lf 9150503900445091135552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040053) (lf 738667310071709708) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 107212853051420) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 918820090991149084) (lf 134702322573461) (lf 134702322573461)) (node (lf 12470512453668972421186) (lf 122604942458892) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1007679) (lf 7748434233061047418900) (lf 1007679) (lf 1007679))) (node (node (lf 85837127663781805736280084) (lf 837765199141748782) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136902151184565) (lf 837769590141796392) (lf 136902151184565) (lf 136902151184565)) (node (lf 138003407855771) (lf 1004410481391730744) (lf 138003407855771) (lf 138003407855771)) (node (lf 3473689) (lf 7231970443788607258660) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 286725) (lf 3473693) (lf 7305793448880598712356) (lf 286725)) (node (lf 103914386186389) (lf 107214061568046) (lf 103914386186389) (lf 103914386186389)) (node (lf 1116994424628740248) (lf 963870381587218472) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 9224371956382669815962) (lf 105015709204536) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 79791760605864921497911300) (lf 3260743) (lf 7453331380370105925682) (lf 79791760605864921497911300)) (node (lf 1466531) (lf 1117012567442522202) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 7527082325669036064814) (lf 581699) (lf 581699)) (node (lf 2031816) (lf 7305649318299359805448) (lf 2031816) (lf 2031816))) (node (node (lf 11745222795) (lf 3416479) (lf 9003002003250161090620) (lf 11745222795)) (node (lf 11142328850567594819598) (lf 918817891967893528) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 129207314784459) (lf 9150566950839874437184) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121147479) (lf 6272640659568023879692) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893331) (lf 837759151358033948) (lf 10268893331) (lf 10268893331)) (node (lf 134702591025317) (lf 819740897712635932) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 1004396185324437524) (lf 16309215443) (lf 16309215443)) (node (lf 2105591) (lf 7305739396888977145876) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3211559) (lf 8117477209723059650596) (lf 1597579)) (node (lf 8117414157133615890572) (lf 1116991674574110772) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7010609527555859234970) (lf 981896874993221672) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 122608700489796) (lf 1827023) (lf 1827023))) (node (node (lf 2885787659) (lf 3162451) (lf 9002956961756329164850) (lf 2885787659)) (node (lf 56628003282983) (lf 927820693310341136) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758931077) (lf 7600923348458071916596) (lf 13758931077) (lf 13758931077)) (node (lf 1957999) (lf 6789203534629336137736) (lf 1957999) (lf 1957999))) (node (node (lf 9731956873) (lf 878300893047848976) (lf 1098986069003272260) (lf 9731956873)) (node (lf 32439284441139) (lf 6641611576436974796824) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535388872717) (lf 927853680941187148) (lf 44535388872717) (lf 44535388872717)) (node (lf 70926621122617) (lf 7231970430594467725324) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 48932092846089) (lf 95668450738216) (lf 48932092846089) (lf 48932092846089)) (node (lf 93696104730989123407855638) (lf 9150395794262824747036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120960373522580) (lf 1004403882979688484) (lf 120960373522580) (lf 120960373522580)) (node (lf 1056889) (lf 7748515297854340235284) (lf 1056889) (lf 1056889)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 828753596270444582) (lf 10000343173)) (node (lf 1564827) (lf 918839888039215168) (lf 1564827) (lf 1564827)) (node (lf 106115557187765) (lf 927840484519739436) (lf 106115557187765) (lf 106115557187765)) (node (lf 942187) (lf 122609640030288) (lf 942187) (lf 942187))) (node (node (lf 42333143965709) (lf 3277149) (lf 909828285704781880) (lf 42333143965709)) (node (lf 31338833158153) (lf 7527172381168909221904) (lf 31338833158153) (lf 31338833158153)) (node (lf 7896134315035445444742) (lf 8043708256622689763380) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852679251) (lf 7453367386077380771848) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 107212584583192) (lf 990907372917112912) (lf 14161191059)) (node (lf 31339638579221) (lf 7896026202248525037592) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523139655) (lf 1004379691844468744) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056315) (lf 909804096448970764) (lf 2056315) (lf 2056315))) (node (node (lf 828750302635278484) (lf 10939662376) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35737953558581) (lf 7896125283639350624284) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 122606687223846) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326211) (lf 747687703466000420) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 828755795293700138) (lf 11208302727)) (node (lf 270353) (lf 927853686511222860) (lf 270353) (lf 270353)) (node (lf 1564855) (lf 1116998268757737516) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 7231754255613330292744) (lf 1892455) (lf 1892455))) (node (node (lf 702640716170477700) (lf 3482023) (lf 7748524327043827548220) (lf 702640716170477700)) (node (lf 1053937981793255562) (lf 702645107438092312) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13490512069) (lf 7379562422871689527354) (lf 13490512069) (lf 13490512069)) (node (lf 1675405039932162148) (lf 7305577262904345001996) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 99516339626131) (lf 927848735823216664) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325524299797) (lf 8043699234030272217112) (lf 64325524299797) (lf 64325524299797)) (node (lf 7583965263) (lf 1004392886252634124) (lf 7583965263) (lf 7583965263)) (node (lf 2105565) (lf 738671708655091732) (lf 2105565) (lf 2105565))) (node (node (lf 14698373275) (lf 117658683621420) (lf 14698373275) (lf 14698373275)) (node (lf 35737953443865) (lf 810743593928343592) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398278219) (lf 1004406082942500914) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490065) (lf 801730899531415588) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 882795692824231972) (lf 77978150488493595035746308)) (node (lf 103914654638229) (lf 837768497676632116) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064487979) (lf 918839882200645672) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241755165) (lf 1004410481660166204) (lf 6241755165) (lf 6241755165))) (node (node (lf 110510650499207) (lf 3162443) (lf 9002857882564526833714) (lf 110510650499207)) (node (lf 55528357437477) (lf 6715299469142098378768) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630403) (lf 7896107279136445759534) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 8117306057544056471560) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892968591) (lf 3441023) (lf 891820484265033796) (lf 13892968591)) (node (lf 11745419407) (lf 1116976278524985368) (lf 11745419407) (lf 11745419407)) (node (lf 8043708269824413548682) (lf 9150503904843137646664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712130791) (lf 765688907835981836) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 918823944650850332) (lf 12282159251) (lf 12282159251)) (node (lf 134702859460757) (lf 918820090991181852) (lf 134702859460757) (lf 134702859460757)) (node (lf 8929206034056095482002) (lf 1004410478975811604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056439) (lf 828743701202665492) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3424553) (lf 1098968476817162276) (lf 1089541)) (node (lf 516129) (lf 878307492667850806) (lf 516129) (lf 516129)) (node (lf 9224227823600260169882) (lf 113257214492712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8657772625) (lf 1099000917779185732) (lf 8657772625) (lf 8657772625))) (node (node (lf 10403029131) (lf 3342675) (lf 7305757431078695960632) (lf 10403029131)) (node (lf 88859811084653856798556166) (lf 900799095143497744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834057990151) (lf 7527172400960118521908) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943823) (lf 8117369107938839773192) (lf 16040943823) (lf 16040943823))) (node (node (lf 720655664502898824) (lf 878307490117713936) (lf 990900775847329862) (lf 720655664502898824)) (node (lf 92487031301390908245950482) (lf 6862999526919656341528) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121509793849541) (lf 9150548943038434689100) (lf 121509793849541) (lf 121509793849541)) (node (lf 113643749955258445950812216) (lf 846753701665669132) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252196339615170568) (lf 107214597963816) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 135802102669491) (lf 7600896313666168111132) (lf 135802102669491) (lf 135802102669491)) (node (lf 134155184144532) (lf 1004413778584485924) (lf 134155184144532) (lf 134155184144532)) (node (lf 1056833) (lf 9002902902068126203924) (lf 1056833) (lf 1056833)))) (node (node (node (lf 11074117765) (lf 3227955) (lf 846767995316830246) (lf 11074117765)) (node (lf 1826967) (lf 963875884313002048) (lf 1826967) (lf 1826967)) (node (lf 12685107357) (lf 864791188308672556) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 122609640079442) (lf 1990887) (lf 1990887))) (node (node (lf 81000833945388945089052676) (lf 3440993) (lf 990893079265935416) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 900799097828081680) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 963869283820683316) (lf 1646665) (lf 1646665)) (node (lf 16846332147) (lf 9002893888271801679880) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161240211) (lf 878297595049787416) (lf 1098999263142838352) (lf 14161240211)) (node (lf 64325524299827) (lf 7896044216647034552344) (lf 64325524299827) (lf 64325524299827)) (node (lf 12322920481182758551566) (lf 1004400582565707784) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056427) (lf 990868890010124300) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 107214061027372) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 927827292662120476) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553853078) (lf 1099000915765919782) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211529) (lf 6936741473815424745508) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 7231970447087142141994) (lf 11208417415)) (node (lf 12953329821) (lf 1117004870861127756) (lf 12953329821) (lf 12953329821)) (node (lf 11806492703664705601592) (lf 109958679560236) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892551) (lf 8117197971152999383048) (lf 1892551) (lf 1892551))) (node (node (lf 918820095354028164) (lf 3277173) (lf 909830484191166524) (lf 918820095354028164)) (node (lf 24741897609229) (lf 7084252369413516525592) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514207752328) (lf 9150548933142830039098) (lf 110514207752328) (lf 110514207752328)) (node (lf 1675403390463279156) (lf 9002677717688710758412) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10268876933) (lf 89620399128600) (lf 10268876933) (lf 10268876933)) (node (lf 101716973740197) (lf 927825093638864920) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965261) (lf 1004403881369075724) (lf 7583965261) (lf 7583965261)) (node (lf 16443482301) (lf 9002758786880050085908) (lf 16443482301) (lf 16443482301))) (node (node (lf 51129505521685) (lf 10939662380) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115288719541) (lf 900818886352863272) (lf 106115288719541) (lf 106115288719541)) (node (lf 12765561280206010400794) (lf 122607492530226) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195157) (lf 7231952429390097743908) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 891802891542118436) (lf 1335429)) (node (lf 121506572181645) (lf 927840490224205876) (lf 121506572181645) (lf 121506572181645)) (node (lf 94905178124558541550665754) (lf 1116998268757737512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853197) (lf 122608163618876) (lf 14832853197) (lf 14832853197))) (node (node (lf 110511187370117) (lf 3342667) (lf 9002893911361545863218) (lf 110511187370117)) (node (lf 88255274414891845003001860) (lf 9150269686876188377104) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940561512800755778) (lf 7600878312461798129716) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925291) (lf 8117315064743311228936) (lf 1925291) (lf 1925291))) (node (node (lf 44531361882121) (lf 95668450910254) (lf 909834882774548548) (lf 44531361882121)) (node (lf 12953444497) (lf 837753097467297816) (lf 12953444497) (lf 12953444497)) (node (lf 1679437) (lf 9150512912042392404040) (lf 1679437) (lf 1679437)) (node (lf 16577880247) (lf 9002812825677532119052) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 927848736091652124) (lf 14429905047) (lf 14429905047)) (node (lf 9002839869819446395028) (lf 85769423519772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443400389) (lf 1004418175557320724) (lf 16443400389) (lf 16443400389)) (node (lf 2023663) (lf 7305757411287486660628) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3195179) (lf 990882084149723172) (lf 4630585349)) (node (lf 10551816850932691550222) (lf 107214598438966) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 35738222026781) (lf 810743593928343596) (lf 35738222026781) (lf 35738222026781)) (node (lf 1585337443753263136) (lf 122608834773062) (lf 1585337443753263136) (lf 1585337443753263136))) (node (node (lf 13624270987) (lf 3211609) (lf 9002857885863061717048) (lf 13624270987)) (node (lf 127005875364007) (lf 79172353753104) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 900818889037381684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040714415) (lf 828737104132898824) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570207763) (lf 963877532305375248) (lf 111056580640842) (lf 5570207763)) (node (lf 6863008549520194945170) (lf 7600869289869380583448) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121509793849485) (lf 9150548944137946316878) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130805) (lf 882782498147827724) (lf 16712130805) (lf 16712130805))) (node (node (lf 101715094462613) (lf 107215269134376) (lf 101715094462613) (lf 101715094462613)) (node (lf 100617327796375) (lf 7600923335263932383260) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 1004423674189283364) (lf 65426915254343) (lf 65426915254343)) (node (lf 3162371) (lf 990873288056635412) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 9002893904764476096550) (lf 13221798021)) (node (lf 2214830105) (lf 107215269527616) (lf 2214830105) (lf 2214830105)) (node (lf 12685058205) (lf 1116992771199516716) (lf 12685058205) (lf 12685058205)) (node (lf 1925315) (lf 122610311200856) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017453136398098436) (lf 3539297) (lf 1098979471933505592) (lf 81000834017453136398098436)) (node (lf 90068884478223274941366282) (lf 918813496337596432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852103) (lf 1116991671688364084) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577880243) (lf 74772696924168) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 819744752580083736) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538930286629) (lf 9150449835259330035736) (lf 33538930286629) (lf 33538930286629)) (node (lf 1071978770998051014) (lf 1004411577682149384) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315707) (lf 1098955282677694476) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 102265520603180) (lf 10537361555) (lf 10537361555)) (node (lf 66524279136297) (lf 100059182366760) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973401625) (lf 1004413778987139114) (lf 5973401625) (lf 5973401625)) (node (lf 3178765) (lf 8117333094534983532580) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3178821) (lf 882798990822244394) (lf 1122313)) (node (lf 864779649611399312) (lf 1117005970372755534) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12953559225) (lf 112157702848556) (lf 12953559225) (lf 12953559225)) (node (lf 16577781959) (lf 6936642379230459625480) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301739535) (lf 3375481) (lf 945859281344397372) (lf 5301739535)) (node (lf 1351112876580225060) (lf 7895909108658213191704) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 58829979639883) (lf 9150485886046581620800) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905641320629) (lf 7231862344203410636812) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147990677) (lf 89620666974236) (lf 12147990677) (lf 12147990677)) (node (lf 103915996995733) (lf 9150548914451132366872) (lf 103915996995733) (lf 103915996995733)) (node (lf 62127843385361) (lf 1004413776973873164) (lf 62127843385361) (lf 62127843385361)) (node (lf 1056887) (lf 6936777493816350752788) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569869) (lf 810743601377476654) (lf 51131384569869) (lf 51131384569869)) (node (lf 136902151184567) (lf 981883680853491752) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439179) (lf 1098983324385181746) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375385) (lf 828752497295687716) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 9002902910864219226148) (lf 1335431)) (node (lf 8117288054694580748428) (lf 963877534721294388) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916399583387) (lf 109958679560232) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810589) (lf 1099000917242314812) (lf 1810589) (lf 1810589))) (node (node (lf 900803497552822404) (lf 3440975) (lf 9002920932959310135346) (lf 900803497552822404)) (node (lf 98967120789636) (lf 702640714223419408) (lf 98967120789636) (lf 98967120789636)) (node (lf 11953940561512599404548) (lf 7896044232040197341236) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846250155) (lf 7453250292487068925960) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389081661512728588) (lf 89619861700624) (lf 1098986069003206724) (lf 10035389081661512728588)) (node (lf 12886327440) (lf 927825091356885016) (lf 12886327440) (lf 12886327440)) (node (lf 51132458688581) (lf 9150566955237920948296) (lf 51132458688581) (lf 51132458688581)) (node (lf 9150697582724241866934) (lf 828739302619283468) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31337759285257) (lf 1116982328255512604) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772796967) (lf 7379508363183486566428) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832672917) (lf 1099000914557960212) (lf 14832672917) (lf 14832672917)) (node (lf 1958079) (lf 846758099712180244) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 6936777503711955402790) (lf 2483200005)) (node (lf 1564833) (lf 927843788759089210) (lf 1564833) (lf 1564833)) (node (lf 35738221977645) (lf 819754091852234796) (lf 35738221977645) (lf 35738221977645)) (node (lf 942181) (lf 1004418179181199434) (lf 942181) (lf 942181))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 8117450199120411656248) (lf 7453250302387237781643)) (node (lf 1035927981061849222) (lf 7896017190651223769104) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113812943986823) (lf 8043699249423435006004) (lf 113812943986823) (lf 113812943986823)) (node (lf 1657395039200723024) (lf 846751502105542664) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 82814444134824463330082835) (lf 1116999919636250640) (lf 9002956974950468698186) (lf 82814444134824463330082835)) (node (lf 8929061901273685835922) (lf 6863008534118911098904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 13758931085) (lf 122606552866852) (lf 13758931085) (lf 13758931085)) (node (lf 141303956283577) (lf 891789697402585100) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101715094446217) (lf 113260637044776) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925142) (lf 7600959364060951412764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419557713788950) (lf 1004403883113906214) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3260675) (lf 1098959680724205588) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 6936777505910978658346) (lf 4764803079)) (node (lf 2214797329) (lf 927851487487967304) (lf 2214797329) (lf 2214797329)) (node (lf 516151) (lf 900825483422728236) (lf 516151) (lf 516151)) (node (lf 1089999768120737954) (lf 6051162634893771505672) (lf 1089999768120737954) (lf 1089999768120737954))) (node (node (lf 86321394720901) (lf 3285391) (lf 7748515319844572790844) (lf 86321394720901)) (node (lf 129205167055019) (lf 9150512881256066826256) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535120437257) (lf 7896107283534492270646) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224480056519836713138) (lf 9003001974662858768392) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182836931262867980292) (lf 878307490654584856) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325255864357) (lf 900803495874592792) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092016033906830) (lf 122604674023432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056437) (lf 6936714443421567451156) (lf 2056437) (lf 2056437))) (node (node (lf 12550627475) (lf 112161125400620) (lf 12550627475) (lf 12550627475)) (node (lf 66524816023605) (lf 113254932512808) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973286937) (lf 1004423674591936554) (lf 5973286937) (lf 5973286937)) (node (lf 3375377) (lf 7231925407792333471780) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133852274697) (lf 3293509) (lf 828760193340211250) (lf 40133852274697)) (node (lf 417827) (lf 1117010366271782998) (lf 417827) (lf 417827)) (node (lf 17248559289) (lf 1117010363385823276) (lf 17248559289) (lf 17248559289)) (node (lf 16644882632) (lf 6272631650169745866760) (lf 16644882632) (lf 16644882632))) (node (node (lf 9731956875) (lf 3539321) (lf 945859281747066940) (lf 9731956875)) (node (lf 61026049810471) (lf 810731499300388888) (lf 61026049810471) (lf 61026049810471)) (node (lf 99740291233316286277107722) (lf 7896134310629814681664) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16712114357) (lf 7748371178268217606156) (lf 16712114357) (lf 16712114357))) (node (node (lf 3691192343) (lf 783715955829489692) (lf 3691192343) (lf 3691192343)) (node (lf 103916265447589) (lf 963856087935942684) (lf 103916265447589) (lf 103916265447589)) (node (lf 12470404365078690807826) (lf 1004423672578670604) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 974959) (lf 801722103438393364) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280076) (lf 878307492130979886) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 136901614280857) (lf 864791188308672552) (lf 136901614280857) (lf 136901614280857)) (node (lf 9224371956933029675210) (lf 1004411580903374904) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490073) (lf 846766895268331556) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p33851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22d242bc8fb10ad4a2e0358254a5134a0c37652878dda4a1624e928390fe23c2940c13524a10c2e18580b505cd20b68fa882ca4ff1fcc478527d83ca463293dc0730cf6133293cc2870ea61d3419f52778216041c016449d890a127293ac019053949ce233871303160efa938c7af0c6947de2b791f698f7159c63d526f8ea218643b9526d850219c414e8011057d49ae0f280ff04a9202e12e88d703fa21d44054cdd84d23372934c2710385499e3a98428a4cb0b7c214526388ce062c1dd5261919e23e647d88f8936726cc9308b0307a62c02930c3eb07b22ffa4d9c3ed07ae0fa45a0497992f226dc4d9843719b9497e3388680a4bb019c023809aa4b70c24172525986220c6a928c48500820574913849c9817302c9285257892612342d552558c4a1c6426085cea4a718948b492490e32173a66ec7af0c6a473c239442b88ca10aa605ccdd07ce0f446054cdd982e0f5466e525196962c3c1e78b56a49f0064010809aa49b491c924524b803a026a924c067057d491e33c86750f410cbe13f832ea48b1d4c21552438f6612023e9c8c90fa5490613881caa47f0a0c33882baa47b118c13984530901476607a845f0d561eac2bc88aba3b21b04423c8ab108d0c1e07a8306a47709b42278621246d10b6232842ca47311943a9842ca46f076c111522f8d4202f417442d9a45e0b6291ac6b50d62197a919c5b30bc90b6613e80a705b148c691881a703423b8a918cf21033e3bb288cc5290a4e147488c522f906a1f5a74cce991ee20684834522d831a1732915c23904860712914c27d01560b62150c281054121fe464887e853f08e412181ca80af015c14f47f391921fca150c04f0541489e44087f590ce1fd2912c057053945a633d9168a44719c48f252218f2a1e443c782b70786092c18a521f8d561f2a90ec6ab08c203d4182521b8f5615e431b520985020e4490452198d9204d40ae832f242f21343f65215a3ca1ec43d05213891e189c31284cca4231cec3a187a0a41f06840ae520d81560b5a426c9011099482e14083852413014c14f520784e2156e082812e839b46042ad8105064107260e4823b039948160a8858e874f117c1d35203806e126c04288798f9e21e28e5c45b2395480601b849aa3ff123c036810f09990af6141807306220af28fec3ab22d1143e059850ea3f707740ec850ea3f318948b8802d03ae09528fbc5790ace2b428fac90b108d094611f8251025d47ce31b81fb23e32334401c907100547be13991ed831a072a8f5c709239147a63d586a90aa21b048f3c8ab113547963a7874d0cbd03c634c86b881db03b400980f0a3c70a0c15e51e1816614428b4c28322d1477e37e868098771d043404ab5956a0c5c61d51dd83a617ca8edc6ab0d81476635582a5060d4606313810f2301475e0598512a3ab1a5435251d384d2472c8e8c637239f21c4469c8d511a54736027829ca39709a423a51c988be0a943558307046a0ea28e3c04d230600b28e2c18b04e60fd40e551c38e92075420b51c180aa12a28dfc6fd0ee5089e36e8151067508961128239044d33661f383d519b146f63348061097146ee85b91b9810e206e40d87cf92061f3a8dbc113063946d63dc8876a3671dc42d74497890a125a8d8c045025203aa8d7c1eb02bd46b613c836505da0a6224fc485093d1f063e088ef0ddd46ae38e8197077d223e447890110ed0a5601e827d05de199414a51a9837606d412a51a78cc2010424f51a58db61d7419e51a3826e057a8d0c66306d20a628cfc71d032e17328cec15f2337207c3f8c8df0fe1466639b873d0f41465e02884a8a32b060438381b10e66464e3ff88d511f9464634b865f004e0ba28c7c45f02fe1c241d4873310aa242c47b518d8ea2180a051c0b101cd028605180110141462e8c481bd02f546268c18255036e05ea8bed17d1f460e1c7c1517d871a0dfc7c94007800e00148be518781620c24173518582f6008c8c1812b01cd460e0a1814104a9460635b855aa2ff189c35b855ea2c30a1c1be9160a2fb1b24197517ba2de0952415c6270ab51f263e4882a9113232444451798f061b0448488ab92162382441c901111d1ee63dc8882906b240441a48958f762242442c4770815213e0c68254906f1f0445547bb8f7622123e2c7c51129209e4138903106d0a76140829c904b240441248398c8a190c003800500060cc416d884f11ea20e28bbc2810541002600480050b0145d6091917391a21f9647387e4a2e306440ca802ca2df064c0c7802ca2db06240c3802ca2d71d440ee8602a2d301cc15f447388b611ca3e5c8d10f96239435f516786e2051419d5165a2ca0f7c1e383db181545968b28cdd0792305a8b2c3cd07c62ffa8b1d16322ca0f941e68b40a2cb458c66e83cb16ad458e1ef83c707ba2d2a8b0c1450da60cea85fc23b0486088a85cd0b9217e148486450b98a4614ac85c4d2f96d6175c697515f83b20774289515b83b607648ad5159847a091411150b784f20a521a1c343216e457c8028345211d0d0e8ac835b06860d5c7f5515f86920d7c7ee515d8bce29aa85bd159216d456e0a2802d0cb60cf28acd159069e0d947ed51599ff60d2c84250b79fda41f41a990b6a2af15e456351558ae22b3a24cc48509313b868aa9157006200d47705157a2aa39c401d8e5ca2ab00cc01c803f1cbd) (ReplayFast.packedGroup 6 0x18dc469884aa5232e9c12e8fd925b6026413884310c364b3c65687af08e621c4404825d19ae0c6c2b38103199604bc8c080c10a024a440ff52db99862e9c62680cb25864b1e12e8431258e32b496cc7af23a211ca935c0f70a9d3f665d38bfb1fb22b0c59e825d0862313406282f919ae210c2bc87e724d53f667ec84cf0d0d4b5e2b98cd6a5ab4af436052cb8896313465080cb259307440ff4fd9967a2e9c5fd92cb2592183c3068cc319aa1d443b686a319ae0a6c7ec8cad081611641f381e71fe618142b3850119953f666268cb919861284225831719420b9464582d11fa24b547ec5283a506125a96ac661092e4b4e94186f0a5934b2c59e8ba717f64b24968cb3d17f64b3c656840b07ce0a6c7fc52cf989a112c18b8ca119160b4435182e505363f5a966c0b301dd4b2e59e8ba717f6182430d92c99986313406592c3258e32b43d783e712194b1e12e84310896328466b81d10f564b160ff91f10c6d4b0e2b78cd6a5831aa42568550a57f21cc47547f990061fe295ed2b30c714aee3ff8870a573499404e52b78d521b0295ac6372567234c47452b18fd20482957c67124914ab69118120a55720dc43e52a98a8203b2953c24b03954a9690d92a3a2e60482950c3e7252a3fda409c87f10254a5e0299176a527205c465528d83ba3352943c7c7119549ae03e80c502454996031806504a9496e3e18812a4a713bc3378680a2eb15e48ba921a91b708dc46d524d823e488e35f87e98fd223aa90cc04501ce483e00d809aa41b1984943464b91be192a901c2a51f8548061359292a3e712ec2e751eb81ee04828f4c04922ed474e59e84070bae33440cb871d233e161c1e18151067946fe0a886dd067946160269184a35b0a0c94b51a185064a328cac2832499464613f9218a31f09748f95187890a480a0e6c6270399456e1eb91ea9817176c8ca49b38506494a489c033241d24461ec918e921f0a148c8490d88b6474a485c56723d12426143915a920f188c935490588d24992481c28324b50c1e2308306920326cc60548fb8506488a47ac485240123be347920c91cf00fc8d048d58cc646b2464c7b1237d230e1429186852309e4148447588b611d2182c46106090b6e13e82da85af09f416b44b3890e12ca25cc48709710ea622f83a8856309ec15842af84f60aba156c27b05590ace13d82b289fb122427e43a588be0e92181c46106050a5e13c8296852709e4149429984f20a62198c27f066111c622d847088df116c237446d88b611b224dc485093521d602084988b03122c2c044b5890e12d225bc487096d15f6245857c8aff122c2bf480d90ea2032439c87510e5219643a886490bb21d442e484590ea2112419c87510651fa643a87e8846f235411b480991aa2022451c8d51145219e46a88c28fcf23543f347ff91aa1ffa007c867001d208e43388228fbb219c3ee47d590ce1f523e1c8c90f851f6e46487da915b232445648e591ce2392450c8e71141212647388489083239c420483191ce20c2429c8fb10a522ce47d88b2911b23ec446413f920e04fa45fc907117d22664838898907f241c41f48179216205a3e3c90b0f8d22f648588bc9163242c458489b9216226a42fc90b10bd2156485885491bf237c47748c791be231a45cc8df1171231647a88c48fb323d43ec48b7920622da40ac90110291ede48087b6914f2404453478392261e0a46ec90d0f05236e488878291b3243c3c1481792121e0a3a5c9050e95192e46d864a902b2364325481391ba192a11bc815046d20464098236901b205c11b47eb902208da3e3c80d046d04fe3f5813e801f1f1c00747c38f86003a3dfc7bf001d1ef63de800e8f6f1edc007441588ba105220bc45d082d106622e841889f7122427d44ff891213fa2c1c48b0b050c2e142830aa4fb188c93e527184d249c2933c46524cd4636311918ca487118c921524985064922916c625245949162329244a477038c91d523d87f648f28fec67b23f9486e133921aa53f1ebc8e552298d1e48a28fdc49123f5143e248850ea40b1b7490251d78922475a8d3c485234d469614391a4a38711748e151e1892247828dec4872379470624691c0a32f12348cb516b8c3245aa18ac46906290a6e140829a8abf189c2af42e3850a0b8a173c28505cd0b9614282e48953123425445ff8c4617fa28ac4910a291436248850ca2cf0a1c8b345598c4e15622abc6270aad1576313855c877b119c1de43c188ce0f021e1c467078510be232842e88531194214442788ca109a15fc283057d0aee14182ba85d30a141744337850e0cda19dc2870675163e249858e85730a0c15c44cb891e132a2e8c6250ba1173e31285ce8b9b18942e643bb88ce0eea1dfc467077d0cfe143833e86730a1c19c433d850e0cf2175c28505d5133624784cc8993123c26444c5891e1312263c48f098d144624885108a27124428945c98c4a17222e5c6250b95120623184808c0f188c30346038c46180a300c6230c0118163118604a2bf12448af527b891e49ea939c3f924e548be142922e80af0a0402b519f8c4a467a113c287044d46ae23391aaa53b011c925817aa53706b494cc8cf0ff723ec3fd52978ce20afa94ac6291fe54a4e0b681c4857b19ec15e529183a63352407c80f046d4a3e09b9250905f23ec417528d831a494c0e248b591aa)) (q (ReplayFast.packedGroup 6 0x182490d88d10fca047c07b8ccb0a6a460299ac63722e64cd29b6c8bf11994dae12f807d02414da623981ff26132024438530781ee047a967d30726124b3a9b3d32109394d9635480f724994d8e45888cb0c714d86307844325b147e606f91f891571aac455535fa2de089a9aec1d703b200b2946c1330c12182c946535b8f56183c31b88d111ca0c5c8ed8c8a8fd3020435e87e902450ede12a83b70629479e35484f30d7e479c2a75359917e22729abc08125594d560ed9238a6a7075c0b48220a3a70f145fd860904ce04cc5148a27044a48dc111815303ae07640b68175167a101c016807d056a474c9a8c639253206ca9a7c1dd22d64d36937859b04414d2e38a87a0a69313cc9a3c6ad0a9d4d1636b87a0a6871ab4182534190e24cfe4698638a51b4a34111533d81ea1aac926533b8c1e4ce690d9337a542234264ec3f519394cd607a811ea6671e5c18a533188863132997d18d044e4912996c69705c9213e312884e88330b4420c532b91661702994c07f02414c9e13492d8a64b18e494c81b081cb03940ba821ea5e3074c0e88cd525e23282991c7ad260d1f8e3fd87e2a643208c440531f81ea0b4408f921d263b47d43ef531b8e9213cc2f9531988e24aec0d85317a2de0f0298ac0fd0aa14c4e3ae8606917709742bc80c5243622ec988c8d104661f9408f530f8e1606142e0530d8af24b62935c6a924d503a602680e8a61711cc948811ea6131aac983d2d1257e1afa982c1e70c094c0e401880ea603128427752ff847a092c0e252f981e6041418286ad19954bce0c583c0a5db19c496f52e1897a197a96fc06723c54b6e33891e2a5af4a4423952cb83ba1812668c67b09950736122812e826707342188cd7259604cc22a844f0c4232b43d6826908e621c443488d323ea0c8c361ccad04d2335c3d68c4d194228a451380e304da4b6c097831b08d21b0c31c92d71972177c2e98b3d19a205b4049808d23f2076410f52d784da038c0978cad17f628a45138099011e025459e840b07ce175c78f8cd105de12848fc906722f702f42a146c388d209b4071812f1452289c2b985671972332c04780950c4e1adc8c0855d245e141418a802d22d2075c8bd4133974e10c40998cad19ae096c96586c325b2183466a92d110de23943d686c123b64b3e35492f919151b0e2188ba7195a4b4443888090ae6159c65c8ccb0c361b0c3068cd50ea2140430281e708b11b0e5d38cad04b611643a986c3039e074c66a906b8a021812361c43103fa054c250876d0b5d04ce5d38bfb19ae4b2c0e6843108963134650828d03a21eac12e906b0d862b0c06288bb0c12183466a8751026632e4040812325c24bca099ccd7194207445618c4d018a22ec3068cd508ba133c09992de91770974967413384ba1eac07b86a9023e1f7c3f087e511361f1c40188d10aa207e431c819d026616e42f2815d0fea22ea361c6870862073466b92cb189a112c650825d0f56074497686090c1a335425092d7167a1b0c46986390bae33442c292fd8eda1692361c6c325f94bb612e87ab03a218dc46688d3100607fc17792fca0d7335c9658ba71452289c2bc85671586332c082906b0c12183466a87510a0220ac2ff86b30d5e162c32f506b989a112c650843119ae4b2c5d385791586159c66586c30ae632e412e87ab03a228a4513861b25fa234c404863503fa4bb418b8b3d08ee068c83586a305c94bf643188e908321dec35d52fb84d605b410f52f7a5ee332a97ccccb0a02460297bc26701ee1aa435f88e90fce228c090855100ee4bd625584eea5e7332c3f386a911d21b02978c50125df079c3ae8604a5db0264903847701c2036c8b69240a5d712ec2ac52e9897615743cb85cea5cf21bc950c8e50d791b0e16892a08d7b1b0c3bc86bca5cb097431b52d184b62042965ccc319ae10c43d5856f25962e9c22a8cad04d24b8c43788e50d854b2e218825d0c1e18dc96c88cd195a200c96552a1862e322a408c7ad08e5073640884550646204422a81cd198618842278ca104da038c656843104d231343d7847310d247d466b92db025e1a1c5fd8cad0132025459e840b25a245dc95052db81e6040c64586ab05a20c12948c7e710e107364088455195a313421887af04d211cc435883f039a2b0c06482f8839b09b46568c4d252232e413487af08e621bc472886b107e28a45138cd7063615bc23492d905f21afc30580c10d4e1aa466a8ccb0c4645ac0ee855b039a163493280950a1600b2948c2690f5e11cc43888d30ada18e496c85d30c16334466a8fd98c4a16148b54811974e3f64948860f0c1a330c66a92db10214b8e3d7847290232b0c12e8cd70af22042970c7ab0a0218142ff82450b0a33442e98639119e234444688e509ca1b0425586a70abd204640892df9996140496ed18106392046561843101ee313419180c5089609cc23b811f19421f843f2845d03a2200c40881f902fa054c0e352dba5222e9c3078cc31fb21a1c96bc099256b12849295291974e0974218929115864ad496c8cad089631346508cd7018a0744967d21b258f47c40ff52b5a5222b0c2bc8cd6a5232e9c12e843125224b1c96c8cad062e335c64587ab256a476a963d2d719714a465d38fd904e209742188099189a4a4496c92c7195a03042258317025e328466b8c8b01e60b443d586ab060a) (ReplayFast.packedGroup 6 0x4dde1ec817f0e120ea25b0d37716c13bb60fa81f71dd94dee383937511fa234c45a8639045616fa9bbc5df26ed17460cb85d0a64b098c992537984c606c25b0cb611a3a17845ae4b618baa175c5b053778bba174c5bb53758e0e1cba629c17f0302314a9b9c17f26c94dc62f08d2e8297053c0a58254a6df05dc10e53658f4e098c2f0932495bf15c42b08adea54711940ed82549a73076c21640e58c3a0394951802c9a4334842b18d38a6c31adc087855c9d870614761535f868248ec1a1535b81624d5634b82e6a69f113c9aa52e384d24b8a99dc5610ae215b456452e183b64912645c61b0ea2140464585ff048a162c35192e10ab14cc63d5826726c94cae0c2870b046e216c1d3531f82ca05bc016419d84ce04843ef87e50f8e23440ce8638a60b011407352f98b0a173297bc7eb0ff606a2978c69f05d14b660ab825703f94b3e3ff885aa587228446852a383ae05a410f528d864e470a926c327082d48ee0a28336a3cf065c2e751d3831a173a300c49309221802835c23502413b0e38583a68a1314240f2860499af00740bd47f98ff207e266ac259018a4932665d32b113d330e40688a499731814122882a90c720244314cad809a039a626c07d25452b0e0c691f2945316148cf4a2781a21fa63ee88808d871f0c41d452d844a45641118cad025d04ce66b86c31586313466587e904da41ac29681331452289c2b78573198632e4071855b044a088c656c047011e4d72626c5670a592fee023926500592e9e0df8047167b499404d47e98a5a1fa49618cc291333b0c82882c320051fa666b8899195a2e9c3f48b3d189a110c06d80e101821ebc835825b0a5a15cc2b38cb91996041497893690c1a33545fd8c8a967b22646568ba72662335c8358ba70a5a15cc2b38cb91996474c3068b3ca3a714b42b38ccb0ae632e444c8cad174e096c97188711012219c83584a10a8613c42808cd503a607f42f781530af6169a835ccd70a5a186c2b78cc29c2b1fec4368474994319dc2654c9d8af616aa645c75120d52cf666a85010942150a44cc7e9174e2264060813319ae09d4231852d1452289c12e856f0f5615cc2b38cc31972332c07080db0c4e04146269243062e4dc46458255039e2fec59e843d1942077c0168539097e15625fdca29144e183466a853903c2156425f802c967b1aac0ff880711ca1aea44cc52d0fd20c5c645813319ae09d42318ba71452289c2b785730ace330c65c8ccb0c4e04142ad8099011e02546269243080e186c25085430a02140c2828cd522de00b4173860d04aa077c650843d05a241d23f4cac319ae1b0e2bc852d99ae38543f486c301c6330c09280df01b22cf46568c4d04da04cc5148a270a5a226421a8ca108ca076c9228221028a00b45fd860b19aa188c8b5935f04a92fee3d78e4b121a09540c4916f1201226659e8cad04d24b9c971452d8fd2385436180e319862cf465687af04d2049406086090c3218dc66a88cd11a22264472852d0d7e13c427986a71056332a361ccd7167a32b470a8269189a1fa4136813323a62fec91b82251942011c21a932725c645dc946887110d23ffc66188d323ea1b0a59ecc4d0fd2385413681331452289c231831719ae322c3558b3d01c6036406f81250542330c92193710f561afc47488e111a647d45fd8c9d0c16335431181dd04a9327631b90fb205a08b4176830497f7187c70a4b3d8fd2335c18b8c8b0d5611845fd8e1504da04cc92187ab23ce330c94686bf11d2234c31b822d04c622ac64e8b3ca3cf322c62687e91c2a09b409986212476088c1128ca103b2482c9b751d39c2a1eac3f4826d026604bc2ad80f322b2332c31086191986479c66a51898316071a70bc2ed1df938565d38e151986313412e9361195a335c3f4825d26b538565d387e904ba313470a8443087a32b465083170ea6335c64587ab0d56385c35f88e911a618dc304860d19aa14e49824e178fd231345d38e15088632b466b831719161aac3d5843d19421d4c3d9825d02661afc47488d30c6e182430681f703ea1dcc66a8ee903ce166c3014e15974e097470a8cad25b2183466a87af259e335a70ac7e902662fec70a812905423afc7ff82c324be413270ac7e9189a335c18b8c8b0d561eac09982752486385470b8ba704ba3cac35f86a311d2238414d88d323ea3ffc31b82ef0c1a07cc83892f919aa3e6c172812f03ce011c8c447e986464cec97b8ac3026609bc3d98cd726724d3c8e9931f19ae1eac5fd80c11586099c3f45371a2da45bc203534f9986182c66a8623269d4c7e6458cd715864bdc13391d3018203d408f87df23ea3134099931f243a32841679354a3a70c8c8e98cd6a6df4dc416882e31e1d474e97b813304de4cec11181d9246e3284921822524162b0c1338c4d0f56474c6459371263d474e0998c4d26764bdc1379243044a482c9b791d315854dc66508c4d0266322c17182d11fa60bcc838536f9e9e43ec179902ca6772b0c304933919ad4bde66b8c4d15862e9c062825902664bdc656831f08861eb4795930b01da03dc665853923014bde99d831d17f603b46268ac3174e031412c87ab0fd314e429f87e923024bdc65c533b989a2e9c0998ac3018a3cac21e8ca10ea61ecc99d8f4f0ee618340fa8cd51dd2079c2cd918ca6772b0c5d3933b19860c7462680c504b2))) (q (q (ReplayFast.packedGroup 6 0x540623b8404a9ff0c2421654fd894203aaa5fc6250c4e52faa7dc44f0ee552de3128627296d53e6094821519594ef609b93bca9ef0efc15f543f909a09fc40a83310d1250faa7ac38723d153b6312862729d953ce00e82bea9e31f3c3f754ef807e0572a76cdeb24f636f26a6c6250c4e355c93d8d4ca9d718943138dff24f636faa74c7710b494a1637780432509539e05882e6a9cb04a404d481b80ba206aa71c62529c317542f08b38a9bf0eac19c53cd80a24f32a6ec6230c4e14cc28754db9b2e48146c4517584ce45d2a6cc5b31af9535e19d842ea9ab0f74a69c1ad257611c2a68c2f103ee0352a67c02302f553360df817aa99705140bd54c98a8e524aa63c59f1b5553162a385b316d900be01d802ea98706fc04d402f805e00f414e8daaa9831a5c17454bf9b4249ec6d654bd84d21ebc23a91cf24e152ee23b8322a97316446cb4cc39986153aa5bcdc324f63882a5ac489283e04f43df54b38c4a189c6e5927b1c6d52c602381bf295f019c04f54ad8c4a189c6e7927b1c75514e312862328a552ae0a2833ca90b3584a428e38a953373493d8e38a94f1db470e54a58fba033aa0fc5e7283d0df6369814506fa0cf2a51c76d085952869048db2a8431994a10524b802a492aa4fc6950a29527647c88d8a9371894a4cc5671a35525e24083bf12010e461c882a0a92b14dc287549380c219a425b54918bc234da3dfc8370f7d523e2508ad0a91b098c3d386352917498439954898a6a512a9f3d3e710f9521631286272909521e3b585a6997f2e843068cbea90b01a427484c6a90721f424c54818a42127aa3fc6c90ddd0c660898318a8fb127c9909420a8f719542c75423a8462202a3cc62323ad51de311862728eb02f43508514a8e71b4c19e54718036039aa37c5610ace2da2a36cb630ade2dbaa35c6250c464812a34c52b093d519e3818772a8bb1aa42b39178a8af093c120809903954d0e07e934295c7189431394571a6a51742b48ae296eb18943138b6d0ace2dd2a32c25d28c71f2c31b54618c4a189ca308ad30ac22b62a30c6250c4e15a42b88d22a8bf167c0e2545d8c4e189469a82530482158c09780991a35516e3d585790f96486aa2cc22b0c71515e12986250482189c2b385790ae6344456c8099025d51563d6846ea8a7051c2c754518d8e1b246bd8d6d240b124c902544f86fe0a6a024c049053951361c59296a897188c313850d8d2a1432a24c069098d511e04c8322a88b1c1c3d483eb08ea510e43688f90e6551063ae81e70859001e33088ed11e2213443f8007093933460398cd0a6fb11349224bc3a6fa2f0c5df5217826a1b241aa815d242e0cc20e6c23903992b962f08ae4a87f1034174541b881a506aa1ec061055d50ee3389424a8730c248f154098152148ca0454378c8e160aa1ac66f099122b632a82e890a322b4428543386ca0bcc14c54318ea217faa17c6970d4950b618493548a231a54288542b8c9a478aa14c6a10a25509e0ee8606a84b0eac15f54238fea05722e8c71d0ba150860218298a5574aac24f525b8eda46ca154c27b05520aac92d536984b64da2a0fc13d0d96160aa0ec1a10111506e198884d11da1bbaa0cc7a908e9505e36483550cc21bbaa0ac7b70fd91f063e0887c8d8702ac36188eea8272094157527f8dda49fc0af5411803603aaa07d2ab0b01503600a802301dd4f5614b86c727a9502e36386eea3af14e48eb54098bce13fa44ac89509f9501e09b815ca80b069c9d05403852e4c8424d5401842a03ba9ffc037093a21e404353fd8faa02229fdc01105391fae42b87eaa7f311a42318318a7ef19343525193a32606b28f0c69523c14ec69d88be8a7eb017c04453f380864d9c14b53f1814e03429b8d367216d0bae35080bd05d534be697937116c912a600884a8a7df1a3c27e4d2f8b621754697533fa67e216a9f6c5e717914fae2c093e9906e221a9f3c8df0dcd4f963318353052d2b9657285d7152d4f8e2d98b76a7c303f411b53df8f8620828ebc69523ad4c2698481fca7bb0b1c9edc1a701114f669b38298a7af02ac34784fea7ab1f0440f53d382a21b7419f53d189da4f3e02584a8a79b14fc25453c188ca11a49e053cb80a60a729e4c46508d24cb29e3c15d24fe1bb29e2c21508b120763ec881ca787138424e53c181620b8a8cdc03f02ba466c14b44cb8cde132a9dfc6cb027a16029dec1a302b94eee14c86ed2773237c40f53b78d921bb29dac463276711a418d53b1a7620f3c1ea8b30a7632bfc1e88beca75f0ffc9d6c171038d4e26233846900ce0ae2985c5db271134563d68acf84ca4c2a564cacf0af2159c5644acf959e15a468a53ab8086125c99090b6a68b1b6c9a243a58e120c9c1e683a4a7533e2c86883691fe51cae38385d90e554d1e07e9346a74f02649d2c18d03894e8e071826d04454e8601a82c70cc60d7c40dc08910360a5a9cfc05d006e02249cec87909314e6e0f3875d0c054e663d893978dfa1d129cac0ff020200b29c9c1d903ae4e46049808d00594a469488474a71f1c6c1e1530784ce15a4983538d84ce15d431c538b8e1606141d4538983021c1c2df538790ae21829c2c3250dc20e629c1c567163d4e06332849ca6ff239440351c781620a148e34d219a4215cc2b38d16a6fb15cc2b18bce9787159c5e152c7a58e18d29b9c3d926e5) (ReplayFast.packedGroup 6 0x58be152938aac5b19ac341562b803e1322b14c4cd09dd332e07e85631995589e32786550d7157b60bf87092bd931061ee8132886710cc5c2843718815896220897c886711042198b88ac470efc1de819323c558860f182e68b0f161c2e6561f84864632b0ec4a10b5d586e2c585010bfd5866026817aac2f1874112561585060a1c1de56138f221e243b996118c365832adac2570c6a233c46687fb100656d40d648dd917e2372b07c66b0d01583634886a4ac1712ecafb55418d665502b04d6010cbd581e00c802701dd534e1ee826102ae1104a69560582e204cab01d2c30a995806249848f0b9157fe14384930dba197a4a5c9491296197a4fac9f313ea197aafec3d301a557ee0c583f9248157e61b390388eef0d547f347358b0e48b2398c7350eee1cc2afbc5870b9157d630b8604a3a309a422091d0abe7063497c55f1816a0b9a967d2cf074d4d6698d93592691332e0c28ccaabdf57bc2b0856d16b557be5ac856316c556061f59580ab97032cae54ccb895a1c2c66552cb8c324b2aaf6d1930e5d57ae3d38638a5374a6c31955d982ae0f942f087a72bb2562aaf4c197078516fe0c285be9017202c31b4ab38af2159c5594f7b9ef640bc7b183551fc9579e2eb8c34abcb01a42ac55c98ae65722af1c44b08a60cf2665cccb0aa1551e1369546abc3159caefc2632b8157760a985acabb70ccc9be55d98462463aaebc17f15b54b2612e843d2591474630791d0aac31ebc8e8d1d12ac14cfe3d3933e8ff3055c3fc55d58e0e170299fc263267d574e3d58638aba305fc0d655cf8f5618c23fcc2570ff206b2ae6c2350aa14cfe9bb85e1267d572e0ab81b2ab931774ae055c78086127aae2d1830331570e38483d90e6557063d592d4ab7f053412a55bd826e1602addc197078156e60218296a827504c40c55b78bbe4e32ad1d173023550f6334943c8457178463f4229829a568a101c561185108060ab81a8836708041148202835f06cc11581aeab6b08c40fe55b3999215a45604aa79556159c55355b180de0afaad7cb0d182a0f4460455ad8d0e56ae20080a0a633098498c55a9a37e0f0aad3c7a72915211642288eaab4b01cc8f14d018ac63402045c8790115510e02e957295bb2b742b08ad688e3510c23855a3883a0cf2acfc2630bc21c240bf87a72b3d568630985850b49567e31c88cf0ff6215c47c8adb035a0d54397559d8f9a021aacdc0130036027aaccc7a704c6178431c5597802251c2acad02f06923f92ac6c3dd17b155fe2ea8b2098ff2c942eb8c7e9d0f0134abf4827904e0aba444c829111246f2742d58d2b2a3a142698e86ab2b136c2709006ab2706e42e75591815e082c077558f90da215c9c5558d9d1a403c26a901aab030984ac0558ba53618e2ac4c4ad0b8156062f09580ab0f051419d5585843603b2ac1d18302f549c693891cf2ac156063d793412ac155fe10a817b0046039aabec05d27fd55ee0a5858ea91717745f0d48b0c71035e57e85d717c1034e38487328007035c00180d2aaf30dc410e5573806e55caabbc4eb00d250d2abac56918f155ce043957190f223d2930d2610c7155be05280d0aadb02c4075556b815252d2ab4c42d1a72078c077556784da0872ab2c0690991534600d82e6a96b09fca5a535184c64d429bdc5d526f5511605394d0a7131764a2253318ad64cc28cad389232946461aa9190aaaf19acaab496b84ba25aaa99c60d2a65558e0949304a6c717549b1550b807e542aa40c03d290151a601e9468a7c311849f0534981fa4d2298dc1d526354b062b292c0a61b099c986555f8cca557a968c44325a124163ad890491df09f447748e784f2239aab0c7af08dd48f63d9923ca2d7188c8b5555f8086126aaaec1db085d4b360288533259951f6332947ca78719849e1555b8bee144a296c26d0a59556628281090ab1479e38e91e6aaab19ac33687a0a87319c4a1c4adb8e120e9a566cadb159a15a46894ac9aaaa2b2256dc5750ac62b6a769ced309be13648874ed39da6134476555578d22197aaaac5750ae6158c56e555380da0952aa8c56d0aea158c568554f8aea15cc2b68ad6aa9b09b40808254aa970fcc15d519d826a46727bdcf7b06a20da48514f7b9f720d4c7bd528ba48e0afc0c4928aaa934d1419e55478c4e041412a554584c206b2aa1c283091e19ec8f2496b8c1a18d24b4c96912d6197aa98c5d52a6122a628f85e7283e184446288a894ff175c53f55418d5e197a486c7af121954fe07b856b0d521542a3ec04328f954f605882e8aa7709b4071855aaa7309bc24055378d52516aa99c1d32a6554d612e81fcaa6709740ff55318f4e4dd2a97c8d710e64a7aa96c5911cad54ae364832ea6c71e9c1319363261554a61b483551b49549ea258e40aa4b128404f4d2b8c4a188c307860d1a552f463128623178e182c5e855238a1e3902a07c5b30d9604f4a075521914e1602a8fc5b3277d547624d88f50086352aa8dc5b31c8d54662b38c6a8efb17c43be87c6aa2f0fd40e355158c4a188ca89c6d10b1d54463148e26a33b00fc8ce8296aa1f359c0f98db6aa1b0e3414d48b1916223daa85c35d052d541e0229506910b0e0c4425509aa1236941b18de6aa130d441a68da8aa0f019ca72543786120b8aa04c5e7286e5022a82c53128952efe5e284a1177d540e011801501cd)) (q (ReplayFast.packedGroup 6 0x23a445985c08387062c0e145c19146170296bc6532c55277696b812293b7276c4ee802ca687027403180690ab934562b58d14a2a701a404e484b832e479c8cf957f2b5105869a193471146212a0adc161000a056a899d1330d0619c4326962d2dc601248a993dfab5a0c8a8a9c6870e424d8423483c5024e04b418b831522a6484472b8dcd1b6e51dc71c8e431c96198c26b96bd0a8e31aca49828b2d52221a8a9c7930ea60ba405c96d52b3544ce34387410d0619c4326962d2dc64d842348e5b2266453c8a992111592135c0948127025a0c5c18a93df0ea6441c1748bab0172088ab71c66f09d61a0ab3cc64d0d26484434053df8ed21d8c90895550d010a4613c82c300ba4f7c14854658f565192afbc7532cf1161e38a8586abaf0f64aeb55bb8e2a57da98ac6ad26294f0e01b93c2a5971d4496547358e2a1cd2ad2c71d2b7555fe33d95a4a5c3113c97048ab88c222aa9abc57726ad0ede23483b698ff1dc43b5839a845731fc115957eadc31e9c31a56dfa24a3d542909140adbb186c35250679e3e419c1778ff294ff005400e809e92e75b7453f8972adbb17842ea8968adb7197c4a585d713cd5b66229831a98e331c42b38c76ac7b58f48cf56d78ace298ab6ac1b904a95b4e3598680ada33d3489b852122355b3e25d91e6ad9b48bc2a156cba7721bc2b64c1b1257611b2b63c0672d4d2316121860290f7231443d56c58a3e3d12a01c0bb0bf607a27e8c2ef20e13f06332804328052f7e5ef8be29de33bc41788fc09e173f4417682f31e154f6602193d8ad87198424b56b78082010c7b142b380c20aca101c2030ade5adaadfc0b30a7203ba610d5bf1841573e3d587cb2b9d19d633a82baad834afcb34504fa09e3b041619000abcf579c58785d51615579e2f095e6ad135a24b3456bf8a424eaaa8cd51918dd5af660d8c1f0ace243460656bb960e303c1e88c02ad732f6457e83eb17c9080e1018c2e97bf159c5ef56b78ace308ab09d6132c595a0e1528302a537098c94d52bfa57e5a0ab5ac271025d2046b44881096bf58d45af538984c24e22b44d2bf2d11584e348961309421a929f7c0ab27dd584e33586810dfe584c8dc56a1976231927e8cfd105e23bda783c2f305da3c1ab09d6a12c2541ce797900105de41cab50c7712d4139861768e60ad672e5cb58c56717215abe13a8453248539ce1778e72a6cf5084332804326cd5ab62eb8d34984b30942eb8b06938725142eb89c2936f5084990955e92f325e413489b6ad570e6c1d58398ad53237c37856a78cea478ab52c6b706355a8e33a831123c55a861c085aead3f114ca33569d80864832b4dc0372419204e36388128aa70b0c2a9569987822402447c88f09f95a5e0b881c4ad2b24345a856939d6e3fdc1619048ad2315cc4f7568f8f56518ab46ced720560b0c82c5531aa623a4eb468e931d155a3616282c71f8d54c68238ff305863ad2749c2c11d25343ea988d0e984330842f08b04ab7f17742ef8b0e92230a94488455380ba154a8dcc7890f2e59fa673cf67033e3fda2a9c03523720a5a078c55301e1317e8b681ca811723d401b808a98b30a1cadf4bb3808248325d5cbab1766317c21e8ce697572eac221843718b12eae5c68435175559e6226842cabdb0f64af64d018f5634025d8d679172e10d45d85535802e00940774d018ade4b5252cc2d12685257e4af8a5899eb074c3069534909334044248cf49a0315cc680568b9336183454156698f5a11d24afd66907d6257ab44c7ad0d7d4d0699b95ce99e34d0494f48498ace33c2181c3a910920c0ab43c2690f5e18e48e792e2ad0b150409756838f5a1aeab40c1a11f0559fe37f8744acfb14042ac567b8f5a1aec95f8810acf3110c21b8c5cac43036c070916ea48b499cb109244ac1308ec125812eaa6317845ac45bd8e0e16f2949c48f091a13ba930c1510b55296652c897495b71cd4b0448658baa1c1c949485d8f4e175493095308f07117438483cd064e1e0c42e886515b608c420b52c584ce031c30792c485630184158567782ee0892b3ac1772c2d1bee37d83989093212442c567386c63ee2b38c2690c7156feadf802ca3a31ebc8e855a3ab4618da5f0c7a70e0e17545f0566fa6765544563564986665924215548b84ce1e9c2ba948aac171e5cb05954095cb066c572566d828e1692b35c23b078159a64af83d312b1296652c83d1147158d62b99634aaf3076cabc842aab7f1e7c3ce81492b7d599e851834b205d59967ff908906a643f2b31cf2f21e6148487056618ce61332b2fc6d306755976082855888e31ea4238565b820201d28ddc035237559662c485ccacaf09a412e826315dd595690285a8aca7449c1a990929da73b4c76b911b09aa44b2b20d1e716c1562633984c4a8b31b4cb20489f913e29962ee85d514c1227e54085d314c912b62568551113e226c45988cb28b25622ae6c0af015a09522e0c707095a57342e056518d360b9aac9c3271d855596ab29592ac9f02e412a564d840a03bab25c33326fa592612183beac8f124c24685a4ac8b16940a3817aac87004400d80eeac8357fc2d5563f94921584526563d832e57fc1e1563b8c2617fa949d2930c7158e634d82e4a3271c1c0c091930e6558de0328198ac6b159c5ad56338c1e463a517c5d5168d257e4af83d9145d58c64ee89db0cbd) (q (ReplayFast.packedGroup 6 0x16b62d69413226516b601d815504f21ef43ec85ac8ddf00ec0aa8665235e199e47a88810fba16b606882af822e392a0aac155122635fa0aac15526b60beca1f8e43286e3584a0d86ef1c5a199402185ad0612373472582c300ba146448188f510ee220441287d5055e0ab40448667079630ec7054155a87e390ca1b8d6128361bbc71686650086121413c86250c4e377c17682ef01561a3c70e8d7f1c96146444788f50a8e21dc4408e390faa49ec6e687c100ba240cab980890f6e0d04089819b02aa3a1c6cd543f8b5a51dca1f54378c4e50dcabb8e38a87f5d346ef5437a8361bbc7168623122635fc72591d71c8650b628c85472abe21dc3dc888329263734338806723c64fbc1848dde9227244c2d6541b8dde468c71651af899e189431384d52e8238e28d1c6271c96134426f8e392aee3582899c5a31b351bbe2d686ef1afe244e17994a68ddf16b42d180510a7e1db412082491c3a088417680ef0162377a2d6c6271cb616b46ef82ed05de38746bf8e4b0dde0d4c1458df528d6169429f82028ddf377c31191d71c861a3c0558e4b1cb6189431389131b9a49ec71c85470dde01140948067013a133c44784ed1c59223e28c888f2abd1bbe725862323ae390c2a386630512358426c86ef1c5a1464447951c8ddf392c26c805f006a188c8eb8e430a8e1224ba5866304f2189429f86a51cae195437788ed0f721edc25a81310b66163c72849139bbe188c8eb8e430d1e12247258e5b2e96198c13c87c1120638b49e684ed1ac200d414b8819102a199ca0d49038c4a189c28c8fc1099e134426f8e39289235823e0c2c3058235847058129297516b672d974b0cc651dc721974f2ea60da42d68d7f0152240c71687c12901240e34b8369007e504cba5866304f2240c40c829712263734a16801b2871244e16182c11ac2382c276847722660c6a481d4771c86122442687b71226240c6e6806100ba5212489c40d08360cc46fa45ad9cb65d4c1b494132e9e51dc72184892e96198c05885ad234637d4489884d287e0cc4333941b081a50dc6e6491381620da401f86630fda206414b8913235e230c6e649138cc60da401f8819052e1fb405894130c9a46bc6e6830925be35844898e56a35f00fca0982c31ac246bcab151a381620da401f94771c861224ba5866304f251ac20d8e5105d20b8c344864d06123734a0d88150fda20648d1829703d60b0cba8541b8c4a189c3348e3909ce13122d6c0b12ea6054ca0d8df528d616b2a0dd7531cb6504cba583690cc6506ca6057539cb6198cba78d9b0d2e1a94ba99477050a5d2c3c987990a8612342cc8e511cae5d5c145940b11da229cbac8df50dbe04f432f85810cde16cc71c575988360ddca5589030c9e373434182c309da3582babc6970d4a51dc33197530a86166472880551afe00ec129824127aa0d041a9835f1bea382c20d847729820c8c22c801b094204bcbaac16d013d4f5633193d4aea7145c34b80b1042a230c29f9563195a392c6e68e2d1ac2044c02e82c309be55caba8d5631ac15d3e3c9878b0ee55d3617694a6a82704dc09a9412ae971b2436394139bea51ac72848278ade558216bc0a7282618f431d882705ad504e85b94131032190c41a82d6a827504c85b574988ee3f728e7d6eb239e59a2ba3c7110b915cce1fe9732ae8b1bd432f574388d21ad43d052c784ba4b1aba0c66f098907860f281e0ae7f0fdca9c573d880209cc240573b8e2247cab9cc7890aad07860f0802cae6f0ffc0e4563b8f620ffc3a245078a0e58eab9ac26d0ab54c4e0f39312ae67114c24047558eaa1d6432f5731ac860732b97c1050ab95cb633687150cbd5cae0f580a2ae5301a4274809eae4f012c2749152ae2b0134b8a57258a7202cc075572385f60c72b90c06728715c7e45c8886ae3b02b4059882aae3714fc0765719828e00b2b8bc71124595c5610a95beaafb0b0cabe57138d960cbab88c08d248159be0188086ac7314c48ea55618f5618da99dc2692ac123feb37933b0ad23422175d63905d620aa419c2a501a60b2441988feae1f1bccaa0570d88ce1c4c3d055c38bc6570aa14c0bd2851132603984c88237097c0ab80c70366201440387fb0fca06a411a811aae172a8403f8afe8cf72ccc03e8ab8899319ec26457098106020454652f18e32173a210c42125e14eee9a283389833198c9dd46d98db21b543d04ac784ae096454946cf96b22b1c03e8c188d9b1b3c36687a0ac371d54b0d48518d9204f4a9588510b015c1e3a9842e9c1305a40ba92769c0f38247038254ae0b1ab4152830699e31eb4134857319e15c0e387870d0cbd4aee1f392baae0312ac9b056ff8d2e54f2b7ec7b507fa1142b7dc6a90ad61afa948c26525215be6354856b25595bde38385db0e655bd61ff8686ade70fe497953798e2212ec8f9824b0ab94a46948812086530ca41d352bb80fa4de495d929eabab06042ed95d488a31144a9c51dba57a476ab78c67d23c95bae3d596eaaddf12ec9b056ed8f4a03d445556eb84ce15e431c56e987d64a7ab73c049025d0be614582f8adcb1c442e756d5871a0a8243dc87b0c215af635580f526ad5aa633b87a08cff555433f45c18bb21702b15c2830629544e9178314a6674ccc1e144c78b5e544c2d3406d80da131aad6c26508e556a63d286c08b831aa43d286c111c6) (ReplayFast.packedGroup 6 0x123c248810f0abd593e121823b044158f611e83148c030774300517f821e45fab1dc33301a958ae1b28fe6abd70fdc3898467077e0ef412781932d461e820ebc1d702ce0882af4c22503d15716868902f06ae43f27adcf5b06ca3e8a7add5c51ed20d3c7ad55c5869a0d9c7f5557595fe177c5f7556f8ece1d843d052c787ea498a065c1d10c1e10f406592c6aac746a410f555b8ace306aa95c25d0c1a202aa8ed51d1df600f4804551d8076010c79a4bff87ba0f2c5ff46938d221a4c3d0551587ca2fb29b8c66526e15416260871d2c7953c67df8f6706a63dfaa68c35f06ae4412a54c3890815529e3af87610b5d523e3b287670b5d52163899398a90355d455b546f8ad230ba0a8c151233d51b60c892c2a8d31c44b2c537180864dc2560c571158150fe2f08b22a86f11a408380bb04a94c662eb9318a8670b9c171869f085550b633b8711099950ae10a9618a8371c4c1e151e18a724782a09d0f90a3243ca89bd1370a3214847a65137a26e149c7a353f38cca4fca961c7110b994b0607b85d325824b0cb7553f5a4f613ba9e3c25d0c1a18da446c56f0c1e5a3a272c5732ba6233c44684e4a3b71eac2b985df23b513962b984e4a78b099caf553ab831656c29c3c71d2bd14db625d972e838709cc0e1535b864e4a349c38ec2a697069c9fa533980ba0b149ed531d817a1a84173413f827e203a98dc6c718314b161a9836506d23dda7d1cfa306a20d8c8474fa39f460d2c7c051d7849608f404b816f0389470638996f293bb099422180c513b9176638385d90e651fae0bf87eb2bad46be3da973c85d70b8c08482eaa34f119423193c4a34714ec9e851878c4a4d2a899d345067d42de279874903aa4c6c6fa88c1045a22842a7441583a2105272dc5af2ab616aa72bc40b235539463638137278d0c3e18791e29c97107419f4e438cc650ca71cc10525d212ecb0484ef0a665972716c66528d1230e023971882470c24a1588c2823b04741168122901b117c0bf880c9c3b51bca364e15847e09340e24d1581ee3452705c60b09e637d631b936d0be5377e16287329b9b15c496248458976597217bc2f7108a1aea6dbc2bb05721934a6848ab81fa22aa6cdc579267135fe3da973e9ac30b8c05a964e860f0fa494f4121854a03d43558307263a04826a2c83110b131ae1f795a498571e443ce87892aaa30ea571c5df0c7129263d596eb0af2487a523ca4702660fb45f84a4787c20f946154a279492291c016496592ca258c0164913922631045b5491387be0fac59a4903835e098470a488f827a5c4a40ed5c504a91fa63f480ce8533527c2a140cd80760a6440e80cc8fb30c5418d47bd8c9a1a02345d0e921f2151c87946678ca21a020aac6530d010466142962a822b479cabf95a481ab1c4c1df40d1a6ba0872061c6ff2c75014e72580d51b6e0454716811902aa35fc01e87bd1ac2045c34588810fea1f74068829d0536014c1a08d9b2826199c061815e8f7b03540248db68d17045471681551afe00f408c868b093104667258527023235fa345d1a3022a38b2333c341090a03546db94130cce396c330974b234e21dc440887d109a1fd446f815d02be1bb40f88e1d06ea0dfc6fa8e0b07b254aa333d413068203546db837b071a37d470e827f03e2057c3f687b70f7a01246b0462f82ba53c4044415581aa47346db411581aa48946db40d581aa045471686271c9605546b084ed02522b22157c6250c4e139cba0415580ee045471680d51c965374721824f0482189c9e6853f09ce38e472b854702aa16cc72885991b3607140d0946c82ab18943138d230ade34d208ac0d5022a04647254115822a35848d787bd0cca03540aa88f52756220416182c71046373470594210ce20d0461d8e5b06d20d941a98d9b1c3a37d4026821529760514089817b0336461a08cc6230c4e145c28c850f1c85045606a8623022a475c7214115a346392c3139577285a38e206ac1551a8a188c3138d7f00760abc6b095771c721f6471686650cce133c24e8e4b1cae220429387dd01a2044c08c81151206390c2a180a90a8e518406a888f1a4a16dc2dc868b0d1a074c31788da920735fc01d8155055e35843338e4b0fb238b42938665099e127444087dd01a2044c72b93670c4e55dc71c8623293e006c01189030026026c72885b315c5240ea8a946b1cb60d4c6fa40d181a24fc40548ddf28ee390a333cd7f007605543ec8e2d055e358431395771c72199433346efa8a61692333ce2d1afe188c3138e4b2346149c377849d1102527c33387dd2add1f6631382af1ac20554abb8e3909da541472586ef9c86189c2a38c6b0ae631e2333c62702262b222d6c54709ae16cc68842af9afe16b472d86671c860abca828e2c855f51dc6ef80a70cc600ec0aa91af055e1bbc3e0ca2711e9199e2d68e5b0cc635fc01d81550c4a189c05487c10586373493d86711c721f6471691af0a42199a3ecc0771afe094c1208627055e1a0c725812f0a3a151ca4747c1815212243de803b02aa09e485b87c11032208471687b70fa61f6ca098d9b055e021c06884cf0a2e47022d6c7bd0b591f060aa8665235e5afa3dec6250c4e017402f94a88b5b35fc2d686ef1c86147472546ef8a2e512a2d6cd7f0f7a390ca3b8ddf014e1bbc71685971ca2122c2d647bd9afe122405486ef1c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x74c0fe4a57891e124c85385b32135294e24784931efa16cc7bc49f1805600640bd96a3143d27b6886848f09263d044f690188efb22f42d985b90ef927b6062936693c303149b449db8376276c17982ed1e25276e93a81bb1e020bc47ea49d38a8203ba4e4c2490f41257e02186650a3e4aaca0f492188d60c6a48ac6652b711ba633186e892131c4c1de41bba4ea06ea41dc1db084d18061ab942089ef12044af41bb837609f626797508377123424884f7037609f43009125228214648a546018c02182c4f6427d9242274c41d81bb042e09f4484876b139d242641d81bb0436272427b483b93b613da0ddc4f712422934015848d0032124c48485ab02f606ec0df883b13c2245492181612c4a274a4f0c493091a53a24edc48d092244dcb6891170a3a3cea4e7c36506c63efa484c4f7091a124c484948693931234248941321c1245624684912cc5242624684910b4220ec473d6df14ae445c2918f3a9077145cb0344f793c213dc24684930c364bf23e2d08106a6435a27bc27d124213dc3e2849321fe124487989c90c3620ec88147c5891a4384aaf88811046124c3e288e70c3e16923e2c7c5220a239e24990ff092243cc3b591032e2645723e2c48d21c25084526802b00320d7c47390b3299a3e7a27bc4f70c36278227bc92113a613dc13e8921004e195c248835706960d8c4f087c52abe21dc41a897d087611044e4863113da0b9c3069141245241ea3e2ca4d091a006485e90931f5206fca6544f784fa24845268021091a006424889090f8a445caaf8881104650841ab836506960d8c8639143213a13dc7d94909949a0084246801909264484aaf8881104650841ab836506960d8c8699151214a3eec27bc1bf1212493c2d084f68f8b09f4490861f0c021f1441dc5e713d91f165268021091a0064892955f1102208ca10835706960d8c86a90a91f7a24240df924f09ef4e8c4f0427d9242009c32b84910926409481889cf04fa3f5427b900113a6278417382e90c624c4c22089ed12fa179c310903689ef12348078921149a00ac0108027003213dc01e80411e023d9c10a8cad13b602640bd44f784fa3f544e7848f2036124c8188491204a123480780270cae120c48a82e705d25964989841b13ca27b47f384f909ee294a13ec9cf091e406c249903109224094246900f1242196c015848304fa02ac34787c5107648a4206833d1fce103c80089f114a704f424c88771106229c3db84fd095e4efa4f8c48d201e2934013803d00823c04a7c8f668f8b1244812868f0156123c80d87c509fa151c81549cf892240942468a53201d24865428341091e12449b39025203640ac2a389e52cb2265c4e78921149227c2542c48d0922445c247910f2236151c4f29659132e0c7216bc03b05ad29d631882e694af147c2958f4694a714648154a4da5265d42521c35f27e528f61a9920c94031aac3548a012cb2299a51bd5710111289e3c787850e8927fe3d8967e93170c8c18e846b0c6124be2f393d6856319a4158431f8c164d620b0c31f005600840138019132e29340b08a2713fe28944c5825d125d28964e48027091a1884071829893ff008400c802b004e0c7c4cb8161144e2724529848d0c12183414c80e31315272630b9712932f123c248965c82c3265c28b963f149a18c44ff860b09e64d249ac889d113628f445f88cb0fc2262c9a782cf02c11f868ee8775278d0c7e318831e823f099c08f46318c620c5c3f0899794a65c4c30b96be8fc31f844c5860d04ba5964526892f9272295a3f0c6310cae123424886a501c618842a14631925e5d3c3f089970c6126769628fa2932f195c30e86a48c6318c43049659132e54dc4ce49a58f4a26924e0c7e511a218da4d2c0f72df1252e1d982be927b05fc22f930325b1246e0c085d726491f86497974f0c62182448d96590fc22794a9b89f08fc30964b2c84910926031449e8a75260e39843f087e510062344964863714865d3498983fd150a28942229532927b0314b2c893d1296270249ec93d0802199a49ec0c52cb224f403e896712974c1c8b9921a927b03148ba491b83d6009c00c80e70f6618c430496590ee2120411c8273249e096448d80c5127a111421e894b243645d446887e5260e259c03e89c0929725c44e48a25148601f4aed8e6307aa28da49ec0c5117639944b8807d1391246e730865b0cae19444f289f11296269407b8c4d243518c649e863112360974b2c89350c1224e6354892d8f56159ca31492984721202318d659126a182432d802b004e006413795cf1252117c85b893f0f4e1c2449e86a90ace18c446588170e8e24e4496844903b610ac19d86212e7a03acabc46318f4e566431889190baa5a8c49b49398922124c3a38749284e24e285bc6092b9e5bf432d802b0676596449a8491127a1aa43d585670c424b849658931125a42dc49c55cfab9e24fc1fb973cab9f123c24985d1126e596449a85d5127a1aa42b395ceaea31944341574f891a124c33386fd0b495d363d387ab15115d2e2a186a4ae7f493c949573d84de11549214e618ad215e453a4e5f9cca398472f5719a0763fa41a48ff8ae2712442499430ade71aa4ae056bf8cae1a92b51c48f09265a3e0c685caac8f1c44b00492f94ae24bcb2c8a4d0cce54dc3049646a55b099c3d592acac8f1bf4b2356598d6e) (ReplayFast.packedGroup 6 0x10c43d5880a801f04fc00796a300560084013801901e6186c4b240f3ac8e186c2f08a6e801f123c09f96010f2e124424985cb0496157c121878f0c0e398422f817d2d46591c079860909061234ba681fb046e095c2f08a8714ee2a242b793c709e6232ca8e88bd03a609fc8ee85ef0ef604f49df8cc3115e03e407d800e846f09fc241848d092225d44b689670f4e09740e9856109e64f1ca8e88cb117a1f1c2f780f901f604f43df93be83f75a8c0fd861f128507ee2f096470c3e268209fc771027e2a043d3813f1502187c4cc865b0cae194430d889f14d217842398968827f187c4cc8609091e1244390823702c2185430d8a7914d220343d78a71027e07ec49b8441020a287cb09855e846f1c8430f899908d6182430a861b14f2203450a40f389ee03cc11b861f133108de079823708b7187c30d8992824301f409042378ee203cc11b861f091a124c2ea85d71342250c8d781610dfa16ac0b88983087e25f2079c0f30baa12ba11bc89d08b6148411b44af81e613dc32d86570ca229942f087a712d211cc30d8a6888e704fc2da8936827f185453c81d30c12031c2b8918f02a61dac92b40f389ee03cc09f861514f104fe0798771091e124c2e9813f08b611cc25785b31df20d941b18f430b423b9a257ceff06ca0d8c7a985a11dd511ce0138657091a124c23985b31dfe3ce49b3844305da18c41738f1088e7009c32b848d091e3ccc77c936705da110c53a8f0c827f174c246848f0922124c23981f1027e12bc27f81ed222a16cc88444ff891e124424990150b66408a257c491092612bc2d990231f620d942d0913e895f123c24890151f5a0d942d0912a827f07c42e9865b005612342478491092604fc2d984af0b42294c7b08fa505e619949ec834108820d5c19d833d02c21df47c344af8b66123424784930b5612bc803911106ca0bcc01d931a895f02a40f5865b00560064247803d0a42126443b888110fa220c41188df09fe18f432386e714ae407c17993d90c020d0422090c502f60cec1fa8160827f174c246848f09261f842d0813f22624064886836503db0bcc9b3413f83e207b42e9825d0b721234249813f201a448c1b2803b0cc65b2c721413f8152120c249803d0a42126443b887d1106237c27f84fb0c7a191c32484af0a961b9c3db8e53027d1f860f8865b00561234248849314a63e9c7b282f326ce0d04220835706760cf40b08f8d0efb4c4c1fb8a8688e7174c2478493113a02a411b803d0a42126443b887d1106229c46f84ff09f618f4323847321ce151c87b44738b66160c09b8f970b421b9c8764237891a123c24990df0b66436a079c8bf03a613dc3b8860913d203cc53887e103f7123c24881fb2cba24da0fdd30d14f903ce3b884f703a622fc4f486090bae174c49f80f303f608dc4b38a5f08e624d42dac099252511ce3d789e113c908deb2c899712464c3450341fb891a124c22086fd0b5608dcb2c894f02e227e2079c5d7091a124c0fd80f308821bf42d5823708e6041448c8171124d11ce24784910ab108de4b38171143103ce2e985d70c1212342478491046e03cc2ac896714be27c449a445b891e124c79485b31e5908de3d7845b04ba074c239848f092621c443482370efa16d487341fb81ea174c3d7845b04ba074c304848d0926186c37e85ab02a6281422089ed101e1f1c40188cb03f6486c0638a6c93db123424784930b6a16e44f64a05a61256b249fc7af04ba182453b89972cb224fc505861b14de031c2b8933493d3097424784910c62058450a85d70ba628144ba8a0b14ee265c139846113d203d45199739090128ce1e283f5265628e2502d1af12ce28144b04a1582c2196c32b8651150229c48d789690bbe2984502c9972e7d22fe30d88be93e3026427749e9927e46bc48c48bf89ee1dc4304880c913b123c248849321c616cc878480d83a61234247849304ba203445f889d14d229bc2e986fd235e296c2d5816102a605c43d78a150882202c2b484ef013224c244ec25d03a615844f48161140a46bc44e8a8093d31584279825d03a61ebc31b88cb117a27c444d89e893e31ebc12e81eb091a124c54086fd0b56054c0b8880b088227c2502c63102c246bc50549e98be617bc3bd85b30a9922fe32d802b0042009c32b8651003225a44b284f30ac222744a786310f5e18dc6fa88cb0ef6226c45e854d0b6617ba44ec4f308c24d2435680fd113a330c45f85b50bdd203612e81d303d600ac24680190926066c2eb8a8114d21bf42b085ab02a605ec4f4863102c228141fe934901fa5214452880d146527a62b0825d03a61ebc40587e1888627a227bc7710c12123c24884930ba258042e596472d461c143c3878f0f2e05f4121823b0496181c2af84f71cc20e9c42d8f25150e29dc30f89a10c3629bc27985610fc13c963b8848f09261744b2396a32c021e1c2e5823b09ee092c24887970abe090c3c786070cb600ac0108027003217844b689671e4a250c30e821d26de25942d0833b1e8e2552792d6a30bc2123c24985cb04961244b0087970abe259c121878f0c0e25b4382817d1cc20e9c42a886910b609740e993e11e4a253a7a3c4f3213e421c1b28fe29e4b50643184e61891e124cb5196470ba225642f08a3889ef0f1427b47e191a6219c3f04c4d8e261d12542cffb20da0bbc79241fd84b6)) (q (ReplayFast.packedGroup 6 0x27bc49d8653084e2904246899b10a610e451196fd0d01214e4f7801f05020a0c00b8fff209a0a2c1618a231d7e48f404d448d804a005c0f580c5087a039c79543bd83fa0c8a1b5c567126507f60fe8019051a040c08c87910f120c5c48c82812c26185c246895508b21dcc370836b149629544ec8a110516159c7ff436b851a0c5c4aa810302321e5c143828306d6214c1e283db079e0ef45064853851a0c5c4aa810302321a9c4b0436b850227bc4cd8a2325c60a2c1ed886d10d6400c429883f06d607cc17c448d8c2e0a3408181190f3a1a9c3cb8469050e00a400f828301c609b40ee812f04aa088c10f956300ee05f421881531fb206641de83c5091a25844b78a7b0f5e4c62246c28d1232292c52a895d149e1eac2b382630bae562a0fec28d020604643c8879d0d4e0c5c48c8469004a07f4071826d025e24b42468a3b149629544ec8a510f56159c35f88e110be584c3108a11053210e4946893f129a28b2246c28d0206046418b81fd01c609b4097802512321e743cb8469003e005c2468609053224fc12184a125ae027c0b682250eda197401485cf1287163c2d4493f803e005cab19524925b0a1c142955c891b0a3408181190d4e0c5c0fe848d125a09a4b3d492d851a24642188427128609a4496448d851a0c5c2468431084e24fa246c28d123229cc0718025264e158c531862109420a620fec28d020604643538919005225544ac848d12ca259c5398a8325c64c9c2b1887114c62024b0981fd1446054c324896f0942186c2638271274d259e12d828d02060464353967a92cb0a3448c89951336159c993448d851a040c08c86a72d16584c24683db12c34afca2a4959851a24645258a55131229442b3860d28c925562188427129e27644c4843d1475253e4a7897b086e275a4a7c4350886261a132c2652cd125361438283050a090c12293329287278c21a8a3e927f27bc52a84351481109e1438285084e10a41228791023124de32c86a49233043c35b8118851b0a3418d49178c3a05dcb0e48b183ba0a623fcc6a9065b09a4408432b9fa23caa16ac4a120dd0b4e883900306a64232146c9cd134e0b4c4a682d513f624fc45889fd122e0f541958929051a114c4fb432b82aa24fc1fe891913ed0a36143828105060a147f6907d20c60a3482242d585aa0fdc0aa42d585a625341438283270e280c0c0893f116227f40148281050a005c48483bd077628243c3823b0bb61204b9e845312fe05ec4fb89cd03a2055c1f28f5d0ff20bbc7b842d3850e0a0c16992c713f50b4e169923d13ed0b4e0aa8401116224dc4fe428d85aa0b4c196832b051e0a341544929864e24a249fc8b113fa24fc4a183fd02a9250e21882870502250c4fb89478e060e4a4a1c8b113fa10ecb9e897e927f27dc21c89cc926f0c9c4e689a712530a1c14083c905163f6a48cc9a7051622c44fe828705020fdc4fd83272e9122fe0b8839691630a1c142844b24cd00660f38018913f140465c475d8d620c52228c3ef08a11cbe3c78787088e24a421546ad8dfa187c22b81772cee0fcc8e688c924f20e62069c7a701a5199e384817f0ff6215c47c81ad2bae1cbc0a99384800f1b2400386ec8cb7003cb7846578856109c34f94e68ca309a42b386a92d1118c6b7b88b12ba9116e2eb845a8b730c2418d40e9842e02cc07445b58af215bc558449180960272241ced3085f120c21784dd09a63b42247c7af252112364c0860d1441120e2178ec509ae3b22217c4db09c6138488541bb9e5643ec0f98f9a80330a1c142875d085d003e00780190375009e330849c8033009c32b801905d2262c32b86a5001e49d4526848d092204a44ed85430ee241ca00cc00f24ea2934013865700320b9c18d831d089604a424140198cae1a940078a4d00321234248863108d60c8c09485430c1252f213ec579267905863568cca80571ebc2dc402188d60c8a00cc27d0056008400c8161013a29320b0c161149a0c74318846b288d0586247800f123225c4b7585790f56234490f88e5129e596495b89668057123c1e2802b0ca216d44a38959079e0f240b096af12a91946015848f12c226ec51883cf0792058491e8a12805700ac3288683132e16d4247800f12ce25c43d782690ace1aa496a402b878a199c32d802b02c2227c3da82752bc6120244fc6670e2619443189622891f293445f812d0252227c32b848f117e1244b2e83c50cce003c24686a50a861ec451286090ee212040b083e712f124d63c88772913f227c1e883e7135e227c1ee83e71356199c1e287132c9524c63a9844d124f186c46449238e260f0245fc19b249e293244fc3c50cce05843da8631004e195c3a9844b090208e4173842c913b09cc1fa87b308961202407c037146d203685c8f2290171e3c3b947e184c259a23dfcf071de10c7e2b0831e8efb15e435f464982ae33d2300c8a7277d17be1eb948a8b7354bcb3844ff8ace5bca27bc7a712d512be94c96e089271114ae5448393b641ca239c2ef1e41116e0c0954484ff0f841f68132846f13e43db41fb847210b209fc3c92c5d003e007974e81f704a4277400f8c3e003c30d960681f30fe4a4240f38486071a007d275001e195c28b86a4801f186c00785b10c12123424985d514de1bf430a845b0b5629ac12e815303a629b4500945b1262265c533880d0ace) (q (ReplayFast.packedGroup 6 0x60c19441618ba6058246dc3f32c7523660a68e4a91571d44afa48538076390a0e1c3f5038520ce0c497108fef1ed4b9947eb8a8256123dfc6132c3512b600782fb003249da21cc5630959104e13395a28747193ca2c43a184c65762181c6a92bc10c063d3937a85fb1ea4afe427d87ca567a0d5c92d060206ac00c828705060a1413e82fd05a240f482f82a5064e247c4d442fd84fa0c040d58019050e0a0c4d182a5207e0c9c48f89d084fb09f417e8301035600641408653050a27544d682d11f9e0a2c4a64301850e0a1493381ab0ca626c4496883310a6275a0d5c93b04fa0e8432c86a5050606ac14282810f7e006417d831b06060a94180827d03560a1c1429267145610e4b3a8a0c860709f40d58287050a499c4d884392cea26a2180c27d05fb35fc0aa41ab927609f417e89df0602038c0d543018602197432c86532d2258c20d5c93b04fa0bf44ef86212746073403b822502a642fc0e7801908c2197414386590506194c04c89a31292098c0d5938713aa0a941ea817f03524bdc3fb80fd10aa278c9bb973b13e906ae0078949127609f417e89df0c424e8c0e680770cba196432989e72db606aa17ec3010ade27ba0d5c18104fa098c143828524ce275c49d801908c20a0c31093a3217e08940ee815313d606ac3a487fb13de1aac3d588d90e0a1c2c17e430184fa24ec49b86212746038c0e68287050a499c18189d7060207744f587490f5642fc00c86ab08c2197432c82830ca645e438283c313aa1c2c38489e713ea0e8cb9d89a31156278a1d1c27d0c42089413e801f002e5d52181c93b04fa24dc0718302860324ec13e83010743038c49b430385020a141d18e171e1d0c06143828524ce006414289ef14820b441d18f0e85ff041441542fd8786275216ac5e12b320a361ec8667119d09f616a827d05fa25ec12e8287050a499c4eb81d100321184140828d129e103c20889d9247a104c4a489f30f4e178417f83c507de275438486670fd60c0446c42ff850e0a044a342fd84fa25ec12e8287050a499c4eb81d105aa006423082810506236c7e28fdd05fe0bf44f787ab07422754181892c91b709f44bd825d0cb20a0c46d89112dba4142488c6530c1218344f5875111921a02484c60d23b9236e00c8911050e0a0c9c389e713de1eac49688db1212268c4a489f305820b0c6054911924a275213ec2d500320b4413e8287050a499c3298921122228ea490c01905f62482488c9b110a70a2c4a08a0e84fb09f400c82d100320bec18d8833850e0a14933828305023f1400c89b1054a28ac181c90902a909f6143828524ce0064168898704ba110c14682ed05e228ec91e841312b629143d385e1060624ac13e8a4086070a1c14292670826291400c96af13620f141f7883314550b5616a89a3125a0b54143828524ce006417d8283063a27bc13a86ab24860c0c146903d10a60a944ea4303878a006491e841307de25244f9830313a9211e01d877d86a61b2460c42d585aa24b4143828524ce0064423892b0efa2902423c287050a499c00c82751482490c3d589b1108e0a3491e841307de256c5228a2b0bc22442423c01905060a1481e82a5127d0b5600c82fb0636211c21e893b04ea490c16a893f850a0a047e78653127e0a2c429894d941a25062098680927f0a141408fcf050e417c0148017135a236c1f789a902f60d447b942d584ba0a14140843d1f9e0a1c82f8283207a00641528327138e26a4355923d082625144e585e12b9234044dc93f305aa26f2423c93b050e0a14933801913361aac4238435051a262491e84132d5e0fbc4a0899f078a25dc4c28303854a05fc3848302908f006417d8283050a40f418d8977054a214c4c2477d8d561eac90e88470ef924eeb918018852300d4148492d80320bec18d4925854a268a48fc41302a9242614382831211214e14082830ca60a1481e8fcf0582214c831491d84761202484c3f71211236e1438283258d214e1fb8680884f0b147e44413850e0a041fe836a851b0a3420989d7088a261a209c439087625ea146c9d1141e10f44c041fd850e0a0c9c3865d0cb2194c931890912e504660c696e480330a340fe8019123226fc2b389c6803307f4146841310a624740818119134626d44e386a70f2209a400c89b1086a204200cc019084e24b44e2843112ee18349934853862e2472209c1fd051a214c48c89bf1346104c4e3485390a607f4146891905020a144df89b501ee268c4e387ab0d52236c22a90711ffe0bbc99848db934633544bb485388d61236089832288274cc41d1c281050a0bc41798fd28743104c1d083a311b50ef6b83845886d71c041c941fd926e0a3448c865303fa0ef4246836b10a6109c49d815518760ff48d783f7123e24fc4928a1712a21eac07b86a924464daa49fc28705020a2c7ff8fe5069e40ba48fc01f002e026c143891f13ae27444ea8949064e01f4755493b803e0a0414180172a62026c499c2732485214e0fe848d06d60ef423b885286d70a3448c857906d5214e146891905020a0ca98807710a6247c4f1892981ee1aa49564853850e0a0422a84530eda214c1458fe5205e0d247f94853851a24644c08925142e0314998448d851a0ef40fe8919050e007c1408283002e24ec53989ef0ad2123423b95310136498c51a84530896288c4948a40891b) (ReplayFast.packedGroup 6 0x231c30885e72a4d14363048a2b038607bc117817708ba20440b487930f16188c31387730a1a16eca268431042a113c3fc9453067a21746d98da51b5622a46d7485d90ba0d4c72a8e2f12be391242ecd6d1be237b46f48e2d0bce21ea408c1690f261e2c02b85a30ee639646da85bb0862113c3fc833d0f070d4c6f9445d838605dc3048a2b045e1e4c31287990c5234bc9cc86fd1192482c218844f0b7652ac3fc8db11c9a0d4c6f744399b6a38ac6f98e4f12be3902117c6090f261e2c22a973d0ee61a943268c3a83df070c51587990c4628c45e88b8f179628cc35481ef15e605c451a822f176a0c045e685d51c9108be134843f102107be3d5826317a2175c31c88d111ca28c435489fc838728ac30482410492188c0f7821f146228cc48e8a3917961aa40e18af30bae577a0e1c7930f16182451886a90f5608bc3b984310c4628ac5e4891d0f32070c4088bb508962eb422e8749060221945e641c38862188c5158bc9123a28c430487930f3208b413382690c562a6c5da89e9089628d45d6874903862f34180c4012731070e383878308722ea45de8099038508be3118a2b1792247437087030dfa28d45e685d50e0e28fc180885d26ea17a4117949c947f0f8c5be4a398c12092412081ef043e188c5158a31146628e40f98d7894731824124824103de087c5188a2b0c4628cc6ca4a359456188c65f41ef8c4628ac30487930f1618940f78773086228d422a845705421fe451b9205147128ee72a83691b6528de51d8d9f1b060d4c6c447f98c4e330465d8a370ff2329251dd5291bf20d446dc4a398c1207bc2d44a379982159c65d4a358b7607bc30486250c4650344a14a338ace2f2c3068d308b77195435241ef8c461824312824104921db435282210c9a195434b940d2c86163c90986090482092411086230c4e143c51585bb03de36447088e3503ea4fb20f7c609048209241108a310a8e07ba518ca2b0c46189c692860d178907be6ca860904820924110891d1c8e28ac31186270bce16cc6988bc91a4a1aa40f795c08b771e4c124842d0c1209041108a2b0c4e350c6c98e131bae38fc71881f517a22eb45e28bcb0b7610443d5945c945728aca258e3d145b18a47204a2b8a3e146c51593d11c4d28ae28f851b1456389a377c6ef0b5d28aea1785230a3618243ce879304a6093c3c58799055e35e47198d5b1bb2392402f80ab239a1a946d8864d0caa00d4511831b062a1a048ef874511923934515934f2402115c10a94df129a36546f7839d03424642515c6250c465034b21858f284a391ca5a8dee944b5cf4b8d4a238f261e2c3cc868123be1d1423b88c89443093c120862702a606840e28e1c943f0044a084a198d8e1b2450bce2928d637a250ac1530b5124766958bd08f0b182c41346f78f2e1e2435986af0dee1d122dfc70b0b7d1cbe1f7872f2c920efc3c2891c81ab1ed448e80d49427188cb0987b10ea21e84508c6a3134d283e1fe96ae941b011459e46f78dee197a505ca0916e217545b64a098bae5242503cd110bae2d6a502c61b1a5d0436084810d1305280e0a2942a8e2b199494244198e2a06442e54305860a1dec20c4a018e221d12079c26b25f605b407949fd8f561b024fdd07f1fe60d447c549f98eda06aa4fbc5850b9527d64b881c493e701c4aa949f18cfa197a4f7c7ab25c927b625086fd0cfa1694351858b0cbd27ae0628ace83cf079c99749e98f665a7a4f3c979043d14263a8858d0a1200b24f2c26d01c618744d5821e93c7235c43996e893c340141aa8fdc93bf09bc3d9845503ba45ac30c934c93b7043401649d987e246224ebc443264d275606f956693a309ac121821d139b036406f89709397161497c86152c3d27269cc898b2421271e2bc826725491c562e491e70e2a0cea000c001001a05722c1c1370b05271632986710cde01d401649bf815e5932446c25d11190a4e1ab8292937b097c03f92b12b51222644482b0937700cca0e46738ce65aa2461c1772cee47341cd400f801e230a4dcc00f2e891d560078754936b003cb9641e1801e0782068c00f01a126c60078e08935f003c8fc49ab801e4d724d3c00f2e05268e00793169343003cb87499f801e317a4cdc00f18b1266600796da932f003cb104995801e582a4c9c00f2a8114b6007852c9317003caab4989801e4e424c3c00f2725261600793949307003c98f40e5801e03924c0c00f238d25fe007923492fb003c6454979801e2fea47dc00f11f525de007921492eb003c8f24973801e45ba4b8c00f22d925be0079170805b003c016465f801e197a4b6c22b051625aea70813292d314d428649678a020bfa4b2d6d714b9257617d895492b7006417d81ab12aa006417d831d12b6257404c86530d0525764ad82710356007c32c86530d061a04352876d0f6247b43a292410f2e5824250853909de0bfc266495b80320bec0d580290cb2194c00b895b0d4a1db43b8831b0d0611540bd961c92b7006417d96d90355255e4ad895707c228324adc3d5079225424acc7710355255623b831a929f0984b64494d88ee100a4a3c6030531250601e8498927f091c4e4493bac12480249bc2870506506a496c3e90ca117be38485ee925710c47ad49258f6a57aa490c26315c5247e3cf8c2a8bb31e942ec491184c6476a47fc269239d0ca6aa888fe8307)))) (q (q (ReplayFast.packedGroup 6 0x19941a28914915322a41f083db16a122a658283dd18192196129824f0482092451546ef947629546af404fa40a38d2017c04f12da00ba262c04702f500be30481c3009e294c25086ef005e288c144925f0e4213143628629038612842678e272d3a3932017c04f03861894313927b14a6128401784ee8f0728b470f834b1bf1033e22a8322805f288c30481c314a612842d2946b0f06013cb0e8147099e2194141851700ce06fc023925d001e05ec08980e3014a07ac454802f019e1f7444093812a21295626c8e4894a729140274a518c9e1a02432c04f03861824432838307025874522c6710d0528ee26d84d71ab5288e5118a4514a2489451d4a518c1236ac90585ae948b288c0e18517009e0a8c24a86090b5e1bbc90594bf1b6a134c6dc8661092e21f446f86c5149e497a511c04f12db1d0492f48c7a8f6145226ac4d51c4115f631286272e81135626b8e2688bb15f471384d51ab5013e22e8741009e1a1a308c0a5005913ee6e082c31aa503ee020815f244e1262027c799049e18240e184a1009e169ca3583c308ba1d0407d95010386128422e87410c12013c3cc824f0b4e51ac1e186250c46131c011879d0f26094c12082490856530418a8407038a026418e40fb8e061172027c45d03861284267804f0a2e1e4c124859b01f625b40268539147613ec715850d0872557c1be887d0eda231c308972b085913ee027845d0e8203ec0e1896d14760e2425084fb144613ba27dc45d07121d043379213003632b40b684fa947736d43148db0946716cc8de4a23837e13ea4b6c0fb1286070c25086090c46189c14c84ef0026006ca6149438386128430486230c4e19bc909801b053113ee312896d2bcd03ee22e838903861284304825304820924311862701f60a640978013004602643b693a302f503ee0e1845d09421be43b686a30356197c33780fa898b182437786c50386145c72c8e2b0bea36d222ec4fb08ba13142558609049e18943cc862312860f0c90285a4928718242d286090f261e2ca29864f0d061dcc51189430702511c2014a2d86a60d946f349438c121bbc27788978c9e1a0a40fc1bf014116de31395b28afb134426c8d5489f728cc22ec4c5009e070c30486250c4612849e685310b6e1174b2a8a36894f188c3128a37240a28ec6cb445d8682070c25384a10a2e188c31385990afa207c4a184d909ae1e0c6be8e411abe117401d80a90a8e06fc27d8acd2996225c08981eb294915f631286231c9a36c47248e471c7a198c36385b30bce15f468c88a70bba23b437345b7838614c425093cd098a013c31286230b6e16645168db11c92391c6bc8dc71c7a16cc2f3803b0152018466694b506e237ba516c04f0c46189c40f894309ae372c6be8e411c9e1174030803b0152151ca5a8cc706e237ca4a1c9430a8e28b24a1c6230c4e344c314845c903f18a46da45b7838614c425093cd098a013c28b860904820924313821f0b6e360c6d88daf2a1e151c5df84d71b6916de3048249038612849e68241043e14c426285170c4e16dc40f8d9f1ac639347228d8103e613642a38bbe903f16dc33181c309424f341208253025e18242d4946b1286207c6ad4943838612849e6881f1af236546e38def03e60b0c8ce481f8c4e2b222dbc1c30a6212849e684c5009e207c0cd86090b5209e424386250c461a1c34187210c9e163c09885b70c5235e46ca8dc71c7a00ec05494ef00c250522dbc6090b5251ac6cc8d7d03e616da40fc1c309421824312862314fe1a0c3278942898b13141578e330c5238da262c04f098a36b40e185171c76198c71095c710fa237c30485a528d629146f544c5809e070c30486250c46189c3379577098a484c267805900361694377829928d61b145258a511b5652dc6aa8de9058600d49f2881f11be2912528c66f0c4e189426284cf0386145c330849710fa237c3408a4f8e421b9a526c1c30a2e198424b887d11be29146a794ed05864e7c48a93ff03360d041b281131d0e379a525c6090b4a51ac2d781c30a2e373c6dc8e2f1ac637e433282c327fe4e7c48a811303360d041a58e871c3d2916331835328fd290671194771ba528e636386c9147236ca51fc6250c4637b49028e3e922b571c9908914947351ac6d24a35826a37e2518ce1f276e379a027c04f241628c2519c6090b5d013e0e186090c46189c02b804f22ed28c61c38a30809f004c02782989463182491285ae9457381c6af819f1b3127f648a86652642571a4afc1a10346354248ec5471c8123766f68def0a8e37aa2fac6612512571a2dbce591b6a37cc331803f026a1b2493f45498b66151c2db854911ba17d2489cdf10b6637aa454cd8106a635b243dc2c70111219630487930f16519a3c1c7831cb12176613860d16f920464898cfd16a60f9465247f99c3636d41b28e588a1b166c22ece410bce393a117c01b013907be1f48b7c838728ac3cc86230386054c0f781eb146208bc0b88a3514662474306825d1a6231d43548445264633ec180850d1a66031456a8be1078a1172286c25d0f32188c1808d330baa574c466880303f20744676844b1c351176a2b8686845f07bc0f58a311456188c519891d0c1a09746988b670d52175cae041ef83de070c0b681ef045e070c515860902ee1174408850d0b3648246da8e2b1c9e010c332849f10fa) (ReplayFast.packedGroup 6 0xd741af8d9e91170f143cc850d0f1610e43a283c50f32093c15183c10a1a001c029859510f636cc6dc8729111621fca63488b8a1a0e446d28db906b636a41a0923b0896458a43fc24f0482189c0cd81cb2aee36b42698a332e3e48ca43dc35f06ae20a62cd8e1e8c23001c029859f1c5e4dc426784d30afa38ea2cdc0070ee2014a286c0070b42014a21cce5906be36d21becb611c0d0d661aa92808693220c453940885b7045c6d841c3809236aa0acc159008200dc6a441599b1e00cc6aa402f805e05646c583571b1905661ae83631bf500be6d38d8306b236a2004cdb3280e360a003c02f0386145c12786250f32189c51584cf0942295c0048159000e49ecabb80150782016416d83490b3648241be850d0c22010caaf8877109a20a46ae8d4f08723532414c2c727b62452308ce2b296e355416081a7006a0222286c7cd0faa2134440955f296e37a47148439873e0d144474349800e28ac4a186272aee002452b81c30942133c1a491cd06fb070c28b8db51b5652fc6a581a7058a4e7a1a4c007002a070c51584a102b200bc3cc824f0c4a189c93d83c105b601644a195770012295c26782891496293471594051aa90b6e30486250c462952003c1590012295c0e18a2b0942133c01785170c12093c31287990c4638dc710800700b20b6c90285a5241245846d683c10086557c03388811aae1f549ee42db8012070c51584a11c4238dc0ac8a57099e00bc28b824f0f320efc6f58349087236b49048e3b0e521984364850c800f05640048a57000e0b6c6f5834986920d1471d92091b590b6e00383410012070c51584a11c4220a40ac8a57099e00bc28b8609049e189412087990c460a1c90285a5241245841be86d31b5a0f04206955f06ae19c443b88811c22197c41a882308361a246ea82db0396355c50182c7052a35d216dc671008e478c01682fb014a0b6a003c009038628ac2508e211052056452b84cf005e145c304824f0c4a1e6431180071bd60a1c90285a5241245841be86d31b5a0f04206955f1f8219c443b82c70cbe20d48f18d5728721a2417d80471baa184416d40078012070c51584a11c4238dc0ac8a57099e00bc28b824f0f320c941df84391b5a48248d68e3b1b8a1ca4330839f000d20a60ac800914ae070c51584a1099e00bc28b8609049e1e6400e8145028e00541df85a51c4237ac9048dad068a10e67e082c1058e37149578d5682b3002452b81c31456128426785170c12189431184c70b4e04c400e946b002a38846c88deb068e20dc71b40158c4a189c529400994ae070c51584a1005e1824127862504821e64311800928d60efc21c81c7098e007400a81591b1e37a40d1834710f60e7c8d68dc282b3005431281c31456128430486230872131c098961d001251ac52b84cf0a2e20a46c481a3008221d441b835d06b222046d28de70fea5b540ac81f31ad920a60e18a2b0c1210e4b0e8a5710520d041a3834512da360a414c0150c4a070c51584a10c12188c21c84c7003a04c40178241049e071c3cc800928d60efc52b84cf0a2e20a441b8d83235a36141cf887b034e01246a4487b8c4a2cb45118a2f169520de0d18041284621d2414c0150c4a070c51584a10c12188c21c84c70262093c0178799001251ac1df8a57099e145c3328fc105820b1c4148d85255e3522414c1a324a1005631281c31456128430486230872131c00e8131002a00bc120824f038e0024a358a57099e145c7158df31b320d1c02080fb093207cc4408d7d0fea0574a7288648f930d7c6d2450da5061bb221cc00928a6193c3cc802f0f16166c3a2868087230d241a28db88013295c0e18a2b0942133c01785170c12093c3cc86230c4e169c2d2800924120e446da8dcb1c560a0c338955f10ee220c21c86950cbe1454369801b29ed10e630485a50b4e070c28b84391c82143436993d70cbe1a5c6ee4391945618240e184a10b4e169452b8009005e48241c8824f0f321f241df837d028a12ac277867105061e4c1248067008e00b48f182dd29451f265158609038612842d385a514ae00249048391099e145c8b092af0f9236cc6d58da51a96547c01b883729051f260e185170f9238a46f88d5d068a0b1c7e047c98f9237a46aa951f034e017c163803527fa22ba3e4c1c30a2e010caaf88771102229c3ea951f1a9e069c02f887a8723070c25084cf005e145c1278799078237246d08dc322c2557ca078dbc8563229ca8f40098c12070c25085a50b4e12ac267802f0a2e093c3cc82a30782458400491bd0f9228cc4898e29073e296c158882910fe557c4a08db3072235ea3e4c609038612842d385a5005e1e6412782a30782458426785171c5637cc1cf888b092e21dc41282b105821f22445c1c3094238ac30485a50b4e19943e4d2091b69002630485a50b4e070c28b87b910ee0024715955f128236d41c88d7c80131ee443b8887106e00bc3cc824f05460f048b084ab0386145c3e489131bd237c424b84990c7e00223e4c887106e222c3e4839f2a3e0ac452dc2c12941295e017824904a6093c1208e070c52380a52ad20522c21692529c66f099928b62d98a3327d24efa515c02f0f324e643434a23805e1e2c3cc967e922b00bc129824f0482092470389151b6925b630486250c46482402b9177002a131a48ac5a322c2070c28b8e2b1be6)) (q (ReplayFast.packedGroup 6 0x11742d081590b2603ec0178253049e090412486230c4e0dec7028dfd1c0e362c245895f026e057492887ed0fe2190431f88a710fa56f42c188750b6625a4a758e0100ba13d43db437b800e014c2d080fb0482093c0e38593005e09241bd8d97033e4734a868d7b1c3208740f8870315d50dee00380530b3a11742d0815901f6090412781c7005e1e741bd805d058a13e46cc8865026e18ba27cc2c5005e001c02986230c4e069c99c939f0fa21fc49de8d9512d214646c9437b81f60904127800700a616840e3859d02b211743ce837b091600bc00380530c46189c6cc8865296604dc928805f02ba190431f863b0fda1ee445387b712d212dc2c184f91c810dee120824f000e014c2d081c7005e18943cc837b29c24e64099437b8482093c00380530b42071c3c587990e020e341bd94968f3b001c029859d0b4200bc6c7813b033e4ef43f687ef114e1f3c45b9339296e48cca8f94e306f637a207dd1cd01f50a2634086870cde13ba07dc0fb05360dfc3c9824906de10ac3ce825304820a7400987bd24be0ba418a812f063903ee912829b06fe09049058249239a08741fe83ff0e420dbc1c383c50512056422e80fb1bce387c36487f881f70564390802f01f618fc43c849d10fa237c43f8df90f92358c72c81350342494243fc63f005e1bc243cce2f0d9237a207dc1590e42189c39280fb1c56363c6b981a103e22bbc57a865115f103ee0178007241a37e43e48d811cb204d40f881a115de03ec293890c88bb133c2be845c8ff300bc707920d1c3d117622e83631c6d1c960178d55241a358a308d46b1ba109f6591827d18a913ee31286231a9e48146ae44e1a91236ba253cde92876370a1c8ce2f1ac60d34a564363899e15f46ab84e11c410d3601a834d270100be2cd802e869b21e40444319800e167402942ad8b423522017c783005d04ee00380530b3a38aa017c13b072236e470f82db06c639646cf834d1bf221fc017800700a6189c2cf8e2f008618441568d632aee38ec269938110ee1ee451983191b9d0b6e003805305da0bcc6f08d810d2e150435242ad82760e446dc8e1f06c6367c1a68df9005e0d043c9824905860b6c6e7413b8276386c09d834d1bce0e446d483691b1a21fc0178341000e014c31382ad008e55dc0df94cb1c22085c2cf8d711c1e00ec269938110ee1ee45198dc10633019ca1d42ad82760e446d483691b1a001c02982ad0b3e383a156c13b072236a41b48d8d1aa613849e188810faa129c0cd8877104a198c1a68de7005e1894392839d0756370427d805d055a579c9ff82fb07ee0c62392c13b072236a41b48d8d1aa613849e188810faa129c0cd887d11be21fc33186c7005e0d045278406894f0e446d4834d1bce00bc1a087930492022416d8dc0811300d402e82c3011104ee1c88365111e36ac1b38d83069a36940178db50e4a21dc3dc84a71b4219c41d5943b2492004409d47258cc20d346d2802f0682001c02986272786352c0239577037e532c6d6821709a6359c01e849c894f0e441b283671b6a21fc4478dab1b06189c253813b2aee36b42698a32894f004402380151b5a3a14519413b86ca0e4443f888f1b560d9c6c1834d1b4a129c1a0800700a61fe409d861f29950b6e1d5923f29fe48ea09dcd4b278621f445c88810faa21dc45387b909c200dc127819b240204e402e8a3305b602146d68d67022651c400a41399a7e1b1c00394bf122a017c9198581096a02143928139027603dc2b48267250e18da447c36506ce20046c1487f8722129c6d98e5506ca3862253c00700a615ec2c98595094d00be01783410f0638342cd8dfb06ca0d9c6d392971b151e0e003876b00a50d3601783410f060d3c1a6834b10fe1f263e48d9e90ff0a6c00388af00a51e0e19283410f0621fc14d950890ff1e0c43f888e9227136c516488f805e0d544478e0c90ff1e0c0a98325289e21fa447c0070ede014a43fc00710fe014a445ca950baa2a5a3c1c3250b361e0a43fc76f146d21ee0088cd685b7017416d80849003001c2cf80528f9338349058db88f0700bc6fd8d8d0f921e0c9058da88f9314346c6402f805e0e461a0829a805f00bc1c8443985be10b21c8c87b07c60f6c1e483e1078a0d043c586250f32188c1c8888f0f92054c44580470e8a244ca658943086225b421c8d3d19ca2f4c67a880110be470c44e8cee8873223c3e4888b008e0d041e2887b07c20f6c1f187990f16001c02987450872244ca65859f0b2a280c6d98dab10fe2452501c35f058239542d994ac92db250c218888f0f92222c0238341078a21ec1f083db07c61e643c587450872244ca65807702a618943118627177634146818d0704ba33d42e9880719ee1f94a2b8ac50ad247aa4a1c799078a1e2c0038053111e1d1421c859510f60f8c1ed824f0c4a090424091651a0a0f04151891506be0d5c70f49159b6616cca5f4913800e014c3c5824102da08642408b56911721ec4458d4b058a52fc0038053111e16546d983e307c20f14127878b0c4a09043cc84390e8a072c9f1488b86be0b1c6b1487b805e223c003805310f636e444594bf0b2a36cc1e2878b0c4a1e6421c87450b661ca461a487b805e21ea3e4c3910f9237e2457c5a11b0500be1e2800700a61dbc2d0802e91170f14445802f000e014c3b7888f911e36e41b08d82911f) (q (ReplayFast.packedGroup 6 0x14c2ca946b0732164432087d50f3b1e746d247d5805e198c161835927e606846c7479d9b0636ac0d082b08c83190400380530b2a18942c886270f3a06843ea479d82b20db4312824f04820714313879d0fab4fd46c2479da3220e7423b84088c83001c02986250b2251ac31393f51b7912d61b6837b002a00bc00380530c4a188c31f86c514721b2436387d5103606841ac84390b1e16440989251143110e692f8dc886db0dec00a802f0f26092432083f30f3a12d431f86c514721b24363867d0faa206c0d08359105237c46e4828706da5094aa589f1003a10e419f48298c4a188ca35858f29e636f240dc6250c46536a3eac00700a616541b88df08f3b19041bd8015000e014c3ea879d071236e42cf88288fab0dec00a87411b7220a43ea8e4c8f3b1d046cf44b58c821c841bd84b50f39200600380531b6616546c144b5855e005425a8db110021f546c144b587fa1c8401786630dda23b447887b90fa60c8c003805304a60904089812f0b3e14f42c884b51b22288471944b5806a017c04281a11036365c2d984b48f3b0dec00a802f2d3636ac01a866310c91906390837b005e1d0432080350f3a20a433188371432219637688f310460a5c16192f5296d20de39087411052198c01a802f25a64e02414c02f1c5e4d9c16d88288f3b1904157879d1c9a20046cf87d5894228823cec00700a61e7436388010b2212847238a211b2d1e76331803506f600bc0038053049e090437688ed11e21ee43f987d3100207143ce94b9005e001c31381a100022cdc59d953701091e76017879d034239423cec02f0c4a36446ca805f0b6612d42b38cce8c830dec00a802f1b7228e43208d832d3620046d54641802a00bc12782410c4e054c0d081c5166e2cec2b38db086fb1fe4599432981f60dec320832906fa00bc0038625121a14bc65187f908022cca297c3ff07fa123667985d716a10df6060802f04a618941208117025e2b2c55c85d707fe2a42194c0fb06f619042c1837d000e014c12982410c4e12343ea85470f3a35cc6bb812f0a5e0ca23eac00700a635e427a8e268f3b001c02986230c4e13d4a4a8e228b0700bc312862719620ffc503448d81f60dec32087410e4200540178037091a36e451c920c891b00dc07d837b0c821d04390802f0c4a188c332938110fa237c2468d8128a21bb2246c37b006e4e0443e88df11021f5433280fb0c821d04390837d00be1894313848d0b0606843fc83fd0f3a206c503479d800e014c10b879c903751e46ca85471b251fe601786250f93175c659479d805e1e4c124838106e210ac5d58a308b07189c2c18b5a891b066c200848d01091906017824f0c4a09045b081c502e232cc2ea81328b0700bc0038b33010a0ff42b4969486fb15f41bd802f04a6093c31282411c660df46ba812f022e2b2c55c85d72d2e2a421bec57d06fa38841bd800700a61504017824f0c4a090431186270a1e38c428c8d0b195e175cb4b95ee86fb15f4003805306fa13d629e919686fb38cc1bd800700a6094c1278625048235d409781171596175ca2f8a9086f7133c26d84e30afa38ca07dc253049e09041248d5101f6133c70384db0afa37fa07dc241049e03ec6a880151b4e094c124837b12be381a1bdc035005e0dec6fe837d0fa21fc422e94071c091176003859100a50df601a800700a6094c127824104920224a75805f010a044c7038e03022e35bc29e94610b2216cc702437b805e001c0298665251e38142c9946b1c1a0ac46f140fb81f6362a1acc0350586206a07dc24f0482072c0038053002a369c6a8802f0c4a189c2d0859f06fa37f426793f305864fd46df4015802a03ec1bd845d09ea0df42678e0d000e014c129824f048209242ca946b0b22362c6f18e071bfa257c158c66106b1005607d84f50b060ac400a8dfe85631e6407d878b06f613d47028745005e04cc1248253049e0904703845d1aa20df4267800700a618942d982b116ee167c4af8d8a8b0703ec1bd84f50c4a11741248253049e09047038d5106fa133c017800700a6538400a8dff0562167c2508d8b1442380a158c24904a6093c1208e071c0a38346fe85ab006e009c1bc88770562378a00ad3fb00290df6129824f0f16189412082490f321d141be44f588ba0dec07d878b0f321d1432084f510ca160c94b44f58c821e6407d878b06f61d1427a845d005e093c120879d0782372c48082c509022c0457f8375073e37ca3cec0fb06f61e643c5874524bd190632080fb06f6117427a87990f161d1431287292bce0b1492f8dce8c8311743cc80fb0f160dec3a2864109ea00bc09985830c5e2c3c16291cd0c4a11743cc80fb0f160dec3a28b610c4e2dc45bb800700a6094c120812f152e15a46e3927b09de38cc2c8951a8c8313d422e879901f61e2c1bd8745005e04cc2c1862f04a609048e68d7d1c9204bc08b8a968c5f069c4324583849e1e2c120879906f20e2ca4b44f586f6358c22e80fb005e093c3c5862504821e643a28d5f0e522d8409984cf239a13d41df8d4f12021b24240838b244a056439244f59a8e00bc1bd8d630e5204cc22e824104920de41ba8d49043a354c0d181f115f5117607d824f0482072a1bdc00700a6164c07d802f0c46189c2d0859d08ba0dec6a88d491aaa35746af8137106e25a46ac85191ab50dee00380530b3a) (ReplayFast.packedGroup 6 0x2600380530b260c647148001005e189431385a10276363c00480150e0255dc3a08e211bfa16cc0d18b38802b002409d800700a616842c983191c52000401786272aee38842d9801500660e0ca7181328067363c06086250482092410e8e0f03e22bdc2f08bd2802b04ec00380530b260c647148627000255dc71085b30012389c2d08d8f1bfa068c5ba4009800e014c2c983191c5216846c78137007200242458001005e093c120819b038e0574a7a87ed1b56229c13c87b7001b016409d800700a6164c18c8e290002189cabb8e212a3e018425340098152029c5204001800e014c000800900663552004c0011abe03ec0038053092a00246b18729002a165419440098012010c00080fb1abe0034017800700a6164c6ae938111021fd49de82ac806716740008d5f05b6358a00ac0011ac600346ae86c706c50036000815f1abd000600080150f3203ec1e2878b00661d14127824103960024163802f0c4a069c1bd8b6127e600342508e2e802b1e6407d83c50f1600cc3a2824f0482072c00482c7002a00bc00380530c4a189c00081a706f634bc9f9800d1c5e167c044860116d9003607d8009058e00bc9f9800700a6198c9d08359001a017c8cd94b7055e167c6c84001806603ec00482c7006a0f14017800700a639640ac866327e60a5c71588210b3e1fcc3178d9900024e8209cc6c70e2900ce019800700a605642ce80fb00120b1c01793f31c5600ce00380530b2603ec00482c7006a00bc1bd850d0b3a4fcc0178e290066363c3e887f1277900ce99c934b296d002600a800700a600246c185a1002a00246c18d4b1b6a0dec07d802f000e014c6dc8a390e52167cb4d8daa801300546a58db506f6001c0298153027200242c9946b0f3a36e2004c0151a9603ec6da81a7027236ac019815306f600bc6d98009026e4a3c27c87ed0c7e2454a904139802a352c0198db506f603ec0d3802f000e014c22e8db3277a1fb43f787b9114e1f3c45b9339027216746dc41ed8f7a1a9207dc015005e001c0298253048203ec6da8d5f006a05641b681ed1c560a44089812f0a7a1674a968e591c9e198c36385531b9619c4340942f0e4237743b88c1905da386a148c36d03da38ac72481591abe00546da800700a60a446be8391291239021c8c117072200bc00380530c4e14ec2ce8ad11cb2151c331855329650a461b681ed1c5639246af80151b6a001c02980510a7a53742ce94612a5a39042cf8e591c9e366436381370cc6122401a8279005e001c1488052872300d413c802f000e014c28b94610b3a54b472c8e4f0cc6122c36383911afa0144a6e8e410b3e366409b82918fd655b470d8ddd0d1e02ac46a82ed10320a4440a87b7096252ca1c8c00700a6188c313851d12d239020f6ce4902b2357c00a8db5005e125433284ef095652cc16185531f82045c0f68d7c86db189c7248ac91c9205642be8e37000e014c1298241025e13d471581ed0a82188c313850f123a34220f6c6230c4e145c28c952282b3133c2be86ef1c6d03ee07d81ed02b10d8e00a8d4b1aaa010c3924159802a352c017800700a60564331815f05b63554021938110fa237c194859528163572194c0151a961b840af82db1aaa010c9c0887d11be35242d5857b282e13ea16dc0151a96198c00380530b3e16446a48d5d0d8e04dc16d85810b660abc6ab42db805e229c476940a82bf133c2be8a3b1aad056600380531ac616842ce8d491aaa05640af84d306c5057e00a8d4b0cca001c0298d630b26357409b802f251e4e049b38877110221343fa815f05b61fe43a084b485b7001c02985931aba00bc1c183731aa6353c21e86cb066107b61bd832901f60db40f684b5002a00bc0038053072210ac1c083890b3e387c6dc8e2f05b64d9a215c37b06da12d432086250f2610ac5bb479386f60db425a80150112206c3c9842b83421f52044c02f000e014c2c8859d1caa36e46cf81370b6600d40d0808887230dec19480fb06da07b425a8015005e001c029842b0bb60e4441485910b3a39546dc8d9f026e16cc01a808982ba52b43f787cf011120a607d837b03da0ca41b684b50856176c1c880150f26206e3818db88723005400380530b2a0e242cf8e551b7216cc1c847d58e06367a215c37b06da12d4320800700a6189431385e116da10ac250859d1a5e18062b08e4c88570dec1b684b50c820054017800700a610ac0ac87931b72164c1b98db30012369430087ec8f271c0c0178e2f1b3e16ac332925128d628d2215c02f0f261894124838106e20e240bb8e1f085636e47178af7169e10f49b34641849e0904b4b44b5802a00bc0038053049e1894120813329c2066c0e285a10b3e36e497a83908873074ca9541ed81f60ca41b6802f000e014c1278625048207b409994e1038a167c07d832906da494a0f6c0fb065210e40b880fb065210e41b88153096a0dec00a802f000e014c2cf81ed100236946d580372786483443b88a70baa4efa0f6c4390c4a0db400380530b3e0e043c9824906e210ac1bd802f2bce0b0c92f8dc31b824d9c0f682ed1ad25bfc6dd4439802a12d4320836d0c4a093c12081c50dc216ac3ea84a11a5e189caf382c30872497c1578dc51b8e36142d981a10ac22db23eac02f1b0636cc01981a1026e00243f688a70b0216cc1578dac8c831b841bd8015000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c4614033808e530a017c9a70e89005602294e4801b3f9c1cf8fc880170004102958280130004141875f0eca1a8c923865e800f000413681db025e095410f814113cd000609d802f0c4e000400580152aee00240068527007a001c029862312d200cc6d68db5100236bc24c85b30152151c43b87b9110612cc020c64309f900be313800100160054abb8009001a149c01e802f000e014c33280411b22134424d88811046508417987711b19010609d859b0012003400a8527005e51f4179850d000e014c2ca8e190272387a00ac015008251e4027800700a6085c00081292551013e00486650016003400086271b2655dc28c8d912b8e13442a388770f72220ca6493ef1b0a5c846c340418012010433091cd000e05740294041801a002400086272aee010426880fa8083189c000957728f20034004804100ce47340ac8dad1b5e125c2a3887711064fbc0918da28083189c0009577009e010407dd1cd1b59013e8e68da0808351e48e6800d001205646d78497236a532200ac00b000200bc0038053049e1e643138d650b2a35ec00a8d67241647a4abb8d6f24120de46ba8d81077e35b49578d69073e53644284015801a0024000800700a6188c313866512d235dcabb85191aea571c268854710ee1ee444194c927de35a4b908d6a8017001c02994890012013c31380012aee00343c18e451c76146472c8009002a010409d849910ee229c44187b9001a16cc2a3800b2b790056027800700a6005402780fb027600240af8e5528d637e409a887710e904d609a800d009e189c00095771c76151c09d802f0f72213444194c90016373c0ad832e82bf013c07d8627000255dc09d800d000e014c2c98e350a8e075443b87b91106002c0e1815f1be1002e32386450015075602780fb027621d4004415f826a189c00095771c6a04ec006802f0f722134a64832f1b92056e1ce92ae81f70034004800700a6146400ac01502b6164c71f404f801a002407d804f0a3200540ea8a3e81f71b8407d404f8012198409d8041093a21dc44187b90c4e0004abb800d000e014c31181c303aa37ac4b48a3f009e53240af97211b79075600486610276010424e887d11be00bca3f41c391061ee431380012aee04ec006800700a618943118325240a38d44b48a3f009e53240af97211b91013e00686250c4628fc9f788dd0a8e013a005c4fd001612da0afc6111bb505763b58db882b7001c02986230c4e25a47224159801a002428c800709c2014a09dc009001a00043128627099e134426e94491c6d03ee0048153092a3272006ce4901f600342d98e4701f6003400484d3005e001c02985930b2a51ac7268def1b2a1b2415885db176503ee00086272aee38ca006c00909a6003407d800700a6522471e400d805e001c3c586250f32189c6628d11001a1c043a283c507fa243467f400d8c4a189c0178cc50002001c12782411a6e00343d3809915b230b40b88267038e18dc1fd88d719fe21cc18340fb8012134c00380530c4a152c07d813b140a00242698159000201dc12786250482056c685809915a605c40e383c507f6123c67c415b800e186c0294159800201dc017800700a618940998cb3197a1e9ca708099157e18742098ba3018a312209dc00909a6152c07d800909a600bc00380530c4a04ec30d8cbc827700043c587990e021d141f992af001239346e38661237a46d424b40fb801200bc12786250482188c29084f31a32333407d8d3d02764ebc5b9413b8c4a188c0038263127234ea07dc6250c46000403b80070f4e17842098b7301322b82004c001000e014c8d180091c55022617980cc806701240004015800e522402940098012189c3128001099e512426a4009801200043c586250f32188c3138015289238840198b610e8a29fc04480fb16ba16cc71488970b1d03ee1e28583000e189429785d729362432044c02f06f900ce019801500731c843434033801200bc127878b04821e6401987452c0a071a019c009002a066c3138625000251247108e2f143235040178623078a06fc2d58d8f0af6285c01c8cb5026632cc658840123d2328c6d580330dd100e60048001037e16ac2bd8a171b1e0f1400a819b0c4e1894a248e211c5e28646a0802f049e090431193af07f6345c68f8d1d19ee1bac019c7af026a00bc00388ed11e221343f9833102b6075421b87490a924cea00ac0090002001c029878b0f32189c01987452aee38847138039002a189c000878b00121e64abb8e210e8a1c847178a19005e02241f992af1b86524c44388df0dda198c0e14089805e18943138b370bae331201cc001005e189c1ff8099007216dc2bc8abc8067000400380530c4e55dc7108e270066026401c80890baa2b7c30d8d288113001c029861b28c100e6003801500a500ce713800700a6003400ac5472912388a006c6250c4e282a004c009002a001c029824f048216840e34009863200047158015037e363ca7a8dab005e066c00380530b2638a409b94ef0fda229c01f8279001235cca3c8e230916189431395771c4216cca8f857f1bd20dcc662800d046d005618c80091ae651e471180010c4a189c71580332aee00547108e270a8e2822019c74102760c646fe800700a616846c781a3002b0c640048d7328f2388c00380530b2638a400086250c4e55dc71094c51c4d) (ReplayFast.packedGroup 6 0x58742d28381028e5862029c0530269039607f80e4906f1e5c3c4874482a305448d5482982d600b210dc21b13a5207628c8f48903703644d7481586e603ba400c6a30e2d066600d81988ff3000426645c78a0a20aa2aac5c70aaa048a3fac06f0571087e136821e8fe71c5c09a479385f6006410580df0f251fc63d883068fdf070c15f47ed876604d220cc22708311dde8c387190cbd0d46a7883510eee40e23f5c469091e47fa3ebd2311cba068c73647d5a462398a38bc71b0e2e197a3e7c2fb003211a416e841f12e2048a3dbcae511151e860f086048f3b0144a7e473fa3ee1cfa34ec69d02691cfe2b88adc8e731ce439f81348333008c0cc4799883e02e4a6047958ec61da409a479388d225c42bf419f834e067a2e3c0710b8d195e5dc843d19d5039e058865705c502be05780e68f1719e44a5419f833e3e7a3c1ceb32d0242ca398ce9f1d4a147c74e472f8826197a110c245047a0882392c52f1ec51c563a1925e8ddf066409146e9828a001a044c08921f91b664d3815a81d7014429f80ea8d9b07040dc83728d97589c4c546939356048a33fc1450059191e09581250245190603195e485b30b649f8462f8ec60a422ffc9a72c26056a2d6c7550bfd0d761ae8361207114be1ae8361205d12463cd878d0e890d264dc802e865302ec05b82da84a740ac8a68353214107762e985d7160902261b48f9a803f0da4882400784aa0cea001d1a309220ca40968003276a0752001c4ed0c860ca4094812d09220234089806500c655dc9e8851709da012c32385990a5e1a1c34187210c9e14c4b738007000605dc123801d003e006c3204003848e11740f5825303ba52ac00180890692179c1b2834b213e426c2d690aa8bcf18bc2b185e686930d2433f862f0bce135c2a3913c8cff0d941a590a68bcf18bc2b98cc8869342647a0913105e6211a044c349011240cc3149030869340943149026811302241a4834f203e16b481c43499fce16b47f040898c5e02242f3901d09ae40da044ccd30ace331a001c0032042405c7f29029205a40ac81785e7069e16cc66640038006452489a8f4b0cc60d9405480888007000c7a78f4d1e8a3d4479f85b30bce0d94666400385e6000c3eb87db1042214c8a790a3227604f41a44007865204b4094849100c65b9c9e8853109da1a0c32786872aee0194323852f0b32091c046962d003a007c00d80590096001c33f845d04a6081ca558fff21ee3cac87790fb211200ecab5467f848e05dc320c9310d25001e09480630d0e091c046801f00361904003893110f51906abb812d0252018cb73864f0d0e1c84123808d00ce019400d8641062e1ed49aa8291141e1d8ca55867f0c5243d487585ad220119fe8828f2f2002422c83988468c83044c34386cb0c9e081cb3b94ab271e100c9af867f0c8242ca365c247003a007c00d887b0d27284c0f4464789da58b4323866d0d05191e27686470f621a1a323c247065204a424881350c8e007400d87630ea657a2323c2470bfb1d4409a432989da02842488065003a55dc02586870d06046433686470cda193c05086870e8256ac40f81c10e8616a4190837d0b1e11a42fe83288c8f0c8c13986850b46071a313c7550c09188e3a881e880a71d540294509a37e4bbc90241378b6604dc36393eb146512468d1804b09da027c311866d0c8e1a1c34293d10922194c33986270c9e1424349846508b11a4e3b1848a8a13191c02584ed013e1a1c311866d273206fc2d4864f2aee046432993d10a12163c0a781b90d0a124446487950afe0c6a342c4010f6a1d1233fc62f0c82135c857467382da27921a8d4f106d20d44855464789da190e37e86868c831524424862f079e326c2b28c968c5f32dc2b38cb08c4f13b40258623013e19b434396f5273118960f181df0059188e27686828c231d14386833a8a9713b4b16804b0a9514be97896e50a5d171e2e38ca08c0302ec28945b7855a590a2cdc5df0aea00aa2c9c985025d160e233818b0245079601181e5234a181a2c0c9e32b3115fe1388103024515f64ce89e11ebd154e0b887012e6e01241cd454bae5e4d0a2a4c5490ae62a8cb97955a8a93307c55585632e5e30ba199c333088e1cba283c5850a0d14f62c28613273514be27686848837106c8df450f8cca571a286c4ad062901be037806b024513ee12291fb22be1abc2ae418fa71e063c2c744f98a3e24ba27ac04708b913863a9844b0ee5135605c8122896b0fb439844b381ee1aa49ab44b1824626ac22e44998932129e25381a703423d72253ce83034639c224ccce71d19000600089f2892f000459e449580022832247c0010ce5122e00089c8891300049dd445d8002560a215c001286d104e0008692877f0004ab743b7800220721cfc0011ac10e46000913286fb0004ba1437b800255221bcc0010cfd0dce00095cc86db000436c436380021b32194c00125710c660009678860f0004b8642db800246a2157c00125150ab6000954c85230004aaa425580024d12129c0012545093e0008980829700040a54249800225e2120c001174d08de00083b683ab000493241c38002491a0afc00123290576000921082b700044bb4159800246620a0c001231504ee0009182827300048c2413580021e82091c00104a903ee76a8ec70a5639a2029c0010db255ea027c4570c3e)) (q (ReplayFast.packedGroup 6 0x158c63c45f98b5e17e42d54bd387aa336a5e8c7690c5d2efead78567159d2eee077819910292bee38085ae84272bec2b4420b8426082c0914bb18ac231e252bc14914ad195e5d886572d412ee63a982909767291c5834af596020f1c581480da172203457a851f1e392eb61f08bfe9757175c63e4abf951a175c55f4b9d9676175c667469d8d3a2e723e4c7c916652e9e3d882909747310c58983e717a92e7659a83e719492e062d585af1cb617dca3d4977829a05244bb83388bf317e42c74b778d32144a5bac3e107b62c625b9c3e107b60f245a04b71adc64d8256ac83715a91a761f083db16a517f63d985fc8d331a6434e4b6f8f661d7c1484b5f96be58d42b18b6e96db055c0d74ad79e6e148c8894569a3ee2b5c2b48d2696bb308c614856b15492af6ad985790ace2af2530d58d15f9267e1a783651fc922de5f9856717f122a64cf854a8c4f189c4548a61194509fe13f88b716ba0fac6204b5daa2a305a5adc7f108052d5e2eb8bf4969f0c1c3f74ad195a2288a5a5c15b0f2a06aa262c14709892cf60a29260964b2a4c2bc8b689637119c3898412961f33042bc8aba95f7145c70e856f0ac25ab257ad0b91e352bbe4d389fe95cb2b643524ae38f621dca3f9c4670fe52b8687d8f4f03e23eda56fcf5503e23ef2541d613077d28be18c86a48f17119c3c58a832d5528365178a0c95bb2c8c1f38be295b319343414ad589d65cba517ca2f189e0f5458c4ad18942281a2dac5b518ed16b62c585ac959f2c2460283d118212b362d585af0c2a163a562ca4f2d752ac67f986291ff12aae87089b720012a9e93c8392953f44944db9036952f2f3c2b48a9e952b446c4db902a95232a9ca378579154d2a264c9855c950f2f2c2b38bc495071d9420986a495031c5c4d14a7d900227aeb09879493a350fc64149c99392274480885231ded274628f85211e05272677d90090a56409a44acc490bae2c4a3acc44313d50b5e17782d681a306ac06844338eb210ca3c9c4d111291d6621f89c88b8303643c9457f835627422b2c5650b810e8e32a83a28a0f1d64283454b8a96000a29bc4690afd13863d984e081ab0fdc06a40e98a6e03a253dc56b24d506460c89468927b095c49e47c1806e1f0253cc5611c1529de13094d494eb1e9495b484baa0a479a348c71d10950c6634883188a5b06ac2964a73a19a3c8428e90c694e346ac15b95fe94df004c9074a17942e5ae2536c5ab072a4f4c535d441240929a605a80b905b514be29793a894cf27f488d48d9872e23641cd422f802608ba527ccd9149d29960e892d894c70d941a78fe894c30f9c599481d8a3644e47a785212239146e28d881c94bf193400d91e28c4f22a45f746078c0e165431349a3ac2a268a52ec6d91372124252dc9b90e89295e0a6812294ab177c0418eb6949f2d4c1e78b44949b008c0f194d682c7058c0e34a059e461474864499d9256267480145a784c62d4a263c5a70296131a40eca052232207248ec91d0ba6177c5b2491d923a2d62525c119031a55dc0e547778eee04d2520d3ab04e201bc2bf91e2947f41347ff82c31d7d28ee026940094730e5c226833e946f0f8c1f48c66946b01bc8f14a3181b2037c0164a2f87ce0f3c58a4a2d840a07321f4c3db07d204ca2a9c3ff0aa51a4e62981ac82e709b4093808f012a1a4a0b3c16702e600b2515c75f0269288e51185d30bbe2c8226dce771eda0b0c7af41df83be262226bc4db09ae138c26c90e889b73afc87c84db21c9288e58d85d718d928862c1822924c528662c180bb1311285e50b8c6707ce2c9250bc3e907da2c62506cbd915fa0f445eb4a0b858e0b0474a41c3a76a070a504c0ff0202260a2e8d3872afe17421c1c3830b5d25b64b681c4940f2c742eb8c72940b447488c8f3c940706ac1118225008e26aa4f9ce6505de3a6a4f3cf0305e23f5a4f2c2f305da3c524f1d0b31fee0bcc79049419e4e3ff4177906e817f090c05f89728fd300f43f4894093c3182c3078b8093a7036406f87f8939310d42218b9c885310b40ef8007085126fe83a8f3105de400a3fcc46712e600b4091814d07850ab683982ad1e260bb478042ad85e20bcc7ea40e581c609b41289609039a04bc15680e4843f038c0e6821e8a530734128855b0ff1146e294851b0a4a3cd2377c1d50ddd26be13896090389265e83c82ef205926064cb9608863f2fc45f58bf317ce0c7c5fb427f84fe26041ed83e316ad26064c08132933f012cb944473a0d211cc7fb48878322221a4c0c3ed07d22cc24bcd0651e360bbc7f7497788ca048a4b6c071031a13324b4c3c107860dbc205495f805a252e09d814b0b55145605d81e10a2921d643a899e89af3af426b8ec0928719941619442927f12846974939825239f2497c5e12919225628c868f0156151c44a94c8923b175c685491592e200b409d81c691e700dc9ce808491bb52f465248d58d3e04d20b0cbf517d22f9c0b08bf291872c142eb8c1c89934e1c26491e6916f2bfc58183df161d1c96212893e8a5f1c94297835f1f711f5e125823d038d1f563eb87d4915f513c45741dd83ba2c2a457c049289a0722447c2910d05222e05c82e8910f16242e5487f9606175c609475b8eb61d5c4f8462f8c5e1a0243cc291187521d602681c88e671e9439948658d2e1db44d387690e89214e02689be90a3) (q (ReplayFast.packedGroup 6 0x1a24436885707520e9c16182ab1d761bc4364864a859345a4ad896e4854f086414d8837144e0d743d88745060e1c143888b9d0b960a9c5968b39030a0b2455882a50c122c9c18b8d9b15190a9e4ad8745134e1a243888a27106e0c1c741867d0922129c03e8abf062e09d456b923f054e3f0a2e5c35d106e1ec43a28711173a256c4d38705144e0c1c191831b0206172c5988b2d167219440c28b3705920a8c8c086a10629172e14d8e83034a0d743d887450e222e742eb87ab195211d44388ab111a6182430d882711b90d7637e828b05363fec74182190e42133c94a8ff906ba3d741b387711fd90d762cf835d006e3fba164c2c91a8a0ea2153c5d70b960aac1538c8c8b9709ec7fd8e830b96167c2ca8fef1fea121433088132785172e741894f1fb6172c27385991fe2244c7fa45cb8b4a13bc0a3942b0a510d762cf85951fde3fd433080270d8e4f9a10cc6870432305c1ae8bd50c4e2f6c57e85df276a2f54304829b1fee28ac51390d70d060d9414892710f6a2f621aec21906ba2c4c6228a550dfa29841ea8a27106e1ed41838c3e86bb0d7410c85cb0c4f298437e8c2f0f6a31322e5c29b0b950d7610c84cb144508663438c170c4e0d7410c957517f218245a142198c4e1bf410c835d160a0a6c6168c18960b177c2e984cb16150d7614d862704320d745828b5116762d1c2b982c720552d460418b4798b23a32582c4cb18bd0d7637e829b092220dc51386270432305c1458b4706ba314c7b382c50b2a167c7e48b051d092d1e5a387b516812d1e09a8307168d2d061f083c907b62d025a1c57326812c162e48cd08c4f086431387b5160a1c4c9cb4b05983a2c141e483e11685086610c829b0b964ed460b86090dfa289c5a894bd17da1ed44474b51ac5a0a6c9da8c2b17452b2e86b87c5060e0da412a833b028a3e3a2e5ca452d25086660b860904322b2c37e8a27106e12442ef85d316161c4409a87b51606172c5864acb8432305c30486fd144e20dc248829b0bbe31041458c5f0e2204d43da8b3118da172e2b9890c8433086446184cb8e224e6210cc6fd0432132c3e442198dfa0a6c10c895b092220dc56c85cb005f1ed401745cb8516172c5a842198dfa0a6c1458e83182e129c03e82188b9710fc6158fec84330a6c1458837144e175c10c87b50e8a0c1c3888cdf15960c5c91f9203191d086614d831b0432132e38887b10e89086668d848d087e19447f68d1104324d8443d84ca8b93467c8b485c90b9619e4ad84c17982e1a1a639ceb90586412a636ca551675319e3af8158968f1c445a34c5f8ba6177c59c4c59948a282a515d3b50e7a1cdcb168a2a96831fc45a04c178dfa305a620cc411d05305e60b868698a73b741af83611d1a4a5c73c4c17985a305a620c4e31fe530d63da8322980319bc3414b05960a0f2c6004b4787c20f245a185d3168d309e53087b5060e309c617cc2f07c20f2458a4c2f95fa0f2c5eb4c2d906e12446154427884e3a32615c6830cda1e52614c1032be1309e5898bd518470f5461f4c1d99262ccc1ea8bee982f305c3434c19a9a240041ad9038982f289c5714c13ae7a0c8a5d1cff721660d9486b4b7594ae0cf2530cba316ea29825f5c7b52a712b5e13a87b5090129fe13a92428a13142498e9440929f001c11381450b5122c67418eb305e6398a442c9930aad17de02480be82bf16ac2fb85ae817f4ecc0af80bf0d0d2076917918082bf02fc050831b024e566c0af8713103a58b418a82b716951e2e27a82490c3a22c20afc0bf01420c6c093959b0806057c05f959b08061c04050961314fe049c096831b0f160e64a588315298224c4517481da9820c343a987f082bf584c3d8844d0ec653040af83148f171ec493c839102be04d418a871108461bba1d5d2790ee502fe40e8409017e102c1d5888503561a5cb098bea875702fc40e88852952102c2048323011e04b4093831b2c260c541d5878a903b1d0405f47b786ca59ca044c0891ffd14ae2b887b68a37146c40e852b15ad02fe05f8322842344744db902c8413011c1088209092d1fa6b29900e8fb31fa480846e78e22584c3d8865b026919362eb8d2d0ace348a1d9c6ab2d0505ce32692490eb902fe1d987d906360bec00c80bf0d2e0c3422b8bfb081502fe1d987d9017e115c20540bf87661f6418d82fb003205cc275872102fa025418d82fb00324d8421881eb024e04a408984cf078a01dc22b8403032e25cc1d680bf0762029434a83150d4e262c27686a50d8a1dc428b894f18261b9c3f496530c52301688f835321211fa6894835321291b9e33287e92abe21f446f86e71eb23d5c3148f50929f30144a78961166232a42eb8302929f2cec6558b9d129d304e60687e9201e402c3149010981b3c0c78086291df930166648961194d1f6609483b30c3e14b21d9c7d9063604b40938c050812102cb0983b2980b28bc09681270e761dc44f584f52c392fee33e86d88fb31f640d58095011e04b40938129285e12844a5802d0c3645ea3ecc12717f61a04b0786710fb103360fb80cc97ff3b9428e8f9897f706ac517865b124d2b4e54985d715a52fde1d6841d024515f6495857c91bb2cd465e85d711b92fae3b2875f0fe51bee35b966087570eac1d996ab0df600221d9c795076a0ecc0918799062914ae29596c4897b12f4281865e97d3) (ReplayFast.packedGroup 6 0x366a065d3b517a1016e3d984630c5e1a04240823b24a900363f89168800f04f410c867d00b64ed408a800713522bfc5fc8263001a1cdc0ad86a7134222dcae0400d944e20dc00687f1276100364d487b50e8a269c3868bf915fe0c0c5f98bf913521a541479181154229245f34007822a4ed410c867d027a001c00687132c2a0aac09e8115000e0ea4006cbad15e9001e08a805b000e04f437e87b5276a0a6c513883718321d14183973d089612241a8887b235a032c006834506be42aa065cc09135a2dec5fe87ab134e032c3518c02822b016c10c867d053604f475b8ff7006a0a6c08a89a91fee082c39b82290de6262a105c72121ae198cb658296822b1ec47fb93b5022a1cdc209876d035626e20fec30d2ca104569da8a27106e2b2a02dc00704320a6c09e84cf00b607f408a8aff2762175c0d38bf52d9e479c45b84e71d164fcc76441158cfa09e439e8115128a2c34581843f25c621bc47283490dea082c35e4115975a0f74233811510fd09e6513883704f22c0c1e387f1160109e62678bad034e0f7443f8c152d9e479c60884e70ace3b2476d8a431d1507f610c867d027a118c3da81fd13522bfc2eb8bf50e22104c1a441fd8f6a016c09e973d0dfa289c41b8745060e1c3438889c303fa269c3518b0d15ce082c13c41fd8796175c603405b8dfa04f402d87b50e8a1c3438889c3134e07f4586820b2e7a1a8c5738279960e183c99b89ee841715e42b7856715162c1c5848503051d07f602d87b50e8a1c4409e8b5700b61ed43a2813d0e22270c4d380072e7a1a8c61285d718662dfc2b7860f0d7a4dfc24941a58c1213820a8d0d106a63fca06bc695051d016e41b82190cfa04f406b8945161a2c0c94f886f11ca2974351805b160d035e41b8219027a035c5fc8bed0bae19445fa937917e5035e2488837144e001c10c867d053604f43d887f10e8a0a9c38881a5138621fc52e843f0d4611b4612886f11ca175c619805b8ade1af2003c13d17aa189c09e8afd04322f8c14d84cf01ae3adc7fb86fd276a2f54513883721ae1f141b48f8f028a016c5ec87b5060e001a02dc3690cc60d943d588ff14ee016c8dd40d7827a132c06b413d83fa4ed410c829b027a0544213820b247e0c4463381fd0536086409e8151084e082c8d6801d276a48fc18882790f6a001c18b806b22d20a0c3a289a72e7a21ec1a886950abe2af481582c71dad09e65b9827916620f3c596427987ce0f54648420b83fa0a6c09e821902a2109c33e93b50e26082c3da86c70e89082e38981fd053604f410c8151084e0a0c2e541518cfa0a6c9da96931fee0a0c0a891ad247e56c40358311061241a417682ef21663c845fd820b0d46590a0a8c283276a1c4c1d4822924b20c440a8831c84534ed40ad413d84520d7411482190cfa0a6c0fe93b51d6e5a4c7fb8283054645a48d6923f059209e401a83110612430c02c801d05f641a424386a10e6e1cf40ac965f06c61d544dc90810b1e1a6486990c7027a1b0a350cff7276a1a843da8317000e1f14589807d15591a867fb93b50f62001c3e28b131896310c61f8c4904c6563cb344229843219f414d81fd276a1c4cb0a86a114c21ed43a2842702a21bcc114815a884f282c21346a18cfa0a6c9da969307521a84363c151063a0c4463341518e2609d456b831702a11a8638996150b9719f49da925902b50ea651388370fe10d766178c23162507f637e81fc845325fc18e41fd83fa1ed414d93b5043219f41148a27106e1d1461383070e1a1c4444a8999054e5cf43518a0706ba2c8c58a8b2115d215bc12e860f2ac2233c42b9593027e3b0c58b8b11064a112c482435d8bae2eac03e8b93156a1aac44642a79d063aec1a983691d4e1ba473a41fd843219f40fe8737276a1bcc4ad82a685ef040c3ae42ab8de60a9e153815a83fb08a45308219106e07f444a8c4b18861944191936d188d07f641b81fd045229849da82190cfa0aac4a48b2316322c5413496690ca221b44348b1f10ae47d452e815b0e0a1c448e48b211622564c9c5810f162e0a8c16f8314855708a453082190cfa1ec43a2870d0e2226645d586a3140e098c2eb856f18c64b9cb3441fd8dfa07f2147c99305fd07f60fe8219276a19f4389883702b508a637e82290f6a0a3c10c8a27106e1d14183870d0e22255c4f882ab173a0bdcb9e8aeb04ba1a8c59a860f0ade4cdc41342f787aa175c64c42ab8f6a0c1c4ab870d13e20a2c1e483e116925cf4576844505562a3c45d860f0d462d12155c7ab15ae0c5c2258b29167e1aac16882f684531bf41478a27106e08a41558b31079e1fc459642ab87ce0f543f88c90845320dc5138b41051d054696d962300de1b4c114411583fa569408a91ab02a2467c53894730d621d6c0ac428f8dfa0a3a153c97f06350a3e1ae8a27106e0a6c14787b50e8a0c1c3828711173a0aac5968b39030a0a9c546857907660ea41519530876715e49508858854f2b5c18b844b164e0a9c59742ab8f6a1d143888b9d0e0a289c41b83070bae32640bf82ab157e01f42bc8eb485572b5c18b844b1912327c153c2d107650a3e153828f04f2086433e8837144e0d7439087b10fe21d1438287110b96254c4a88b31165a2ce452e929f030a0aaa2e5c7b10e8a1c443828a27106e1fc413c87210bae286c50e8ca919320d2494f817f0557)))) (q (q (ReplayFast.packedGroup 6 0x124e5128322890f114c19143758d0e121c01393b5000e0a2492f960f0d0219b45e881ed0a7e278c1ba96092d5e5a621bac66d077e2f44528832316de0dd21e5c6b70795124608b8aa28797043c18a42e3a94e1dda162c309058a0c6c19982e514be0b8a1a8c52b1a5d077646185df03b90b161848db68503006c0f4806e84ef167c16241fb8f6a5bf418391ad247e0c5cacb41a3863a2b5c18d416b81f61ed456b84812c7a0c7207dc31b0646040c18a404fa6c20c72013c027009e03ec8e6816b03da497c2a082c482d747349da80070dfe289c41b816b03560e6c1c9844d17f601340a2867d0caa1a5c34a81fb03460a042a084ef058a55fc0399181005a133406e8276850355a43f8833e82d7001c9da86ff106e289c1c78c2b02d60a0427742c59d2618a41628e8f05823a5a162c2c7058a3f2a140c4530fe245a41c6416b8dfe20dc6158a27239a139c0b5853f042a166451d885301da5d1c3f881990c8d03ee00380fb03561134140835124a50dd61cd8393028a0c8c27092432cd60cfa1a8c281000e03ec0d5844d276a1bfc33e88370db21a5c1a893cb106e289c5a587f10e2229b21a8c1ab009e4ed441b86d90d2a1a5c32a8a27099e009c003839b07260514248835103f60bdc1e585c90b2a150a0fdc6970f6a120458d81fb07210d460d586d90d2e0dd40a286950caa1c841a08b4b0fe22b8c388833f0b2a10b411c81e30fee05e452782f7064600b48b4811300b20d4424987d10932397c2908e88893300dc042449391be22e41b285e5206a16cc80f44919e1625021bac2c71cbe0bcc4f943518bae0f9c5e94281800e03ec0d5844d034e12840f641a7a44a1bfc1cd8a270347167c57140fb804e013c9da800717a20e3c37f8a27106e30ac0d181a701f60a041ba8bfb0caa1a541a8845305ed03ee9da8bd10dfe20dc6158a27071e0e5c07d82870d462fea0d3c007009e009c0d193b517a21bfc41b8a27071e4f2c07d93b517a220dc61587710a861a544ad8bfa81f71dc48ea84530fe2293c4e482c70e6203ec1778e670a3e39ba0d1c04f276a2f4400386ff106e30ac513838f004e4894b1c84e70aae068c24884a118fe069a248c007009e009c9da8bd1071e1bfc51388371856139cb1c8557034648942cf84a1034f387422987f1149e069c606902d0a4640820d3c2c71cd60bbc75041a3a44a175c1f381a703460f5424887d51ce6129a248c5992e8e114c3f88cda804f001c0138491244a1c041444491804e013c248868724be1a0433784ef0b3a0c0a248c0270e02001a13cc2df0639009e0138007035609e4226c68715b22bba13cc02704f2001c1cd9225276a1134b0786810cda0efc2d7444d83564ed451388370cfa1b6434b83a905ee1ed456b8481063a0ee611e875c85ef0c6c17b832287531fc4936438d86360c8c0928314804f09e40038027244a0e348d943518cfa4894140849924d9009e02793b517a20e3c13c800706a2009a1c7c28510c90d461a88c7f06050d469da86710d0623ec5e8816b0eda20dc006c00d09dd05ae29f87010b761d8cb0684570fe20ea2013d3b517a21c8413c800706823b843b68837150a30ac267816b12f2009c164c87d11be0d920b5c04f12b64ed45e8876d106e30ac5fd8695000e09e40b584e70aae0ee4a9883030a763872153d1e7059109e69e5835104f2001c0d589ff0f621bfc577878f0ee60a9c56c427982d6013c003838f106e289ca2693b508ae1dc43f889ff0e2209e402684930d462bbc141830284f311341c78837185619f44ff870d121e114ca26895b06462fec34a86a3051e3874833416b892205ac9128007239a1f543818278893324948d583ca89234f2c0b5c04f000e0d440b593b50dfe31fc248830286a3013c9da86812c1e497c33683bf060754c43148c731ff105ae9da800713fe46e437f878f0e1e1a0c0b581ab15c61b64153c59f0d461a5c34a835082d7001c4ff870f0d061c4c388870d2372177c3b88457089a0ddc487849913fe1c3c34187110e1a1bfc1a0830302f205ac35291d50cb20a9a24cc6ff0bc20d04273963900aa1664250855709262a141b288ed114e12643148a050c991266860907f2a3e432a249d3b501da04ac5dd43b9872e31fc22685a927a60ee44f542798b5e1dc430d942f04f112461cb839b09321da43b18453038616e41918e992c2627ac177825507721f54ad888d90c8d121e912925288db167c1cd427984f23a621e5c32306360a3c08184ef062a01cc26643a9a81a28e21b2c6f10c7e1baa1a8c9ff0e225214380835115f61dc4536435193fe1c4438694850cfa133c3808a270e420d040b58179053a0a9c3b88393067e55a44bc8a851162198496993c2854f289c39088c90b4a163c3039591101a25e454282a70cc24b4a181c9ff0e1a1a8c4ad89f0854f25e4b618a8484ef16942a185c501b609dc1b9404f809e04f4610404f800e013c58685d7054d013e00389ff0e22270c4d386a3184a15bc35e88e911d6234c439835106ca0c0cb57887f25a2013a1b2cd9b0c1e013e0278ae686a315bc13185d72ac2183c1a8435d8c26227a1a8c04f16fd0a9e1538c3286072a2c2eb82a715510aae37b972e854f1c444ff427985e21e0a114c6e724f508660bc882884170d94858415b8c365872003c007043204f695a81ec8273049409c41158c12) (ReplayFast.packedGroup 6 0x41041618fde87d319b41df43cda016414c1618ec8857b45a415e87f287830a4434043a98db634e21c6d0131d9e0b0c82b43039d964154161900e85a70c0c169414f829e500a1bac0c7023902fe1fe83ff017d00f601e8efc869740e44db9126867f267cb33430394c640ec1a590ac85ef0bdc181834f2c550c0e855834b20710bde882908b06a6400216fc6950c010ae64bb833a85574d848b483ca851f0fc41f785f684a7094c587423fa0063d7c0f98ef4811308fc04442538ade2b0211fc7b7205e0d9c7b141fb83f608fa127c2bb03861d4c9da82bb05721fd40e1801b003a188a126c447235d08fe5ec8be507be2f5211dc0b509a904ae11d812b02660f5c61f422b86e632b2114c14506f5084e5b58b2b16a62bcc3d480f50eb1072e9e088d52a79069e5238bb3166a0f8c5b5400182d20814000802c834712342ef85d316a9062637c865e82d7070c51a415181620e32077c15120fd016e60c8ba2804f06348f392f1057d001e003805b004e07240779241240e013412695bf23020bfc0d1876d106d009e013805b000e084cb5a80ef8426256c191831d04e647148d781cb0eda21940c48837235a0c52013c05b000e069cafd8833235a09c411f81c90426093c013962d045205aa013c1a7000e20cc920818d14a60724126818700b657ec8d68271047e084c127804d2796009c0a9930109de54d4b0685bb040603bc24c859f0b46166432d927d071a05ac0b88a4d2bc610c418f825304560a3c4f0885c851f44bc2d99146834f016c003895b047e0c8c24991af034e08a2126c21503562732115cc3316fe08ac618423f847e09340e54277856a0c6a02dc0070426016c18d8323106649040c591ad04ee583c18a4277800e016c191827110664ed40e48213049e04ba11dcbe517ae0f345ea4213847a4a9a03ac4c300e9009e1098027276a28ac3418a27174d08ae3d58438845358b46154213804e1a1a0fdc3e9146e310a013c007004e19c414f93b5148207ec1914027800e07ec01388330645009e0fd800703920c6c9da8213064649041388103004e582412780fb0b4620da109c1fb000e072418d93b50646583c92082710206582412780fa804f001c109818d049607ec0e4831b12b6009a109c1fb000e490419141fb800e072413991c5039606240fd93cb235a0ea20d3c273039606248e291ad0cfa1ed48f781c910ea069c18e82290caa0d220fdc00704e6072c0c491c503924f2c8d681fb04ee001c0e493cb04e6072c0c491c5235a07ec2cf830283f7016c00382730396062433e895b0f6a46bc8f793b503f60c743b688370e8a2fec3868695042508a60598213851e58a20fdc273039606248e291ad12b61ed40e481a78312092c1a489830d6204f6170831482570f8c1e48c5680b7001c13993b500b5009e4c1802709dd016e5e89242804f19bc26686fb230202f418a400d8d6e45fc0879512800f084c003802712b6113409e805b276a1bfc41b8bfb0d2a19540fd828f144e003409586a30fe228348668a7318e100361098007276a04f40d386ff106e03ec4ad844d144e0032109c4a703f7001c09e93b50dfe20dc51383230f6a0c1c0fd926d08a616720fdc13d000e4ed437f8837144e0c8c3da81350e220c744ad844d17f61a540d3822b027a001c37f8a27055504f69da8007027a1a04337960f24be1a1c02d8027000e5abcb978a1709de433491283a917bd04f6340866d17a2583c3de925f06460c743d99243052208ec11e875f0ea60f0418a82e90026008c14e8aa680b707ec14e8011244a001c4ad844d00b6584c9da813d17f6195434a828f09de50b44ff41fb800e009c4ad844d00b6584c9da813d17f6195437f8a27034e1c8416f80fb0452139c09581fb039a2b4498082130f621fc4afb8b4f141a007478f8ff321a20cfc01d877d20fd08a616f8007276a256c226805b027a069cb0980fb04522fea16fc0072d5e016e003802712b61134191805b0dfe289c16f922505550b7e013800712b61134191805b276a1bfc3da87450e2220dc5fd8695144e069c18e822ba30208ac27742ab88a611b44f4422ba4f61fac3ae405b80b608aa153d3831645084e4ad8213055615bc5d58e1c84270c749b0821283f7139cba391e70cfa0a9c38892250e0256ec2cc874513e20e5c3da93d306360b7c17b41a78dfe20dc142852a804f07ec9128375004e4ed400396390dfe289c41b812b034e0e3c615845708e6139c2ab84fd090e5abc3f89657177e2b3cb7995ae89fb4ed437f88370256069c61584e7099e48941c784732c721c841a0895b17f61a242dc8f011d1a3f5481c9025203640ac053851d00be151c27e88931122237c3dd84b70c8a18ec37645b9858e39b41778ea282571bfc41b8a27244a014429f84930b7650bc09589ff2d5e1fc438880fb235a2eec037817711b1109e9b08a908753109cb4941fb86ea001c37f8a27106e16e41d480070b720a0c2268375004e4ed437f883717f60b140fd8a2708e60ab434a84530d461dc43f888e7158916e60038375276a1bfc41b859d071e114c07d41fba76a1bfc41b8a270b720a0c0fd844d17f60c8c114c6550d2a0a3c11484ee8b734ed437f88370b3a0e3c229838c8b3b1bfc41b81ab02d614ae226869717f5148e10a80ec8a3f1c5c1e04503a6aa0ab2253d6af000d1266a17960d0629)) (q (ReplayFast.packedGroup 6 0x77e2f281b527fe4e7c3328fc6836b3b6c74583531d55053e04c849302e2469c0df840506360bec00c8c0103c5022e374808b0fb104063f4808b0db50266157814f0356026412580ff0202260c0939268813316340a781ab055e09c40ef818d038e05c404c8467099102661578271029e490c157827103be06340e3858d1066053c0d581b503be16341578271031a071c0a789b3035620cc04c93b506361a8418a88370d0d077e2c682af029e09c428d818b038e05c413881ab0b06077c04c858f0d0d146e157814f04e2490c28d41b58b42260c0da805104e24ed418d86a1085605ccba5451b829e06ac157883304e201442c680990c864ed418d86a102e6146c3434643838e061c321889715991326264919e8b1f119c939889716e9146e4d3939885b71dc428d414f8b1a053c0288127276a0b6c92d458d855e001a0a7c58d039a02640288ae508961dc43b68543029e16922c6c2af0b1a090c13893ac8b1b073422c831b03be0afe17d8018855f0abc15f80990b390afe9da82af0ce606ac0dc81bf00a2026434387410b56163439d83f9112e09c409382bf129619acb5295650b1d0afe02885ab0b1a09c409382bf1296048c8d086f7131119ce15781bf0927014492d42af855e11dc0d584928c0f19bc29441e3836e14dc0b884590ea6078c0ae89830622596a2e0ccd1062a0f2cac4457f817617ec46340f38c3e03ca1ffc9711306071a028c6f5000e0ffc09483ff0126014404680990afe4f3a2c4d3b5024515fe138816d01a219cc4ae801887ff01441ff816d04e20714252c57f0b8225521ffc93b00a301440df83ff035605bc25284a1092606dc13893b510290ffe23b8051094a12840b881bf02ca05bc0db827108b2119420e881507fd129602884a5037e06ac9e68492894b11dc02881bf02ca05bc0b88459094a10762328287083a26140a044a5a79a0ffe24981cd050a5c1a157c27102c304bc081831a82a305845f7405182a206ac13886f51c2a129402889f501b628ba0a8c2af02a20fec13886f5038a0ffc25280512c26465c06d858912e1129637a89ae87ff09c414289af00a202c44fa4151855e0fec1ff86f5094a09c40e2815524be583cb04815113e90abe23b86f50c0e128413892ff2456160c70a8405063611643d88753055e126237ccc710ade2ec2303c2710dea4bfc91585831c2a11dc20284590f621d4c4474589850603ea15fc093011a09c4093831b0296048c4c4858f0172193c15f850c8993026404982710b1226144c4884f0c0e078c8df86912302132237bc0b901f51636138858d120e262237ac0991802152a0efc1e303bd0826104929c8de725b42774509a40a14248df4419a3ce10621d7c3af2bfd1bc617b9167003d1bae4ad86eb0e82196c19193b508ee0c64b6e8ae28dd71bac3b2875f27f20f02375d2530dd606fc36385ae8ddb186c2d746eb8bee11dc0514111815a044211fc445047d12fe008801d097d1ba67478edf06a63aba36dcedd1d5a0d4c746437d9372269c1be46a194d2260a1a4c67d069116de340925f0cd60c52123c5b7143d002e123800a8bfb26d456d413d88c617f2083c10702790c4e34d83128cff0a1c33f469989422142333c3d90ccd185e13689d28c0f09c450c400b8472002a2bbc61713d915562bb89bc850324fc5b0418f8f361552051c1ed09420c8c36381ed2c3a063c48b81790502028c2a184e1245d0a0618e86c706ce07b4b0e818f02f212b448b860706460fbc23e93b508e6123427085fd062a0a048d6418f8d8e16941918607063a4ed420386990d2e0c2418686810cda212c2fe818e8d33181c20386c706ce0c8c23f831d12b61a643b9922112e9181e0f684a1000e0124303839b008e49749258a6f06460c7436386a109c25302303c00703da0c8c363973d0c0d1b1e30d81ec8c0f181cb0e46c389c24cb2300c6b70b8f171c25fc4bf0c01191e559948088db191c4f389be83ef2a5c2bc846c83eb19340fb81f51dc511b62368a968d431234286469988c6123427087b306f51a2600994ce8cb307f409a417582ea05a40164651aa0658620ddc1bb15c119367c190b503e63c621d4c145075119167f989b721750ea6ac383a9066d16d634b924526590d6e2da85710ade2ada0a6c33b0672053491c432b86b619141954313862657c2323c9e5137d191617982ed1e1d0d6e77e8fd305e23ffa105c20b2b8a0d6c1af8ffe841757141058ff28c7f12b4190463b94ae0cda317c07d2649007e00f89cf2bf23d9a1d7c467075e104a00fcf9f003e400228ec51d1782175c5784569932620aa1aad54f06a906ee2b481ba8c4f04344154623841e081c0ea4607898a1692300c1090ab91796602900a8b97299c81545c98bba177c5b545c7805a04242e345b98b4a0d9c2c745b3936a474a000c20d0001167620086868ad307d40fb8ee8899b1d7c3b2887886cf59b42d742d584c60b521aac4cd0ade45521a7c34f06ce0d54845434f9efe0d3c7cf418f8c9e48140c745578afa179a295c73f0ad114762ef85d315ed13f65518579183d11362268134821304244ed44d5a7720d92266d54f22ae3432253c08929560cfa249d60904e204bc50481c4891b1e2449a448794d646fa239c787101511b62b38a9c824332145998cb71572324c5f7825f02410cfe19f9664889b070c35c43f19d52) (q (ReplayFast.packedGroup 6 0x4ba093c169004a11dc0d5801704ea164a02ac3190db1005e02a8047009a09d4303801700260044002812d0e221c74093412d808e013402a8477025a130461d96090b9a04ec2ca808c82771304340412d808e013402a801104ea156ca1a4055809a011cb04805508c604b4343962d0e821cecb72815d112e1d8409e85b8825b011c02a84ee824f0864203408f800a0e1a012d6e3004a07b43d8812d004a50bc00288a9024e256c9fb93b515ca1a94b068975145e104c04a808f163605643888b4f01f6252c56b87f72c6e12c492d40cd88421962014c69d181e2c1c1ee8bf0804b4ed401280290d02583c1f44029804a256401293b500522b64b1689a7077d00a69da80290cfa001435186d906ca1b2c18b85f6814b11dc2fb4025800a22a401480a5276a04a42a18025019a17dc34a875106360bec00c813b291e0bec00c83c106fa1d1209dc78702a9033634a83170ea21ecc14883c10d7205640af40258252001445485430d2a4ed405280290532009409d80cd062e1b2c3d982e2819b00a409480051152150c14c80252b3651d409385f7019904ee00288a9025a049c26340cd863616dc33e8364817720dcb0740a5a76a02ec0a584530176052cb5783890356011c0968127027602ec14e814b025200144548029062e5abc05f8687011e00b405284cf0f7a0a3c1b883c502a6145c03b96130b6a1a0433683bf0a8613c428a812302fa0334156832b0c5211b2066c341022606a454a8aab06962a7c5ef8163035e1ff441882cd136e198c0668f3a835300144e882370682084435e88e311d21fec41788a306621eac31582af03520b2c1528b10846f00144e882ab02c502ee00285f7025a049c09d814b008e22a4094829d06360bec00c838d2c260924047802d017608dc95786ef062a041c4da80bd06d508de17d8019046e1a5c05e871706d70efc2a14237862a08dc1b5925e81770c6c17d8019008e00b400288a9025202ec30d85428493584c17d8019008e0a74096812702760014343959b295e1bfc12483150726108ca60438d86360bec00c814b2c261e543b4876302ab28441e0414b800a04b4093814b276a13d40aa87690ec6115417d8291078217dc00c836482ab0c6c4aa973c829700a400288a9025a049c09481ab02964ed409d878a829704a4002959b0d1218742964029824e4d842ae955925da19ac357838d012a023c0a581552c1e00a44fc802c805300a44dc4155824e157404a812d011e1e7c00288a915aa05544af414b824e04b4047809513361e7c3c88797000a17dc23b891f03560a743fc802d0276052c1cc86df13e2101a1c6c1272c5a15721c3cb13188a30dc4888c4a86e709a42d343658f6228443518a5a866331449a38c3883cf11240f343038cbe2ee4a9e42e7853a004c14d838705ce0a6c14e801329820dbc9be8245048608e43a9942f070e012400283172d0a0c242398ae312d21022173d4c1285e0c8c16ac61b09c10afe6378579155d0ae61d58398855f2f5c5f282d515f904e600281388557178463d421b8f4e086a05cc65709fe02e2153c1ab02e909ee34f82e6837742fc91b839e830f061c0dd8c6884e309c47768ade84e33e7c79781f32205086e3d58c8283c71dfcad341df83be2e3206bc0d70d49077e2b98b9681a318ec15c81db0eae034421641bb8ade31ba0dac26d0369061e2b68186836b073410e41878ae631da028c3ad00a2048a05cc0b9030e2ebc21a8bb6830f10f42218ce882c70014153414f8b8619dc36a871e8203061c0b140f391160c52073c81d05550346a7380e70caa0ae204cd3b50826026205ccc61172210dc62d40998ed21d8c3ca83110899024e1ed83c9189d02360d5897515c5021619581bb01122e1202cc3110fd9014605c8423115a2dd2002c0510252001407980510372024c046800502da09c40948127276a03440918955057e261a028c00502da163490084a50391001604c8129000a57ec0aa91c5013200140c5827108ce0dcc092831b00a205bc0b28983138a0ad48e0868080a70fd493192f30f0e1b5c510848080a3062c0e24005813204a40038051010a053c028808509de016400281ab276a09c404c81b706e6260c261816f102a04940b8866f1876101439d87430c3606ac2d2848d00a5016604c812504e2014404293b509de19bc61d894b000a06ac9d281c50de60164080814f8802494a080c31b2d4a4604b8e8b80810b021400281ab036e09c404c93b506e604940b78165112e2b644e2865e81171d4c493408584e2071404c800503562b9402cc0db01c225c2002c0990252001c23b8099092605c48d38271036e0dcc0b2816f08b21074002853726aa5c1a002c49302de05c40b2805108b210742068271013206dc8d388150d461d8c3b6851706e6086cb8a944d037e0f14218819b02261e640a784cf2602494c18d815d22d21c8417d86a70032260c4f880590d8a022c08081b5000a1214479808503be24e47488e811cfe3a2413d8661241a0d9434788390c95077e2fa86291dbd021674685f51db9001618183f1071a0d9447688f1109a1f4c19880050c52021476641b5879a23cc76d85f51d15040608081e311e61ba431486da8203179447981b48117022c5fc896117d9022e08981df03c6040431486e901164e7c330905c8203040433286612071078e3f486290fb1) (ReplayFast.packedGroup 6 0x1ed4200827308c609343808171020227641c888af117d05060a08b8d02aa06ea0a3c88723ae04220a0cb7902be2ba4061800515322e5c1338155134a051c5c88b932d9e5bbc5c396ed1705030e0af8ae900ee05040e480c3172600140aa814717321004191414181862e4c0af8ae9012a05c40b2816f170a052c1e281bd02aa051c5cc83f908022de45c38b8b121a4a7c304886d10ae04fcac9938b17062e241518469095a0c543e78141084a23220aac15f15d200140aa41478baa06a2061cb9701862e640a38b8d02be2ba403b8005153207143cd871d170e07549d281df172215ac10884ab2a7e226c4708a748423051c5c680c31732071438e8b8703aa057c5748077274a5a3c2cc84ee83bf057c574816f02ca063404a897b097604342e389f70abe0b7c42741d58f4a057c574818d000a2a6411e827317160f4c132886f03aa4ba45c841d591ca057c57480052df62a620e2c147171a057c574818d00ee001454c91f323a62e44255953f114a21cc0ea81c5039209cc1e28265171507560af8ae923a612ac0028a99028e2e340c691f3172254fc4528873245a030c5cc807702e216645c281d504e62e2c1ef826483ab001437591ec8187051c0618b8c828f057c5748005028e2a620ddc5dd0351030e0af8ae92e2e1c4404a897b0f62196c0618307026a2e141138b8708c611945c58b89086611641938de483532e5c0af8ae9000a2a6413381ba82bf057c0ef81a904c62e5c0ddd3372ba5057e04a81bb1732057c5c981d502aa4db4b5941d583762e645bc83ed0f4e06a41318639119e23e45cb87330efe57020afcb7907da098c5f08b7907da1e9c04a8155172e159c0af41bb83522de404a897b0f62196c18393b5170e05fc1ea815d172e001c3d58077004a055499241af8e76001a0d4c09512f617842eb85df17322e4c5c687b10cb61c440b4d3b50269057e3188b9109565cba04ac095172d056625591e6828f02045bc409582d202545cc8147171a1a9c3cb95a911d2228c0d48a9902b22ba40ea856502be54fa0acc1a9153205a404a8b990d4e051c5c695a911d21f9c03f825f0aaa47ac07a8158835302545cc81690d4e001457481a9171609841f59688835306a40b4809517321a9c0a38b8d2b52238c47c87a5000a2ba4ae18b870bc620bc3fd8b7901060fb416682cb0bb206bc1518b9306d231ac5c241a982d202545cc86a7028e2e34ad488e311f2001457485e3096a2de20b4c14703bd02560a381df172e1e5c9cc809515d2001454c82670d4e0f1420096891715057e5c984ab23a5051e5cb814702be05a45c88005153215ac0dd41479732057c5cb8005153205a45c8856b028d05a63cb8ac30491057e04a8ae8828f02545748005153203dc5cb87ab0d4e25ec0af8609028e19ac36088e91146153c27885ad1315057e04a8ae9000a2a64353945a828f2e5404a8ae9000a1e5c3059399171e03f625086ea812b051c5cc8b9701fa2a642bc815f012903f607e81a882bf25ec11b815f1726177c4ca8b8c812b2e5c5cc826312f606a404a8a99046e2e4c0b48b8f0942084435a86b113721bac41b421197321e7c3c8879712f6589c2454147972e098c35395c9171a025454c85790376084204ac2630d4e1e5c4bd80fd172e2e645bc85e107da0a341478b91097657040a38b8f2ab202544b791f2851f1eac2b392bd14e90a365c982492d622f82124cb930d4e151435b8b97170611843d58249028e15e45c78a99000a041457480fd17322de438383ed2dee24bc31888fd11ee12ac45a88172cfa4c2c2f48b9484932e5c12487070baa084454c800515d256644678b7911f20fb43994249973246dc54c800501fa2ba211bc5d702bd08460ea8b910d6e2e0c5cb87a5243e56620eacae917221adc5c18b970f4a1a9c3cb82672b922e345618b930baa487c9e241bb81ee06ec2f081d515d106ee9e288d111ca1e9c0dd41d58f4e1a9c3cb85d51726474c2558551113623840ddc6a70d7e2e5a0d4cb970f561a9c5c681df0f96248207ecb970f3e25ec07e8567028e2e445c786b70d661abc25089b9004a4c0407896130dda186c09c854281fb2e5c3d582630d4e03f45c985d725a903f60128b9702d22e3c3538007078a38e49808b9109565a244858b8b01fa0c5c5c141698f561a9c3cb89cb172a1b04959878482bf098c35385792b8105665c186b71721025635b8b83000a2ba45cb809512222e3204ac0e1020a025409782752d49055654c8579172d052e03b8006828f15bc5cb41438af6467a047c15f002e09d42318005011e14b40a5845c811f049c0478005002e05ec0a1846304ea117408281470d124634a4f408f802e09d42318005024e05ec22e86892996050c081920b2866023c23681550c52140a047c005002e049c0bd814708c609d422e8103299605640af920b1446023c2a185a305ed057e2318a2e80e305dc0b4812908ee06ac13a815f00e2280a0afc169062e09d423181d500ca01a40ed96e502bd05a600b8477035605a413a81a901b2164a0d4c01708ee06ac0b4898504ea118c4b78a2d0245057e0028691080d05660c885d1080d055619581bb0d124d520a5c4a1002e06ac4c28147020a03fc12289470ebe169209dc5e104c612bc0d6412d851a5b82038c005002e165413a919f080e51b4961974702f626140388a31004a))))) (q (q (q (ReplayFast.packedGroup 6 0x35a053c57317d1027ea4c8d1080bb265c7a74037808a04a4b92400380ba000c8e68eee80070174024800700ba0a6c14e8013009239ec7dc8117013e0a541898fab006e0f14a27836f22fa0a3c0018f75081e029c17882cd0f810a5602e8049069a39ea04fc3131f56145c29086a50d2a3ed202ec09f1ed2001c73d83131f563ee414a86651b3a0ab47b78a2f00ba0b0c28b957302261bac27e43139b3a027c73d8345099e139c7dc8faf00be0dac1b682ad055e3dbc77781172cde1f343dc831286db027c003436b813e001c04f8e7b244a3da416182ad1edd0d1604f8e7b1f723efc27192251ed20d14341962d0cde13f41b4c1130a910d367df84e31f710d1604f8e7b058629147b742bb815200c408b80412b390ab615d925f0ce20ab215dc3110ce20bec00c8d9d00a90ab615682ba861f019c04e429589be027c73d412382ba001a057c067061e541c9d58273024626ac057409f813e01247b4409f813e00945b8831c813f09c47d5866500863ee4abb8faf09a2027c7da85190a8e126c43b87b9110653249f78f6f2e423dd204fc2711f563ee404f8527068a02cc777409f84e23eac7dc95771f5e13440218665093622044118877104a00946ce91e10d2a3bbc04f8f6f06963e4c160943d052a0bec98e8f748697009437593de813f19c404f925e868b145c2884271804a09c2198c34500050c4e267963909ce3ed4a648fae850f3c7c0f98f8a8083220c3dc805f0a8e010425b406d99a20f2c03685c084f74864003425183260eea05ac0b5062609ec0ae41afa2c218420a7c477000d03c60a7802501e212843d89252829f03c43c6814e81e34ed4078814f804a28bc00340f1804a4c0407880e1004a053c07286a309420b8c002866f0b4a0cb432f9613026b4ed41b640f1804a053c0728135050e1a8c25082e3039a150c12893010b4a19bcaff89750cbe1dcc1b680f12c260c5c18683bc829f04d414384a105c60094329801903560bec198854304a203c625082e3004a4c042d280f10f2a06bc0a7433183560b8c012800501c61a64003428789420b8c0128331050e19749c3834b0486582429c88ab0b710d2e32989370d010cc635184a105c600944c087170a3e0f0c198867d075e1692198c025256904d647d81350caa16ec1418025057a4c02196d6450dd904d614188fb276a262c09a8025035e497a171c2df276a186c51742df804a001a16ec27509010a061fb91e705010b6601d82ef27e10b3631e82d885731284a1742ab800a4fdc29d8517050206a214bc8e10d75098635485670659075e22a861f0f6609bc0bb870308a259dc0eb91cd057106863da83f7189903a6011801305ba1432061c4270639021e1e28006807f198c01a835f058e0a5a001c03f0226000c0d09096807f00fc130909a8007030c7f582ab2086428c0018eb109be1994abe403f8556410c0018eb100ba030c7f582c3006a00fc85184d901d2425c85582cd05be021a166c03f01d2425c85580031d62428c26c80c31fd600d41559043059a421499c82df8f9a1ee45198599214d0b360018eb12146045c78b8df7055f14fc51740e980063ac485184d90556410c0618feb007e03a44a1955f022e21dc78b87b9292653242a291e1213d0986155904300063ac402e80c31fd60b0c01f90a31bee068484b866509be03a4ab98fc1101e045c1a0819b1e2e0abc1a186eb1801068601f90a32156167c31490ac800700fc01280470342425c27680032c5a4d0a0d0c03f008e009485182ab2086030c7f58df701d20684aaf88770f7209841608203210a42ac84d81bf00665324a4991bd146617dc925806300ca427c2a285b1214e11f42bf812284c300fc01280e901863fac0d0955f10ee209402382ab2086080c84d97232879080e01284eb22a5068685184dd215503a685185250a32149c856909f01d23c5a01fc03f04063ac40d0909709ce3002101d6e3007d0686155904301863fac7c090a309be0d340d090aa807f426c01f909704c2426c2a58eb121461364155904300c23e0485589bb0f9a1ee4a649493213e1514298820284c30aac82180c31fd60b0c2a58eb0807f030c7f58f81007e428c15590430cca134424e888110460b3484282df0586098475842df807e199424e8877104a50f49f982fb12aa15f2166c2c12a150aae33882ab06220a0c6fb82cd00ab015434042cd82963ac495780250ce21a0419188fb124904e609c8650855f085409c8e86855b0fdc18d42ab8ce20aec34088fb124a0c6a04fc283063a0c4436c409d813a001404f40c381860a9e024800681870a6c1bf908f239a3c5c06182f1053a4184151c013051d030e14d837f211e0e147c091cd1e2e07c41308eb11bee030cb0b8a2e851f0b9c9aa428d8d9a29ba138d7270a950986130802527bd099601280a084c3009427686ea849301bc8d64237998254dc55d421d80fe2a92108c22303b20a9a0efc6190ea21ecc22a877283530ab40d441d580a216d20e2c463000a005c22e41bb888210fc04a40f3848a076c07941a9844a09c404a415f848609bc23180a502be0874094849482bf0194125824304de118c1db80710481055606282f882830014191409582be2ba40028323012a057c5748141173205545c291af0802001454c8b79060252142258711170e2e245c983c9172e0eccac94155a35e) (ReplayFast.packedGroup 6 0xafa049ca6103f6097c07c809317b20f1c5eb425f97aa310c53081fb079e03e461f41b1a1b23fe41a9908280b3016420441838a0e26d20b3c273274904c63b286a3068a197a064c0c90129048e08282a32e69021e01280868153048c33a84be80ff5304195407980fe097c46788d10ff61f940d88235026100c6384845f0af2099c3d286a9266229d44d2953722f200c447188e900f2215c47c88a303061cb453d86e50dc602a42f5868d05521f0c1d2874a81c709b401280e302c1017e15a8074805b09b40b389d500be0e2401643bd81060f845b643bb887629921dbc14f15ad07ce78281f320750ece0e8841683ab4ed40ea43afa76a1cba155d3b505550eae9da9546851b4ed41464329a76a0ca21cfd3b50c450abe9da82ae84774ed411d4249a76a0922066d3b501990e669da8bf681a34ed40684059a76a0162104d3b504110e569da8a7c87274ed41e04391a76a1332000d3b5000105ae9da816a871b4ed45ba438ba76a2dda1c4d3b514ad0e1e9da86e685474ed41514385a76a2a0a1bfd3b5169d0dee9da8bfa86f34ed43ca4371a76a24521b7d3b50fdd0db69da873886d74ed436c406fa76a01ba123d3b5048d0da69da84f480134ed40044363a76a284a1a6d3b5092d0d2e9da8494868b4ed4247432fa76a122a196d3b509110c669da841286274ed41df4309a76a0e42177d3b506c50b669da8318858b4ed44274291a76a0a4212ad3b504a909069da824082bb4ed40ae42bd86225b1a15dc02524b908a62bc968683c7550c15e41a9a5f21614462419fa52e0e2c07f84808263097c9944127800a0c72091d57f2d4e5cba070d3b5024502d612b95d080a3014407080510d360c34a7380b481c34ed43a1837102ba1d4c114405186e2049c07093b500a21ef4185412788fa06f420540b5a76a0dc418d80b5024e0c72070ca5122cd036eae4857303c502be1928e5681571ffc349409d8b92343a025c04b013901ce25e856880bf0e6407f839480ab0afc2b98ab680834ed40d440039f364ed400181ab00aa3b948e68f5f0082009401b804506965b8c18e832322fe3e0c54882c11eda19c4057405580aa01060018041000d01560018049004a3d7c1a596e3063a3e0c9b08a910c8e0b04177828b1eda3dcc1628abc80074ed41388e770156139c7cb805f00e648947af8f9f01c23b9406d8003280a3e0c7cd81ab2c7228bc7cc8bff0a76123415d80550ce2136a070d3b501563e6c27382711cee06ac157853f1f0607242dd9639033e221470e40dba76a02ac7cd84e71f2e01cc1388e77244a0304b1c875f1f322ffc15d84db000e1c5443c40ab84e239dc522922509b64f347728073180258b47cd8369092101ce13884cf1cee30047cb84d91f3501069da804115ca133437640419f2a133c37580b9004a3dcc73b80731f2e0c2414080db1ebe3e64aaf80ab10ee01047cd40dba76a0c2437580251cee044c2678f9505023d7c4a18f6d0e2a23ec51784cd0a6a1dca039c309276a28bc03982811ebd01ce9da8f95099e1bac01280731cee02e47b981131286557c7b688771102220c3ee82d91dca150429c8fa11f3213e47ce86d1001101ce73b80b91ee6044c0d580030cc20a0447a8f5f10ee22044a1884d0fba3db416c807322d247f4772839d1eee15f406d80e10d9204c419743099f2a0c247cc85191f350c2628b91d4860711dc79542c38832121a158c1090ab10aae2fb847d092d0a0607f829a81031b3c04080831525096e12d9418835346c4094828c826304c401641a38bb60ac204dc0250135053619180050bed04f623e855b010903fe07f8049244a0a2207fc37f07fa0fcc0d1926d2c2603ea04ec06909d20272042c463145e145c181847703560c5c13a8463004a1b2c02a812f099a19b407f83bf027a0a6416184770356118c18b86cb00aa19bc18180252c1219b42e7922504ea04bc1df91590c9e133405c8005011e06a41558085050219f40a68556860700142318a2f055e13342a080e301c20cb4161c3fd05850bc629c91d485cf566446788f90bc21e9c99f87091bbe4dca16ed1f510aa456a093c275024e0712165c08f05b90a961ea82a505950aee02f82ba80a709cc029400b848a002a172c025103d041e358810682734ed409c4001809a000215ec28305790b361a084a6855b119421442a384da206a115d3b504550a7601280e4851f1d4c30f844f11910a1603e906b26c907762b78561179d07561bc829106c902e601280b883470a8c14e40b9a7920ab400381d52c260b3434b942f0a2e0a141788a0f14260a3c36c89a702ba1ec444b8c01148a2a0c3a983032e5e0b94445922f05ce4e8c05c960925e102e600296570b7202e456881a30a3a07742218a3f0c52226205cc0b9209e1a2c26b8c1a85e30ab416142cd829e0c6ca178697029e07549e48005050a0c34003879514fa269c20441d5a79200140ea814f059a0c34003840308161c4c3ca42cd83aa053c18d41d5859a0c5c0ea8007000a100a166c697185250bc156831b04ea5a1436141d5a7921a5c18582cd14fe09d418b81d4859b50bc142880113020c6c9e480050d2e0a1418683090a3e0f0c20587b10fe21d4ca60802306f50b0e078868683eb5bfcb6641f183ea193479181f11f210ab634b828527921d7c3b2829103110a569da8a2e851f19f42ff41178b76)) (q (ReplayFast.packedGroup 6 0x7442188b35163a2c1c14581ff03f2182414d8ef3034e0d8437e81f280632d340e88431166a2c74583828b16560b4417a8843107a20248fa885f0062296420a822d16c607e417583471f9a0a8478442bf80ba1baa130cb6916c609845a9405d80ba00940c7405d92b64fdc4ba96390d4a4894a17831d0646460404c8107093203ac12282bf17ba2d74195877108aa181442e805c857f0c8cb1c831d2302026491282bf08ee14ac1389530857f0c7419196392302026424c823d0d4a0b649214221804602c428640c986461ecc22a82b508e61234b27822101920c52021c025064500f60ee80ee807700f4021803b1e6d0ae633e895b0dd60d9201ec03d20150a463d88a1102d106c64ad84bf013609fc3134031a3ea217c018414b829606c2141c5df0aea01e4adb427d990609f4625427b80aa5bbc323424f85721baa05ac15702fe1c2419392cf016904f60e8924c821b1d040444085800a099409e962d010a0bc417f408d821a1f5a039d243047a24cc3d9895b038601cc04c831d09321a8c30d80690cfa196c1be808c80e7070c921823d12b60c7435b882b23aa1a549b0837b14a201ca0e1d243047a070cb168c010ab9070e921823d12665cf40b5895b01321ecc18e800704f6126453782710d46186c14c87510ee60a444dc839282d70094042800681331ecc14182c5062e021413a82a52e7a1d8c04c824f03860afc0b5880125be5cc2162c0e90ce20b14351818e858b0c74188828306d61a02152c08514fd09fe194898284ef471418792f28477024404b862481930c64185823b29820c343928588818f031c064420f8d8e1d9c3b082910ee206ac3b5883714ba0c1c34b800724920094191831d0772490a0a5c3c503ba5c62061c14b1d6e030c13890bc818743340a58eb72dc6430c26880491fee199402180250646030c074831d20924d84323852b0516145c55e849b10ee1ee4a6490c70a72114c4f14207840e083c2c4421d96a62da45498d1516c502063678081043a2c1a108c26b02da4e920fbd7092e1507c6094834a809f013c29541ef87320e32098c75f0eca0bbc09841e196b6102a0eec35f0661063e14a8006830b09c400340f7ae0a20b41524037800e00dc0748f6b27a25b8c7c2942f23aa3e1c7b88f890f263e2a01bc0e91ed601247ae8517004a09c4b718f85063a0c8c7c3866500860bec7c5936109a2126c43b87b9104a5324a1e8f89006e14d4b9e864703ee0a2c0f88453157903a601292af25da497c47d8311186a0c1a070c6c9008628f2036c0a72a310046074806d00220f14b9e831b06460bec01280190cb6583407040e995ca01b61e2973d06460f14b9e80e2802300441e28c12802301b41e2973d056a004422b827e8023187cb9e8473019a004400d8277134503361369353035628c4108822480db0f14b9e890080d30ad405140398dfa03c2018c1d105a20c12013c027178e01a42ea8069179600c40138bc70e0e1ccc47e88d300720e9454d4039979600c40348027178e1c1c390873311fa22d4469800515e65754255959903ba5b4cb974031807200c45d4403980d20f5c5be403180622ed4034803915e62df41f18ba102e20aca01cc1e100d100c60f78068804f009c01c8068804f01a40368a9b004e2ed40c78af307d6178447f8bca804f01b454d80690e4226344c88bcb019a2bcc0c6802704e62df48e291ed17520f141fd91d917422e6c0188bc50976043c8bf968f058a10ac2fd87bd0a2503365e5806d153601a40ce8b7c80db2df403681dd26da1a9c034800515e6098c5e583ed019a5b045da40cd820a4bac25d802504ea156c96684ee80db01a45e5800515e61c840369599119e23e45be83532b5101b60028af300d223a4469959880d30a545e5806915e601b45d480cd176a0f443f0887111a603a4b7582df153503a60348af3179a175c2658bc681cf26549bc40cd979a033401283b6819b2f343da806915e62a6c06685d7178e1bf450040cd979615e40348af300da2ea40bf87ab16fa0f54317406da90a2f32034c1411796001454d857904ce1eac5e6898f00d203345e3806d178a03dc35480f9000e2ea403b80970122117c0c2870b23d6271c3ef860911361f1c40b8a7b0e8e17b427887a1179101b60348bcd000a263c18e82730f6a043c35b80f9000e025c048837100da1e3c1b780e901cd01b63da868509d60bbc5444069979a46bc13987b516fa001454d826717961eac5de96bd09662e6c5e2936100da1c4403443a58baa5baa1a9c77f179a0fb42f0873283c30fb45be418f80422ed2013c027019b09cc0c684012e76292a013cbcd04e62df40028a9b0122025c03b895b04ce2f2c4d28bc509765b3c0138ba923b22e6c087917f07960b140f094288043001401040bd92b617f433785b280db460403680bd019a48bc20f818e856709cc0c5951684bf001420584030e260de2118c669056508be39081130d021a1c336866b04be0de40514069800a256c0c691ed245a071c034822f001d04d6b438c648223169409a85b880d701ac088419d8af2099c3d3807d0bc20fb4ae0936526a21e0411a823103390036006831c83bb07745434345800e009418e4287850e433a15fc1c323c50ade047848080b303ec02c831a856b1bf412f42a988060adc07d425f8ebe1d941c941fb8ea653ea02ac0550aea) (q (ReplayFast.packedGroup 6 0x485a01ec0ef007a5652028c7b508020d22026c005037a06dc11540358af645aa000c0010646000410a821702ee06ac102816d009a4e8c06680d9048e25cc2014001842a06ac03780ad00020134106821726a62614084820502da07c40bb803500a2179c3ce84ee80a308540d5806f015a0004026820d042e4d4c4c289b102ee473415a805101d60bdc20c85090b49014601a8215035601bc0568001009a083410b9353130a05dc8e682b5040a05b40f8805100d618a41694051880e59048f384ef09420d4201ac2150356085c03780ad000205dc8e682b5006a0cfc02882c3055e1692035cd7f016100d610a81ab009a083410b935300de26144d8810900d602b40008177239a092c15a820502da07c40598d7f2dca00d4157842f09de1f2201ac0352d1a166427781508167101c099839d23ce538401a914d20563b5c82c968d225a15ec33181f706b24d8c444406f856a0834102816d03e205dc10a81ab009a16240378407032e25cc1d883b503260eb430b80dd239a02cc19f896b006a166414440b3a39a094c1a882f680df0abc03740b180a20ea2037c215241635fc10682050b120ad40b681f1042e4d4c0bb81ab009a1694113806f01b2037405980b1033220ec2e28585049213bc24182b106aa58b419f80db15722ccc6498cb1063e321403e80f680df08543da920b1afe08341028589056a05b40f8821726a605dc0d5804d02ea00044b7806f09de120c39d811703fa072c0f38110822f0214b1685a5044e15742868ac9067e048201ad68d20563b5c8a69145006a4f52018c0310629045627981d3022a29e42f98779118222842a641158eea1decb0193c681bf10ec09e4075832a01d206dc0130441035e14082a6818304a4146400b809a002a05fc0ff017d016e378805a815f06e40af409f84ea071204ec9190c01023e012807306450206572862d0c121d443818069011e0014b098967109200945af808100da15cc2b1895b01ca0d8c5e18d2108864e24b748d3510e2161440486032862073c05740818ea218245728703011e0014b09896716be01a4424862901021c844b283eb253e21b43fd88b3013a1e1c0d4809f2616116c2bd8a14815f073406085332bba07e204ec0050e061dcc1ca84090185023e3a8895b15921efc4c9835c8103584c4b3896506c6348203fc23b053d01a63a8861513d100c618682e90e9e05a2016c1f70cf62fba014c02d16b22c740188b5316d215cc01480270886275cb43860d013a24745b3805d8e22272a014c03106e600b45ac807f16a62da400880db19e22dac48e87b1140206443568028805b017458e8b6900622d4c0168a93164a01a4109802708860314114821d2dde34ba016c05d163a00c45a9802d004e110c0408d2f015e0982040c05d16d600b40138b1d00622d4c5b492d110e2234c221837309ee3374b438b670c1238740408811011e2d94057d60d26d9023e58e803116a600b4013844300ba2dac383847081031d4458e803116a62da4016802725a221b4459805d16d601fc4b1961319724db425f972f0a162d9425582190b7a15ec2d44031960e020423e808f16d61fdc018408f80622da43d2808107de2d14047831716561aac16e8296810301fc040845300610206b9e802704ba2da43d587b314fe2a4c0578b6b00ba28045ac8081123a5af425984e516565c045b140af94fe023e1178a9280d301740478b5308aa01a2047c01115262da402e8b6b0f4a11ac8e588ff10d234bc42f8fd916ce01a42188457089e2cd45a6928d238602bc5a2402d805a01fe3818030805b00b45a981d7006100b602e8b6b12c600c422b961300fe09b401281050ab612fc06f80d9135600b203fcb6916c624b4583405d811e017403f8b4c811f023c06b8a0f0061035e5a9808f004e258c58e84430b76035c130408f8dfa2c94549807f169a01740138b690f56023c2258b1d16a6277403b82bf000d023e549807f169a1d4c5b4811515c501763a9844f0dfa34e457180b900ba1bac107407f92c601fc30f865b1192115c018407f8dfa009c20689630cb6017458e85bb087a023c46485af065e01fc1c081790f2e27a400381b104c101fe03f8458811f2c745b4860905c622ec549407f80ba1dc492d85a506ce05ec2628007002e0afa018cb35163a2c1c145803100521ecc08b81610536055403f8027088a3bd406282cb152501fe137973d0f662c7411292370446023c0cf81d9164a01fa0b0c029163a2cd40188609052a1ecc5b4953914fe009c54984451175045e0188029052a045a0aac225047e009a08bc7b32a7229fc076402980622cd458e8b0705162d4c191831b005210fc0b5840b08061c4c3d885f7163a2cd45a9843f160e0a2c0aa8027022e09b437e8e1d02c249bc35b91812e3a0e2a0b5c29b1fd9055658e8b3516a610fc5b487ad005211bc4388867160e0a2c08b8e1d0d6e46040f084f10e8e1d444848b66822f0a6c7ff4031853610c45b4803116a61eb4014846f10d620fc59a8b1d160e045c06082f8822f10c4018802906362cd458e8b070516045c205894d0e260de435b8260822f0c8c58e80b9041e419c7fc8629018500c658e896308aa009c01880c51526045c0b5403188aa009c225847708622cd458e8b0700620c5c54981a7100e21040aa41a788aa009c225847700620c5c56380ed169a) (ReplayFast.packedGroup 6 0x50c2025c17102da00140a98c4b18ca06ec04a92e310e2202467a8c81000631f44ad804b0c1e31dc02b81350ba6175463785771905015e02a897d0c8d012e63280930041000e0018b2300ba012c0b680950e6a16642cf816502e2168c9169717233e0cec62580571906315403884730296017c23b8c648097000c591805b00062c8c02e818d012a01c40358c6504e6059c91e81c7244a012c625968f083211dc2c88597133901ae04a8003164601c40028ab704b21ebc01083c5039201dc0358c7706b627041ba407180062c8c4ad860f0c1a31dc64081832be5017e1e9802080bb000c591805d00b7187c02d405d80ba000c5918005156e025402f86150c36320463b835b015a074c0388711043658cc9e3815311a21f941ba80770392059c1e2807e80e302540018b23000a2adc02f861b015a03b41ad8c770c2a320402e8267031a173c255811518f22b0c6378f4d0bba320c180832280bf017c035c00316461a8c05e405f812a01740018b23000a2adc1ad80ed015a3d3a02ec0031646256c304805b012a183c3068c77190257cc28395a10e32062202dc18d000a05b413581270422071c0a683f523420322005c3d717c5000e005800304f60c72005c003156e002c64182632b3223443f28be307da0a12007c3ed17c5000e001805b18ca003c02d8c650016000c4ad802500be0c5c035805d020a048c054807480d7315464182e717c50176012800312b6017202fc02500b631940058c830006256c0cb80712b32232c44d808700d631e40418c3d0206017c1514087804a0c5c61e80832e6a31e2041c159262901c6001895b004a065c02e806b804a54ec42284bb09f60eaa02dc19b00162744641800308d65ba42c0886d11f2016c17e8c550e3a065c07191f30df1017607286f880b7002c2358003033627446328c6f010e00ac02e814d0185003e042973c8017002c001800f18ca016c5f1405d814e54ec0c3405b8f5e31bc2ef808307ce240c2cd80210056054c55b8609030e009410f400f98de177cb7e8c4b2e7a115437e828107ee225c02d400b8006066c4ad8be301ae002cb7e8c4b0162017403584eb14de479cb72974708320c7403280af001e09ec4fd406b80ba000c00596fd1896035c0cd800707ee253418e827b0e825bf419f806b02190176001800b2dfa312c13780d703360094003874107ee01c44a683170afa06d409280d080170c8c01280e3031d000e04a80031896002c3d886ff00ba31941fe8a0080bb312c37f87b100ba280464083c50c1a0082005cc830016000c6258095043602d462a80b31196235c45e88732dd23194199806918ba32040e887490c1a050c2f840b38bc213dc05940b587b2178412b89cb0186320407f860d09ee00844678c6508a6199a005c09503361c743888c5519060f640058c6504b621b447c89d101a5002e38e8c550e221e3c3c38003189602542298c8304ae086c2f0870313d201f430480ff0259000e04a81570006031c00580b50f66066c4ad80d913a2177c63780250cb6053c06640d9939632043d9895b0186021406c865b08ee033206cc60d1906086c09d95b502fa10c48f982a4816b055c12b819b0e3a1c4462a8c83043627440bf95ed016a04ec37081a518b9002e06380030f660d0404a819b156e002c218843b18ba1d4c066821b13a20a0c63780c301b21e5c38e824f0559036655b80c700061ecc04a800b086210ec62e8753019a086c1418c6f1906055c4ad89cb1902183409d817d24aa161c1d740cd8e221bf4571961102d1031e1f08be280172adc0ab83410336002c0638c8100ba16148cf827c818f183421c821b0e224e6423b90fb018e186c63b400b956e256c1ad827b0c8e015461e897d01ea3204b67860d03a624f462a4003812a055c1a0819b18ca0f740dd80210c12183c3068c7719021d4429e805d0b0a116464186032862000cac08239048a002c2808369025e191a03fcc65004352f403f8c7d0bae0084591407fa97a256c03f8c8313a21774002818d18de243432384bb028e4ba203fd4bd00fe31bc2ef8b23000a0154486407f84d21ebc235895b08ea2434438880901ce191c37c800502c60094072807f000e02540dd834108061924059ca29190101fe62594bd1646177c63789d112b60e1a03ec20f0ee501ee63281bb1896195c218807b00fa576c62a83cf17c501f61e2895b048601f403f8b2280fb0fac03e407b98ca31bc03d824302822c8c9c4807d87a2320c46d8c5480f73194aed8c5507a20f4c5918553190501be08986150c3632041ad8c7723a2319403784312a66218c059406f8226186c1ad8c7723a2319413386090ae2033421d8c5d00de46bc591820f07ee2f8c62a807d02fe0dd43f1820080df15c413386090682320c10d83a10c6e2c8c46788d1113a1f945f18c55023a047c384807b046608d403740cd8ae2099c063821b0c6e4c446e640c7a35e2f8c591807d023502ce3b7844b18ba07446e687750436037c0d08c5481630f8c1e483e11906315407c8b22815b031c0628c7680df01f403b81130c12186c30f80ed00de02b457c8007080207b2056c8f910ae01dc0568b23238a001c62a83c508020e9c641821b064e1cb490b918e815b1114181800680df23e442b807d00ee330459d8ba51896001c8e283c50802326c1d381330f4e1cb48c78dcd087a)))) (q (q (ReplayFast.packedGroup 6 0xce00e93d1006602fc00f8686806700941918025007200cc00e820327a2035c1cd839708f611e41c4803d0566479c19a85f9069900f61cd8447072e02ec1844033848a08f43eb834c803b00e4101802500ee47a400e803d008a4d84190847708fa00cc0448cc11576321c3558046806706fc019887b048213ec3204045a3d24f440128cbb008a06fc019887b04120aac05281db0b4a46fc19f4045997647a401294bb011100f600e93d1004a00f400f80a0807b00748f4803904064f4401281bf038216bc2d58609046e3dec0448b3d08360e8c161822708ee18fc0f7401da3d200e4101802512b64f44022803d0a5e082c20c8b3d001e007413f804b240a53a2025c67f234a1e842ca81e4808b256c03b8cc1157601144948cbb26c202342ae8c870d4e011e07a92ac808b1eac5f880770052026c0ce806500ce04ccb728923197a32541ea891a803b02440338065003a47a401c8203004a225c3438265023220dc4919343067600f46608abb195e32f49608cba807300e402393d124b6023a01cc045008e0f1457293d1004a007c10783232e7a0a1c013403586aa13ac027402b81d24162011d0590582035c815402181824c1200fc00b0dd500460038091012e03e44ad92af002220dc00f40118cfa001c07c92af12b6004408389b8802319f400380f9255e024404b895b137200443ae401f8a1a0c540118011847a0ffa007c04701360e7c43d400b856a03c2001c01103d601440078ab7015a31dc0058b23000631f40f580ed0bae15c47a6400f803e0f1400881eb00a231dc307804b004a0edc0058b23001e320a00fc01100a231dc307800318fa002c591801f19061c1c497401f803e312c381801103d6014463b860f0096114c3d9800318fa002c59185d704ae256c50783fd156e0d6c03e86330cb601e4637401f802207ac0288c770c1e012c0018c7d00162c8c2eb81810682055c09d929b19060d6c37c86fd04ea0094082855b000e027c150814f003d00460288c77012a0044641802118ca09bcb7e8c4b0dfa077cb9e845519020fdc305861f051e4d4c14d833705a500860058add0022320c028800b1646000c63e85d700562b9401c835a802302540018c7d0e0e014463b800b164600440108c6513be3204305892e8043002c008805118ee2c8c0018c7d2dd20084436860b1166320401a930a80a301440058b23001e015c6328055190201443d3800318fa1c1c0058b2304c6256c3188c0b125e2f8403b84d90c1a31bc04a84a12e7a0394375405780a21e9c0058b23000631f41f596e910da23e4b7b405580a21e9c0018c7d00162c8c2eb826313be01a404a8c4b02ae0f948c940519906014402a8c5d0896022a02acc8300a2015402b8c4a80ab320c02a8095000631f40058b230bae098c0c0815700b61fec06381ac80b7320c02a80950876002c591815700b61dd4028880510c233d406f83b31902315419287511249016e6418055012a000c63e800b1646175c4ad805b189601743068c810ea215dc1488c6f00be1fec467892100da1efc4c9405f80162c8c0018c7d0bae0ef45f1405d84c618d48f883ba80b7320c0288057941e114c1fe807280ab015402896fd18961ed4005800318fa004431086fd2e7a277c0fd83f7190231749ad8c5480ab0144b7e8c4b0f6a000c63e800b1646175c131843117d635fc1e28c550c421bf414d81fb091a317419695931256216c0a980aa80a331940018c7d00162c8c2eb80510302256c14e8ab725762f8a028cc650f5e000c63e800b1646175c0c0895b012a534c625804b0c1a320449885770102195c09a404b98ca000c63e800b1646175c66e807b0041002e025814104e6014462583fb0016320c07c87b5049a5cdc8dc870102020c2402488be80170504025800b05663152005c00318fa17540a0805118960fec00580c280a305040258005156e000c63e80511906086c2ea8055078a0fd45f18c550bde31bc02b885b10aa234c47b93c526ea0d6c370815a80af000c63e85d5156e04fc61e805711fa234c45a93c5261e5c043234057878a3b0c192937508ee0d3a02ac00318fa014464185d50682050402582b30256030a028c14104e6012c002895b01f210043eb81c9038e01540288097063a05cc170897080ab000c63e8c6f0ba60172025c005156e000c63e816d02e20254625804b04e60154218843b235e31746419243113a17545f1812b009a315402f85ef01fa31ba02ac04b00aa015c0b88c4b02da02540028ab7000631f402d83c5009a100464185d501fa017e04a8c77015a183c0378f5480b709cc0028ab7000631f44ad9243089631740e88dcd18ee016c64185d500bb030c0588be280b71a8c028405780aa012c0b88c4b02ca00144ad87a3043603e420081af00a24a5c35186fd06b600f202ac04b02e2312c0b2800318fa31bc2e980550f46086c07c8401235e06bc62a80c308961bf40ee8c5d064e0a6c7f34055800631f463785d3000a01540b6809502a62adc9c68439119a320440180570c12184c05681b280af001455b800318fa31bc2e9938d119e23e40a9805502da025421c8c810096015c37086fd0e56320a02bc005156e000c63e8c6f0ba64e3446788b302da02540b7895b0ea21ecc270877318ba07446e68c770d46015c2bd858b0b7e197c62a871b08ee09da02bc5a50a62) (ReplayFast.packedGroup 5 0x35c80582b5223e198c00290bb06ae0bb4001800d24be414c16084d50525003615a8431000a42ec06b900b06ae000c00f848d059e003401a8ae2803f447c00290bb01ae402c30d801d1d92135401f40038e42000c363911c8007035c80582ed056a447c331800521761c8492f905305820a4c41087db103220d47128003003e444c17891d51e6e00ec28b9444803f48a447784110d56007a010c0d720160b1c1608ec9255e414a00fc7230e4e45e200bc39b072e111c9e9400da35e00140068001800a2b5c18e800101aa1ed40028481047a0ad40d58007005e1a5c0b94001856a005c00081a127a5000615a8001003616aa00bc005056a19f43da848104722b5c000801b03561d6c21685ab04f257fa000c00107fa2b5c039400180020014039400195ae006c3da81ab004a021413a80170cfa13bc00082b70b2614a42ca946c803700140c240138036004c04d4019800a0d12006c265000d002e0028006800300040268138800b0b64005800512b60a041c8801f0052006439d815d06f60c4c3a687510ea63004013800d00424f3419182cd090616741fe802d173e32d43068ed8801b0b64002895b0016007c00c837b180205743a9875111f61cec189829500460c740068543053207d405b83148047007c0ae87530e9a0b64002895b06f61c84014839105020f141388323059a16741fb83fd005a0ce47358e8b1db63aac011884680330a5400c868680531da43b1815d0725007e1c88295000a58b400f853b064611dc246400b8016007c25082948033128400f400b800a2b2496e8005001614c4014400b86aa001601880190172002c042803301f60c6c00282a90cf20e12018c00b0d0500660058687006600640188ae3006602e40058085006b23ec07d40318ebe0db200cc0330016021400280b9006a1da43b18019095200c201ac77100160214019825f07020e0a019c00b2c59006618d82fb00320a4402c403181f60dfc02c4029803e256c564831d0646460408793610d6e11fc23b85350d2a141409881e308e61384018402798261bf4191847d063a1a0c14a82d90ce21884067848d019203cc000822280473ad423b82811d7e0bcc745401d803a009402180ed00825cf200ec01d27a20094572801f0646475416d8072803b009401a81ed0dfa00740198171007a00cc00e83410072080c9e8802501360aec0328063008e01241bb8523040e09440118323004e026c03280a1099e29bc925834100ee11e4223834d001a07a44fb80288047030c01185ca805300a46128ad3008a0f5478f80c50c89011e01e808e808b338c4948ce0807b00cc00e8025070202fc0df80a305c9)) (q (ReplayFast.packedGroup 4 0x597c00e82d50019004e0a28149000a00940098021000d004e00281c7039209cca234009804a0034014801d000a001c00980090056195436986dd002a186c25185a4805700a4002800700420cf42258016801300a400280070042007415e802b067a186c00484e080571ecc12a4029803a00148e2818b04e6071c04b814500320274256809900a5009600280290ed200743b180248053003400281c2803b001400e8006802f0014013800c80070ad4002801704e2000c016801d0a2e00bc4fe82c1005203a482d4029805a09c4001801d0a2e00bc4fe8017058200a4015402f84e2000c00b8049005a40bc014902a802f012400e851704e2000c7f9801905f6143c43b88250f72003401b90d1018603a4b71904721820184118866909a60e7425c81372196005c113907f03460382016c34123d214ba014c01d0a2e198439480492d6e0b2424f400b80160ae2013c00b00e500964ad81d48047002c55e40218016492a00ac95b15010036191800b800a0b7a001c2b5000641dc05c86970d4a186c0fa84e10645000e00190dd003e1a0400190dd003e001485d800d00420ad416780d72016002c07480252dc6414c341831d221620dc17d83150216004403082d7002a3cda00fc66d0cd60de2006c2b5000643740028769189a000c06590dc8007) (q (ReplayFast.packedGroup 1 0x6400693610046000c0058001071e0044007400b801a0014340801f004d002600482b5053600940028343003e006c00e800b0d0100260048013066e) (ReplayFast.packedGroup 0 0xb800108a60032000c005000e0024012800509d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33851 : (runProg 6 (evenMask 217) (s33851,get4 s33851 0) p33851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h48 h84 h86 h88 h104 h106 h108 h116 h118 h126
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u116 (R u113 Z2568 113) 116) 118)
  have u52 := (R u116 Z2647 116)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u116 (R u88 Z2898 88) 116) 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,(R Z7243 u108 108),(R u1 Z3 1)⟩,⟨Z696,Z4336,Z696,Z696⟩,⟨Z1439,(R Z5237 u84 84),Z1439,Z1439⟩,⟨Z2343,Z6464,Z2343,Z2343⟩⟩,⟨⟨Z160,Z3641,(R Z7573 u108 108),Z160⟩,⟨(R u113 (R u65 Z847 65) 113),Z4688,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1655,(R (R Z5409 u86 86) u120 120),Z1655,Z1655⟩,⟨(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u120 120),Z6751,(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u120 120)⟩⟩,⟨⟨(R u79 Z331 79),Z3866,Z7719,(R u79 Z331 79)⟩,⟨Z1145,(R Z4924 u84 84),Z1145,Z1145⟩,⟨Z1899,(R Z5729 u120 120),Z1899,Z1899⟩,⟨(R u106 Z3007 106),(R Z6912 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z519 15),Z4134,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1326,(R Z5068 u84 84),Z1326,Z1326⟩,⟨(R Z2107 u42 42),Z6100,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3245 63),Z7106,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3495,(R Z7265 u104 104),(R u65 Z27 65)⟩,⟨Z720,Z4402,Z720,Z720⟩,⟨Z1482,(R Z5275 u84 84),Z1482,Z1482⟩,⟨(R u126 Z2394 126),Z6536,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R Z192 u84 84),Z3684,(R (R Z7613 u104 104) u108 108),(R Z192 u84 84)⟩,⟨(R (R Z915 u86 86) u114 114),(R Z4770 u84 84),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R u106 Z1749 106),Z5530,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2745 113),(R Z6786 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z378 u24 24),(R Z3988 u86 86),(R Z7754 u108 108),(R Z378 u24 24)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z4946 u86 86),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z1931,(R Z5786 u120 120),Z1931,Z1931⟩,⟨Z3071,(R Z6977 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z580,Z4184,Z580,Z580⟩,⟨Z1355,Z5106,Z1355,Z1355⟩,⟨(R u106 Z2181 106),Z6172,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3263 127),Z7124,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,Z7322,(R u1 Z44 1)⟩,⟨(R u79 Z746 79),(R Z4502 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1512,(R Z5328 u86 86),Z1512,Z1512⟩,⟨(R u49 Z2513 49),(R Z6612 u108 108),(R u49 Z2513 49),(R u49 Z2513 49)⟩⟩,⟨⟨Z247,Z3738,(R Z7653 u104 104),Z247⟩,⟨Z972,(R Z4823 u120 120),Z972,Z972⟩,⟨Z1799,(R Z5556 u120 120),Z1799,Z1799⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z6834 u108 108),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z434 65),Z4050,(R Z7808 u108 108),(R u65 Z434 65)⟩,⟨Z1288,Z4980,Z1288,Z1288⟩,⟨(R u118 Z1970 118),Z5914,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u116 Z3112 116),Z7003,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z608,(R Z4224 u84 84),Z608,Z608⟩,⟨Z1392,Z5151,Z1392,Z1392⟩,⟨(R Z2214 u47 47),Z6252,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3324,Z7173,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,Z7422,(R u1 Z104 1)⟩,⟨(R u15 Z764 15),Z4568,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5365 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z6716,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z286,Z3826,(R Z7692 u108 108),Z286⟩,⟨Z1065,Z4889,Z1065,Z1065⟩,⟨Z1833,Z5617,Z1833,Z1833⟩,⟨Z2965,Z6884,Z2965,Z2965⟩⟩,⟨⟨(R Z485 u42 42),Z4084,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1304,Z5019,Z1304,Z1304⟩,⟨(R u48 Z2032 48),Z6016,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u126 (R u118 Z3211 118) 126),Z7044,(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4280 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1408,(R (R Z5202 u84 84) u86 86),Z1408,Z1408⟩,⟨(R u48 Z2261 48),Z6348,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3393,Z7218,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3456,Z7249,(R u1 Z7 1)⟩,⟨Z704,Z4362,Z704,Z704⟩,⟨(R Z1445 u84 84),(R (R Z5244 u84 84) u120 120),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2348,(R Z6476 u108 108),Z2348,Z2348⟩⟩,⟨⟨Z165,Z3649,(R Z7581 u104 104),Z165⟩,⟨Z864,(R Z4724 u120 120),Z864,Z864⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5425,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,Z6756,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z341 79),Z3880,Z7733,(R u79 Z341 79)⟩,⟨(R u88 Z1156 88),(R Z4929 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1906,Z5753,Z1906,Z1906⟩,⟨(R u63 Z3025 63),Z6934,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4146,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1330,(R Z5076 u86 86),Z1330,Z1330⟩,⟨(R u106 Z2113 106),Z6120,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3250 127),Z7110,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R Z7272 u104 104),(R u65 Z31 65)⟩,⟨(R u15 Z726 15),Z4416,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1495,(R (R Z5282 u84 84) u120 120),Z1495,Z1495⟩,⟨(R u48 Z2465 48),Z6548,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u1 Z201 1),Z3701,(R Z7623 u108 108),(R u1 Z201 1)⟩,⟨Z925,(R Z4778 u84 84),Z925,Z925⟩,⟨(R Z1761 u114 114),Z5536,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u63 Z2814 63),Z6808,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4000,Z7765,(R u88 Z391 88)⟩,⟨Z1238,Z4953,Z1238,Z1238⟩,⟨Z1939,Z5794,Z1939,Z1939⟩,⟨Z3087,Z6983,Z3087,Z3087⟩⟩,⟨⟨Z586,(R Z4198 u84 84),Z586,Z586⟩,⟨Z1366,Z5118,Z1366,Z1366⟩,⟨(R (R u106 Z2185 106) u108 108),Z6192,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3271 63),(R Z7132 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,(R Z7338 u108 108),(R u65 Z64 65)⟩,⟨(R u79 Z750 79),Z4520,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1529,(R Z5334 u86 86),Z1529,Z1529⟩,⟨(R u49 Z2520 49),(R (R Z6636 u104 104) u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨Z263,Z3756,Z7663,Z263⟩,⟨(R (R Z992 u24 24) u52 52),Z4860,(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1814,(R Z5563 u120 120),Z1814,Z1814⟩,⟨(R u49 Z2921 49),(R Z6841 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4058 u86 86),(R Z7822 u104 104),(R u65 Z446 65)⟩,⟨Z1292,(R Z4988 u120 120),Z1292,Z1292⟩,⟨Z1983,Z5960,Z1983,Z1983⟩,⟨(R u63 Z3140 63),Z7012,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4244 u84 84) u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1396,Z5160,Z1396,Z1396⟩,⟨(R Z2236 u108 108),Z6272,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3328,(R Z7183 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R Z7429 u108 108),(R u65 Z118 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4600,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5373 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),Z6723,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z295,Z3831,(R Z7700 u108 108),Z295⟩,⟨(R Z1074 u86 86),(R Z4905 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1848,Z5655,Z1848,Z1848⟩,⟨(R Z2987 u62 62),(R Z6894 u104 104),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u106 Z492 106),Z4098,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1308,(R Z5026 u120 120),Z1308,Z1308⟩,⟨(R u48 Z2039 48),Z6040,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u126 (R u118 Z3218 118) 126),Z7052,(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩,⟨⟨Z669,(R Z4292 u86 86),Z669,Z669⟩,⟨Z1412,(R Z5222 u84 84),Z1412,Z1412⟩,⟨Z2301,Z6412,Z2301,Z2301⟩,⟨Z3399,Z7223,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,Z7253,(R u65 Z19 65)⟩,⟨Z710,Z4378,Z710,Z710⟩,⟨Z1456,(R Z5260 u84 84),Z1456,Z1456⟩,⟨(R (R Z2373 u42 42) u62 62),Z6500,(R (R Z2373 u42 42) u62 62),(R (R Z2373 u42 42) u62 62)⟩⟩,⟨⟨Z176,Z3663,(R Z7590 u104 104),Z176⟩,⟨Z885,Z4741,Z885,Z885⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5510,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6763,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z349,Z3885,Z7740,Z349⟩,⟨(R u88 Z1162 88),(R Z4937 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1920,Z5762,Z1920,Z1920⟩,⟨(R u127 Z3050 127),Z6940,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4155,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1334,(R Z5080 u86 86),Z1334,Z1334⟩,⟨(R u106 Z2167 106),Z6136,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3254 127),Z7114,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,(R Z7278 u108 108),(R u1 Z36 1)⟩,⟨(R u15 Z731 15),Z4432,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1500,(R Z5298 u84 84),Z1500,Z1500⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6572,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R Z7636 u104 104),(R u65 Z226 65)⟩,⟨Z941,(R Z4790 u86 86),Z941,Z941⟩,⟨Z1785,Z5543,Z1785,Z1785⟩,⟨(R u127 Z2847 127),Z6817,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z406,Z4016,Z7786,Z406⟩,⟨Z1260,Z4968,Z1260,Z1260⟩,⟨(R u118 Z1956 118),(R Z5808 u120 120),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z3095 u52 52),Z6988,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z590,(R Z4206 u84 84),Z590,Z590⟩,⟨Z1375,(R Z5135 u120 120),Z1375,Z1375⟩,⟨Z2189,(R Z6208 u104 104),Z2189,Z2189⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7146,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3560,Z7349,(R u65 Z68 65)⟩,⟨(R u79 Z754 79),Z4534,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1538,(R Z5344 u86 86),Z1538,Z1538⟩,⟨(R u113 Z2532 113),Z6660,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z270,Z3761,(R Z7672 u104 104),Z270⟩,⟨Z1025,Z4868,Z1025,Z1025⟩,⟨Z1819,Z5575,Z1819,Z1819⟩,⟨(R u113 Z2946 113),(R Z6849 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4066,(R Z7836 u108 108),(R u65 Z452 65)⟩,⟨Z1296,Z5002,Z1296,Z1296⟩,⟨(R Z2002 u47 47),Z5984,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z7021 u104 104),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4258 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1400,Z5178,Z1400,Z1400⟩,⟨Z2241,Z6300,Z2241,Z2241⟩,⟨Z3355,Z7192,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R Z7437 u104 104),(R u65 Z129 65)⟩,⟨(R u79 Z789 79),Z4628,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1629,(R Z5382 u86 86),Z1629,Z1629⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6731,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R Z299 u86 86),Z3848,Z7706,(R Z299 u86 86)⟩,⟨Z1084,Z4911,Z1084,Z1084⟩,⟨Z1871,Z5709,Z1871,Z1871⟩,⟨(R (R Z2991 u42 42) u62 62),Z6901,(R (R Z2991 u42 42) u62 62),(R (R Z2991 u42 42) u62 62)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4112 u120 120),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1317,Z5034,Z1317,Z1317⟩,⟨(R u48 Z2045 48),Z6060,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u126 (R u118 Z3223 118) 126),Z7070,(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩,⟨⟨Z688,(R (R Z4304 u86 86) u120 120),Z688,Z688⟩,⟨Z1423,(R Z5226 u84 84),Z1423,Z1423⟩,⟨(R Z2318 u47 47),Z6428,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3417,Z7229,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,Z7259,(R u65 Z23 65)⟩,⟨Z716,Z4392,Z716,Z716⟩,⟨Z1471,(R Z5268 u84 84),Z1471,Z1471⟩,⟨(R u126 Z2384 126),Z6512,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z185,Z3672,Z7599,Z185⟩,⟨Z889,(R Z4752 u86 86),Z889,Z889⟩,⟨(R Z1734 u42 42),Z5515,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2738 113),Z6781,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z368,Z3976,Z7744,Z368⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4941 u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1925,Z5774,Z1925,Z1925⟩,⟨(R u127 Z3061 127),Z6971,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z562,Z4168,Z562,Z562⟩,⟨Z1339,(R Z5086 u86 86),Z1339,Z1339⟩,⟨(R u106 Z2171 106),(R Z6152 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3258 127),Z7120,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R Z7286 u108 108),(R u1 Z40 1)⟩,⟨(R u79 Z742 79),Z4464,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1505,(R Z5314 u86 86),Z1505,Z1505⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6588,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩⟩,⟨⟨(R u65 Z237 65),Z3729,Z7644,(R u65 Z237 65)⟩,⟨(R Z964 u84 84),Z4816,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1789,Z5549,Z1789,Z1789⟩,⟨(R Z2855 u120 120),Z6825,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z421 1),Z4032,(R Z7799 u104 104),(R u1 Z421 1)⟩,⟨Z1283,Z4973,Z1283,Z1283⟩,⟨(R u118 Z1960 118),(R Z5835 u120 120),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3101,Z6995,Z3101,Z3101⟩⟩,⟨⟨Z599,(R Z4214 u84 84),Z599,Z599⟩,⟨Z1382,(R Z5145 u120 120),Z1382,Z1382⟩,⟨Z2198,Z6232,Z2198,Z2198⟩,⟨Z3318,(R Z7157 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3577,(R (R Z7378 u104 104) u108 108),Z88⟩,⟨(R u15 Z760 15),Z4548,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1547 u86 86),(R Z5353 u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2536 113),(R Z6688 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z275,Z3765,Z7684,Z275⟩,⟨Z1048,Z4877,Z1048,Z1048⟩,⟨Z1825,Z5599,Z1825,Z1825⟩,⟨(R u113 Z2955 113),(R Z6865 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z481 u42 42),Z4072,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1300,Z5012,Z1300,Z1300⟩,⟨(R Z2025 u104 104),Z6000,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3164 127),Z7033,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4270 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1404,(R (R Z5197 u84 84) u86 86),Z1404,Z1404⟩,⟨Z2250,(R Z6324 u104 104),Z2250,Z2250⟩,⟨Z3375,Z7201,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z147,Z3633,(R Z7470 u104 104),Z147⟩,⟨(R u49 (R u1 Z821 1) 49),Z4676,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u88 Z1646 88),(R (R Z5394 u86 86) u120 120),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2635 113),(R Z6743 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3860,(R (R Z7713 u104 104) u108 108),(R u15 Z315 15)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z4918 u120 120),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z1886,Z5719,Z1886,Z1886⟩,⟨(R u126 (R u106 Z2997 106) 126),Z6908,(R u126 (R u106 Z2997 106) 126),(R u126 (R u106 Z2997 106) 126)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4124 u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1322,(R (R Z5057 u84 84) u86 86),Z1322,Z1322⟩,⟨(R u48 Z2050 48),(R Z6076 u104 104),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u63 Z3234 63),Z7098,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z692,Z4316,Z692,Z692⟩,⟨Z1430,(R (R Z5232 u84 84) u120 120),Z1430,Z1430⟩,⟨Z2328,Z6448,Z2328,Z2328⟩,⟨Z3433,Z7234,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,Z7244,(R u1 Z4 1)⟩,⟨Z697,Z4346,Z697,Z697⟩,⟨(R Z1441 u84 84),(R Z5238 u84 84),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨Z2344,(R Z6468 u104 104),Z2344,Z2344⟩⟩,⟨⟨Z161,Z3642,Z7574,Z161⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4698 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1659,(R (R Z5415 u86 86) u120 120),Z1659,Z1659⟩,⟨(R (R u116 (R (R Z2696 u84 84) u114 114) 116) u120 120),Z6752,(R (R u116 (R (R Z2696 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2696 u84 84) u114 114) 116) u120 120)⟩⟩,⟨⟨(R u79 Z334 79),Z3868,(R Z7723 u108 108),(R u79 Z334 79)⟩,⟨(R Z1151 u24 24),(R Z4926 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1900,Z5730,Z1900,Z1900⟩,⟨(R u126 (R u106 Z3010 106) 126),Z6913,(R u126 (R u106 Z3010 106) 126),(R u126 (R u106 Z3010 106) 126)⟩⟩,⟨⟨(R u15 Z524 15),Z4136,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1327,(R Z5073 u86 86),Z1327,Z1327⟩,⟨(R Z2108 u42 42),Z6104,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7107,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,Z7266,(R u65 Z28 65)⟩,⟨Z721,(R Z4410 u120 120),Z721,Z721⟩,⟨Z1490,(R Z5277 u84 84),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6540,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R Z193 u84 84),Z3686,(R Z7617 u104 104),(R Z193 u84 84)⟩,⟨Z917,(R Z4774 u84 84),Z917,Z917⟩,⟨Z1751,Z5532,Z1751,Z1751⟩,⟨(R u126 (R u118 Z2787 118) 126),(R Z6788 u108 108),(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩⟩,⟨⟨(R Z379 u24 24),Z3992,Z7758,(R Z379 u24 24)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R Z4949 u86 86) u120 120),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120)⟩,⟨Z1933,Z5790,Z1933,Z1933⟩,⟨Z3075,Z6978,Z3075,Z3075⟩⟩,⟨⟨Z581,(R (R Z4190 u84 84) u86 86),Z581,Z581⟩,⟨Z1356,Z5109,Z1356,Z1356⟩,⟨(R u106 Z2182 106),Z6176,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3264,Z7127,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3533,Z7331,(R u1 Z45 1)⟩,⟨(R u79 Z747 79),(R Z4504 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1514,(R Z5329 u86 86),Z1514,Z1514⟩,⟨(R u49 Z2514 49),Z6616,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z255,Z3739,(R Z7655 u108 108),Z255⟩,⟨Z973,Z4824,Z973,Z973⟩,⟨Z1800,Z5557,Z1800,Z1800⟩,⟨(R (R (R Z2885 u24 24) u52 52) u54 54),Z6835,(R (R (R Z2885 u24 24) u52 52) u54 54),(R (R (R Z2885 u24 24) u52 52) u54 54)⟩⟩,⟨⟨(R u65 Z437 65),Z4052,(R Z7811 u108 108),(R u65 Z437 65)⟩,⟨Z1289,Z4981,Z1289,Z1289⟩,⟨(R Z1972 u104 104),Z5922,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u116 Z3115 116),Z7008,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z612,(R Z4230 u84 84),Z612,Z612⟩,⟨Z1393,(R Z5154 u120 120),Z1393,Z1393⟩,⟨Z2229,Z6256,Z2229,Z2229⟩,⟨Z3325,Z7176,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,Z7423,(R u65 Z115 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4578 u120 120),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5367 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),Z6719,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z288,Z3828,Z7697,Z288⟩,⟨(R Z1070 u86 86),(R Z4891 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1836,(R Z5622 u120 120),Z1836,Z1836⟩,⟨Z2969,Z6889,Z2969,Z2969⟩⟩,⟨⟨Z488,Z4086,Z488,Z488⟩,⟨Z1305,Z5021,Z1305,Z1305⟩,⟨(R u48 Z2035 48),Z6028,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u126 (R u118 Z3212 118) 126),(R Z7046 u104 104),(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4282 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1409,(R (R (R Z5205 u84 84) u86 86) u120 120),Z1409,Z1409⟩,⟨Z2262,Z6404,Z2262,Z2262⟩,⟨Z3394,Z7219,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3458,(R Z7250 u104 104),(R u1 Z8 1)⟩,⟨Z705,Z4364,Z705,Z705⟩,⟨(R Z1446 u84 84),(R Z5245 u84 84),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u48 Z2350 48),Z6480,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z167,Z3651,(R Z7583 u108 108),Z167⟩,⟨Z875,(R Z4734 u84 84),Z875,Z875⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5429,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2712 49),(R Z6757 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3881,(R Z7734 u104 104),(R u79 Z343 79)⟩,⟨(R u88 Z1158 88),(R Z4931 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1912,Z5755,Z1912,Z1912⟩,⟨(R u63 Z3037 63),Z6936,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4148,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1331,(R Z5077 u86 86),Z1331,Z1331⟩,⟨(R u106 Z2115 106),Z6124,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3251 127),(R Z7111 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R (R Z7273 u104 104) u108 108),(R u65 Z32 65)⟩,⟨(R u15 Z727 15),Z4422,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1496,(R Z5283 u84 84),Z1496,Z1496⟩,⟨(R u48 Z2467 48),(R Z6552 u108 108),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u1 Z213 1),Z3703,(R Z7626 u108 108),(R u1 Z213 1)⟩,⟨Z926,(R (R Z4781 u84 84) u120 120),Z926,Z926⟩,⟨Z1765,(R Z5539 u120 120),Z1765,Z1765⟩,⟨(R u63 Z2815 63),(R Z6811 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4002,Z7775,(R u88 Z393 88)⟩,⟨Z1247,Z4957,Z1247,Z1247⟩,⟨Z1942,Z5802,Z1942,Z1942⟩,⟨(R Z3092 u52 52),(R Z6985 u104 104),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z587,(R Z4200 u84 84),Z587,Z587⟩,⟨Z1369,Z5128,Z1369,Z1369⟩,⟨(R (R u106 Z2186 106) u108 108),Z6196,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7136,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3542,Z7339,(R u65 Z65 65)⟩,⟨(R u79 Z751 79),Z4522,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u126 Z1530 126),(R (R Z5337 u86 86) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2524 49),(R Z6640 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z267,Z3758,(R Z7667 u104 104),Z267⟩,⟨(R (R Z995 u24 24) u52 52),Z4862,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z1815,Z5564,Z1815,Z1815⟩,⟨(R u49 Z2932 49),(R Z6843 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4060 u86 86),(R (R Z7823 u104 104) u108 108),(R u65 Z447 65)⟩,⟨Z1293,Z4989,Z1293,Z1293⟩,⟨Z1990,Z5964,Z1990,Z1990⟩,⟨(R Z3149 u62 62),(R Z7016 u104 104),(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4246 u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1397,(R Z5162 u120 120),Z1397,Z1397⟩,⟨(R Z2237 u108 108),(R Z6276 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3335,Z7184,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,Z7430,(R u65 Z126 65)⟩,⟨(R u79 Z785 79),Z4604,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1606,(R Z5374 u86 86),Z1606,Z1606⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6724 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R Z296 u86 86),Z3832,Z7701,(R Z296 u86 86)⟩,⟨Z1075,Z4907,Z1075,Z1075⟩,⟨(R u116 Z1854 116),(R Z5660 u120 120),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2988 u42 42) u62 62),Z6895,(R (R Z2988 u42 42) u62 62),(R (R Z2988 u42 42) u62 62)⟩⟩,⟨⟨(R u106 Z495 106),Z4100,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1314,Z5027,Z1314,Z1314⟩,⟨Z2040,Z6044,Z2040,Z2040⟩,⟨(R u126 (R u118 Z3220 118) 126),Z7056,(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨Z671,(R Z4294 u86 86),Z671,Z671⟩,⟨Z1413,(R Z5223 u84 84),Z1413,Z1413⟩,⟨Z2303,Z6416,Z2303,Z2303⟩,⟨Z3403,Z7226,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,Z7256,(R u65 Z20 65)⟩,⟨Z711,Z4384,Z711,Z711⟩,⟨Z1465,(R Z5262 u84 84),Z1465,Z1465⟩,⟨(R u106 Z2379 106),Z6504,(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨Z178,Z3666,(R Z7592 u108 108),Z178⟩,⟨Z886,Z4742,Z886,Z886⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5511,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6772 u104 104),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z353,Z3886,(R Z7741 u104 104),Z353⟩,⟨Z1171,(R Z4938 u86 86),Z1171,Z1171⟩,⟨Z1922,Z5763,Z1922,Z1922⟩,⟨(R u127 Z3051 127),(R Z6941 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4156,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1336,(R Z5082 u86 86),Z1336,Z1336⟩,⟨(R u106 Z2168 106),Z6140,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3255 127),Z7117,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3515,Z7279,(R u1 Z37 1)⟩,⟨(R u15 Z732 15),Z4448,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1501,(R (R Z5300 u84 84) u120 120),Z1501,Z1501⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6576 u104 104),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R Z7638 u108 108),(R u65 Z227 65)⟩,⟨Z943,(R Z4791 u86 86),Z943,Z943⟩,⟨Z1786,Z5545,Z1786,Z1786⟩,⟨(R u127 Z2849 127),Z6818,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4018,Z7793,(R u1 Z408 1)⟩,⟨Z1262,Z4969,Z1262,Z1262⟩,⟨Z1957,Z5809,Z1957,Z1957⟩,⟨(R Z3096 u52 52),Z6992,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z591,(R Z4208 u84 84),Z591,Z591⟩,⟨Z1376,Z5138,Z1376,Z1376⟩,⟨Z2191,Z6212,Z2191,Z2191⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7147 u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R Z7355 u104 104),(R u65 Z69 65)⟩,⟨(R u79 Z755 79),Z4536,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u126 Z1539 126),(R Z5346 u86 86),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u113 Z2533 113),Z6669,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z271,Z3762,(R Z7673 u108 108),Z271⟩,⟨Z1031,Z4870,Z1031,Z1031⟩,⟨Z1820,(R Z5578 u120 120),Z1820,Z1820⟩,⟨(R u113 Z2947 113),(R Z6851 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z459,Z4067,(R Z7845 u108 108),Z459⟩,⟨Z1297,Z5003,Z1297,Z1297⟩,⟨Z2015,Z5988,Z2015,Z2015⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7026,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4260 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1401,Z5181,Z1401,Z1401⟩,⟨(R u48 Z2247 48),Z6312,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3357,(R Z7195 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R Z7439 u108 108),(R u65 Z130 65)⟩,⟨(R u79 Z790 79),(R Z4638 u120 120),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1630 u24 24),(R Z5384 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2632 113),Z6733,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z300,Z3849,(R Z7707 u108 108),Z300⟩,⟨Z1093,Z4912,Z1093,Z1093⟩,⟨Z1873,Z5711,Z1873,Z1873⟩,⟨(R u126 Z2992 126),Z6905,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z502,Z4114,Z502,Z502⟩,⟨Z1318,Z5042,Z1318,Z1318⟩,⟨(R u48 Z2047 48),Z6064,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u126 Z3226 126),Z7071,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨Z689,(R Z4306 u86 86),Z689,Z689⟩,⟨Z1424,(R Z5227 u84 84),Z1424,Z1424⟩,⟨(R Z2319 u47 47),(R Z6432 u108 108),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3418,(R Z7231 u104 104),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R Z7260 u108 108),(R u65 Z24 65)⟩,⟨Z717,Z4398,Z717,Z717⟩,⟨Z1478,(R Z5269 u84 84),Z1478,Z1478⟩,⟨(R u126 (R u106 Z2391 106) 126),(R Z6516 u108 108),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩⟩,⟨⟨(R Z188 u84 84),Z3680,Z7604,(R Z188 u84 84)⟩,⟨(R (R (R Z912 u84 84) u86 86) u114 114),Z4759,(R (R (R Z912 u84 84) u86 86) u114 114),(R (R (R Z912 u84 84) u86 86) u114 114)⟩,⟨Z1735,(R Z5518 u120 120),Z1735,Z1735⟩,⟨(R u113 Z2739 113),Z6782,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z375,Z3980,(R (R Z7749 u104 104) u108 108),Z375⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R Z4942 u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,⟨Z1926,(R Z5776 u120 120),Z1926,Z1926⟩,⟨(R u127 Z3062 127),Z6972,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z565,(R Z4178 u120 120),Z565,Z565⟩,⟨Z1340,Z5093,Z1340,Z1340⟩,⟨(R u106 Z2172 106),Z6156,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3259 127),(R Z7121 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,Z7289,(R u1 Z41 1)⟩,⟨(R u79 Z743 79),Z4470,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1506,(R Z5321 u86 86),Z1506,Z1506⟩,⟨(R u49 Z2509 49),Z6600,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3732,(R Z7645 u104 104),(R u65 Z238 65)⟩,⟨(R Z965 u84 84),Z4817,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1796,Z5551,Z1796,Z1796⟩,⟨(R (R (R Z2881 u24 24) u52 52) u54 54),Z6828,(R (R (R Z2881 u24 24) u52 52) u54 54),(R (R (R Z2881 u24 24) u52 52) u54 54)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4038 u120 120),(R Z7802 u104 104),(R u1 Z424 1)⟩,⟨Z1285,(R Z4976 u120 120),Z1285,Z1285⟩,⟨(R u118 Z1967 118),(R Z5854 u120 120),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u116 Z3106 116),(R Z6996 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z602,(R Z4216 u84 84),Z602,Z602⟩,⟨Z1388,Z5146,Z1388,Z1388⟩,⟨Z2203,Z6236,Z2203,Z2203⟩,⟨Z3320,(R Z7158 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,(R Z7382 u104 104),(R u1 Z90 1)⟩,⟨(R u15 Z761 15),Z4556,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5355 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6700,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z277,Z3771,Z7688,Z277⟩,⟨Z1049,Z4878,Z1049,Z1049⟩,⟨Z1827,Z5602,Z1827,Z1827⟩,⟨(R u113 Z2956 113),(R Z6868 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z482 u42 42),Z4074,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1301,Z5013,Z1301,Z1301⟩,⟨(R Z2027 u104 104),(R Z6004 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3165 127),Z7040,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4274 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1405,(R (R Z5198 u84 84) u86 86),Z1405,Z1405⟩,⟨Z2252,Z6328,Z2252,Z2252⟩,⟨Z3378,Z7215,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z153,Z3635,(R Z7479 u108 108),Z153⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4682 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u88 Z1647 88),(R Z5395 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2636 113),Z6747,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3861,(R Z7714 u104 104),(R u15 Z318 15)⟩,⟨Z1129,Z4919,Z1129,Z1129⟩,⟨Z1893,Z5720,Z1893,Z1893⟩,⟨(R u126 Z2998 126),Z6909,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨Z506,(R Z4126 u86 86),Z506,Z506⟩,⟨Z1323,(R Z5060 u84 84),Z1323,Z1323⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R u63 Z3238 63),(R Z7100 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,Z4318,Z693,Z693⟩,⟨Z1432,(R Z5233 u84 84),Z1432,Z1432⟩,⟨Z2339,Z6452,Z2339,Z2339⟩,⟨Z3434,Z7237,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3454,Z7247,(R u1 Z5 1)⟩,⟨Z702,Z4348,Z702,Z702⟩,⟨(R Z1442 u84 84),(R Z5239 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2345,Z6472,Z2345,Z2345⟩⟩,⟨⟨Z163,Z3644,Z7577,Z163⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4700 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5421,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R (R Z2697 u84 84) u114 114) 116),Z6754,(R u116 (R (R Z2697 u84 84) u114 114) 116),(R u116 (R (R Z2697 u84 84) u114 114) 116)⟩⟩,⟨⟨(R u79 Z335 79),Z3871,(R Z7726 u108 108),(R u79 Z335 79)⟩,⟨(R Z1153 u24 24),(R Z4927 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1901,Z5741,Z1901,Z1901⟩,⟨Z3018,Z6916,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),Z4138,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1328,(R Z5074 u86 86),Z1328,Z1328⟩,⟨(R u106 Z2110 106),Z6108,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3248 127),Z7108,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R Z7267 u108 108),(R u65 Z29 65)⟩,⟨Z722,(R Z4412 u120 120),Z722,Z722⟩,⟨Z1493,(R Z5279 u84 84),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6541 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨Z194,Z3688,(R Z7618 u108 108),Z194⟩,⟨Z922,(R Z4775 u84 84),Z922,Z922⟩,⟨(R u106 Z1753 106),Z5533,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R u118 (R (R Z2802 u86 86) u114 114) 118) u120 120),Z6789,(R (R u118 (R (R Z2802 u86 86) u114 114) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u114 114) 118) u120 120)⟩⟩,⟨⟨(R u88 Z382 88),Z3994,(R Z7759 u108 108),(R u88 Z382 88)⟩,⟨Z1235,(R Z4950 u86 86),Z1235,Z1235⟩,⟨Z1935,Z5791,Z1935,Z1935⟩,⟨Z3083,Z6981,Z3083,Z3083⟩⟩,⟨⟨Z583,(R (R Z4192 u84 84) u86 86),Z583,Z583⟩,⟨Z1363,(R Z5112 u120 120),Z1363,Z1363⟩,⟨(R (R u106 Z2183 106) u108 108),Z6184,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3269 63),Z7128,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3534,Z7332,(R u65 Z62 65)⟩,⟨(R u79 Z748 79),Z4506,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1517,(R Z5330 u86 86),Z1517,Z1517⟩,⟨(R u49 Z2515 49),Z6628,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z261,Z3745,Z7659,Z261⟩,⟨Z978,Z4857,Z978,Z978⟩,⟨Z1812,Z5560,Z1812,Z1812⟩,⟨Z2912,Z6839,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),(R Z4054 u84 84),(R (R Z7818 u104 104) u108 108),(R u65 Z440 65)⟩,⟨Z1290,Z4982,Z1290,Z1290⟩,⟨Z1977,Z5938,Z1977,Z1977⟩,⟨(R Z3120 u108 108),(R Z7009 u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4234 u84 84),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1394,Z5157,Z1394,Z1394⟩,⟨Z2230,Z6260,Z2230,Z2230⟩,⟨Z3326,Z7177,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,Z7424,(R u65 Z116 65)⟩,⟨(R u15 Z766 15),Z4584,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5370 u86 86) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z6720,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z291,Z3829,(R Z7698 u104 104),Z291⟩,⟨(R Z1071 u86 86),Z4892,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1843 u52 52),Z5641,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2980,Z6890,Z2980,Z2980⟩⟩,⟨⟨(R u106 Z489 106),Z4088,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1306,Z5023,Z1306,Z1306⟩,⟨Z2036,Z6032,Z2036,Z2036⟩,⟨(R u126 (R u118 Z3214 118) 126),Z7047,(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4284 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1410,(R (R Z5206 u84 84) u86 86),Z1410,Z1410⟩,⟨(R Z2266 u42 42),Z6406,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3395,(R Z7220 u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,Z7251,(R u1 Z9 1)⟩,⟨Z708,Z4370,Z708,Z708⟩,⟨Z1447,(R Z5258 u84 84),Z1447,Z1447⟩,⟨(R u48 Z2352 48),Z6492,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z172,Z3654,Z7584,Z172⟩,⟨Z876,Z4737,Z876,Z876⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5437,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2717 49),(R Z6759 u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3882,Z7735,(R u79 Z344 79)⟩,⟨(R u88 Z1159 88),(R (R Z4934 u84 84) u120 120),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1918,(R Z5758 u120 120),Z1918,Z1918⟩,⟨(R u127 Z3045 127),Z6937,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4153,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1332,(R Z5078 u86 86),Z1332,Z1332⟩,⟨(R u106 Z2116 106),Z6128,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3252 127),Z7112,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3508,(R Z7274 u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z728 15),Z4426,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1497,(R Z5286 u84 84),Z1497,Z1497⟩,⟨(R u48 Z2469 48),Z6556,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u65 Z221 65),Z3704,Z7629,(R u65 Z221 65)⟩,⟨Z938,(R Z4785 u86 86),Z938,Z938⟩,⟨Z1770,Z5540,Z1770,Z1770⟩,⟨(R u63 Z2826 63),(R Z6813 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4004,(R (R Z7777 u104 104) u108 108),(R u88 Z396 88)⟩,⟨Z1248,Z4966,Z1248,Z1248⟩,⟨(R Z1948 u54 54),(R Z5804 u120 120),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z3093 u52 52),Z6986,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z588,(R Z4202 u84 84),Z588,Z588⟩,⟨Z1370,Z5129,Z1370,Z1370⟩,⟨(R u106 Z2187 106),Z6200,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3273 63),Z7137,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,(R Z7346 u104 104),(R u65 Z66 65)⟩,⟨(R u79 Z752 79),Z4524,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u126 Z1533 126),(R Z5338 u86 86),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u113 Z2530 113),(R Z6652 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z268,Z3759,(R (R Z7668 u104 104) u108 108),Z268⟩,⟨(R (R Z996 u24 24) u52 52),Z4863,(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z1817,Z5572,Z1817,Z1817⟩,⟨(R u113 Z2940 113),Z6844,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4062,(R (R Z7826 u104 104) u108 108),(R u65 Z449 65)⟩,⟨Z1294,Z4993,Z1294,Z1294⟩,⟨(R Z1998 u47 47),Z5968,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7017 u104 104) u108 108),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4254 u86 86),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1398,Z5163,Z1398,Z1398⟩,⟨(R Z2238 u108 108),Z6280,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3351,Z7190,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z7433,(R u65 Z127 65)⟩,⟨(R u79 Z786 79),(R Z4612 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1627 u24 24),(R Z5376 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6726 u108 108),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R Z297 u86 86),Z3842,Z7704,(R Z297 u86 86)⟩,⟨Z1081,Z4908,Z1081,Z1081⟩,⟨(R u116 Z1860 116),Z5675,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2989 u42 42),(R Z6896 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u106 Z498 106),Z4104,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1315,Z5030,Z1315,Z1315⟩,⟨(R u48 Z2041 48),Z6052,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u126 (R u118 Z3221 118) 126),Z7057,(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩,⟨⟨Z679,(R Z4296 u86 86),Z679,Z679⟩,⟨Z1414,(R Z5224 u84 84),Z1414,Z1414⟩,⟨Z2305,Z6420,Z2305,Z2305⟩,⟨Z3412,Z7227,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,Z7257,(R u65 Z21 65)⟩,⟨Z714,Z4388,Z714,Z714⟩,⟨Z1468,(R (R Z5265 u84 84) u120 120),Z1468,Z1468⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z6506 u104 104),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩⟩,⟨⟨Z180,Z3668,Z7593,Z180⟩,⟨Z887,Z4745,Z887,Z887⟩,⟨Z1712,Z5512,Z1712,Z1712⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6774 u108 108),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z357,(R Z3910 u86 86),Z7742,Z357⟩,⟨Z1181,(R Z4939 u86 86),Z1181,Z1181⟩,⟨Z1923,(R Z5765 u120 120),Z1923,Z1923⟩,⟨(R u127 Z3056 127),Z6942,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4158,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1337,(R Z5083 u86 86),Z1337,Z1337⟩,⟨(R u106 Z2169 106),(R Z6144 u104 104),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3256 127),Z7118,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,Z7282,(R u1 Z38 1)⟩,⟨(R u15 Z735 15),(R Z4458 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1502,(R Z5301 u84 84),Z1502,Z1502⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6580,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩⟩,⟨⟨(R u65 Z232 65),Z3722,Z7639,(R u65 Z232 65)⟩,⟨Z960,(R Z4793 u86 86),Z960,Z960⟩,⟨Z1787,Z5546,Z1787,Z1787⟩,⟨(R u127 Z2850 127),(R Z6822 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4020,(R Z7797 u104 104),(R u1 Z414 1)⟩,⟨Z1265,Z4970,Z1265,Z1265⟩,⟨(R u118 Z1958 118),(R Z5825 u120 120),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z3097 u52 52),Z6993,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z593,(R Z4210 u84 84),Z593,Z593⟩,⟨Z1377,Z5139,Z1377,Z1377⟩,⟨Z2193,(R Z6216 u108 108),Z2193,Z2193⟩,⟨(R u127 Z3297 127),Z7151,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R Z7357 u108 108),(R u65 Z70 65)⟩,⟨(R u79 Z757 79),(R Z4542 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u126 Z1542 126),(R (R Z5349 u86 86) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2534 113),Z6672,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z272,Z3763,(R Z7678 u108 108),Z272⟩,⟨Z1032,Z4871,Z1032,Z1032⟩,⟨Z1822,Z5579,Z1822,Z1822⟩,⟨(R u113 Z2952 113),Z6859,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z462,Z4068,Z462,Z462⟩,⟨Z1298,Z5006,Z1298,Z1298⟩,⟨Z2016,Z5992,Z2016,Z2016⟩,⟨(R u127 Z3162 127),(R Z7027 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4262 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1402,(R (R Z5194 u84 84) u86 86),Z1402,Z1402⟩,⟨(R u48 Z2248 48),Z6316,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3359,(R Z7197 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,Z3620,Z7440,Z139⟩,⟨(R u79 Z792 79),(R Z4640 u120 120),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1631 u24 24),(R Z5385 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2633 113),Z6736,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,Z7708,(R u15 Z308 15)⟩,⟨(R Z1097 u24 24),Z4913,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z1880,(R Z5714 u120 120),Z1880,Z1880⟩,⟨(R u106 Z2994 106),Z6906,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u106 Z503 106),Z4116,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1319,(R Z5044 u120 120),Z1319,Z1319⟩,⟨(R u48 Z2048 48),Z6068,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u63 Z3232 63),Z7081,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z690,(R Z4308 u86 86),Z690,Z690⟩,⟨Z1426,(R Z5229 u84 84),Z1426,Z1426⟩,⟨(R Z2321 u47 47),Z6436,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3420,Z7232,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,Z7261,(R u65 Z25 65)⟩,⟨Z718,Z4399,Z718,Z718⟩,⟨Z1479,(R Z5271 u84 84),Z1479,Z1479⟩,⟨(R u106 Z2392 106),Z6520,(R u106 Z2392 106),(R u106 Z2392 106)⟩⟩,⟨⟨(R Z190 u84 84),Z3682,(R Z7607 u108 108),(R Z190 u84 84)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),Z4760,(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R Z1736 u42 42),Z5519,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2743 113),Z6783,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z376 u24 24),(R Z3982 u84 84),(R Z7750 u104 104),(R Z376 u24 24)⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R Z4943 u86 86),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨Z1928,Z5777,Z1928,Z1928⟩,⟨(R u127 Z3063 127),Z6974,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z569,(R Z4180 u120 120),Z569,Z569⟩,⟨Z1341,Z5103,Z1341,Z1341⟩,⟨(R u106 Z2179 106),Z6166,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3260 127),Z7122,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,Z7296,(R u1 Z42 1)⟩,⟨(R u79 Z744 79),Z4472,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1508,(R (R Z5324 u86 86) u120 120),Z1508,Z1508⟩,⟨(R u49 Z2510 49),(R Z6604 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3733,(R Z7647 u108 108),(R u65 Z239 65)⟩,⟨(R Z966 u84 84),Z4818,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1797,Z5553,Z1797,Z1797⟩,⟨(R (R (R Z2882 u24 24) u52 52) u54 54),Z6830,(R (R (R Z2882 u24 24) u52 52) u54 54),(R (R (R Z2882 u24 24) u52 52) u54 54)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4040 u120 120),(R Z7803 u108 108),(R u1 Z426 1)⟩,⟨Z1286,Z4977,Z1286,Z1286⟩,⟨Z1968,Z5855,Z1968,Z1968⟩,⟨(R u116 Z3108 116),Z6997,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z603,(R Z4218 u84 84),Z603,Z603⟩,⟨Z1389,Z5148,Z1389,Z1389⟩,⟨(R Z2210 u47 47),Z6244,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3321,(R Z7163 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,Z7394,(R u1 Z91 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4558,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5360 u86 86) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6713,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z282,Z3773,(R Z7690 u104 104),Z282⟩,⟨Z1063,(R Z4880 u120 120),Z1063,Z1063⟩,⟨Z1829,Z5606,Z1829,Z1829⟩,⟨(R u113 Z2958 113),(R Z6877 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4078,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1302,Z5015,Z1302,Z1302⟩,⟨(R Z2028 u104 104),Z6008,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3166 127),Z7041,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4276 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1406,(R (R Z5199 u84 84) u86 86),Z1406,Z1406⟩,⟨(R u48 Z2259 48),(R Z6332 u108 108),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3380,Z7216,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z158,Z3637,Z7567,Z158⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4684 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u88 Z1649 88),(R (R Z5405 u86 86) u120 120),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u116 Z2681 116),Z6748,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3863,(R Z7717 u104 104),(R u15 Z320 15)⟩,⟨Z1141,(R (R Z4921 u84 84) u86 86),Z1141,Z1141⟩,⟨Z1894,Z5723,Z1894,Z1894⟩,⟨(R u126 (R u106 Z3003 106) 126),(R Z6910 u104 104),(R u126 (R u106 Z3003 106) 126),(R u126 (R u106 Z3003 106) 126)⟩⟩,⟨⟨Z512,(R Z4128 u86 86),Z512,Z512⟩,⟨Z1324,(R Z5064 u84 84),Z1324,Z1324⟩,⟨(R Z2104 u42 42),(R Z6084 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3240 63),Z7101,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z694,Z4322,Z694,Z694⟩,⟨Z1433,(R Z5235 u84 84),Z1433,Z1433⟩,⟨Z2340,Z6456,Z2340,Z2340⟩,⟨Z3436,Z7238,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3455,Z7248,(R u1 Z6 1)⟩,⟨Z703,(R Z4360 u120 120),Z703,Z703⟩,⟨(R Z1444 u84 84),(R Z5241 u84 84),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2347,(R Z6474 u108 108),Z2347,Z2347⟩⟩,⟨⟨Z164,Z3647,Z7580,Z164⟩,⟨(R u113 (R u65 Z857 65) 113),Z4704,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5422,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u120 120),Z6755,(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3875,Z7729,(R u79 Z340 79)⟩,⟨(R Z1154 u24 24),(R Z4928 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1905,Z5745,Z1905,Z1905⟩,⟨(R u63 Z3024 63),Z6917,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4142,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1329,(R Z5075 u86 86),Z1329,Z1329⟩,⟨(R u106 Z2112 106),Z6112,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3249 127),Z7109,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,Z7268,(R u65 Z30 65)⟩,⟨Z723,Z4414,Z723,Z723⟩,⟨Z1494,(R Z5280 u84 84),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6544 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3697,Z7622,(R u1 Z200 1)⟩,⟨Z924,(R Z4776 u84 84),Z924,Z924⟩,⟨(R u106 Z1756 106),Z5534,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2806,Z6806,Z2806,Z2806⟩⟩,⟨⟨(R u88 Z385 88),Z3996,(R Z7762 u108 108),(R u88 Z385 88)⟩,⟨Z1236,Z4952,Z1236,Z1236⟩,⟨Z1937,(R Z5793 u120 120),Z1937,Z1937⟩,⟨Z3084,Z6982,Z3084,Z3084⟩⟩,⟨⟨Z585,(R Z4194 u84 84),Z585,Z585⟩,⟨Z1364,Z5113,Z1364,Z1364⟩,⟨(R (R u106 Z2184 106) u108 108),Z6188,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7131,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R Z7336 u104 104),(R u65 Z63 65)⟩,⟨(R u79 Z749 79),Z4518,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1527,(R Z5332 u86 86),Z1527,Z1527⟩,⟨(R u49 Z2518 49),(R Z6632 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z262,Z3746,(R Z7662 u108 108),Z262⟩,⟨Z984,Z4859,Z984,Z984⟩,⟨Z1813,Z5561,Z1813,Z1813⟩,⟨(R u49 Z2920 49),Z6840,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4056 u84 84),(R Z7819 u104 104),(R u65 Z441 65)⟩,⟨Z1291,Z4985,Z1291,Z1291⟩,⟨Z1978,Z5956,Z1978,Z1978⟩,⟨Z3124,(R Z7011 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4242 u84 84) u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1395,Z5159,Z1395,Z1395⟩,⟨Z2235,(R Z6268 u104 104),Z2235,Z2235⟩,⟨Z3327,(R Z7181 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R Z7427 u104 104),(R u65 Z117 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4592,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5371 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6721,Z2594,Z2594⟩⟩,⟨⟨(R Z294 u86 86),Z3830,Z7699,(R Z294 u86 86)⟩,⟨(R Z1072 u86 86),(R Z4904 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u116 Z1847 116),Z5653,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2986 u42 42) u62 62),Z6892,(R (R Z2986 u42 42) u62 62),(R (R Z2986 u42 42) u62 62)⟩⟩,⟨⟨Z491,Z4092,Z491,Z491⟩,⟨Z1307,Z5024,Z1307,Z1307⟩,⟨(R u48 Z2038 48),Z6036,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u126 (R u118 Z3217 118) 126),(R Z7048 u108 108),(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4290 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1411,(R Z5208 u84 84),Z1411,Z1411⟩,⟨Z2300,Z6408,Z2300,Z2300⟩,⟨Z3397,(R Z7222 u108 108),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,(R Z7252 u108 108),(R u1 Z18 1)⟩,⟨Z709,Z4374,Z709,Z709⟩,⟨Z1452,(R Z5259 u84 84),Z1452,Z1452⟩,⟨(R u48 Z2363 48),Z6496,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z174,Z3661,Z7587,Z174⟩,⟨Z877,Z4738,Z877,Z877⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5467,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),Z6760,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3883,(R Z7736 u108 108),(R u79 Z346 79)⟩,⟨(R u88 Z1161 88),(R Z4935 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1919,Z5759,Z1919,Z1919⟩,⟨(R u127 Z3049 127),(R Z6939 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4154,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1333,(R Z5079 u86 86),Z1333,Z1333⟩,⟨Z2135,Z6132,Z2135,Z2135⟩,⟨(R u127 Z3253 127),(R Z7113 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3510,(R Z7277 u104 104),Z35⟩,⟨(R u15 Z729 15),Z4428,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1499,(R (R Z5289 u84 84) u120 120),Z1499,Z1499⟩,⟨(R u48 Z2471 48),Z6568,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u65 Z225 65),Z3706,Z7634,(R u65 Z225 65)⟩,⟨Z940,(R Z4789 u86 86),Z940,Z940⟩,⟨Z1783,Z5542,Z1783,Z1783⟩,⟨(R u127 Z2846 127),Z6814,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4008,(R Z7778 u104 104),(R Z401 u104 104)⟩,⟨Z1259,Z4967,Z1259,Z1259⟩,⟨Z1955,Z5805,Z1955,Z1955⟩,⟨Z3094,(R Z6987 u108 108),Z3094,Z3094⟩⟩,⟨⟨Z589,(R Z4204 u84 84),Z589,Z589⟩,⟨Z1371,Z5130,Z1371,Z1371⟩,⟨(R (R u106 Z2188 106) u108 108),Z6204,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7144,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3557,(R Z7348 u108 108),(R u65 Z67 65)⟩,⟨(R u79 Z753 79),Z4530,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u126 Z1536 126),(R Z5341 u86 86),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u113 Z2531 113),(R Z6656 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z269,Z3760,(R Z7669 u104 104),Z269⟩,⟨Z1023,(R Z4865 u120 120),Z1023,Z1023⟩,⟨Z1818,(R Z5574 u120 120),Z1818,Z1818⟩,⟨(R u113 Z2943 113),Z6847,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4064,(R Z7829 u104 104),(R u65 Z450 65)⟩,⟨Z1295,Z4996,Z1295,Z1295⟩,⟨(R Z2001 u47 47),Z5980,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z7018 u104 104),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z618,(R Z4256 u86 86),Z618,Z618⟩,⟨Z1399,(R Z5169 u120 120),Z1399,Z1399⟩,⟨(R Z2240 u108 108),Z6292,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3352,Z7191,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,Z7434,(R u65 Z128 65)⟩,⟨(R u79 Z787 79),Z4616,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1628 u24 24),(R (R Z5379 u86 86) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6727,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R Z298 u86 86),Z3847,(R Z7705 u104 104),(R Z298 u86 86)⟩,⟨Z1082,Z4910,Z1082,Z1082⟩,⟨(R (R Z1866 u104 104) u108 108),Z5696,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R Z2990 u42 42) u62 62),Z6900,(R (R Z2990 u42 42) u62 62),(R (R Z2990 u42 42) u62 62)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4110 u120 120),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1316,(R Z5033 u120 120),Z1316,Z1316⟩,⟨(R u48 Z2044 48),Z6056,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u126 Z3222 126),Z7067,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z684,(R (R Z4302 u86 86) u120 120),Z684,Z684⟩,⟨Z1421,(R Z5225 u84 84),Z1421,Z1421⟩,⟨(R Z2317 u47 47),(R Z6424 u104 104),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3413,Z7228,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R Z7258 u104 104),(R u65 Z22 65)⟩,⟨Z715,Z4390,Z715,Z715⟩,⟨Z1470,(R Z5266 u84 84),Z1470,Z1470⟩,⟨(R u126 Z2382 126),(R Z6508 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z182,Z3670,Z7596,Z182⟩,⟨Z888,Z4749,Z888,Z888⟩,⟨(R Z1733 u42 42),Z5513,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6775,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z366,Z3915,(R Z7743 u108 108),Z366⟩,⟨(R u88 Z1216 88),(R Z4940 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1924,Z5766,Z1924,Z1924⟩,⟨(R u127 Z3057 127),Z6970,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4160,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1338,(R (R Z5085 u86 86) u120 120),Z1338,Z1338⟩,⟨(R u106 Z2170 106),Z6148,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3257 127),Z7119,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,(R Z7283 u108 108),(R u1 Z39 1)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4460 u120 120),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1503,(R Z5313 u86 86),Z1503,Z1503⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6584 u108 108),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩⟩,⟨⟨(R u65 Z233 65),Z3726,Z7642,(R u65 Z233 65)⟩,⟨Z961,(R (R Z4796 u86 86) u120 120),Z961,Z961⟩,⟨Z1788,(R Z5548 u120 120),Z1788,Z1788⟩,⟨(R u127 Z2852 127),(R Z6824 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4028,(R (R Z7798 u104 104) u108 108),(R u1 Z415 1)⟩,⟨Z1282,Z4971,Z1282,Z1282⟩,⟨Z1959,Z5826,Z1959,Z1959⟩,⟨(R u116 Z3099 116),(R Z6994 u104 104),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z594,(R Z4212 u84 84),Z594,Z594⟩,⟨Z1381,Z5140,Z1381,Z1381⟩,⟨Z2197,Z6220,Z2197,Z2197⟩,⟨Z3317,(R Z7154 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,Z7361,(R u65 Z71 65)⟩,⟨(R u15 Z759 15),(R Z4544 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u126 Z1545 126),(R Z5350 u86 86),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u113 Z2535 113),(R Z6676 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z273,Z3764,(R Z7681 u108 108),Z273⟩,⟨Z1046,(R Z4873 u120 120),Z1046,Z1046⟩,⟨Z1823,(R Z5584 u120 120),Z1823,Z1823⟩,⟨(R u113 Z2953 113),(R (R Z6864 u104 104) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z471,Z4070,Z471,Z471⟩,⟨Z1299,Z5010,Z1299,Z1299⟩,⟨(R Z2024 u104 104),Z5996,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3163 127),(R Z7030 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4266 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1403,(R (R Z5195 u84 84) u86 86),Z1403,Z1403⟩,⟨(R u48 Z2249 48),Z6320,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3372,Z7198,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3632,(R Z7446 u104 104),Z141⟩,⟨(R Z810 u112 112),Z4644,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u88 Z1643 88),(R (R Z5387 u86 86) u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2634 113),Z6737,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3858,(R Z7712 u104 104),(R u15 Z309 15)⟩,⟨(R (R Z1098 u24 24) u54 54),Z4915,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z1885,Z5715,Z1885,Z1885⟩,⟨Z2995,Z6907,Z2995,Z2995⟩⟩,⟨⟨(R u106 Z504 106),(R Z4122 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1320,Z5045,Z1320,Z1320⟩,⟨Z2049,Z6072,Z2049,Z2049⟩,⟨(R u63 Z3233 63),Z7096,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z691,Z4314,Z691,Z691⟩,⟨Z1427,(R Z5230 u84 84),Z1427,Z1427⟩,⟨Z2326,Z6446,Z2326,Z2326⟩,⟨Z3432,(R Z7233 u108 108),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,Z7264,(R u65 Z26 65)⟩,⟨Z719,Z4400,Z719,Z719⟩,⟨Z1481,(R (R Z5274 u84 84) u120 120),Z1481,Z1481⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6532,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩⟩,⟨⟨(R Z191 u84 84),Z3683,Z7611,(R Z191 u84 84)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z4765 u120 120),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R Z1737 u42 42),Z5526,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2744 113),Z6785,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z377 u24 24),(R Z3986 u86 86),(R Z7753 u104 104),(R Z377 u24 24)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R Z4944 u86 86),(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨Z1929,Z5781,Z1929,Z1929⟩,⟨Z3068,(R Z6975 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z579,Z4182,Z579,Z579⟩,⟨Z1343,Z5105,Z1343,Z1343⟩,⟨(R u106 Z2180 106),Z6168,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3261 127),(R Z7123 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,Z7321,(R u1 Z43 1)⟩,⟨(R u79 Z745 79),Z4482,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1511,(R Z5327 u86 86),Z1511,Z1511⟩,⟨(R u49 Z2511 49),Z6608,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z244,Z3735,Z7648,Z244⟩,⟨(R Z967 u84 84),Z4820,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1798,Z5554,Z1798,Z1798⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6832 u104 104),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z429,Z4044,Z7807,Z429⟩,⟨Z1287,Z4979,Z1287,Z1287⟩,⟨(R u118 Z1969 118),Z5886,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3110,(R Z7002 u104 104),Z3110,Z3110⟩⟩,⟨⟨Z605,(R Z4222 u84 84),Z605,Z605⟩,⟨Z1390,Z5149,Z1390,Z1390⟩,⟨(R Z2212 u47 47),Z6248,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3323,(R Z7166 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,Z7412,(R u1 Z92 1)⟩,⟨(R u15 Z763 15),Z4560,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5363 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R u113 Z2540 113) u114 114),Z6714,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩⟩,⟨⟨Z284,Z3823,Z7691,Z284⟩,⟨Z1064,Z4881,Z1064,Z1064⟩,⟨Z1831,Z5611,Z1831,Z1831⟩,⟨Z2961,Z6880,Z2961,Z2961⟩⟩,⟨⟨(R Z484 u42 42),Z4080,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1303,(R Z5018 u120 120),Z1303,Z1303⟩,⟨Z2029,(R Z6012 u108 108),Z2029,Z2029⟩,⟨(R u126 (R u118 Z3208 118) 126),Z7042,(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4278 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1407,(R (R Z5200 u84 84) u86 86),Z1407,Z1407⟩,⟨(R u48 Z2260 48),Z6336,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3392,Z7217,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z159,Z3639,(R Z7571 u104 104),Z159⟩,⟨(R u49 (R u1 Z831 1) 49),Z4686,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u88 Z1650 88),(R Z5406 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R u116 (R Z2694 u114 114) 116) u120 120),Z6749,(R (R u116 (R Z2694 u114 114) 116) u120 120),(R (R u116 (R Z2694 u114 114) 116) u120 120)⟩⟩,⟨⟨(R u79 Z328 79),Z3864,(R Z7718 u108 108),(R u79 Z328 79)⟩,⟨Z1142,(R Z4923 u84 84),Z1142,Z1142⟩,⟨Z1896,Z5726,Z1896,Z1896⟩,⟨(R u126 Z3004 126),Z6911,(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u15 Z518 15),Z4130,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1325,(R Z5067 u84 84),Z1325,Z1325⟩,⟨(R Z2105 u42 42),Z6088,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3241 63),(R Z7102 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z695,Z4328,Z695,Z695⟩,⟨Z1436,(R Z5236 u84 84),Z1436,Z1436⟩,⟨Z2342,Z6460,Z2342,Z2342⟩,⟨Z3437,(R Z7241 u104 104),Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33851 ok33851)
