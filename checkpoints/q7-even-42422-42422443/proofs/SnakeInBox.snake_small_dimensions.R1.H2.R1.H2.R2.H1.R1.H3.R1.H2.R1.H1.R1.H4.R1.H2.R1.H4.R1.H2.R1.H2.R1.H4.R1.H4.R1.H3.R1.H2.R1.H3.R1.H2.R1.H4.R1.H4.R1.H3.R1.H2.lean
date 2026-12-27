import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s12145 : Store4 := (node (node (node (node (node (lf 57349) (lf 680005) (lf 3178857) (lf 1044950569250971730)) (node (lf 24740957921293) (lf 12987084341976450695200) (lf 136350381572208) (lf 8117450174931155845132)) (node (lf 2214830097) (lf 16846250155) (lf 7516553244) (lf 882796790993584166)) (node (lf 66524279136297) (lf 8658034785) (lf 136347495825504) (lf 66524279136297))) (node (node (lf 872488965) (lf 6241689621) (lf 3383707) (lf 8707493781512778776584)) (node (lf 12013723795) (lf 1990851) (lf 6443089936) (lf 8707628896098669903892)) (node (lf 125355399856260) (lf 7852679219) (lf 6442811432) (lf 8707908131370195288106)) (node (lf 12027736550504854511682) (lf 3473693) (lf 882786897200971796) (lf 12027736550504854511682))) (node (node (lf 7231862348606289805445) (lf 8120885273) (lf 10939383836) (lf 8707628889501600137224)) (node (lf 10268893331) (lf 15906676901) (lf 83570400231448) (lf 9003056024455457079316)) (node (lf 24741897609229) (lf 16712130791) (lf 1116992771199516716) (lf 1099008059235991608)) (node (lf 127556637982856) (lf 3522875) (lf 1098969576328912934) (lf 127556637982856))) (node (node (lf 10268778629) (lf 68725987057755) (lf 13087146028) (lf 6125057699778824273932)) (node (lf 3959660571) (lf 1908841) (lf 9150548914451132366872) (lf 1044925280483213348)) (node (lf 2007219) (lf 8389615675) (lf 1116992771199991862) (lf 2007219)) (node (lf 1613965) (lf 3244363) (lf 1044942872669577284) (lf 1613965)))) (node (node (node (lf 1106053) (lf 7852499027) (lf 3285391) (lf 1062972122370768988)) (node (lf 5301739535) (lf 1892581) (lf 963853888912556048) (lf 8117513225325939146764)) (node (lf 303139) (lf 68727060930605) (lf 6443089948) (lf 8560172046994641551398)) (node (lf 11585104751532957843482) (lf 3219847) (lf 882780300131205128) (lf 11585104751532957843482))) (node (node (lf 4630618117) (lf 135804116164807) (lf 13086588944) (lf 8707529810309797806088)) (node (lf 14161436819) (lf 7852597349) (lf 8322285584) (lf 990873288056438804)) (node (lf 22542605918217) (lf 16443662547) (lf 6443089960) (lf 945863679390810168)) (node (lf 98531217821735768159698950) (lf 3178789) (lf 1004423673115541524) (lf 98531217821735768159698950))) (node (node (lf 9597689991) (lf 8120967193) (lf 10939760668) (lf 8117450172732132589576)) (node (lf 14429642899) (lf 9003074085041038983332) (lf 963853888912719896) (lf 7231871364596804927524)) (node (lf 1400999) (lf 16577880247) (lf 117654187327532) (lf 9002956971651933814852)) (node (lf 12175256455500754599946) (lf 3195205) (lf 882803389875388466) (lf 12175256455500754599946))) (node (node (lf 5033517067) (lf 68725718605853) (lf 13087244332) (lf 8560027917512914272268)) (node (lf 119857170497674) (lf 16712016101) (lf 83570400690200) (lf 8117450188125295378468)) (node (lf 1351829) (lf 14020102025499227619420) (lf 8322285626) (lf 1351829)) (node (lf 15906414733) (lf 3195219) (lf 1099000917779185732) (lf 15906414733)))) (node (node (node (lf 1597573) (lf 7852417045) (lf 3506545) (lf 1099005860212703327)) (node (lf 1224996691971784716) (lf 1876131) (lf 2684583952) (lf 738671706507608084)) (node (lf 1351843) (lf 7584211023) (lf 119855089664028) (lf 990885382684344362)) (node (lf 614467) (lf 3293449) (lf 1044909887320743944) (lf 614467))) (node (node (lf 9463472261) (lf 1108007568553951382) (lf 10939662352) (lf 7231862342004387381256)) (node (lf 1946361877) (lf 7315693605) (lf 963853888912588824) (lf 7748515297854340235284)) (node (lf 57727112241161) (lf 16846315699) (lf 1117010363385823272) (lf 1098986069003108408)) (node (lf 1630405) (lf 3326245) (lf 1004410480049553444) (lf 1630405))) (node (node (lf 13355835527) (lf 120410684874907) (lf 4496654376) (lf 8707908112678497615880)) (node (lf 1677893641) (lf 6912794663) (lf 83571205570584) (lf 8707610890496253411364)) (node (lf 1958055) (lf 8121131113) (lf 136347495694380) (lf 9003056050843736145988)) (node (lf 1053962173196812426) (lf 3162439) (lf 122610311200824) (lf 1053962173196812426))) (node (node (lf 11476787339) (lf 8389369885) (lf 13087244346) (lf 8707610877302113878028)) (node (lf 221199) (lf 7181262891) (lf 1116976278794076184) (lf 8560280132286187012132)) (node (lf 134152365310100) (lf 2056439) (lf 117655261151318) (lf 134152365310100)) (node (lf 102158438020456222074355730) (lf 3408225) (lf 1044943972181205062) (lf 102158438020456222074355730)))) (node (node (node (lf 1204363) (lf 958533) (lf 3187075) (lf 6051162634893771505672)) (node (lf 5570453523) (lf 1892515) (lf 6442778640) (lf 9002749779680795328532)) (node (lf 1351717) (lf 1657395039200723052) (lf 8322416668) (lf 8560172049193664806954)) (node (lf 1663171) (lf 3457297) (lf 882782499154460684) (lf 1663171))) (node (node (lf 11074117765) (lf 991319) (lf 89620399128600) (lf 747672308692598792)) (node (lf 1237015) (lf 15638241477) (lf 83565836828696) (lf 9002902902068126203924)) (node (lf 57728185999369) (lf 16712114405) (lf 136347495825448) (lf 1062970465587003448)) (node (lf 15637995657) (lf 3309867) (lf 1098968476817285156) (lf 15637995657))) (node (node (lf 1122313) (lf 9224371956933029609626) (lf 13086867500) (lf 6272559594774731063308)) (node (lf 84122707067016) (lf 15638257831) (lf 83569326637080) (lf 8560054952304818077732)) (node (lf 16308953267) (lf 136905775554793) (lf 963870382258569270) (lf 16308953267)) (node (lf 1663117) (lf 3293511) (lf 1004413780731969604) (lf 1663117))) (node (node (lf 13624500363) (lf 778327) (lf 13087244366) (lf 990868890009927692)) (node (lf 1826971) (lf 15906726059) (lf 8321826844) (lf 9003056033251550101540)) (node (lf 135252212596902) (lf 8658067577) (lf 1117010363654537302) (lf 135252212596902)) (node (lf 1089988771729391762) (lf 3539297) (lf 990902975072010314) (lf 1089988771729391762))))) (node (node (node (node (lf 90117) (lf 958547) (lf 3211625) (lf 1044957723190165586)) (node (lf 9887652997285959254020) (lf 843877) (lf 83564762955792) (lf 8560172032700990390284)) (node (lf 6509830173) (lf 15772246187) (lf 136347495268380) (lf 990883183661088806)) (node (lf 66524279136281) (lf 8657969249) (lf 8322416736) (lf 66524279136281))) (node (node (lf 2483101701) (lf 7852498965) (lf 13086457872) (lf 6051198663690790535176)) (node (lf 14161207443) (lf 1990819) (lf 117656066375696) (lf 9002776801278559600660)) (node (lf 10847144904496058220550) (lf 7718199347) (lf 136347495268392) (lf 882803388063350834)) (node (lf 12027664488512300269574) (lf 3522845) (lf 891794096455729172) (lf 12027664488512300269574))) (node (node (lf 1105927) (lf 991329) (lf 13086867484) (lf 882780298319167496)) (node (lf 10268893319) (lf 16443547845) (lf 1116976278524985368) (lf 9003074038853966594068)) (node (lf 59926403964965) (lf 16712130775) (lf 136347495383084) (lf 8117459212916736180292)) (node (lf 1663051) (lf 3350935) (lf 1099000915765919782) (lf 1663051))) (node (node (lf 83572078723204) (lf 53332555816989) (lf 136347495268387) (lf 738667308461096972)) (node (lf 6107144219) (lf 66528037642281) (lf 963853891463200792) (lf 1062939679261130788)) (node (lf 12013838485) (lf 16846315739) (lf 1116992771468492854) (lf 12013838485)) (node (lf 1941725) (lf 3260747) (lf 1044957722250641476) (lf 1941725)))) (node (node (node (lf 1138821) (lf 6241804309) (lf 3408241) (lf 1098999263142862940)) (node (lf 1171595) (lf 1925349) (lf 83569326358544) (lf 9003001976861882023948)) (node (lf 319523) (lf 13429734148749317144620) (lf 117654187327516) (lf 8560280133385698639910)) (node (lf 516155) (lf 3260675) (lf 1004410478170505224) (lf 516155))) (node (node (lf 2483200005) (lf 118211661586583) (lf 13086703632) (lf 6125057697579801018376)) (node (lf 1220629) (lf 7047258181) (lf 136347764326416) (lf 1044916484390191124)) (node (lf 57727112241189) (lf 16577880275) (lf 8322138152) (lf 990899676335603768)) (node (lf 15503909063) (lf 3195173) (lf 1044916484390510612) (lf 15503909063))) (node (node (lf 10134560903) (lf 1549304248956272664) (lf 13087244316) (lf 8707745983091911983112)) (node (lf 14429642887) (lf 1892455) (lf 83569326522392) (lf 7748380198661611896868)) (node (lf 1400975) (lf 16577781975) (lf 117655261069356) (lf 8560280149878373056580)) (node (lf 12175328513094792527882) (lf 3227973) (lf 1004410480989077554) (lf 12175328513094792527882))) (node (node (lf 9597722763) (lf 8389402717) (lf 100066497790006) (lf 9002749775282748817420)) (node (lf 10478164982626875818004) (lf 136355080093924) (lf 1116976278525444120) (lf 8560172045895129923620)) (node (lf 2007205) (lf 14020102025499227553884) (lf 7516979278) (lf 2007205)) (node (lf 1062970471896088716) (lf 3277145) (lf 1004418178912763974) (lf 1062970471896088716)))) (node (node (node (lf 1138823) (lf 761925) (lf 3539313) (lf 1099005867393450088)) (node (lf 1224996691971784712) (lf 1925351) (lf 2953019408) (lf 7231862348601457147924)) (node (lf 1368227) (lf 1958123) (lf 7516979228) (lf 1044928579018096682)) (node (lf 680003) (lf 3293453) (lf 1062924286098661384) (lf 680003))) (node (node (lf 10000343173) (lf 1108007568553853078) (lf 13087146000) (lf 8560027915313891016712)) (node (lf 10268876947) (lf 6778560549) (lf 981868287690506264) (lf 8117450179329202356244)) (node (lf 31338833158153) (lf 16309182643) (lf 7516979240) (lf 990907372917112888)) (node (lf 13356277897) (lf 3162407) (lf 909817291058266148) (lf 13356277897))) (node (node (lf 11208417415) (lf 138003407855771) (lf 10939662376) (lf 9003056017858387312648)) (node (lf 3825410069) (lf 16040927463) (lf 819738701508034584) (lf 9002758795676143108132)) (node (lf 130853293572238) (lf 8121131065) (lf 8322285612) (lf 9003002015344788996178)) (node (lf 1663173) (lf 3211591) (lf 134148203995192) (lf 1663173))) (node (node (lf 13624270987) (lf 1810650) (lf 10939531342) (lf 765688906225369100)) (node (lf 86441664369572614215221262) (lf 16040960235) (lf 117653515862044) (lf 8707854084876131860516)) (node (lf 1499191) (lf 2056431) (lf 1117010363385905238) (lf 1499191)) (node (lf 133605092909203) (lf 3473761) (lf 1062958370959122502) (lf 133605092909203)))) (node (node (node (lf 1335435) (lf 565269) (lf 3391869) (lf 6124949611188743929864)) (node (lf 10134659219) (lf 1990891) (lf 136347495235600) (lf 747678905762365460)) (node (lf 88255274378863047984037892) (lf 1657395039200723048) (lf 136347764326428) (lf 8707746001783609655338)) (node (lf 1728707) (lf 3490065) (lf 990868890211549196) (lf 1728707))) (node (node (lf 13221601413) (lf 712729) (lf 10939105308) (lf 8560036922513145774088)) (node (lf 1677910035) (lf 15638241445) (lf 83568118530072) (lf 8117513229723985657876)) (node (lf 10994736873683535806474) (lf 136355885498596) (lf 136347764326440) (lf 1098999263142838328)) (node (lf 1908933) (lf 3277107) (lf 1004410480183771174) (lf 1908933))) (node (node (lf 22541666230281) (lf 9224371956382669815962) (lf 10939531308) (lf 666609714423037964)) (node (lf 10268885140) (lf 16040911015) (lf 83569326800920) (lf 9002776810074652622884)) (node (lf 1089971177395601554) (lf 16712122612) (lf 100063075106870) (lf 1089971177395601554)) (node (lf 14832722117) (lf 3342663) (lf 1004418178778546244) (lf 14832722117))) (node (node (lf 7453250302387237781643) (lf 778319) (lf 117658683834454) (lf 1044912086343680012)) (node (lf 1237135) (lf 16040943819) (lf 5234851868) (lf 9003074047650059616292)) (node (lf 135252212596886) (lf 8658067569) (lf 119854284406874) (lf 135252212596886)) (node (lf 1089990970752647314) (lf 3162467) (lf 1044946171204460618) (lf 1089990970752647314))))) (node (node (node (node (lf 90119) (lf 679957) (lf 3309929) (lf 1099000918718709842)) (node (lf 9463480452) (lf 876645) (lf 83565568262160) (lf 8707745985290935238668)) (node (lf 6509830169) (lf 9224444023324234301610) (lf 8321859612) (lf 1044926379994841126)) (node (lf 66524279021593) (lf 3162371) (lf 136347764326496) (lf 66524279021593))) (node (node (lf 1409392645) (lf 7852302357) (lf 10939072528) (lf 666607515399782408)) (node (lf 12013756563) (lf 8929278100447367282850) (lf 7516979216) (lf 882786895388934164)) (node (lf 1035927981061849222) (lf 16577896691) (lf 8321859624) (lf 891820483057057848)) (node (lf 12027736546106338197510) (lf 3359007) (lf 1004418175557320724) (lf 12027736546106338197510))) (node (node (lf 4764803079) (lf 794649) (lf 10939531292) (lf 1044909887320424456)) (node (lf 12282175639) (lf 16443547813) (lf 83571205537816) (lf 6272640672762163413028)) (node (lf 59926403964941) (lf 16712130743) (lf 6443089964) (lf 8560181070686570725444)) (node (lf 58829174300683) (lf 3547567) (lf 1004410480452206634) (lf 58829174300683))) (node (node (lf 2885787659) (lf 8389369947) (lf 136347495456812) (lf 7231862344203410636812)) (node (lf 14698111123) (lf 13282196222757368004648) (lf 981868288093667352) (lf 1098968476816965668)) (node (lf 16443138213) (lf 16846250203) (lf 117654187327546) (lf 16443138213)) (node (lf 1810573) (lf 3359055) (lf 1062957271447494724) (lf 1810573)))) (node (node (node (lf 1204357) (lf 7852417093) (lf 3457393) (lf 1099000919389798492)) (node (lf 1171591) (lf 1990885) (lf 83570400100368) (lf 8707908114877520871436)) (node (lf 352291) (lf 15906717924) (lf 119853210615836) (lf 8707908129171172032550)) (node (lf 565315) (lf 3285391) (lf 909801897895477256) (lf 565315))) (node (node (lf 4630683653) (lf 1108007568553951430) (lf 10939531280) (lf 6272631650169745866760)) (node (lf 15944596496403) (lf 7047258149) (lf 83565568294936) (lf 1062930883168108564)) (node (lf 31338833174537) (lf 16577880243) (lf 117654187327528) (lf 1044942872669356088)) (node (lf 14430036103) (lf 3227941) (lf 1044957719029415956) (lf 14430036103))) (node (node (lf 11208302727) (lf 1794139) (lf 2953117731) (lf 8117513223126915891208)) (node (lf 14429905047) (lf 7047274567) (lf 83570400264216) (lf 8117315080136474017828)) (node (lf 1958059) (lf 16577650871) (lf 1117010363385823276) (lf 9003002007648207601732)) (node (lf 12175328519691862294538) (lf 3293509) (lf 1099000916571226162) (lf 12175328519691862294538))) (node (node (lf 10403029131) (lf 6510321693) (lf 13086867514) (lf 747674507715854348)) (node (lf 10478164982626875817996) (lf 7315742795) (lf 83571205996568) (lf 8707745998485074772004)) (node (lf 2007189) (lf 1056879) (lf 136347495694414) (lf 2007189)) (node (lf 12322920488879339945998) (lf 3318163) (lf 990900776048754758) (lf 12322920488879339945998)))) (node (node (node (lf 1204359) (lf 958557) (lf 3252619) (lf 1099008059235991647)) (node (lf 1224996691971768328) (lf 1990887) (lf 2953117712) (lf 7748371182666264117268)) (node (lf 1400995) (lf 1958119) (lf 136347495694364) (lf 1062942977796014122)) (node (lf 1614019) (lf 3375377) (lf 1098953083654496264) (lf 1614019))) (node (node (lf 11074084997) (lf 9076798001593970114710) (lf 10939760656) (lf 8707601867903835865096)) (node (lf 10268876933) (lf 15906709733) (lf 83569326391320) (lf 8560172037099036901396)) (node (lf 57728185999397) (lf 2007157) (lf 136347495694376) (lf 1098993765584617528)) (node (lf 1908935) (lf 3309863) (lf 990882084351082532) (lf 1908935))) (node (node (lf 13355901063) (lf 9224371956933029675210) (lf 10939760680) (lf 9003074032256896827400)) (node (lf 3825410057) (lf 16577798375) (lf 819738702581776408) (lf 765702100364902436)) (node (lf 11289920813158002606098) (lf 8121032761) (lf 136347495825452) (lf 9003074085033454960744)) (node (lf 1810635) (lf 3227975) (lf 891820484734795844) (lf 1810635))) (node (node (lf 11476885643) (lf 794719) (lf 13087146062) (lf 7231889365801174908940)) (node (lf 1269911) (lf 16846266603) (lf 6442778652) (lf 9003001990056021557284)) (node (lf 100617327796375) (lf 2023663) (lf 117656066457686) (lf 100617327796375)) (node (lf 1089990970954113218) (lf 3490145) (lf 1098987168514957382) (lf 1089990970954113218)))) (node (node (node (lf 1597579) (lf 958485) (lf 3416479) (lf 6272523563778688778248)) (node (lf 10403094675) (lf 1925315) (lf 8321826832) (lf 9002758786880050085908)) (node (lf 10773348921001831055364) (lf 1657395039200706664) (lf 3892674600) (lf 8117513241818613563434)) (node (lf 1459221259480481796) (lf 3522833) (lf 1004423672578670604) (lf 1459221259480481796))) (node (node (lf 11074183301) (lf 8120967255) (lf 13086588956) (lf 8707610875103090622472)) (node (lf 1677910023) (lf 16443613413) (lf 963853888912687128) (lf 9002956945263654748180)) (node (lf 15771984011) (lf 8121147447) (lf 963870381587218476) (lf 1062977062656868408)) (node (lf 1613961) (lf 3309875) (lf 1004418176765280294) (lf 1613961))) (node (node (lf 9740061028098481635332) (lf 1810525) (lf 13087014956) (lf 8707529812508821061644)) (node (lf 10268885128) (lf 16577781927) (lf 963853889584152600) (lf 882795691481956388)) (node (lf 1466533) (lf 16712122600) (lf 1116992771199860790) (lf 1466533)) (node (lf 1810629) (lf 3162443) (lf 990899676537126980) (lf 1810629))) (node (node (lf 1155085) (lf 1827035) (lf 10939662432) (lf 1062926485121597452)) (node (lf 122056126677134) (lf 16040943787) (lf 117653515894812) (lf 765703199876530214)) (node (lf 135252212498582) (lf 8658067553) (lf 119855089713242) (lf 135252212498582)) (node (lf 8929206034056095482002) (lf 3228003) (lf 1098989367538212938) (lf 8929206034056095482002))))) (node (node (node (node (lf 77978150488493595035746308) (lf 6241804357) (lf 3244397) (lf 1044957723861254236)) (node (lf 1140973575) (lf 106994141370981130044981282) (lf 83565836697616) (lf 8707754992490189996044)) (node (lf 6509830161) (lf 1941613) (lf 100063880069148) (lf 1062940778772758566)) (node (lf 11585104751532957909018) (lf 3187075) (lf 136347764326512) (lf 11585104751532957909018))) (node (node (lf 2483134469) (lf 1761367) (lf 10939105296) (lf 8559955857719852957704)) (node (lf 14161240211) (lf 7315726437) (lf 136347495694352) (lf 945837291111645204)) (node (lf 31338833174565) (lf 16846332147) (lf 100063880069160) (lf 909834881834975288)) (node (lf 12027736550504384708614) (lf 3473695) (lf 990873288258060308) (lf 12027736550504384708614))) (node (node (lf 4765048839) (lf 991257) (lf 13087146012) (lf 1062924286098341896)) (node (lf 14429659287) (lf 15369543845) (lf 83568118562840) (lf 747687701855387684)) (node (lf 59926403915789) (lf 16577880279) (lf 136347495546924) (lf 8117513256112264724548)) (node (lf 12175328519692063694914) (lf 3178821) (lf 1098971775352168490) (lf 12175328519692063694914))) (node (node (lf 5033271307) (lf 6241869853) (lf 10939760684) (lf 8117306059743079727116)) (node (lf 14698111115) (lf 16712016103) (lf 981868289972715544) (lf 7748515306650433257508)) (node (lf 16443138197) (lf 138004951548122) (lf 7516979258) (lf 16443138197)) (node (lf 1941645) (lf 3457359) (lf 1098986069003329604) (lf 1941645)))) (node (node (node (lf 1335429) (lf 5570600981) (lf 3482023) (lf 1062977062656868447)) (node (lf 1224988445433233416) (lf 1876163) (lf 83571205406736) (lf 6272631656766815633428)) (node (lf 417827) (lf 1957999) (lf 119854284357660) (lf 882798990016839722)) (node (lf 581699) (lf 3293443) (lf 1004423672310235144) (lf 581699))) (node (node (lf 4630814725) (lf 999917328870719638) (lf 13087014928) (lf 738665109437841416)) (node (lf 15944596496389) (lf 7315693637) (lf 83565836730392) (lf 1098959680723943444)) (node (lf 57728185999399) (lf 16846315731) (lf 117655261069352) (lf 1062957271447273528)) (node (lf 1035945575395639430) (lf 3309861) (lf 1099000914557960212) (lf 1035945575395639430))) (node (node (lf 11208351879) (lf 121510733439131) (lf 10939105320) (lf 9003001974662858768392)) (node (lf 1253401) (lf 7047274535) (lf 1116976278525018136) (lf 8560036937906308562980)) (node (lf 1368207) (lf 2039929) (lf 7516979244) (lf 8707908145663846449220)) (node (lf 14698504331) (lf 3342661) (lf 107758515421240) (lf 14698504331))) (node (node (lf 11476770955) (lf 68725987057693) (lf 13087146042) (lf 8560036924712169029644)) (node (lf 270351) (lf 7315742763) (lf 1116976278525575192) (lf 8117513238520078680100)) (node (lf 16443023509) (lf 1007727) (lf 8322285646) (lf 16443023509)) (node (lf 12322920488879339913230) (lf 3375457) (lf 1004423676470984774) (lf 12322920488879339913230)))) (node (node (node (lf 1335431) (lf 761877) (lf 3473785) (lf 5460866824533992112136)) (node (lf 1204243) (lf 1892547) (lf 117653515862032) (lf 8707601874500905631764)) (node (lf 1466531) (lf 1657386792662171752) (lf 8322285596) (lf 1098971775351849002)) (node (lf 1630403) (lf 3408145) (lf 666609717040283660) (lf 1630403))) (node (node (lf 10000375941) (lf 794711) (lf 13087244304) (lf 9002749773083725561864)) (node (lf 83572884127876) (lf 16443580645) (lf 83571205439512) (lf 9002893894868871446548)) (node (lf 57727112224777) (lf 16712114419) (lf 8322285608) (lf 1044956066809086008)) (node (lf 1630345) (lf 3162411) (lf 1062939679261450276) (lf 1630345))) (node (node (lf 13356032135) (lf 8191345281055680184474) (lf 10939383852) (lf 6051198665889813790732)) (node (lf 84122774184073) (lf 15638257863) (lf 819738703387082776) (lf 7231889378995314442276)) (node (lf 12282388627) (lf 113643749955258445950943288) (lf 136347764326444) (lf 12282388627)) (node (lf 1941707) (lf 3260743) (lf 909834883244310596) (lf 1941707))) (node (node (lf 13624369291) (lf 778331) (lf 10939760718) (lf 882782497342423052)) (node (lf 1269903) (lf 15906726091) (lf 136347495235612) (lf 8707908128071660404772)) (node (lf 135801968418983) (lf 137455464202462) (lf 1117010363386036310) (lf 135801968418983)) (node (lf 981902380672499858) (lf 3514795) (lf 1099000917913403462) (lf 981902380672499858)))) (node (node (node (lf 7158066364012550996100) (lf 7852499013) (lf 3539325) (lf 630578718380752904)) (node (lf 14161191059) (lf 1925283) (lf 136347495268368) (lf 765693304271880212)) (node (lf 10773348923200854310916) (lf 1990771) (lf 5234851880) (lf 9003001993354556440618)) (node (lf 1630279) (lf 3391773) (lf 1098955282677751820) (lf 1630279))) (node (node (lf 13221798021) (lf 6510272537) (lf 13086703644) (lf 765686707202113544)) (node (lf 3691192343) (lf 15906676933) (lf 83569326489624) (lf 9003001981259928535060)) (node (lf 128654337392778) (lf 16712130803) (lf 100062001020972) (lf 1099005860212703288)) (node (lf 1908873) (lf 3359035) (lf 1044926379995160614) (lf 1908873))) (node (node (lf 10268778631) (lf 6510321755) (lf 10939662380) (lf 9002677717688710758412)) (node (lf 10268868744) (lf 15503777959) (lf 963853890657894424) (lf 990882084149461028)) (node (lf 1466517) (lf 16712106216) (lf 100063880413238) (lf 1466517)) (node (lf 1941701) (lf 3195211) (lf 1004423676336767044) (lf 1941701))) (node (node (lf 15944059559947) (lf 1827031) (lf 10939760736) (lf 1098955282677432332)) (node (lf 2214830105) (lf 16846250187) (lf 6442811420) (lf 8560054953404329705510)) (node (lf 31339772715033) (lf 8658034801) (lf 119855089844314) (lf 31339772715033)) (node (lf 761939) (lf 3260771) (lf 1004423677276291154) (lf 761939))))))
set_option maxRecDepth 524288 in
private def p12145 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf1c0c645ad85f20c322d2c7db0b5207fc2d244e78b5a181c27387db03fe180a2d6c5ad03ba178a2d6c4e70fb6180c13e820704e6181a0d2c04705a20692273c61309ce08742d644e78c261f64101860289cb004c04244b389661f7c272826f09cd1f7e131826909d91f7613e827287eb0e0c3be83f506351f6613f827d0fb11f6e19487888fb3027c0fb44b7806a0b1a259c4b3096e12d2172c2ab06aa04bc172410b808e042a320c1410c81064603382ed03211f5e166804503491f5616682e4823f0acc017811e8fa70a6c19d47d18766042a1d6c14702350c2e1d6830a879f0ca418143ab8756101a1d7c3cf07621d921d5c3af07270f340c6411d855a0eac08e408380ce0ebc1c980828f9f0b3409147cd86520cea3e5c0a90666056a3e4c2c502411e1e16687868f8f1dd408d433183e608d2196c33106591f161b0836a88370b8420d81c0830f03841b081868717041c1c545078a3606042834579849208fc2bc47c38c8e034435647558f861cf41a987548f870d441aa874088430b8c21044b784c212da051c0a7014603f23e0c17b018a057c06d47b38f66063205ec383020e02f2079c0f301211efe01880848f7b0c0409f479d82061e721f3c3e707e51eee06682328f73031c11947b784d60db2206c37d08191ed60e780e704b1107e1bd8101061202041fc441b80b2024a1dcc41b012503b60708361083e03b21b6c30906d9001e00383b88f670b941c483c880930124031438b8112024205ec31101120fe205dc0bd017605541c6838a82eb03f40ba815281e70e64079432d865a0dda1d5c2e507120eaa3d7c3a9023d1e76137837d03410626070836103110eee13f83ba8eeb0ec41e740f184de040c040877d0eea0fcc07883990121107e1b583a38746107a3bdc0ed07430e84048440d881a06820f6c31103d91dd6081877486db0dec3bd877c863b0dd41194317863a0db418b477b87e20fcc1fd83fd06d60dbc18c47758efa1dd4076475d81c203b2210c311063510760d083f587ea104220dc3e50729106616c878a882b024c209c39d06350e861cc83a0881f03ec06e440d86d60fec1f840498092012c07e4409856a0baa1ffc75d0ef90fe60488319073b0e7420943f7806202141f6c01300c50f16044809287830f041fc43c3806e0212140c1130f5d07c6089808c83971eac3ce41af828e1dea034c2f100d10476084811c8277043409d41a184ea0a02091c18f0341042e0858122832306440e5419d832e06ba0c6c18d0339068e0c781a2834b063c0d241a9831e06a20c9c19303e107b613d81ec87830f141e0439d878a0e721cdc3f707350ec61e183b0800f0fb4003439387da0e4a1fec40f08190f9e20783e687f7107420d438f88420e3a1f2c42107c90efe21083be87d710241f543e1882a0f821d2c41907490e1620c8384850f0ffc14343a787fa0a1a1d2c3fb050d03ce1d380f2871f0e940794007871e001a1c5c38b000d0e161c28006830f062c0c34189831606220f7c27b03dd07260c881c8839b06440e641c78322071a3c5c1130f151e460cd87908efb041c3be477786661dda3b2c2b10ec9069e0c781a684ab09f412a41d1833207420fac19b03e904960898124827f045409f41fd833607f20fbc19b03ed08d613f8234846709fc119423184fe08c20adc11702b507ee0cd81fa845b09fc116422f84fe08ba12dc27d04b5095e13e825684b309f412c47ad832e1eb23d8c2c10edd1e260cd878880f3045403c440384fe100a3d7c759024a0b640e0476b809a1daa3d6c05705be06ba046c08d0116007a0bdc0c502f51eae101821d04321ac20fcc19b03f11ea608880350f160a2409047a781c203aa3d2c2110e8d1e8e08183f901d60e8e1e283a28f43090c11c852c89bb091c121823909b91e7e16c82ea858f0b04090403f858e00fa3cec6b7040a1d223cdc6bf0e9a083c3a941f9866607e23ccc5af0c0a083c2f441f9815207e23cbc03707b11e5601a8793809a018a3c8c09f03f51e3e01980b70f1b0054031478b809a04923c4c27d04fe07d216dc2dd05b60dda0aac10f02a90e460cd809f03f10c0e0cd81f880bb0b3402282e500ba10141f6839080f30c0c03c813e8f0f0aac1724315862a0c4c1524785835e0702253c4a7010214523c1c0d501a2196a3c0c63f01a21a7a327c37106b90f361f683cc8c9b03d406e403f807e0482324c64d0c9e0834324477f85160a341b3475985be1d623bec27507060a023bdc2b105de0434032876502760edc1d4406980d204ea3bcc779026604b436447798e0204a436e4777815207f23bac3f1073f10741cf4773818e03723acc1130eb10fd61fb83f48ee30aec3b7c03902411db606280dc823b0ab408e41a785a2011c0d3476b80ae0702203c10902390eb620383ac8ed304dc08d4767870e0f1a3b2c109004e1d9208fc109023d101e20a84068ecb051c08f4763869a03340bd476181ae03f2201c34d019a08c21eec35906ed0f660378084813b05ac357409b813a026c07e43b5876a0fb41ec43d188320f721c3c38707a10ede20c83b68777031c07e43898712100a1c6c38d07750f4e1c483d28ebf0aec090c11102410ece20c83b28ebb02541f98399881e0e62065c0c90196007a3adc0c30182007a3acc057024913861228243046e13823abc1ff04261ca208dc1090235) (ReplayFast.packedGroup 6 0x40412e80ed08ea02240488397073e1d7423740ed83320204080825d01da11e4084847081db0204080837b061203b4306846c833310bc2198423020609741c181a107e20fec214842b0706097421b801d86121f12008c01d002202140cc828f053a0c320ccc195033207aa306c0890622107a304c0c7045d103619c835e85eb09bc081840c85e70bcc17a83768bff0ce41644571848a15c22f5c37506b90aae2f582ab0dda0a9c3754531848608dc29845ef8e52177e10187308ba31adc10a86b28463086c10c86c283e707cc10d86aa83e705bc11841ab805a0632064c197035603240f9423184321cfa0f9c23103e60a922d4c6e106a21b922d2c343046116763b382ee8b1f1d042c7867e877305943b143af865607ea077c029055e0eba04fc32d02b50256019809e811f023c0778094838b02241dc81c488130e14204458f828a1c5a273c34506b90cc6344871d02821bba185c2b3055a1cb2145c29305160baa14cc29905220baa106c6190e361bb40a08684812f0ac4185833080bb00f43af4025804a08342ef402589ce163c01281b10bdd00960f0859d0b4a00940ef86090b4a0a9c02e8131012d01762d280d100ba0d542e8420d841a18343ed82010bfd0836112820d0cca16a2273c1bb09cd19963ec85fe8c8b0ad41864407880e046a320c16d01b518fe0b0876281cb039c072463d856e0cea072c0e5003d1466019851886c70d8c1b282a48b7b002c2de45e380720212001c27b04ee000a05bc0290bc618da00ac015016d000e1ea838707c20f1c0e48003031918de13d82770c6d18ee13d827705da071a31cc27b04f21f3a31bc0670391027e04f801e8c6701140d141cd85da07321a5c34506ed0cbe1a5823286570cbc1958376846b0d1c1bb832f04690c9e16c8124864b0c9c19283768c630d0419f82a48c5b0d0c1194573857a1f4c186438585120a4c186434d85ea0c32134c57b0b0609a42894349855e0e12155c2b305550cc6158833082fb0d242b9410d869a05f205fc0c9021902ee05f80ba86d70dac3c2462b828e1b52310c12f026a1b3230ec7030e6e04ac36f44c9846e091426446198c32051c0a286d68c3319d40a186648bb31bdc2ec868c8397072c3d5821b04021af2128c07704a203a21d5c2b3005e0eaa20ec23709bd0c661c1841d063114b611d852c8c2718dc10c86308c0f04e4096870c8b630aec2d846058c0e1b8c30286348c0f181c30281270c79181e32381290e0d1816099812d0da1180e371867d02821c522edc5db028a051c316411f823e1dd417745e98bee17a4319862b025e18ba2f4c5e9026a049c31d45e98bd219122fbc5f7027204b409986ce8bef17dc36381310dc117de09b81290e090aae15782ab0ded17ae15682b105661d3a2f4c12b0c71176e30e81430c3117660a087208b9b1884320863481530ccc05445cb8c7e050c31745c58e1e050c36e43f58d76083435943c185660fd21b5c197032a0702075c36101c203ac1b541898f3a0f040c440a9815207ea0d4c047035107be1be81ee8a33027c05b423f847e171428c84e88b8b092412085708a3308f426f419b833614622e1c06d00d603f206cc75b01b2007a2dec019016d036605980d889bb137426782450aa116ee179830c8b630b4c175458b84e607aa0cdc19b032e08b22bfc11703360ccc152445d88b61174152457382b205ea28cc0cb04651376123824309950e8e11984dd045903ae1d180ea89cb1e8c0d044e182b605c226ec0c903f5095612c825501ca0c0a08ec2cd023906a616881a882fb03340be44078fa20ea21fac02f07e9042e168810a87eb1f1c177423f8b0213bc11f857687cf014c09243bd80da02121d6c4c1048a14ca1d2c3a509de09142c043a5848e090c27443a1801213921c9c01901090e3615587b284ff0d1c13f4385805206320fbc4dd03ed0cc601383ac85e300ac20342e5859e0b92177c2b30a3104ee0a2813a850f008c301410d868e0cc2034c10d00d104ee03282ef027509fe15182a10196007c0d6823284230d343dd420f85a60b541bb41ef83420f9c0f7405180a203f20fbc4e109d6138411d857283a30c241bd8318838b022418881ee82e701bc09f415586220fd2084c08907421d72055c0310f25025e10d80970fb617dc10285da812f083c01582ad021217dc2bf818f0b7a09fc13e80ab0b7617a410885db03361ddc0fb87890b96025c00c8295063e0a6c0e885d9038a162c3c5817302aa0e34143814905e21712055c20f00560ab42fb80ab04fe09f411287990b86066c3bb81f70f12173404b8015052a0c7c1c9815502e604920e2c2ad0212063c02285eb07520e1c1c283a5038a1f5a1c9c3930779083e2fb820f043608742f4420f841e17dc3ed821b0bb5083e2fb820f042216c40b585e88bef07742fb87db042e087430645f7842e08142ff457f8b4a0874102857e897b12fc11b84bc8bd704dc203457f8bee1f6c2bf45bd859a0b3c2f585bd0bed17ae10e85a48b7b0b3416787db0afe08142d2457f84fe16f43d685ea8a3300bc0c643ff820e0ffa131c2630a310ebe1d7818c84c715fc13185828c070ab43b445af8066018a2d2c7dd0b4a180c2d482150b5d180e2d286030fb207fc10a86048bef09fc2e187ad0bed180e2d286028b1f06f42c746038fb217fc101860c8b4b05b42d245e387a2)) (q (ReplayFast.packedGroup 6 0x16e28b80b10c4a016c254430782da096a11dc41d061208ec2ba425b81d606ec212841d047615d418480ff8e82086439740eb85d20d342dd83dd01d6109420e40eb884a0c1c11d825b0aea03fc058827106f603ac2b24485832a114e10c846e832f0e440cb441f84761562209c427082610dc218441385c2114c20f8245098212ec20980810959107e29985290622022427a841f0a6d114e24c82450909110e1a180548807114c0cc43e786121812094c2dd02521a6a16ec75907ce18b2116c4030eb208b411782dd07cd0a3e1478147028604a416880bd0df90a3e183862f051e051c05e861e875f135418484d684bf099c135825e84c7098c221431d8536125a17fc237048a138a149c575047613b212dc50b047612d2111c2930f160a82052c0e504b5028605080a4841705fc2b14209875e0824111820a81f30af423340a381f2028a17dc2fb05fd0b6e1a582da846b0c7411a44bd8606072a24dc42f0c79107624d841d09d1126e11d8570885f0a542174497851a0c32240c00d0f1911fe00983c286f30dfc1bc442186fe108204bc147012d0fb600583ec84c7084c13144438886174222fc45f0d4a081439442638432098a22fc20104361a9a105c20b08be1d22052c0a501f9117605980da875f1e6c22e87a50411028e05183ae8373005c06381b901b911f61378556847311f42a882390a9111f612182370a9911ee05a80b3003d11e63bc864282631c04098864286cf039c1b3447784da09ac27c4475864a0cea11ac235065e0a92239c7010dba04ac3964471825e04d436441938326198a237c70f0cee050436e425f84be1442236c289052a0cea04dc3e5003e026c06d446b8e5e19dc0a2870e87170e040cc8133025a0e2c3024459828e1cba229c1390266176433481450db10e063018381028a18aa1c0c663028619ca13fc5bd0785032622c8452817f09fc06480be86f30e041bc858284c7110c35f40d9816a0362130c26304de0984287446986ea0d6a233c2f3061909f63d0827c85b70b6c09244618eb218fc3d6445f8442082222ec209044a1e6a22dc0d501a618a222cc78301a6185a22bc32b08ab028c18144538f06187a225c44b089f113c11082230e61113e39582250e75112e04e84498d4a111e10f86a8888b146c13585148887086c10e82170e990966072825885ff0bfc1bb4441867205c221fc6dd0dbe088434842078d5a085c39c40cb8d921b3410386ca80ef032c117407380ee01cc21940f984a603e221ec0e5039e01ea21dc0c501f90fd605980b50119014e0468152809f014c02780fc84130fd410486bd043e1ac2104c20704121ada1fac3f50d7d01d603a80fc868b0d143e04439857a19141a685bb07ba0a2a21bc34306b908ce0db823280a3014406a80d10d21014631780d30c4500960128050809300940244429804a10a2179c02505e50ebe01283ae813f009404f4235804a08d221ac0250b850cae012832a864b0094192434b804a0d2a219c0250ec1083e012820e865b009419640a3804a028a0bac02502e90b6e01282da87bb00941ee409b804a026a1bbc02506ed03f601280fc886312f4122852c885f0a34175442d828e0f0213ec5310a69009613e87dd004909f613e8267085a097c1328516885b09f4133851104d614321fcc08906220c241fc442b80be007a214c03100910ce619c83370549109e2138243048a130a213c4bf048e14d2212c34306b5108e0a286fa86370e0c18d40558992132c11d854880a3015402843b585d20b9c1524095876a042a008c01101290d8e008836281cb0044072441b802218c206cc01101b10c56008831483e300440f843e580221d6a065c0110195007e008801e854b004415243958d5604ac348438b8cc20514362429f825e1b6214bc0290ccd07b637e812b0e25064e336812b0cf5045e10a8296817b01bc3de408d8022003c04640bb8206139203ec10f0175003e0078473085a022422d847d062211fc20f8444802f031c316400f80fa02f403e8423022e044c08a819308d6003c00b81bf022317ac1af815301f6190200bc7730835003e22f8453002e0444148829f022a003c031843900b605fc186828e817b090c240407d80fa10942118467020e0444089845708761e7413783f302aa0e6417085f7078901f6212842302220a4414f8113022a0c3405e807d010210a422440bd817a11dc1c5839907e61df412e81ec817b03c418480bd088107b6148829f061a044400d8113001e11dc044838b08260e5417083e50bd207b40de81c3010a07aa209c3830622104c1c544258846113c3db8454884710c4213842502220a4414f8113022a108c21a830d08530c243028603037e176409781350da1108e00d800f0109106e11b847a882b1c1c39e812b0dc50b4633686630252187a150c31302a50a7624d8497047a126214bc21904061d1a0ffc215042607fc3a4426784ce09c4136857c851f172c32341998bb617320cbc5ef0432080439a40f581ea036a0cac6e50e2e050433f40f981f20dda0c9c34502f1042613c8277032503b6168840681230dc41ad401d86fe022418882e308290046048801104ba110c2258447062210f41bd81d108160fec00e843e812300440cc809108d20974150828f053a0a5c22e8459011204040ca81970f3a0fcc1cc846108360552048c1990102) (ReplayFast.packedGroup 6 0x5c40ad812d801a0e4a078c27f0071034e1d7818109e10326064824902fe1582064c4ef0153060426a40398122021414c828b00721d7c15d85b100160bac09f82d703ee08d407d81528073104c01c808505160244054842f071605c40a580a10816056a054c05d01920e2a048c413004a00e404280a902a21e7c15d827f02e205240488177029e05d41bb81f70efe094c11640a98f3e0ae415d814901510216078803d010a0adc1ac8337025a003c1738363036a0e8c069412d801e0cdc15b831507b9034e122805b846e016a048c3a1064d02163b8809108d209fc0b8834b01a6027c035800d0109034e19680d281e303c401f813081e304b408a81f3082600940968039037603c2096c1bb025a04c60b4875f02d600341ad833f068612f2096c1bb00720094209838b001e0b640548359067204b41bb82fb06ca162a054c20d033204cc054412d82a20e2a078c149017b181405e8613025a1de410c86d2817b049c09981470c3502a610c866b08461b6a04ec133025a1b3201cc03d048a102401c8237084a016e258848909be03c42714039856e0d642334025813a02f402d803f02d6070405480390ede0ef414481cb004a178c1b5822b086902a604e80bd00b6104c0b5803f02c202a40b981490262058e10c821b0d5d0586355872d044a1cfa054c03f02d60b5202dc0bd082617a402d8161015207840bc40a98bd205241c081df08c2070202dc413017a17a40a4800f013a05c41af816300b607dc0f381c1045a0b2416f815104520ccc05482a506c60bec182405b82c602f41af841300b600f40f48307074a0c2412184f082c702f420985e90292058c1c040bd813a059405e803f0ebe1dc40b5800b02e6081c145813e840f02f40b58469013a059401f877102e6072c1ad832b0686052c22a417388d6163c11280ff8d5a1a7c0a2865a817b027412080ff017a0a2c0b940bd829a02f41ee817302e20a6c0a580d281ff081c217863d02ca081c0dd805b007a0e9412180ff061213c2103c1bb08260594007809d040e181423c825b056e0cdc18a83dd051e086c348425b82e2024423481cb06961f2a103c1bb02ca003c04e805b05b2096c15b820706c605441ee420784e612cc103843f02861c4212dc1bb02ca09041748469012202740b882d904b615fc0e5425b83b20c12120c165013a104c1c081490c0a0b440a386910376086c23c41f3866e0ed40cec2fd06020f720b2c09d02ca10240b5864505361d7c006803f03960d6c1a1830282cb0ad42d681e7087206540dd845281d7084416e409d82d203ac20985e90292059404e41798ed6070414082df0ec60daa0b2c27f082603ac2f4814902da058e0ef848481d7058c3cb805d01d602720b1c05d01d605b420983810292181416881470dca06ec10c847881d70ad40b4816d0b5a06ec0b240d3869602840ad40c98b7a04fa04ec27f0701016e122803d8826016c04e803d0192058c06980eb09d609040b5875481d70614075858106121612069c0d309d213ac17182410ca204cc37b416382f2058c0ce84eb0302091c269419d830a05fc123855c82f30cf4069c18501aa16042c283090ca204d431a40c9813a016c20980d3007e032427484eb05c607ca064c03d02f20324075417982d2034e01e809d08260c1c1208413013a00f418380c980b60e94184819c807b027402d841302f2034c01f82c7007a0324275818109a6096c1dc81f684b713a417183530d82086c3a840c9858e00f43d88185094e0322069c31700a213a4275835305c615cc19a405181aa034c12d8050862f0c5c19ec4e909d606041a982e309a60cd40b38246866b1be40998652862f06140bf855d02be091a0f9c1f30e5905e60bc816b02f20b1c01e803f05ab078c22542478ec607da0bcc17900b615ca11dc1f703821d8c3ac4179813a104c2f481df029205960f38484813b016c209828b013a08ec3af87710576002c01e82eb0f3e0b5418b833502ca05e412383e709d60604269424785c2091c27484eb09a60dfc19e8357082e0ff421084da862f016c11d82bb05d60b543cf8413062e0f9c275818109a6102e08681f687cf06140bf855d02ba05e218bc05b047600fc3af803d00161dc404e828b048e090407f4247819203ac0a2813f0f0108ee02d849b04750906274830909d908ee04e805b082608ec27484eb037613b418480ff06a6195409986fa8477027402d81bb074a067418480ff01aa195410c864a833b091c2c241298b0a09042ba409d8812016e02d835f02d6104c02d819d047604a427684e906120c1c2768309096a027413881dd026a1bca183c73d0c8e04dc3714129825207020cec1df033908ee02d8307086e08ea183c05b06be104c183816d01d50c1e1af816b06be05b4028830700a210342d687810282079c064430781aa034c12dc1350c4d06760e0838502520b1c0048437033904a62f484e70eb103ae22d87c2816305b41af409d86120c5c20583fb06f612d413887c509b1016e02d84ed09d212d41bd848b09b6020408083f880b7104c17482e700b605fc058809d084a03ac22d863f0abe0c242ad40eb82de059c3b182dd0abe0f9c2ad409d82fe08ec22d816d012211a404e40b1869a16ec1ee8425013b0d2c20f405b85ce104c075825b066a0c1c3e1823b00b60c2428980b1013a189431f812900a1))) (q (q (ReplayFast.packedGroup 6 0x33e01080b7019e1754010821503ba17b2067c35104f609e413a863907b60f5c1ea83b107d60f841258191043a085406780e3037a1e3c2d040e385c2070401f87650b66076c2da40b784320082016c02103be08640f3827b04f2166401681bf036a16242ea804503460f541f081d70c6e175a016c0210bc20d4413d827506be15b2010c02d0b72008430a81e703be075c2cf85e70bfa0acc05b402d804218543d8859f04f609d42a280238942020428440218042008c2fe81b10bce0754109860a8047008c2dc802d0bce0abc31d83e1079606ac0b48164805b06c4010c5f5004216540de85e70042165401185b902d2059401683c7070e18e40d2402d805a03e2010c27b04f201140d183d507c20084071859e804309ec13c804503460e1c1e383d507c200840c885fd01f2074c2f340f9855e0632011c19d039a179c01185f50b3a00da011c0230b3e07342f3819d085a04dc0da86108047008c1d483d101c718ec0d0403784f609e43194023833a008c1588037023604cc2e940378562050c07185c7006e05240b285c101f2174a0e6c19d00460ac40f4859f037600ec3088137039a0ea4071811a839b06ec308827b039907a60f481bb0c2107a60a3819d04f60a1c1d481cd870e1f5c0d885f4834b06fc308419d8b2a06742cf81bd01de179a0cec19d037a179a0cec19d034307642fe419d84f609dc17681c707a20f1c17740e382860f642e340df837a037a05ec0e30179064e1848318828b04c40a281470d1d056e0ce819281e311cc0ad80f0825f04bc09381350e1906760ce8127026a19ba097c6f7025e1b420cec669025e19820ccc1bd001101c6133807082fb08840be4085855a02120cbc0570135060e09583aa82fb087c0b24179841e0d720bbc3950d35025604a81a080370a540be81248027006c00940bf853602fa00fc313003d004e009843c817f0a8c05f41758a8208f429e405d80ba07aa049c093073a0c6a078c0f10dd505960b2800882e70edc3d7416f837e00220b2c17302ca1a640b78405079a0bba0b7c1650d3206fc36086af026a0d543c3816e82cb06fc3608035058e1b0c01f86b702ca197c1a483c707920edc1c4813b0d46052434e82e50d5d05ce0de86b682cb00fc0b2416f836e1ae20b2c1e504c50586130826882bb05742628527030614ea0aec15d041613c20aec1850302135a0adc47108e5056632785eb05b5055e07d80da81f3049c17840dd80b20022041c02701060452064c61d0c420372063c009019206dc15e828d05220b040f181d7018e12043c7821109c1031e0638009036e017c03082330c120dc412c879101b5032607c81e3057e0af41468009036e017c0308075072203240fa40f983c60af415f8009051a120407c414d8b520d541a986f881930b0415e829101ca03240b887cb042207e207cc30300e9036607c821b01b103e637382050d25005e27f814d095e124c0838243046e140c27e8017033e13ec044850501f207bc1888500829b091427f413f8dba116433b41318cb219740a18656822f1d5c39582010e650456013811a8227030422e406780ce073207cc0f904da09ac28240f98aa609c427f40f1824e1c22075c37101f1037630e86f1024e1c2a03dc64d081e01ea02dc47700b614da06cc2010d29034e07d83f501b503260f181d704ad030e1bd83f8803f022c00f40bf851a02fa05ec1010ef501c612f8070814f018421540a389ea13dc11e84f2813b111413682710b0902561bc837d0706161a048c0a1013d0216167840680eb07fc08b874d04021d4a038c51704ca143202ec0a704a1016e13884f480af01c403a4055886a0f0a028c095034900e622786a5088e1aba012c5c50e5d005627184ed047a13c2004c00900720054012835e807b031c108832f024900e601e80150012103c007876d01ba030c193815306ea0b4c01c403d801203740618015029a052408a840f01be0ba40b6803c802b00243b9801504f900960b680de802b002406e80c301be0054012835f0bd6193c0b782db0bd1009600480dd01861db41938015001e0ba406e80c301f6037c0128469007b0d6c20d801f01b1009606e82e70079007e09e8152802b00243b982390012037c00f816900121db406e80c30bd2052414081df03c2005200fc1bb003e002406f805d01ba030c3b68327081210bc3b9863d072202f40f281ff013a192200fc00901be10bc3b9863d032d00260128009003e110c1ae403980720d6a020c21d0e61009600f800905ce06d401281b505ce002400780550c5a109401ec0fb00730ce40ce82a0804b03ac02a401f8012137200ac40307010026004816b002a07dc0048039082617a4116863f0eb2070416187cc802b00240b584130072009400a8051007a10dc02d401582da002601c835f0012102c209803d004a00e41af80c9001217a40b4803f038207dc00a82450122181c118864a802b0b0423382290395002601c835f001200fc0ae823a801300e41af8149001205c400a801f03c2072c0bb8151029e028c0ba401f82e2055c0ac8177004a104c01c811306be100c23382f3057e07dc020821103e2015c0a88175003e0d9c1bb40158f9608b40fb40098826009401c815f048e0524004827f080500261c281250012005201cc085093600e2048c30901a500e604880390ee2021421780f10816) (ReplayFast.packedGroup 6 0x89c03b80e9017e069c1d281fb07aa0b8c12683e1013a019c39581d50e4d00360fb835f079e117a003c677001606dc39281bf006a017c003800d0022006439381d5022d006639481c303d6080c07c87310c9e0112006c6770e5a1cbc15382cd031e0064006872703d60bb4139824d00ce0f840138729014a193c02285de804f07e41818723063e043c1d3400d83aa073c038872a800f017c005872f036e1c9411387b9007a18241a38701034e0f541f08007003207ec12681cf00ce1c9a003c1b700221822002c26f0efa0fc41fd839f07de0efc1be818b0f8a061c070875d06c2062403f8369064201f40028087000d002e006800b019a03ec06385ad061a088c004400b804e036c02a800d001606b4013803701b6048c0eb81b700f5009e06a800d0016009c2d28573001206cc0e540278012003400582290465002e18e800d0c5a08bc1088573001212dc005851901ed002e06d80b3016a003c3c88055011a015c005400d804e05ac013831d023605a401f82c7001a078c0fe8208804f0c74013811b03ea078c0ef8074804f046c0fa816f057a0cec1398071001206dc1c284e700121e2c1a780c903be079c013811d0756032c07986f0823b1ba43a5811d0e85046e0f180c7063a0d3418682f704a9000e3c5864d000503a61a1811a80bb03a4127805c814f07b436a400f801e029a07cc00f01f1030600780c0805f003c0174125801e1102091c00f08f5029600780a480ef003c03b409b801e026a072c00f01c9046e007819a822311f42a84109806611fc03180d700a9020e106821b0105033e019809300c617ac0ac80d701a2052c06740df81be06ec05841038a420c2429b4015802a15e409440ff85fe0a4a032c4310c5a109a003c065000e04ea07cc27303aa029207bc7cb02e100e601b803881e70b3c1c640eb8efa0fcc1cc8107078a04e40aa40e381ee055c024406f81120c4403740dd875a037429782370a65037629982430086024a022c373008903563c780088023018402f800f07ca004406d40d182de00241a2805f022210640ac40cf801e065c0a9402381a605a407a83bb004503162a780c5046e152a062c54f019e031402184cc819f090c2aa40c5848a153a060c41b06b9004e1a081788017002c00940bf868e02fa05bc12f082902160958084813301c406440938a6a14e429d84f70a46022e081826f0612064c1b782f480e7086c014402f80e611ea013c02f0d02009c374402f805e0a5a01cc0390116024c0b68194812700e40cc84528117066401480390116024c23780990282088438840998072022c21f403982d6066404581690071022e0f1808a8127022c0f181990cf2084c33b408b8702022c0b5858e8117024c045846a81270e04112816901fd022e01f838081070514098869702821a82029c12d07b2014a037c1070125013e1588147010500a6045802903ba1a92014c0290d5a01bc0044029811600a40f2865a80530374312816f005203e41e383b702761a7c0a4804e811702640458449007e026604c80dd0c49026604c865b0d2201bc0de86ad01de1a9204cc1e10d4a084c354408b82d60592037c4b7011606fc0bb81bd00de1a92045c08b02a215cc075804d05b5022e0f186a9037a05f4352406f8d2200dc0f3869f0cb605041e0404f837a1a9434d86ab03061a4401a87c902c501161628474808706e421b403785f2031c186401b8036013401680db08321e2c06082950f5213840ac846c8037013400d814f006d006e0268033001e006c0a7809a803700cc00c80d702be19040b4804d0036003c045843301ca07ec1168071086a015c0a8804306e20b6c11c833104061c7c34581410de9010e045817b06ee088c1b340378066003c21980e504e500b606280da804711540e5402180de1efa000c00101e50016000838e8007013c09240018006086c0008023000a06c40db858901aa046c00180d104f209d41f183eb04960d542e740038002000c05b80e30b4100160f085d4800702dc01181e5005900060008099033e008413d8279006e001430085ab06520e441088003008a068c09185bf00860b2c09240058c72000e002802303ca0764001403784360016084800480030424000800582360f7c1e980ce8003008c0ec81e50002000e00283d507c209ec13b8003050a071a002c2130bf1000601181d904f609dc13c80370346048c0028001050606341e383d1039206fc2c6411b8046079c0ec85e50c76175a084c1e10045026610080230042081408481330132046a099c3e907a6080401181e1019f18e406785e08237059c0f085c88213008c0f085a0805b086c0844023823600b413d82750045046e13d82750a89042610985a681c706c42d140cf806e038a05bc16d004102661918099021100b6010802d02da165a016c02d042e166a016c21b03ba1662010c0cf016e00b401081dd042a166a067c1e1016f02dc06785dd042a0082071c1bf0b11033e01681e5016e1662022c27b04f206a2016c0b7005a008402285e5036206ec0de85f30c1e164c31c82a906a20e1c20087d5026e00fc2db4045816e09ec13c80cf01aa038c0dd81bd0be2164402281a307aa0f840c881d30bf5038e0b785e081ab06c40da85e0819f02dc010827b04f209d41a880cf036206dc2c482150bba07542eb819107c60fac12580d50b9d)) (q (ReplayFast.packedGroup 5 0x6f400f8059000e04d40df874f007e1a0a010c00b003e046401081bf016e03bc0ad4021837a04640df80f0803f0fdc01883d9003e06fc08483bd01c60eec0058119003602dc01081430471007e01883d901a1004e00f801309e9007e00f826b0026124400f8013002e0db406e401f89f2004e009849d00021492009c0130932037404584948027004c06e80010a42113422880050a39004e01b84ad0972000600480230102000c0058101003e00040db81bf00260c24061815b007a19c2009c0130a6e020400081bf0046000c0ad4001803e004c02c8081020200c43df83bd00d600d42b4856f031603840448001017203f201ac081011e0e6c208800303a20c3c029401f80b202040478397073e004c00181010ad60224025801f00621efc2b3875d04ba014c1b987b4803f008c0df815b01b9004e02c80810202023c1cc83f3002609b404a401380460204001834f02de139c026805f00c2034401a85eb00260f640a5815b01360244067801f024901360b780590102008c00183f702b6037402d83fe809702040b080bd0af5012612182370aed0116251823d095500860538021026a049c37f4041820e041401b402581ba00940c280a8807300e4268403f835e1c62002c0e106f609bc002403d80a21a1a01dc4a906121292001c041001206f400181490016020c004804d003616ba001c03b008a05bc3b5803d001205640a880ab064a00b40018289067500ee01d83bd0012006c01f4045808200f40a8814f02e2028404f80090f7e02ac036843a8083008c004403f8852002201ec109001100e62ab82490aa500de241848b090e1234045848e800b001405680ba806b05bc32740058efa0fc41cf8107000a02bc3d340298012003602c80070046002c006821900521b943c7805f01ae0164003812300ae10d42c7811e805301640b6800c804f0d54037402382d6008a012c56102fe13ba011c03502420a340de8023006a002c0de878f07da12041fb804900ba072a010c6c5053e029a00cc0ff06121072008c273013100360398007801206fc0cc80070012004439380190cee003436e830b0e5a04240db80290e4a00ac0108701008e0212010c10902921c3c014802b02e601a200cc199000e002c39786dd003205240d7870e803300440048199000e002c397872705da003436e830b0e0203c408a804f092a025c1d4810107660f440c8810b038900460cc800700f21c3c005872f03b219dc0d786dc801b00340f38038801b04fc0108024800f0664003816900521dbc1628040800f00240cc8677000e1e54380800b0e5e06dc39281bf0e5a00d43c7806307da12040258065001a) (q (ReplayFast.packedGroup 4 0x2400780d3001a008c02c800b0042004c00880b701ea00b41dd801500020c240244001808a00042834015807600040154013801603740498355003e040c184849d00de14aa003c005001206fc0098009001a008c001800b016e001c00b83090029005e11f810d004900560ae810d0029001e21b8018800b05bc0048023000e001408980d300420074007800d002203d401683bb0036005c24f401b830205d2008c0d30012008c219801b01ce004200bc009001a005c062811101d6151a00ec00900b2031424a8093001a009c28f4005801200a401c8005093e092401b40058082004c02c80c5000a133c00e84c6800b0314124846308ca150c002801680530024240835f086e03541e78028800f00240118521005e034c0108551000e00340c0853f02da00b2010c5eb0086037c22b80b1004100be2908009099600340bf81850a7e139c2a8402b8016144c28b851506120d5400f4029804606f40104007800e0532010c00701b1007e37b8007801206f4003801f01ae0154019805f001600bc1fa843301ca162a003c1bd003e001c0ab80f500be01841d581bf0016046415580290776026c0db80210036024c14e80a306aa00043a286b50e12011c01580ec8043002c06885ff027a030200fc013000f001c0108003023d001e01081490016) (ReplayFast.packedGroup 0 0x50012001c0df80030226)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12145 : (runProg 5 (evenMask 217) (s12145,get4 s12145 0) p12145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h84 h86 h88 h90 h94 h100 h102 h104 h106
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u87 := (R (R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88) u120 120)
  have u96 := (R (R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88) u120 120)
  have u93 := (R u96 (R u94 (R u90 Z1527 90) 94) 96)
  have u78 := (R u96 (R u94 (R u90 Z1538 90) 94) 96)
  have u126 := (R u96 (R u94 (R u90 Z1539 90) 94) 96)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u23 := (R u87 Z1129 87)
  have good : Claims4 f s12145 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u44 (R u42 Z2138 42) 44),Z3793,Z6663⟩,⟨Z261,(R Z2478 u40 40),(R Z4722 u120 120),Z6997⟩,⟨(R u15 Z760 15),(R u113 Z2744 113),(R (R (R Z5085 u78 78) u86 86) u120 120),(R Z7333 u92 92)⟩,⟨Z1403,(R u63 Z3270 63),(R (R Z5869 u112 112) u120 120),Z1403⟩⟩,⟨⟨(R u1 Z36 1),(R u42 Z2154 42),Z3881,Z6729⟩,⟨(R u65 Z446 65),(R u113 Z2537 113),(R (R (R Z4879 u72 72) u103 103) u112 112),Z7080⟩,⟨(R (R Z913 u84 84) u86 86),(R u49 Z2921 49),(R (R (R Z5204 u84 84) u86 86) u112 112),Z7486⟩,⟨(R Z1786 u36 36),Z3455,Z6131,(R Z1786 u36 36)⟩⟩,⟨⟨Z87,(R u44 Z2252 44),(R (R Z4158 u78 78) u103 103),Z6791⟩,⟨(R u79 Z539 79),(R u113 Z2574 113),(R (R Z4934 u84 84) u120 120),Z7171⟩,⟨Z1082,(R u127 Z3049 127),(R Z5350 u86 86),(R Z7687 u92 92)⟩,⟨(R (R u100 Z1868 100) u108 108),Z3596,Z6291,(R (R u100 Z1868 100) u108 108)⟩⟩,⟨⟨(R u100 Z182 100),Z2351,(R (R Z4304 u86 86) u120 120),Z6901⟩,⟨(R u15 Z621 15),Z2647,Z5045,(R Z7235 u92 92)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R u63 Z3128 63),(R Z5650 u120 120),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z3665,Z6559,(R u104 (R u102 Z1963 102) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u42 Z2142 42),Z3823,Z6696⟩,⟨(R u15 Z309 15),(R u113 Z2525 113),(R Z4745 u72 72),Z7023⟩,⟨(R u49 (R u1 Z821 1) 49),Z2768,(R (R (R Z5168 u78 78) u103 103) u112 112),Z7359⟩,⟨(R Z1471 u30 30),Z3320,Z5991,(R Z1471 u30 30)⟩⟩,⟨⟨(R u1 Z42 1),Z2229,(R (R Z3988 u72 72) u86 86),Z6746⟩,⟨(R u65 Z452 65),(R u49 Z2543 49),(R (R (R Z4900 u72 72) u112 112) u126 126),(R Z7114 u92 92)⟩,⟨Z973,(R u113 Z2946 113),(R (R (R Z5288 u84 84) u103 103) u112 112),(R Z7646 u92 92)⟩,⟨Z1791,Z3488,Z6156,Z1791⟩⟩,⟨⟨(R u65 Z115 65),(R u44 Z2261 44),(R (R Z4186 u78 78) u126 126),Z6844⟩,⟨(R u79 Z551 79),Z2593,(R Z4946 u86 86),Z7178⟩,⟨(R u88 (R u87 Z1156 87) 88),(R u127 Z3057 127),(R (R Z5404 u86 86) u112 112),Z7758⟩,⟨(R Z1893 u38 38),Z3633,Z6411,(R Z1893 u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z2358,(R (R Z4312 u86 86) u126 126),Z6914⟩,⟨(R (R Z669 u78 78) u93 93),(R u100 Z2687 100),(R (R Z5051 u112 112) u120 120),Z7253⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z3200 u30 30),(R (R (R Z5704 u93 93) u112 112) u126 126),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u102 Z1969 102),Z3699,Z6568,(R u102 Z1969 102)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u42 Z2146 42),Z3831,Z6707⟩,⟨(R (R Z377 u24 24) u40 40),(R u113 Z2529 113),(R (R (R Z4751 u72 72) u78 78) u84 84),(R Z7041 u92 92)⟩,⟨(R u113 (R u65 Z847 65) 113),(R u63 Z2814 63),(R (R Z5186 u78 78) u126 126),(R Z7430 u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3357,Z6019,(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u65 Z62 65),(R Z2238 u108 108),(R (R Z4038 u72 72) u120 120),Z6754⟩,⟨(R u42 Z472 42),(R u49 Z2548 49),(R Z4915 u78 78),Z7131⟩,⟨Z980,(R u113 Z2956 113),(R Z5301 u84 84),(R Z7651 u92 92)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z3496,Z6196,(R u104 (R u100 Z1845 100) 104)⟩⟩,⟨⟨(R u65 Z127 65),Z2339,(R (R Z4191 u84 84) u86 86),Z6881⟩,⟨(R u44 Z580 44),(R u49 Z2610 49),(R (R Z4951 u86 86) u126 126),Z7186⟩,⟨(R u88 (R u87 Z1162 87) 88),(R u44 Z3085 44),(R (R Z5413 u86 86) u112 112),Z7767⟩,⟨(R Z1923 u103 103),Z3642,(R Z6480 u92 92),(R Z1923 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),(R u42 Z2367 42),(R (R Z4512 u93 93) u126 126),Z6930⟩,⟨(R u15 Z732 15),(R u49 Z2719 49),(R Z5056 u126 126),Z7287⟩,⟨(R (R u90 Z1338 90) u92 92),(R u127 Z3253 127),(R (R Z5857 u112 112) u120 120),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2109,Z3759,Z6591,Z2109⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u44 (R u42 Z2150 42) 44),Z3866,Z6714⟩,⟨(R u1 Z426 1),(R u113 Z2533 113),(R (R (R Z4780 u72 72) u84 84) u112 112),Z7052⟩,⟨Z864,(R (R Z2883 u24 24) u40 40),(R (R (R Z5191 u78 78) u120 120) u126 126),Z7450⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3395,Z6063,(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R u65 Z67 65),(R u44 (R u42 Z2245 42) 44),(R Z4110 u120 120),(R Z6767 u92 92)⟩,⟨Z512,(R u113 Z2570 113),(R (R Z4921 u84 84) u86 86),Z7144⟩,⟨Z990,(R u90 Z3006 90),(R (R Z5310 u84 84) u120 120),(R Z7683 u92 92)⟩,⟨(R u100 Z1854 100),Z3524,Z6231,(R u100 Z1854 100)⟩⟩,⟨⟨Z141,Z2345,(R (R Z4284 u86 86) u103 103),Z6886⟩,⟨(R (R Z612 u80 80) u92 92),(R u113 Z2624 113),(R (R Z4998 u93 93) u112 112),Z7199⟩,⟨(R u90 Z1265 90),Z3099,(R Z5639 u112 112),(R u90 Z1265 90)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z3649,Z6540,(R u104 (R u102 Z1954 102) 104)⟩⟩,⟨⟨(R u65 Z239 65),(R u63 (R u15 Z2420 15) 63),(R (R Z4648 u103 103) u126 126),(R Z6978 u92 92)⟩,⟨(R u79 Z750 79),(R u113 Z2733 113),(R (R (R Z5072 u78 78) u84 84) u126 126),Z7291⟩,⟨(R (R Z1389 u92 92) u95 95),(R u63 Z3265 63),(R Z5862 u126 126),(R (R Z1389 u92 92) u95 95)⟩,⟨(R Z2133 u106 106),Z3764,Z6615,(R Z2133 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u44 (R u42 Z2139 42) 44),Z3794,Z6664⟩,⟨(R Z272 u38 38),(R u49 Z2509 49),(R (R Z4733 u72 72) u78 78),Z6998⟩,⟨(R u15 Z762 15),(R u113 Z2745 113),(R (R Z5086 u78 78) u86 86),(R Z7339 u92 92)⟩,⟨Z1404,(R u63 Z3272 63),(R (R (R Z5870 u112 112) u120 120) u126 126),Z1404⟩⟩,⟨⟨(R u1 Z38 1),(R u42 Z2155 42),(R (R Z3980 u72 72) u78 78),Z6731⟩,⟨(R u65 Z447 65),(R u113 Z2538 113),(R (R Z4893 u72 72) u126 126),Z7081⟩,⟨(R Z940 u23 23),(R u49 Z2932 49),(R (R Z5206 u84 84) u86 86),(R Z7568 u92 92)⟩,⟨(R Z1787 u36 36),Z3458,Z6135,(R Z1787 u36 36)⟩⟩,⟨⟨Z88,(R u44 (R u42 Z2254 42) 44),(R (R Z4160 u78 78) u103 103),(R Z6819 u92 92)⟩,⟨(R u79 Z543 79),(R u113 Z2575 113),(R Z4935 u84 84),Z7172⟩,⟨Z1083,(R u127 Z3050 127),(R (R Z5361 u86 86) u93 93),Z7737⟩,⟨Z1871,Z3613,Z6292,Z1871⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z2352,(R Z4305 u86 86),(R Z6905 u92 92)⟩,⟨(R u15 Z622 15),Z2665,(R Z5046 u126 126),(R Z7236 u92 92)⟩,⟨(R u90 Z1322 90),(R u127 Z3162 127),(R Z5652 u126 126),(R u90 Z1322 90)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z3666,Z6560,(R u104 (R u102 Z1964 102) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u42 Z2143 42),Z3827,Z6699⟩,⟨(R u87 (R u79 Z340 79) 87),(R u113 Z2526 113),(R (R Z4747 u72 72) u112 112),Z7033⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z2776 u38 38),(R (R Z5179 u78 78) u112 112),Z7392⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3323,Z5992,(R u63 (R u15 Z1569 15) 63)⟩⟩,⟨⟨(R u1 Z43 1),Z2230,(R (R Z4004 u72 72) u93 93),Z6748⟩,⟨Z459,(R u49 Z2544 49),(R (R Z4903 u72 72) u126 126),(R Z7115 u92 92)⟩,⟨Z974,(R u113 Z2952 113),(R (R (R Z5291 u84 84) u103 103) u126 126),(R Z7648 u92 92)⟩,⟨(R u100 Z1799 100),Z3489,Z6159,(R u100 Z1799 100)⟩⟩,⟨⟨(R u65 Z116 65),(R u44 (R Z2267 u36 36) 44),(R (R Z4188 u78 78) u126 126),Z6846⟩,⟨(R u79 Z556 79),Z2594,(R (R Z4948 u86 86) u112 112),Z7182⟩,⟨(R u88 (R u87 Z1158 87) 88),(R u127 Z3061 127),(R (R Z5405 u86 86) u120 120),Z7763⟩,⟨(R Z1894 u38 38),Z3635,Z6412,(R Z1894 u38 38)⟩⟩,⟨⟨(R u65 Z221 65),(R u42 Z2360 42),(R Z4458 u120 120),Z6916⟩,⟨(R Z694 u30 30),(R (R Z2695 u84 84) u120 120),(R Z5052 u112 112),Z7254⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z3201 u30 30),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u102 Z1975 102),Z3729,Z6580,(R u102 Z1975 102)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u44 (R u42 Z2147 42) 44),Z3832,Z6708⟩,⟨(R (R Z378 u24 24) u40 40),(R u113 Z2530 113),(R (R (R Z4752 u72 72) u78 78) u86 86),Z7043⟩,⟨(R u113 (R u65 Z853 65) 113),(R u127 (R u87 Z2847 87) 127),(R (R (R Z5187 u78 78) u112 112) u120 120),(R Z7431 u92 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3378,Z6023,(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u65 Z63 65),(R Z2240 u108 108),(R (R Z4040 u72 72) u120 120),Z6761⟩,⟨(R u90 Z488 90),(R u49 Z2551 49),(R Z4916 u78 78),Z7133⟩,⟨Z984,(R u113 Z2958 113),(R (R (R Z5307 u84 84) u112 112) u120 120),(R Z7674 u92 92)⟩,⟨(R u100 Z1848 100),Z3498,Z6203,(R u100 Z1848 100)⟩⟩,⟨⟨(R u65 Z128 65),Z2340,(R (R Z4242 u84 84) u120 120),Z6882⟩,⟨(R u44 Z581 44),(R u113 Z2621 113),(R Z4987 u112 112),Z7187⟩,⟨(R (R u87 Z1181 87) u95 95),(R u44 Z3087 44),(R (R (R Z5414 u86 86) u112 112) u126 126),Z7839⟩,⟨(R u104 (R u102 Z1951 102) 104),Z3644,(R Z6491 u92 92),(R u104 (R u102 Z1951 102) 104)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R Z4634 u103 103) u112 112),(R Z6934 u92 92)⟩,⟨(R u15 Z741 15),(R u113 Z2727 113),(R (R Z5067 u78 78) u84 84),Z7288⟩,⟨Z1341,(R u127 Z3254 127),(R Z5858 u112 112),Z1341⟩,⟨Z2125,Z3761,Z6595,Z2125⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u44 (R u42 Z2151 42) 44),Z3874,Z6715⟩,⟨(R u65 Z434 65),(R u113 Z2534 113),(R (R Z4782 u72 72) u84 84),(R Z7056 u92 92)⟩,⟨Z887,(R (R Z2884 u24 24) u40 40),(R (R Z5192 u78 78) u126 126),Z7451⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3397,Z6087,(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨(R u65 Z68 65),(R u44 (R u42 Z2246 42) 44),(R (R Z4126 u78 78) u86 86),Z6776⟩,⟨(R u15 Z513 15),(R u113 Z2571 113),(R (R Z4929 u84 84) u103 103),Z7159⟩,⟨(R Z1046 u23 23),(R (R Z3012 u106 106) u126 126),(R (R Z5312 u84 84) u126 126),(R Z7684 u92 92)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z3559,Z6256,(R u104 (R u100 Z1856 100) 104)⟩⟩,⟨⟨Z158,Z2347,(R (R Z4298 u86 86) u112 112),(R Z6889 u92 92)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R u113 Z2633 113),(R (R Z5032 u103 103) u112 112),Z7201⟩,⟨(R Z1287 u93 93),(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R Z5647 u112 112) u120 120),(R Z1287 u93 93)⟩,⟨(R u102 Z1955 102),Z3651,Z6548,(R u102 Z1955 102)⟩⟩,⟨⟨Z244,(R u63 (R u15 Z2421 15) 63),(R Z4682 u120 120),(R Z6979 u92 92)⟩,⟨(R u79 Z751 79),(R u113 Z2738 113),(R (R (R Z5080 u78 78) u86 86) u103 103),Z7292⟩,⟨(R (R Z1390 u92 92) u95 95),(R u63 Z3266 63),(R (R Z5863 u112 112) u120 120),(R (R Z1390 u92 92) u95 95)⟩,⟨(R Z2134 u106 106),Z3765,Z6619,(R Z2134 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u44 (R u42 Z2140 42) 44),Z3799,Z6672⟩,⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R u49 Z2510 49),(R (R Z4734 u72 72) u84 84),Z6999⟩,⟨(R u15 Z765 15),Z2750,(R (R (R Z5087 u78 78) u86 86) u126 126),(R Z7340 u92 92)⟩,⟨Z1414,Z3317,(R (R Z5871 u112 112) u126 126),Z1414⟩⟩,⟨⟨(R u1 Z40 1),(R u42 Z2156 42),(R (R Z3982 u72 72) u84 84),(R Z6736 u92 92)⟩,⟨(R u65 Z449 65),(R u113 Z2540 113),(R (R (R Z4898 u72 72) u112 112) u120 120),(R Z7108 u92 92)⟩,⟨(R Z967 u84 84),(R u113 Z2940 113),(R (R (R Z5207 u84 84) u86 86) u126 126),(R Z7643 u92 92)⟩,⟨(R Z1788 u36 36),Z3460,Z6148,(R Z1788 u36 36)⟩⟩,⟨⟨(R u1 Z92 1),(R u44 (R u42 Z2255 42) 44),(R (R Z4174 u78 78) u112 112),(R Z6826 u92 92)⟩,⟨(R u79 Z544 79),(R u113 Z2576 113),(R (R Z4936 u84 84) u126 126),Z7173⟩,⟨Z1086,(R u127 Z3051 127),(R (R (R Z5393 u86 86) u103 103) u112 112),Z7738⟩,⟨Z1887,Z3620,Z6312,Z1887⟩⟩,⟨⟨(R u1 Z200 1),(R u42 Z2354 42),(R Z4307 u86 86),Z6907⟩,⟨(R u79 Z657 79),(R Z2671 u36 36),(R Z5047 u112 112),(R Z7237 u92 92)⟩,⟨(R u90 Z1323 90),(R u127 Z3164 127),(R (R Z5694 u93 93) u112 112),(R u90 Z1323 90)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z3680,Z6563,(R u104 (R u102 Z1965 102) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u42 Z2144 42),Z3829,Z6700⟩,⟨(R u87 (R u79 Z343 79) 87),(R u113 Z2527 113),(R (R Z4748 u72 72) u120 120),Z7034⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z2801 u86 86) u120 120) u126 126),(R (R Z5183 u78 78) u112 112),Z7395⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3324,Z5999,(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R u1 Z44 1),(R Z2236 u108 108),(R (R Z4034 u72 72) u112 112),Z6749⟩,⟨Z460,(R u49 Z2545 49),(R (R Z4904 u78 78) u84 84),(R Z7116 u92 92)⟩,⟨Z978,(R u113 Z2953 113),(R (R Z5299 u84 84) u112 112),(R Z7649 u92 92)⟩,⟨(R u100 Z1800 100),Z3491,Z6160,(R u100 Z1800 100)⟩⟩,⟨⟨(R u65 Z117 65),Z2295,(R (R Z4189 u84 84) u86 86),Z6870⟩,⟨(R u79 Z557 79),(R u49 Z2597 49),(R (R Z4949 u86 86) u120 120),Z7184⟩,⟨(R u88 (R u87 Z1159 87) 88),(R u127 Z3063 127),(R Z5406 u86 86),Z7765⟩,⟨(R Z1896 u38 38),Z3639,Z6448,(R Z1896 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),(R u42 Z2361 42),(R (R Z4484 u93 93) u103 103),(R Z6920 u92 92)⟩,⟨(R Z695 u30 30),(R u49 Z2706 49),(R (R Z5053 u112 112) u126 126),Z7255⟩,⟨(R u94 (R u90 Z1333 90) 94),(R u63 Z3234 63),(R (R Z5833 u103 103) u112 112),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R Z2001 u40 40),Z3756,Z6587,(R Z2001 u40 40)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u44 (R u42 Z2148 42) 44),Z3854,Z6711⟩,⟨(R (R Z379 u24 24) u40 40),(R u113 Z2531 113),(R (R (R Z4768 u72 72) u84 84) u86 86),Z7047⟩,⟨(R u113 (R u65 Z856 65) 113),(R u127 (R u87 Z2850 87) 127),(R (R Z5188 u78 78) u112 112),(R Z7432 u92 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3392,Z6027,(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R u65 Z64 65),Z2241,(R (R Z4046 u72 72) u126 126),Z6762⟩,⟨(R u90 Z499 90),(R u113 Z2568 113),(R (R Z4917 u78 78) u112 112),Z7134⟩,⟨Z985,Z2965,(R (R Z5308 u84 84) u112 112),(R Z7677 u92 92)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z3505,Z6219,(R u104 (R u100 Z1850 100) 104)⟩⟩,⟨⟨(R u65 Z129 65),Z2342,(R (R Z4250 u84 84) u126 126),Z6883⟩,⟨(R u44 Z585 44),(R u113 Z2622 113),(R Z4988 u120 120),(R Z7190 u92 92)⟩,⟨(R Z1259 u26 26),(R u44 Z3091 44),(R (R Z5415 u86 86) u120 120),Z7852⟩,⟨(R u104 (R u102 Z1952 102) 104),Z3645,Z6535,(R u104 (R u102 Z1952 102) 104)⟩⟩,⟨⟨(R u65 Z237 65),(R u63 (R u15 Z2411 15) 63),(R (R Z4640 u103 103) u120 120),Z6936⟩,⟨(R u79 Z747 79),(R u113 Z2731 113),(R (R (R Z5069 u78 78) u84 84) u112 112),Z7289⟩,⟨Z1381,(R u127 Z3257 127),(R (R Z5859 u112 112) u126 126),Z1381⟩,⟨(R Z2130 u106 106),Z3762,Z6599,(R Z2130 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u44 (R u42 Z2152 42) 44),Z3875,Z6716⟩,⟨(R u65 Z437 65),(R u113 Z2535 113),(R (R (R Z4783 u72 72) u84 84) u126 126),Z7067⟩,⟨(R Z888 u26 26),(R (R Z2885 u24 24) u40 40),(R (R (R Z5196 u84 84) u86 86) u93 93),Z7475⟩,⟨(R (R Z1735 u36 36) u38 38),Z3399,Z6088,(R (R Z1735 u36 36) u38 38)⟩⟩,⟨⟨(R u65 Z69 65),(R u44 Z2248 44),(R (R Z4128 u78 78) u86 86),Z6777⟩,⟨(R u15 Z517 15),(R u113 Z2572 113),(R Z4931 u84 84),Z7162⟩,⟨(R u87 Z1065 87),(R u63 Z3025 63),(R Z5346 u86 86),(R Z7685 u92 92)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z3560,Z6272,(R u104 (R u100 Z1857 100) 104)⟩⟩,⟨⟨(R Z165 u36 36),Z2348,(R (R Z4300 u86 86) u112 112),Z6899⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R u113 Z2635 113),(R Z5043 u112 112),(R Z7228 u92 92)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R (R Z3122 u92 92) u108 108) u128 128),(R Z5648 u112 112),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z3661,Z6555,(R u104 (R u102 Z1961 102) 104)⟩⟩,⟨⟨Z247,(R u127 (R u79 Z2443 79) 127),(R (R Z4710 u112 112) u120 120),(R Z6980 u92 92)⟩,⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R u113 Z2739 113),(R (R Z5082 u78 78) u86 86),(R Z7295 u92 92)⟩,⟨(R (R Z1392 u92 92) u95 95),(R u63 Z3267 63),(R (R Z5865 u112 112) u126 126),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2135,Z3769,Z6627,Z2135⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u42 Z2141 42),Z3813,Z6692⟩,⟨(R u15 Z305 15),(R u49 Z2524 49),(R (R Z4735 u72 72) u86 86),Z7007⟩,⟨(R u15 Z767 15),Z2753,(R (R Z5126 u78 78) u126 126),(R Z7341 u92 92)⟩,⟨(R Z1470 u30 30),Z3318,(R (R Z5872 u120 120) u126 126),(R Z1470 u30 30)⟩⟩,⟨⟨(R u1 Z41 1),Z2189,(R (R Z3986 u72 72) u86 86),Z6745⟩,⟨(R u65 Z450 65),(R u49 Z2542 49),(R (R Z4899 u72 72) u112 112),(R Z7112 u92 92)⟩,⟨Z972,(R u113 Z2943 113),(R (R Z5246 u84 84) u126 126),(R Z7644 u92 92)⟩,⟨(R Z1789 u36 36),Z3464,Z6155,(R Z1789 u36 36)⟩⟩,⟨⟨(R u1 Z104 1),(R u44 (R u42 Z2258 42) 44),(R (R Z4180 u78 78) u120 120),(R Z6827 u92 92)⟩,⟨(R u79 Z545 79),(R u113 Z2577 113),(R (R Z4944 u86 86) u103 103),(R Z7176 u92 92)⟩,⟨Z1095,(R u127 Z3056 127),(R (R Z5395 u86 86) u103 103),Z7755⟩,⟨(R Z1892 u38 38),Z3632,Z6347,(R Z1892 u38 38)⟩⟩,⟨⟨(R u1 Z201 1),(R u42 Z2355 42),(R (R Z4310 u86 86) u126 126),Z6913⟩,⟨(R u79 Z659 79),(R u100 Z2681 100),(R Z5050 u126 126),Z7251⟩,⟨(R u90 Z1324 90),(R (R Z3175 u93 93) u126 126),(R (R (R Z5702 u93 93) u112 112) u120 120),(R u90 Z1324 90)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z3684,Z6567,(R u104 (R u102 Z1966 102) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u42 Z2145 42),Z3830,Z6703⟩,⟨(R (R Z376 u24 24) u40 40),(R u113 Z2528 113),(R (R Z4750 u72 72) u126 126),Z7038⟩,⟨(R u49 (R u1 Z831 1) 49),Z2806,(R (R Z5184 u78 78) u120 120),(R Z7424 u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3325,Z6016,(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R u1 Z45 1),(R Z2237 u108 108),(R (R Z4036 u72 72) u112 112),(R Z6752 u92 92)⟩,⟨Z470,(R u49 Z2547 49),(R (R Z4905 u78 78) u86 86),(R Z7117 u92 92)⟩,⟨Z979,(R u113 Z2955 113),(R (R Z5300 u84 84) u120 120),(R Z7650 u92 92)⟩,⟨(R Z1817 u103 103),Z3495,Z6168,(R Z1817 u103 103)⟩⟩,⟨⟨(R u65 Z126 65),Z2328,(R (R Z4190 u84 84) u86 86),Z6880⟩,⟨Z565,(R u49 Z2598 49),(R Z4950 u86 86),Z7185⟩,⟨(R u88 (R u87 Z1161 87) 88),Z3071,(R (R (R Z5412 u86 86) u112 112) u120 120),Z7766⟩,⟨(R u102 Z1906 102),Z3641,(R Z6455 u92 92),(R u102 Z1906 102)⟩⟩,⟨⟨(R u65 Z226 65),Z2364,(R (R Z4504 u93 93) u120 120),Z6929⟩,⟨(R u15 Z728 15),(R u49 Z2707 49),(R Z5054 u120 120),Z7279⟩,⟨(R u90 Z1334 90),(R u63 Z3238 63),(R (R (R Z5834 u103 103) u112 112) u126 126),(R u90 Z1334 90)⟩,⟨(R Z2002 u40 40),Z3758,Z6588,(R Z2002 u40 40)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u44 (R u42 Z2149 42) 44),Z3862,Z6713⟩,⟨Z406,(R u113 Z2532 113),(R (R Z4778 u72 72) u84 84),Z7051⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z2882 u24 24) u40 40),(R (R (R Z5189 u78 78) u112 112) u126 126),(R Z7433 u92 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3393,Z6031,(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R u65 Z66 65),(R u44 (R u42 Z2243 42) 44),(R (R Z4048 u72 72) u126 126),Z6763⟩,⟨(R (R Z507 u78 78) u106 106),(R u113 Z2569 113),(R (R Z4920 u78 78) u126 126),Z7136⟩,⟨Z986,(R u90 Z2995 90),(R (R (R Z5309 u84 84) u112 112) u126 126),(R Z7682 u92 92)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z3517,Z6227,(R u104 (R u100 Z1851 100) 104)⟩⟩,⟨⟨(R u65 Z130 65),Z2343,(R (R Z4282 u86 86) u103 103),Z6884⟩,⟨Z593,(R u113 Z2623 113),(R Z4990 u126 126),Z7192⟩,⟨(R u90 Z1264 90),Z3093,(R (R Z5417 u86 86) u126 126),(R u90 Z1264 90)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z3647,Z6539,(R u104 (R u102 Z1953 102) 104)⟩⟩,⟨⟨(R u65 Z238 65),(R u63 (R u15 Z2417 15) 63),(R (R Z4646 u103 103) u126 126),(R Z6972 u92 92)⟩,⟨(R u79 Z748 79),(R u113 Z2732 113),(R (R Z5071 u78 78) u84 84),Z7290⟩,⟨Z1382,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z5860 u120 120),Z1382⟩,⟨(R Z2131 u106 106),Z3763,Z6600,(R Z2131 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u42 Z2153 42),Z3879,(R Z6719 u92 92)⟩,⟨(R u65 Z441 65),(R u113 Z2536 113),(R (R Z4797 u72 72) u86 86),(R Z7070 u92 92)⟩,⟨(R Z889 u26 26),Z2912,(R (R (R Z5200 u84 84) u86 86) u103 103),Z7485⟩,⟨Z1765,Z3452,Z6099,Z1765⟩⟩,⟨⟨(R u65 Z71 65),(R u44 Z2249 44),(R (R Z4144 u78 78) u93 93),(R Z6781 u92 92)⟩,⟨(R u15 Z518 15),(R u113 Z2573 113),(R (R Z4933 u84 84) u112 112),Z7169⟩,⟨(R (R Z1074 u86 86) u93 93),(R u127 Z3045 127),(R (R Z5348 u86 86) u112 112),(R Z7686 u92 92)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z3589,Z6283,(R u104 (R u100 Z1863 100) 104)⟩⟩,⟨⟨(R u100 Z176 100),(R u42 Z2349 42),(R (R Z4302 u86 86) u120 120),Z6900⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R u113 Z2636 113),(R Z5044 u120 120),(R Z7234 u92 92)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R Z5649 u112 112) u126 126),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z3663,Z6556,(R u104 (R u102 Z1962 102) 104)⟩⟩,⟨⟨Z249,(R u127 (R u79 Z2446 79) 127),(R (R Z4718 u112 112) u126 126),(R Z6981 u92 92)⟩,⟨(R u15 Z759 15),(R u113 Z2743 113),(R (R (R Z5084 u78 78) u86 86) u112 112),Z7304⟩,⟨Z1402,(R u63 Z3269 63),(R (R Z5867 u120 120) u126 126),Z1402⟩,⟨(R u44 (R u42 Z2137 42) 44),Z3771,Z6660,(R u44 (R u42 Z2137 42) 44)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12145 ok12145)
