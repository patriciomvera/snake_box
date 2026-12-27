import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s39521 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 6272559592575707807752) (lf 57349)) (node (lf 12953329821) (lf 92366493253667) (lf 8707709977384637136946) (lf 12953329821)) (node (lf 1035945575395639430) (lf 1134992876326469660) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020816129425576) (lf 14227865678) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5033271307) (lf 3506487) (lf 129751768203276) (lf 5033271307)) (node (lf 1053937981860438154) (lf 107214866874426) (lf 7453376426261984362564) (lf 1053937981860438154)) (node (lf 133605092925651) (lf 981877083783938088) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 1004411577682149384) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403094675) (lf 3408225) (lf 7748479269057321205780) (lf 10403094675)) (node (lf 1499191) (lf 1116978477548142608) (lf 1499191) (lf 1499191)) (node (lf 1549304248956297302) (lf 1135023665873649708) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528440295513) (lf 1004421475568648234) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14698373275) (lf 14228676643) (lf 107764085456946) (lf 14698373275)) (node (lf 12685107373) (lf 119853210615824) (lf 12685107373) (lf 12685107373)) (node (lf 1892581) (lf 1117009268035223606) (lf 1892581) (lf 1892581)) (node (lf 139105067180221) (lf 1004421476776607804) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1597579) (lf 3522833) (lf 120955406614536) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 878307491996762156) (lf 7748479288848530505784) (lf 88859811084653856798556166)) (node (lf 1908873) (lf 1134992876326748188) (lf 1908873) (lf 1908873)) (node (lf 16040943787) (lf 1135024768069632086) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957888523) (lf 3547567) (lf 8560136003903971360780) (lf 24740957888523)) (node (lf 1433647) (lf 1116998268757737507) (lf 8707836089169320017990) (lf 1433647)) (node (lf 134705007206611) (lf 9298140890235679752232) (lf 134705007206611) (lf 134705007206611)) (node (lf 2007157) (lf 1004410478438940684) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 3342697) (lf 118758396592166) (lf 954848892909928580)) (node (lf 66524816023607) (lf 837764092583575568) (lf 66524816023607) (lf 66524816023607)) (node (lf 120410684874907) (lf 9150404811357684154414) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283609) (lf 13288333382) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 86322065875085) (lf 107215269134352) (lf 134152767569976) (lf 86322065875085)) (node (lf 9298023808194401632412) (lf 7895963154052764991516) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7315693637) (lf 9150449853951027707962) (lf 7315693637) (lf 7315693637)) (node (lf 1056863) (lf 1004423676336767044) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1105927) (lf 3440927) (lf 8707709954294892953608) (lf 1105927)) (node (lf 1384489) (lf 1135014320024813612) (lf 9003074058645175894072) (lf 1384489)) (node (lf 1810635) (lf 7084333443002902364200) (lf 1810635) (lf 1810635)) (node (lf 16980484331) (lf 1117010363386036310) (lf 16980484331) (lf 16980484331))) (node (node (lf 774704907278172292) (lf 3260747) (lf 9003074034455920082956) (lf 774704907278172292)) (node (lf 63225878470707) (lf 14227996707) (lf 9003056064037875679324) (lf 63225878470707)) (node (lf 8117540287063797563540) (lf 6863008545114027376684) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104933028053) (lf 828743701672427540) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5972877333) (lf 3539313) (lf 120957688315946) (lf 5972877333)) (node (lf 16711622825) (lf 1135002771930857488) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766869) (lf 1116988373153202222) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615675) (lf 15839256684) (lf 8389615675) (lf 8389615675))) (node (node (lf 778273) (lf 878296495806578716) (lf 129755526299716) (lf 778273)) (node (lf 1153027620231151800) (lf 9150359765465805717532) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798631) (lf 1135009369001164858) (lf 7986798631) (lf 7986798631)) (node (lf 2056431) (lf 972888576562495562) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7305658333200028598407) (lf 3309867) (lf 8117234002149041668108) (lf 7305658333200028598407)) (node (lf 1400875) (lf 878304194132918326) (lf 8707773033276978577468) (lf 1400875)) (node (lf 1062970471896088716) (lf 837761894902612008) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449927727) (lf 122610042732607) (lf 7449927727) (lf 7449927727))) (node (node (lf 10035172900632860393480) (lf 3539287) (lf 111060607123476) (lf 10035172900632860393480)) (node (lf 12685041813) (lf 136352529055840) (lf 12685041813) (lf 12685041813)) (node (lf 119311441748167) (lf 7896071249239915102252) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 12819152934) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946378259) (lf 3375485) (lf 7305793452179133595690) (lf 1946378259)) (node (lf 35738222026781) (lf 105559559241744) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 7084387493895012302902) (lf 1827031) (lf 1827031)) (node (lf 68727732084797) (lf 1004411580903374904) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1237135) (lf 774711499381112872) (lf 129756868477016) (lf 1237135)) (node (lf 1459221259480481796) (lf 837755299040804892) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642341) (lf 963875879816708160) (lf 66528037642341) (lf 66528037642341)) (node (lf 8658034753) (lf 1099000919121363032) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 90119) (lf 3293449) (lf 8707529810309797806088) (lf 90119)) (node (lf 417827) (lf 1116985074618228776) (lf 8707746006181656166450) (lf 417827)) (node (lf 1777863) (lf 116558702444572) (lf 1777863) (lf 1777863)) (node (lf 7315742795) (lf 117654187327566) (lf 7315742795) (lf 7315742795))) (node (node (lf 9597722763) (lf 3440955) (lf 7231925394598193938444) (lf 9597722763)) (node (lf 33538124898317) (lf 105558351306816) (lf 8707773037675025088580) (lf 33538124898317)) (node (lf 133604958691475) (lf 963886879764824104) (lf 133604958691475) (lf 133604958691475)) (node (lf 8255332435) (lf 990866691188293640) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161436819) (lf 3514795) (lf 8117450179329202356244) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 819747494782369808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885013) (lf 981879283209945132) (lf 16711885013) (lf 16711885013)) (node (lf 66528305946681) (lf 12819251250) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 33537051025429) (lf 136352529055779) (lf 127555295051826) (lf 33537051025429)) (node (lf 139100906021037) (lf 136347495694352) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925351) (lf 981884780768084022) (lf 1925351) (lf 1925351)) (node (lf 141304224653501) (lf 1062952873400983612) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409359877) (lf 3326229) (lf 6936777487219280986120) (lf 1409359877)) (node (lf 127005338443943) (lf 116561320181804) (lf 8707709980683172020280) (lf 127005338443943)) (node (lf 58829979639883) (lf 6862963506918730334248) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444023324234301610) (lf 1135026967092887642) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957888517) (lf 3260741) (lf 7453367388276404027404) (lf 24740957888517)) (node (lf 11142112669538808283150) (lf 14228676686) (lf 8707854105766852788298) (lf 11142112669538808283150)) (node (lf 134704470319253) (lf 1116985074618597416) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936103172250681444) (lf 1004418175020449804) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 450583) (lf 3244397) (lf 134151559610406) (lf 450583)) (node (lf 4362543145) (lf 963864884028997648) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956933029609626) (lf 9150422825756193669166) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185273) (lf 14094426194) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506840682645) (lf 119859854393360) (lf 115461338054716) (lf 121506840682645)) (node (lf 516143) (lf 9150341751067296202780) (lf 516143) (lf 516143)) (node (lf 1908965) (lf 116560715579450) (lf 1908965) (lf 1908965)) (node (lf 1007711) (lf 1062972120760156228) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 9002920909869565952008) (lf 2617368583)) (node (lf 57728185999369) (lf 107214061289518) (lf 7969876248729490063420) (lf 57728185999369)) (node (lf 13624713357) (lf 783718700582027304) (lf 13624713357) (lf 13624713357)) (node (lf 139104127590573) (lf 1135026961187078234) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3154255887) (lf 3457359) (lf 6567806583544469602324) (lf 3154255887)) (node (lf 12550856883) (lf 138552693776508) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 819749696624312364) (lf 1761367) (lf 1761367)) (node (lf 16712114389) (lf 891794096455729172) (lf 16712114389) (lf 16712114389))) (node (node (lf 3825377289) (lf 3277173) (lf 6789203553321033809962) (lf 3825377289)) (node (lf 33539064487979) (lf 100063074762768) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 116559910273070) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599027) (lf 16376389748) (lf 16980599027) (lf 16980599027))) (node (node (lf 516111) (lf 878307490923020316) (lf 120959567364166) (lf 516111)) (node (lf 1597507) (lf 783712103512260636) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 981890277923471424) (lf 15638257863) (lf 15638257863)) (node (lf 2023647) (lf 1062960569982378058) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2751537159) (lf 3440943) (lf 7969741114352389636108) (lf 2751537159)) (node (lf 58827831894059) (lf 963877534855512118) (lf 8560235109484052758588) (lf 58827831894059)) (node (lf 12322920488879339946054) (lf 9150422822457658785832) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040911023) (lf 1004384089891045384) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971768328) (lf 3293529) (lf 129752305074196) (lf 1224996691971768328)) (node (lf 16443138197) (lf 1135043453861691459) (lf 16443138197) (lf 16443138197)) (node (lf 118211661586583) (lf 9150449846254446313516) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 1004410480183771174) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644179) (lf 3506557) (lf 8117450191423830261802) (lf 3959644179)) (node (lf 68723570860061) (lf 14227718160) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695200) (lf 864791189248278582) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889492573) (lf 972878680957845560) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8191210140627507527822) (lf 837761893560287267) (lf 134155183489116) (lf 8191210140627507527822)) (node (lf 1613957) (lf 864776895597117468) (lf 1613957) (lf 1613957)) (node (lf 13282196226605860044900) (lf 981890278326222912) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249050873) (lf 1099000919389798492) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 6789167505832317108232) (lf 1106053)) (node (lf 1417349) (lf 1135014319756378152) (lf 8707809056576439468082) (lf 1417349)) (node (lf 1777861) (lf 963856089681149980) (lf 1777861) (lf 1777861)) (node (lf 8255266891) (lf 136347495694414) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476787339) (lf 3326269) (lf 7231952416195958210572) (lf 11476787339)) (node (lf 12684992683) (lf 963877535526600768) (lf 8707854102468317904964) (lf 12684992683)) (node (lf 8043744303020015894674) (lf 1135023665605214248) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846332147) (lf 1062972116733624328) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946329093) (lf 3228003) (lf 8117540251321749930004) (lf 1946329093)) (node (lf 135801968418983) (lf 963862685005709328) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278171) (lf 94565516967980) (lf 51133398278171) (lf 51133398278171)) (node (lf 113643749955258445950812216) (lf 14966784056) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537050976269) (lf 94560953065488) (lf 107764488110136) (lf 33537050976269)) (node (lf 16980123837) (lf 1135043453861691408) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 1116992771199991862) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345131228) (lf 1004411581708681284) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630683653) (lf 3490073) (lf 7231952413996934955016) (lf 4630683653)) (node (lf 127005875364007) (lf 107213927219244) (lf 8117459206319666413624) (lf 127005875364007)) (node (lf 12175256455500754599946) (lf 7895981175048344272936) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930661) (lf 136353669906544) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887652997285959254020) (lf 3211591) (lf 8707745985290935238668) (lf 9887652997285959254020)) (node (lf 91277957943849737030778894) (lf 13087146062) (lf 8560262143176444936274) (lf 91277957943849737030778894)) (node (lf 134704738771141) (lf 6862972516317008347180) (lf 134704738771141) (lf 134704738771141)) (node (lf 1675407239156768868) (lf 1062926485121916940) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 12282159251) (lf 3211631) (lf 8707709970787567370278) (lf 12282159251)) (node (lf 12953526455) (lf 1116987273641295888) (lf 12953526455) (lf 12953526455)) (node (lf 53332555816989) (lf 864786792409727022) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 14496292952) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572181645) (lf 13087146000) (lf 129754989428796) (lf 121506572181645)) (node (lf 1564847) (lf 6862963500321660567580) (lf 1564847) (lf 1564847)) (node (lf 2007269) (lf 9150548933142830039098) (lf 2007269) (lf 2007269)) (node (lf 909375) (lf 1004418178912763974) (lf 909375) (lf 909375)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 9003001974662858768392) (lf 10134560903)) (node (lf 11342766217) (lf 963877534318641198) (lf 9002893916859104002108) (lf 11342766217)) (node (lf 1613965) (lf 7084369471799921393704) (lf 1613965) (lf 1613965)) (node (lf 1957999) (lf 138546787516512) (lf 1957999) (lf 1957999))) (node (node (lf 3154239495) (lf 3227987) (lf 7453250299084138692628) (lf 3154239495)) (node (lf 16308986035) (lf 1117010368419266646) (lf 16308986035) (lf 16308986035)) (node (lf 65426915254343) (lf 7084387488397454164012) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298276040563618513108) (lf 972858889748545556) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5973155873) (lf 3375481) (lf 8560118005998136262698) (lf 5973155873)) (node (lf 138001394393259) (lf 116560715268112) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 963865984212058158) (lf 16980353181) (lf 16980353181)) (node (lf 16846315739) (lf 1004411580500721714) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319063) (lf 981891931620196380) (lf 120959835799626) (lf 1319063)) (node (lf 680003) (lf 7084369465202851627036) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 1135012667535769664) (lf 16577781959) (lf 16577781959)) (node (lf 9445859000902036996286) (lf 1004423677276291154) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9740061023700435124228) (lf 3162419) (lf 103363488743436) (lf 9740061023700435124228)) (node (lf 96218878664843) (lf 1116999922186387510) (lf 8707836083671761879100) (lf 96218878664843)) (node (lf 63228026216531) (lf 7896071247040891846696) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323242088) (lf 9127583752) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3422724115) (lf 3490139) (lf 8117369114535909539860) (lf 3422724115)) (node (lf 1515669) (lf 783712100156669968) (lf 1515669) (lf 1515669)) (node (lf 9076798002144061571222) (lf 94564443078700) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 1004421475300212774) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 3408255) (lf 7969885246033140170794) (lf 10537361555)) (node (lf 68723570745373) (lf 119860995244048) (lf 68723570745373) (lf 68723570745373)) (node (lf 942181) (lf 9150449851752004452406) (lf 942181) (lf 942181)) (node (lf 68726792364093) (lf 1062972119954849848) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 4362346525) (lf 878307491728326696) (lf 6936804531906789441586) (lf 4362346525)) (node (lf 56630687883271) (lf 864776896805077020) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282196226605860028456) (lf 105560633245760) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162371) (lf 5460866824533992112136) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3408145) (lf 103363220307976) (lf 1138823)) (node (lf 30239724216359) (lf 819749693805658147) (lf 8707854092572713254962) (lf 30239724216359)) (node (lf 14564237449) (lf 85769423945756) (lf 14564237449) (lf 14564237449)) (node (lf 16846266603) (lf 981902380738756694) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 8560117989505461846028) (lf 7453250302387237781643)) (node (lf 12684992653) (lf 107215269396544) (lf 9003074065242245660740) (lf 12684992653)) (node (lf 121510599237843) (lf 9298122875837170237480) (lf 121510599237843) (lf 121510599237843)) (node (lf 16846315731) (lf 9396019212) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312389) (lf 3178857) (lf 97867675353126) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 1116985074618007568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 1135001672419770412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456473) (lf 13154902084) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85835946946058649289785356) (lf 107214597963792) (lf 118759604551736) (lf 85835946946058649289785356)) (node (lf 12684992669) (lf 6862945485923151052828) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 954868686601584698) (lf 7315726437) (lf 7315726437)) (node (lf 9335178535360133824700) (lf 972885277557686335) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3490077) (lf 7231970428395444469768) (lf 10000375941)) (node (lf 1035927981531660455) (lf 1116987273641484332) (lf 8707854095871248138296) (lf 1035927981531660455)) (node (lf 14698504331) (lf 9150359772062875484200) (lf 14698504331) (lf 14698504331)) (node (lf 13429734148749317144620) (lf 9150566962934502342742) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11610988683) (lf 3342663) (lf 8117540246923703418892) (lf 11610988683)) (node (lf 1071961176664260774) (lf 119860996104282) (lf 8707908156658962727000) (lf 1071961176664260774)) (node (lf 121510330671253) (lf 783720899605282860) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576213) (lf 12819005460) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429905047) (lf 3441009) (lf 101166478721066) (lf 14429905047)) (node (lf 136902151184567) (lf 116559909863440) (lf 136902151184567) (lf 136902151184567)) (node (lf 1567305453124927516) (lf 116559910125614) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445854496202495295672) (lf 14967079004) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8117414157133615939724) (lf 756690503801831452) (lf 115461874925636) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 7895981168451274506268) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986815079) (lf 9298140900131284402234) (lf 7986815079) (lf 7986815079)) (node (lf 2105583) (lf 1044943972181205062) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 6567707499954620760076) (lf 13355835527)) (node (lf 12416524425) (lf 95665028358190) (lf 9002902924058358759484) (lf 12416524425)) (node (lf 15906611397) (lf 819747498674798632) (lf 15906611397) (lf 15906611397)) (node (lf 7584210991) (lf 1826879) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 3408215) (lf 101165002326036) (lf 11745222791)) (node (lf 1515699) (lf 1117012567442522202) (lf 1515699) (lf 1515699)) (node (lf 47834326425623) (lf 9150422824656682041388) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 1044916484390510612) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573028833030750228) (lf 3506553) (lf 8117414162626811232298) (lf 10330573028833030750228)) (node (lf 9224227824150619963546) (lf 105558351282192) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 1116988373153349678) (lf 778331) (lf 778331)) (node (lf 16846119099) (lf 1062972119552196658) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269911) (lf 107212853608476) (lf 127557442535506) (lf 1269911)) (node (lf 1728707) (lf 819740901605031964) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 116561118363712) (lf 1908841) (lf 1908841)) (node (lf 8658067553) (lf 1004423677678944344) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1138699) (lf 3309875) (lf 115458116829196) (lf 1138699)) (node (lf 129205167055019) (lf 116561320296506) (lf 9003002003250161090620) (lf 129205167055019)) (node (lf 12470512451469747699730) (lf 9150449844055423057960) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1657395039200723048) (lf 1004406080123928584) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3422773267) (lf 3277149) (lf 8707691946493453205524) (lf 3422773267)) (node (lf 2007229) (lf 963856087935844368) (lf 2007229) (lf 2007229)) (node (lf 66526963769431) (lf 981901278542774316) (lf 66526963769431) (lf 66526963769431)) (node (lf 9150697582724241866934) (lf 14966669354) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627475) (lf 3539327) (lf 9003001993354556440618) (lf 12550627475)) (node (lf 12953559227) (lf 138552693194768) (lf 12953559227) (lf 12953559227)) (node (lf 942187) (lf 1135007169977630774) (lf 942187) (lf 942187)) (node (lf 114852675792889672121417788) (lf 1004411581171810364) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 794657) (lf 981891932425502760) (lf 7748479285549995622450) (lf 794657)) (node (lf 12027736550504384708614) (lf 116558702166044) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016101) (lf 1135012667536048192) (lf 16712016101) (lf 16712016101)) (node (lf 3227907) (lf 7231754255613330292744) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90117) (lf 3326211) (lf 81372987424776) (lf 90117)) (node (lf 12886220956) (lf 92366493474856) (lf 7453367409167124955186) (lf 12886220956)) (node (lf 1630405) (lf 963886878959517724) (lf 1630405) (lf 1630405)) (node (lf 1925227) (lf 14227996750) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 3522871) (lf 134149814779916) (lf 2885804043)) (node (lf 1053944578930204810) (lf 1116999922454822970) (lf 7969885260326791331908) (lf 1053944578930204810)) (node (lf 118211795902611) (lf 92365419823144) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679219) (lf 909801897895477256) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 3440993) (lf 7969840197942238478356) (lf 14161191059)) (node (lf 31339772796967) (lf 1134992876326060048) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384981) (lf 963864884700430380) (lf 14564384981) (lf 14564384981)) (node (lf 70926621122665) (lf 1004423674591936554) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 8043618171440365453450) (lf 117660831105059) (lf 115460666966066) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 119854284357648) (lf 12685107357) (lf 12685107357)) (node (lf 1925349) (lf 1135023666544738358) (lf 1925349) (lf 1925349)) (node (lf 141304224719085) (lf 990895278490615868) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 873778601320824964) (lf 3178773) (lf 127552476479496) (lf 873778601320824964)) (node (lf 88859811120682653817520134) (lf 107213927071788) (lf 7969840217733447778360) (lf 88859811120682653817520134)) (node (lf 15638143113) (lf 9298275991627431346204) (lf 15638143113) (lf 15638143113)) (node (lf 16846250187) (lf 119860995293274) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559941) (lf 3178821) (lf 8707709956493916209164) (lf 15944059559941)) (node (lf 25841409253391) (lf 1116998268757762112) (lf 8707854103567829532742) (lf 25841409253391)) (node (lf 121510330785941) (lf 92366493712424) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867123) (lf 1004411577950584844) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1237015) (lf 3506539) (lf 120957419880486) (lf 1237015)) (node (lf 3825655849) (lf 864785690750451728) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029675210) (lf 837765193437495342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 14966898758) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 103914386186381) (lf 13086867472) (lf 107764756545596) (lf 103914386186381)) (node (lf 532543) (lf 8043537106642709839900) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 9298023806540972556346) (lf 7852564549) (lf 7852564549)) (node (lf 1056831) (lf 1044942878508122180) (lf 1056831) (lf 1056831)))) (node (node (node (lf 1006706695) (lf 3473695) (lf 9002857859474782650376) (lf 1006706695)) (node (lf 31338833174537) (lf 878301994572759086) (lf 7305793462074738245692) (lf 31338833174537)) (node (lf 1941707) (lf 783718699374067752) (lf 1941707) (lf 1941707)) (node (lf 139104127639725) (lf 9298276023513268551766) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171471) (lf 3293515) (lf 91269397528596) (lf 1171471)) (node (lf 11289668611578869858322) (lf 14227996739) (lf 9003074085033454960744) (lf 11289668611578869858322)) (node (lf 9002984002601856041108) (lf 7084369473998944649260) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980582645) (lf 846758098034458644) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972877321) (lf 3178869) (lf 127554758180906) (lf 5972877321)) (node (lf 136902151184553) (lf 864791188308672528) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510733455517) (lf 1135002771931119662) (lf 121510733455517) (lf 121510733455517)) (node (lf 8255332443) (lf 15839518828) (lf 8255332443) (lf 8255332443))) (node (node (lf 221207) (lf 878297595318222876) (lf 134153572876356) (lf 221207)) (node (lf 9445602264933595545760) (lf 9297933718055750565916) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6912794663) (lf 9298276008120105762874) (lf 6912794663) (lf 6912794663)) (node (lf 2056415) (lf 1004421477716131914) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1122313) (lf 3326251) (lf 91268860657676) (lf 1122313)) (node (lf 32438747504683) (lf 878307492667850806) (lf 9002920938456868274236) (lf 32438747504683)) (node (lf 61028197556295) (lf 954865386858692648) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 134155384815679) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224988445433233416) (lf 3178841) (lf 118757188632596) (lf 1224988445433233416)) (node (lf 16443220147) (lf 138551552344160) (lf 16443220147) (lf 16443220147)) (node (lf 135804250415315) (lf 8043645201829859950636) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986798647) (lf 14966636582) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946378251) (lf 3391869) (lf 7453367404769078444074) (lf 1946378251)) (node (lf 68723839311931) (lf 105560632983568) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450695256) (lf 837769592691966006) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 68727732019293) (lf 1004413779926663224) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1564823) (lf 878296496611885096) (lf 134154915053656) (lf 1564823)) (node (lf 1459221259480481796) (lf 837755300114546716) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129454227497) (lf 963875880890449984) (lf 62129454227497) (lf 62129454227497)) (node (lf 8657969249) (lf 1044956066809110620) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 155655) (lf 3326217) (lf 9002677715489687502856) (lf 155655)) (node (lf 1417385) (lf 1116999921246863400) (lf 8707755013380910923826) (lf 1417385)) (node (lf 1908935) (lf 1117009266290393116) (lf 1908935) (lf 1908935)) (node (lf 7315742763) (lf 1117010363385823310) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 3506491) (lf 8117369110137863028748) (lf 10403029131)) (node (lf 59927477723179) (lf 107215269249088) (lf 8117540277710028996676) (lf 59927477723179)) (node (lf 133605361377491) (lf 116559507619880) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 1044940126038065160) (lf 8255332403) (lf 8255332403))) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 8707745989688981749780) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 837761893560287248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354006221012) (lf 981879284283686956) (lf 136354006221012) (lf 136354006221012)) (node (lf 70926621024345) (lf 14966734898) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 33537051025421) (lf 138551552344099) (lf 129754318340146) (lf 33537051025421)) (node (lf 139100906021021) (lf 138546787385360) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 100063075106870) (lf 1990887) (lf 1990887)) (node (lf 139104664527069) (lf 1062972120223285308) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630585349) (lf 3375385) (lf 8560090965708674318344) (lf 4630585349)) (node (lf 100616656707719) (lf 963877534184423468) (lf 9002857885863061717048) (lf 100616656707719)) (node (lf 50033081278475) (lf 7084324435803647606824) (lf 50033081278475) (lf 50033081278475)) (node (lf 1941613) (lf 14227996768) (lf 1941613) (lf 1941613))) (node (node (lf 9887580933094851559428) (lf 3293509) (lf 7969876222341210996748) (lf 9887580933094851559428)) (node (lf 11142328850567594852390) (lf 117660831105102) (lf 9003002010946742485066) (lf 11142328850567594852390)) (node (lf 121510599237829) (lf 1134999473396514856) (lf 121510599237829) (lf 121510599237829)) (node (lf 1675407239156768882) (lf 1004421473555382284) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 712727) (lf 3260781) (lf 7231970444888118886438) (lf 712727)) (node (lf 66524816023593) (lf 981879282806915088) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956382669815962) (lf 9297996778346138517550) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956054201) (lf 14966997074) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 103914654638221) (lf 13087014928) (lf 118759872987196) (lf 103914654638221)) (node (lf 1581247) (lf 9297915703657241051164) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 116560715710522) (lf 16443613413) (lf 16443613413)) (node (lf 974959) (lf 1099000917779185732) (lf 974959) (lf 974959)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 8117540244724680163336) (lf 4764852231)) (node (lf 10920940896786378440712) (lf 116559909863459) (lf 8117450201319434911804) (lf 10920940896786378440712)) (node (lf 14832722061) (lf 9150368779262130241576) (lf 14832722061) (lf 14832722061)) (node (lf 15906676909) (lf 1135026961187209306) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301739535) (lf 3490127) (lf 6789167512429386874900) (lf 5301739535)) (node (lf 12282388627) (lf 981902379597906006) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587207) (lf 819749697698054188) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664461525) (lf 1004411578487455764) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5972860937) (lf 3309941) (lf 7748434245155675324458) (lf 5972860937)) (node (lf 94905178124558541550665754) (lf 1116992771199516688) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353237) (lf 116559910404142) (lf 16980353237) (lf 16980353237)) (node (lf 16980599019) (lf 1004403883919212594) (lf 16980599019) (lf 16980599019))) (node (node (lf 778255) (lf 107212853329948) (lf 129755660517446) (lf 778255)) (node (lf 565315) (lf 783712104586002460) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 105559559356480) (lf 15638257831) (lf 15638257831)) (node (lf 2023615) (lf 1062972121162809418) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1140924421) (lf 3457327) (lf 93467883945996) (lf 1140924421)) (node (lf 90068884478223274941366282) (lf 981891933365026870) (lf 9002956967253887303740) (lf 90068884478223274941366282)) (node (lf 12322920488879339945998) (lf 9297996775047603634216) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 131407344877742) (lf 1004393985495842824) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 3359067) (lf 134150351650836) (lf 1204243)) (node (lf 1548473) (lf 1135043458626453624) (lf 1548473) (lf 1548473)) (node (lf 135804116066455) (lf 9298023798844391161900) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 1004411579695415334) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107127827) (lf 3539325) (lf 8560172049193664806954) (lf 6107127827)) (node (lf 35738221912093) (lf 6443089936) (lf 35738221912093) (lf 35738221912093)) (node (lf 12987084341976450662432) (lf 954868686333149238) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 68727329366109) (lf 1004421476508172344) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1318945) (lf 878304193193394216) (lf 129757942218856) (lf 1318945)) (node (lf 1630279) (lf 954868684588318748) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040680) (lf 981890279399964736) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 17249050817) (lf 1062977062656868447) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 7969759126551875895304) (lf 1138821)) (node (lf 1876141) (lf 783720896249823267) (lf 8560262125584258891826) (lf 1876141)) (node (lf 1908933) (lf 9150548916650155622428) (lf 1908933) (lf 1908933)) (node (lf 7181262891) (lf 138546787385422) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3350935) (lf 7305739392490930634764) (lf 11476885643)) (node (lf 11611234445) (lf 981890277923356707) (lf 9003002007648207601732) (lf 11611234445)) (node (lf 8929188018558074372242) (lf 963862685677174824) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 1099000913752653832) (lf 16443662547) (lf 16443662547))) (node (node (lf 1243008891726479364) (lf 3260771) (lf 8560262109091584475156) (lf 1243008891726479364)) (node (lf 7010591510958326464662) (lf 981877083783626768) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626072694859) (lf 1116987273641721900) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445145505848) (lf 12819333180) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51129237020685) (lf 94562496643088) (lf 108863999754296) (lf 51129237020685)) (node (lf 106115557073053) (lf 6346436651858344083484) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990851) (lf 1135007169977909302) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345131196) (lf 909834883244310596) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 8117396129536604045320) (lf 9463472261)) (node (lf 127005338427527) (lf 94565516541987) (lf 8707809059874974351416) (lf 127005338427527)) (node (lf 12175328513094792527882) (lf 8043555127638289121320) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129722662957) (lf 138552693194864) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9887652997286160605188) (lf 3227975) (lf 7969885229540465754124) (lf 9887652997286160605188)) (node (lf 96218744414351) (lf 136352529055822) (lf 8707836095766389784658) (lf 96218744414351)) (node (lf 119311307415701) (lf 7084333445201925619756) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104933028083) (lf 1062972117002059788) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642899) (lf 3285391) (lf 9002902911963730853926) (lf 14429642899)) (node (lf 12416639145) (lf 1135001672419213328) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605853) (lf 864786793483468846) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302812229816) (lf 14967046232) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6936696433977169445004) (lf 136352529055760) (lf 134153036005436) (lf 6936696433977169445004)) (node (lf 1581121) (lf 7084324429206577840156) (lf 1581121) (lf 1581121)) (node (lf 1876165) (lf 9298122885732774887482) (lf 1876165) (lf 1876165)) (node (lf 115457138689183988937637950) (lf 1004421477447696454) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 9003056017858387312648) (lf 11208302727)) (node (lf 15637749927) (lf 981891932828155950) (lf 7453376421863937851452) (lf 15637749927)) (node (lf 1941725) (lf 819747496393097256) (lf 1941725) (lf 1941725)) (node (lf 7584211051) (lf 1135043453861691488) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301723143) (lf 3277139) (lf 7969759133148945661972) (lf 5301723143)) (node (lf 133602945163411) (lf 1135024766928781398) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106488855) (lf 954865387127128108) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1004421474092253204) (lf 2023543) (lf 2023543))) (node (node (lf 5973155849) (lf 3424633) (lf 9002839863767970807850) (lf 5973155849)) (node (lf 7010609527555859234970) (lf 102261024309264) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135028616763703452) (lf 9150548926545760272430) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16846315707) (lf 1004413779524010034) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319055) (lf 85768349704220) (lf 127556905664586) (lf 1319055)) (node (lf 1614019) (lf 819740899323330588) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 963886881375436864) (lf 16577781927) (lf 16577781927)) (node (lf 2105473) (lf 1062972121699680338) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11342520455) (lf 3195187) (lf 107761535320076) (lf 11342520455)) (node (lf 129204361732267) (lf 1135014320695902262) (lf 9002983988851651575868) (lf 129204361732267)) (node (lf 50033618214931) (lf 8043645199630836695080) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323242088) (lf 14966390792) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570207763) (lf 3539291) (lf 6936804515414115024916) (lf 5570207763)) (node (lf 2007225) (lf 837755296490422288) (lf 2007225) (lf 2007225)) (node (lf 9076798002144061472918) (lf 94565516820524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 1004423674323501094) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361547) (lf 3441023) (lf 9002920928561263624234) (lf 10537361547)) (node (lf 11658630518499585654812) (lf 14227865616) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 827427) (lf 9298023804341949300790) (lf 827427) (lf 827427)) (node (lf 114852675792889672658419804) (lf 1099000916973879352) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6509830173) (lf 107213658636328) (lf 7231952437086679138354) (lf 6509830173)) (node (lf 12027736550504854511682) (lf 864776897878818844) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016103) (lf 1116998268757999680) (lf 16712016103) (lf 16712016103)) (node (lf 3187075) (lf 76974940848136) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3440913) (lf 107761266884616) (lf 1204359)) (node (lf 56628003282983) (lf 819749694678155308) (lf 8707908135768241799218) (lf 56628003282983)) (node (lf 15637979273) (lf 1116978477548699676) (lf 15637979273) (lf 15637979273)) (node (lf 15906726091) (lf 117661972037718) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3473729) (lf 9002839847275296391180) (lf 1155085)) (node (lf 15906349229) (lf 105560632983587) (lf 7969903275824812474438) (lf 15906349229)) (node (lf 119311307530437) (lf 981877084186689576) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846315699) (lf 14966423564) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108525670533) (lf 3211625) (lf 101166210285606) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 1134999473395925008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 9298276000423524368428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456441) (lf 13154115652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127537679366701088780) (lf 107214866432016) (lf 120958627840056) (lf 85837127537679366701088780)) (node (lf 16980091053) (lf 7084306414808068325404) (lf 16980091053) (lf 16980091053)) (node (lf 7852597349) (lf 8043645209526441345082) (lf 7852597349) (lf 7852597349)) (node (lf 9445872510601273245884) (lf 972885278027612228) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1155205) (lf 3522845) (lf 7969840191345168711688) (lf 1155205)) (node (lf 1035923583082487942) (lf 1116999921515298860) (lf 9003002001051137835064) (lf 1035923583082487942)) (node (lf 15772246155) (lf 9297933724652820332584) (lf 15772246155) (lf 15772246155)) (node (lf 13429788193594314407980) (lf 117655261151318) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 95118293049477) (lf 3162443) (lf 8560280119092047478796) (lf 95118293049477)) (node (lf 1071961176664260750) (lf 14227865635) (lf 9003056061838852423768) (lf 1071961176664260750)) (node (lf 134705007206549) (lf 783720900679024684) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549875) (lf 14966489108) (lf 16980549875) (lf 16980549875))) (node (node (lf 963870385950048390) (lf 3457393) (lf 103365502009386) (lf 963870385950048390)) (node (lf 136901614297257) (lf 95663954444304) (lf 136901614297257) (lf 136901614297257)) (node (lf 1567320846287716380) (lf 981880382318821422) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2056315) (lf 15570821224) (lf 2056315) (lf 2056315))) (node (node (lf 8117414155484147122316) (lf 878294296783290396) (lf 118760409858116) (lf 8117414155484147122316)) (node (lf 11806492703664705601568) (lf 8043555121041219354652) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274567) (lf 1116994970223116346) (lf 7047274567) (lf 7047274567)) (node (lf 2105567) (lf 1062958370959122502) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208417415) (lf 3195179) (lf 6789068428839538032652) (lf 11208417415)) (node (lf 15637881001) (lf 107214061568046) (lf 7969903270327254335548) (lf 15637881001)) (node (lf 14832672909) (lf 9150404808059149271080) (lf 14832672909) (lf 14832672909)) (node (lf 7449960527) (lf 122608163479612) (lf 7449960527) (lf 7449960527))) (node (node (lf 9346855575561) (lf 3424599) (lf 103364025614356) (lf 9346855575561)) (node (lf 12416606357) (lf 1135026965952036954) (lf 12416606357) (lf 12416606357)) (node (lf 65426781003799) (lf 9297996777246626889772) (lf 65426781003799) (lf 65426781003799)) (node (lf 8121147447) (lf 1062930883168428052) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573028833030750216) (lf 3539321) (lf 8560136020396645777450) (lf 10330573028833030750216)) (node (lf 9224227823600260169882) (lf 116561117970448) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 1135002771931267118) (lf 778327) (lf 778327)) (node (lf 2072701) (lf 1099000916571226162) (lf 2072701) (lf 2072701))) (node (node (lf 1269903) (lf 1116999920441557020) (lf 134154512400466) (lf 1269903)) (node (lf 1613893) (lf 9150404801462079504412) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 1117009268706312256) (lf 66528037642343) (lf 66528037642343)) (node (lf 8658067521) (lf 1044953867785797695) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1006739467) (lf 3326259) (lf 118756651761676) (lf 1006739467)) (node (lf 129204361715851) (lf 963877535123947578) (lf 8707908141265799938108) (lf 129204361715851)) (node (lf 12470512453668770955282) (lf 9298023796645367906344) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1657395039200706664) (lf 882780300131205128) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5570256915) (lf 3342685) (lf 7231970434992514236436) (lf 5570256915)) (node (lf 16443220117) (lf 981870486713761808) (lf 16443220117) (lf 16443220117)) (node (lf 6510288983) (lf 116559776055340) (lf 6510288983) (lf 6510288983)) (node (lf 2039929) (lf 1004403883382341674) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 107212852977692) (lf 9003056036550084984874) (lf 14698111123)) (node (lf 106115557187757) (lf 117654187327504) (lf 106115557187757) (lf 106115557187757)) (node (lf 876579) (lf 981901279213862966) (lf 876579) (lf 876579)) (node (lf 114852675792886373586534460) (lf 909830485197799484) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362346513) (lf 92365419511843) (lf 7969840214434912895026) (lf 4362346513)) (node (lf 15503909063) (lf 85768350056476) (lf 15503909063) (lf 15503909063)) (node (lf 136904835899561) (lf 9298276011418640646208) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260675) (lf 7969624018563054534664) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 6936642379230459625480) (lf 155653)) (node (lf 319523) (lf 107213658914856) (lf 8117450195821876772914) (lf 319523)) (node (lf 15637995717) (lf 981901277469032476) (lf 15637995717) (lf 15637995717)) (node (lf 7449976939) (lf 136353669906510) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885902347) (lf 3359035) (lf 6789203536828359393292) (lf 2885902347)) (node (lf 1053944579064422538) (lf 1135014320964337722) (lf 8707755023276515573828) (lf 1053944579064422538)) (node (lf 133605361361107) (lf 1116985074618318888) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986896979) (lf 1004413776705437704) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161207443) (lf 3473761) (lf 8117414150532183326740) (lf 14161207443)) (node (lf 65424633258023) (lf 774711497837576208) (lf 65424633258023) (lf 65424633258023)) (node (lf 136903762043093) (lf 963864885774172204) (lf 136903762043093) (lf 136903762043093)) (node (lf 66528306077785) (lf 1062972119015325738) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1286173) (lf 119859854393379) (lf 118759201898546) (lf 1286173)) (node (lf 16980091067) (lf 1135026961187029008) (lf 16980091067) (lf 16980091067)) (node (lf 1990885) (lf 963870382258569270) (lf 1990885) (lf 1990885)) (node (lf 141304224719069) (lf 1004423675799896124) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1089541) (lf 3277077) (lf 129751499767816) (lf 1089541)) (node (lf 100617059377319) (lf 116559775629347) (lf 8117414170323392626744) (lf 100617059377319)) (node (lf 1044953874094915720) (lf 6420241649148895789096) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16846250155) (lf 119860995424346) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740152582149) (lf 3195205) (lf 9002857861673805905932) (lf 24740152582149)) (node (lf 61026049810447) (lf 1116999922857476160) (lf 9003074066341757288518) (lf 61026049810447)) (node (lf 134704470319301) (lf 1116985074618466344) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867109) (lf 909804096918732812) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 188435) (lf 3178861) (lf 127554489745446) (lf 188435)) (node (lf 66524279136297) (lf 94563234840592) (lf 66524279136297) (lf 66524279136297)) (node (lf 8191345281055680184474) (lf 954865387261345838) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905641107641) (lf 13557555274) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 121506572230797) (lf 14228676624) (lf 108864268189756) (lf 121506572230797)) (node (lf 516155) (lf 756690505747988508) (lf 516155) (lf 516155)) (node (lf 15906709733) (lf 963886880972783674) (lf 15906709733) (lf 15906709733)) (node (lf 1007735) (lf 1044942872669577284) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 8707745983091911983112) (lf 2617319431)) (node (lf 57728185999399) (lf 878304193596047406) (lf 7453367414664683094076) (lf 57728185999399)) (node (lf 1663117) (lf 954858789788827688) (lf 1663117) (lf 1663117)) (node (lf 15906726061) (lf 119854284406874) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140973579) (lf 3342667) (lf 7969741118750436147220) (lf 1140973579)) (node (lf 11289920813158002606098) (lf 14228676720) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9003002017000365523092) (lf 819749695416352812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641205973) (lf 882786897200971796) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 2214764553) (lf 3195253) (lf 129753781469226) (lf 2214764553)) (node (lf 1116998273120780456) (lf 116560446799888) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16980353243) (lf 963886880167477294) (lf 16980353243) (lf 16980353243)) (node (lf 8255266907) (lf 16376127604) (lf 8255266907) (lf 8255266907))) (node (node (lf 221199) (lf 878301993364799516) (lf 111063962566726) (lf 221199)) (node (lf 1153027620231151776) (lf 783712102304301084) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040927463) (lf 116561118085184) (lf 16040927463) (lf 16040927463)) (node (lf 2056383) (lf 990902975072010314) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1140924423) (lf 3359023) (lf 6789149493632830849036) (lf 1140924423)) (node (lf 58827026571307) (lf 107214598160438) (lf 7969939299124273365052) (lf 58827026571307)) (node (lf 43435743043599) (lf 837761896110571560) (lf 43435743043599) (lf 43435743043599)) (node (lf 110620845065368920025317422) (lf 1004379691844468744) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1224996691971784716) (lf 3227993) (lf 120956211920916) (lf 1224996691971784716)) (node (lf 1466517) (lf 136352529055856) (lf 1466517) (lf 1466517)) (node (lf 119311441748119) (lf 864785692898099244) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 1004400584578973734) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959660571) (lf 3416479) (lf 7748515309948968140842) (lf 3959660571)) (node (lf 33539064438813) (lf 1116998268757737488) (lf 33539064438813) (lf 33539064438813)) (node (lf 12986944728738600517664) (lf 9150422830154240180278) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 68727732019261) (lf 1004418177973239864) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1826967) (lf 878297596123529256) (lf 127558113624156) (lf 1826967)) (node (lf 1459221259480481796) (lf 9150422815860589019164) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66527500738601) (lf 9150548936441364922432) (lf 66527500738601) (lf 66527500738601)) (node (lf 8657969217) (lf 1062970465587028060) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 155659) (lf 3178765) (lf 91268592222216) (lf 155659)) (node (lf 1384581) (lf 1134999473395925027) (lf 7748542335944778924082) (lf 1384581)) (node (lf 1630345) (lf 1135023664799907868) (lf 1630345) (lf 1630345)) (node (lf 7449960523) (lf 119853210615886) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476770955) (lf 3522875) (lf 8707664920497642422284) (lf 11476770955)) (node (lf 59926403964941) (lf 116561117970467) (lf 8560262135479863541828) (lf 59926403964941)) (node (lf 133605092909203) (lf 116559507750952) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 1044909887320743944) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 3162467) (lf 8117477200926966628372) (lf 1220629)) (node (lf 101717107957927) (lf 864783491727163408) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 9150566939844758159404) (lf 1794139) (lf 1794139)) (node (lf 66527500640313) (lf 12348547128) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129237069837) (lf 107212852920336) (lf 134152364916786) (lf 51129237069837)) (node (lf 12953559213) (lf 136347495825424) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 1116992771199860790) (lf 1892547) (lf 1892547)) (node (lf 139104664527037) (lf 1099000917242314812) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409392645) (lf 3424537) (lf 8707664918298619166728) (lf 1409392645)) (node (lf 127005875314855) (lf 981891932693938220) (lf 8117450199120411656248) (lf 127005875314855)) (node (lf 58829979607051) (lf 774711500119310376) (lf 58829979607051) (lf 58829979607051)) (node (lf 68727060930667) (lf 136353669906528) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887652990688889487364) (lf 3342661) (lf 8117450174931155845132) (lf 9887652990688889487364)) (node (lf 11142328850567594852366) (lf 119859854393422) (lf 9003056054142271029322) (lf 11142328850567594852366)) (node (lf 134705007239381) (lf 9298275998224501112872) (lf 134705007239381) (lf 134705007239381)) (node (lf 1675405039932162148) (lf 990868890211549196) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 3691175955) (lf 3309933) (lf 7969840207837843128358) (lf 3691175955)) (node (lf 8120705081) (lf 94564442800144) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 864786791201767470) (lf 1810525) (lf 1810525)) (node (lf 136904835801273) (lf 14496235583) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506840682637) (lf 7516479504) (lf 120958896275516) (lf 121506840682637)) (node (lf 1564859) (lf 6420241642551826022428) (lf 1564859) (lf 1564859)) (node (lf 1941733) (lf 1135023666813173818) (lf 1941733) (lf 1941733)) (node (lf 974943) (lf 909835982755938374) (lf 974943) (lf 974943)))) (node (node (node (lf 4765048839) (lf 3227943) (lf 8707836055084459556872) (lf 4765048839)) (node (lf 1333122668064743432) (lf 116559910035502) (lf 8560172059089269456956) (lf 1333122668064743432)) (node (lf 1810629) (lf 9297942731852075089960) (lf 1810629) (lf 1810629)) (node (lf 16980484269) (lf 9298276025712291807322) (lf 16980484269) (lf 16980484269))) (node (node (lf 3154239499) (lf 3539279) (lf 6936741465019331723284) (lf 3154239499)) (node (lf 16308953267) (lf 117660831187030) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254355) (lf 9150404810258172526636) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980549861) (lf 909808494965243924) (lf 16980549861) (lf 16980549861))) (node (node (lf 5973155861) (lf 3342709) (lf 7231952432688632627242) (lf 5973155861)) (node (lf 94905178124558541550600218) (lf 1135007169977434128) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832803997) (lf 1117009267498352686) (lf 14832803997) (lf 14832803997)) (node (lf 16980599003) (lf 1004406082942500914) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614215221262) (lf 116561320050716) (lf 134153707094086) (lf 86441664369572614215221262)) (node (lf 581699) (lf 9150368772665060474908) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 105560633098304) (lf 16040911047) (lf 16040911047)) (node (lf 1958111) (lf 1099000918181838922) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2751537157) (lf 3506479) (lf 97865930522636) (lf 2751537157)) (node (lf 90068884532266470469812234) (lf 107214598307894) (lf 8117540273311982485564) (lf 90068884532266470469812234)) (node (lf 12322920488879339913230) (lf 864783492666884136) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856946281) (lf 1004396184519131144) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675923) (lf 3391835) (lf 7231925398996240449556) (lf 1543675923)) (node (lf 12685090965) (lf 756690501989793808) (lf 12685090965) (lf 12685090965)) (node (lf 9076798002144061571270) (lf 116559775907884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130743) (lf 1004413778718703654) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959644171) (lf 3359103) (lf 8707746001783609655338) (lf 3959644171)) (node (lf 68723839311917) (lf 7516831760) (lf 68723839311917) (lf 68723839311917)) (node (lf 843877) (lf 864791190456238134) (lf 843877) (lf 843877)) (node (lf 68727329366077) (lf 1044940129259290680) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270365) (lf 864783491727163427) (lf 134155988795496) (lf 270365)) (node (lf 56630687948871) (lf 7896071240443822080028) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196222757368004648) (lf 9150566950839874437184) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 17249018049) (lf 1099005865245966440) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 97865662087176) (lf 1204357)) (node (lf 125355869667460) (lf 783720897659125804) (lf 8707836078174203740210) (lf 125355869667460)) (node (lf 1613961) (lf 981870488190664732) (lf 1613961) (lf 1613961)) (node (lf 109412288176133265261412394) (lf 136347495825486) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624369291) (lf 3375425) (lf 7969822179145682452492) (lf 13624369291)) (node (lf 15906218155) (lf 981890277923381312) (lf 8707908145663846449220) (lf 15906218155)) (node (lf 8929206032956583854226) (lf 963862686750916648) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880275) (lf 1004396184787566604) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 3309923) (lf 8707836061681529323540) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 92365419511824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 1135001672419639340) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775554793) (lf 14966816828) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51131384569877) (lf 107213926793232) (lf 111063023042616) (lf 51131384569877)) (node (lf 139101174472877) (lf 6420223628153316507676) (lf 139101174472877) (lf 139101174472877)) (node (lf 1089999768121016514) (lf 9298276005921082507318) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 9445872513900345000124) (lf 1004413780731969604) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 8560117987306438590472) (lf 10000343173)) (node (lf 127005875298439) (lf 107213927350316) (lf 8707836081472738623544) (lf 127005875298439)) (node (lf 12175328519691862294538) (lf 774711501327269928) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930605) (lf 1135043459767304312) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293049483) (lf 3260743) (lf 8117477196528920117260) (lf 95118293049483)) (node (lf 131403384971431) (lf 138551552344142) (lf 9003056058540317540434) (lf 131403384971431)) (node (lf 134704738771093) (lf 783720898397323308) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641320661) (lf 1099000914021089292) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159239) (lf 3375473) (lf 8560262118987189125158) (lf 12282159239)) (node (lf 16711622839) (lf 864786790262095888) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 9150449847353957941294) (lf 68725987057693) (lf 68725987057693)) (node (lf 9187586568371679461560) (lf 14765514844) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8117288054694580748428) (lf 138551552344080) (lf 108864805060676) (lf 8117288054694580748428)) (node (lf 11806208975238779568160) (lf 774704903049543708) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 981886979791339578) (lf 1892455) (lf 1892455)) (node (lf 2105595) (lf 990900776048754758) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355786375) (lf 3424553) (lf 9003074032256896827400) (lf 13355786375)) (node (lf 101716168335497) (lf 107214061436974) (lf 7969885255928744820796) (lf 101716168335497)) (node (lf 1810573) (lf 954863187835404328) (lf 1810573) (lf 1810573)) (node (lf 7584211047) (lf 1135043453861691504) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301985295) (lf 3293523) (lf 8117333085738890510356) (lf 5301985295)) (node (lf 1089973376620322962) (lf 119859854442586) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 65426915254295) (lf 837764095133827116) (lf 65426915254295) (lf 65426915254295)) (node (lf 8121147507) (lf 990873288258060308) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330428900450144256008) (lf 3449251) (lf 7453331375972059414570) (lf 10330428900450144256008)) (node (lf 9224227824150620029098) (lf 102262098051088) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 9150566940944269787182) (lf 1826911) (lf 1826911)) (node (lf 16846250203) (lf 1004418177570586674) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564833) (lf 85768349966364) (lf 134153975529546) (lf 1564833)) (node (lf 1630403) (lf 954863187030097948) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 981901279884951616) (lf 15503777959) (lf 15503777959)) (node (lf 8658067577) (lf 1099000918718709842) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11342520453) (lf 3227955) (lf 108861046964236) (lf 11342520453)) (node (lf 102815948431499) (lf 878307492936286266) (lf 8560280145480326545468) (lf 102815948431499)) (node (lf 63227757748243) (lf 864783493874843688) (lf 63227757748243) (lf 63227757748243)) (node (lf 1657386792662171752) (lf 1004400582565707784) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3422740499) (lf 3178845) (lf 7231952420594004721684) (lf 3422740499)) (node (lf 16443187349) (lf 864776894657298448) (lf 16443187349) (lf 16443187349)) (node (lf 9076798001593970114710) (lf 1116987273641574444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 1099000915765919782) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 3473791) (lf 9002956957358282653738) (lf 12550643867)) (node (lf 11658900736126696767532) (lf 14227996688) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 876647) (lf 100062001217590) (lf 876647) (lf 876647)) (node (lf 114852675792889672658419772) (lf 882808887433527356) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270353) (lf 116561320149032) (lf 8707691962986127622194) (lf 270353)) (node (lf 12027664488512300269574) (lf 9150449837458353291292) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835915945) (lf 1135012667535917120) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195139) (lf 6789032397843495747592) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597575) (lf 3457297) (lf 111059801817096) (lf 1597575)) (node (lf 56628540137479) (lf 878301994438541356) (lf 7231970454783723536440) (lf 56628540137479)) (node (lf 1908953) (lf 1134992876326617116) (lf 1908953) (lf 1908953)) (node (lf 15906726059) (lf 117661972168790) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559947) (lf 3506497) (lf 7231970430594467725324) (lf 15944059559947)) (node (lf 15906218125) (lf 105560633008192) (lf 8117540278809540624454) (lf 15906218125)) (node (lf 134704738771155) (lf 981877085260431400) (lf 134704738771155) (lf 134704738771155)) (node (lf 16309182643) (lf 1004400582834143244) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295474325) (lf 3228009) (lf 103365233573926) (lf 14295474325)) (node (lf 1515577) (lf 783720896249823248) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 7084369475098456277038) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775325369) (lf 14966882372) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85837127663781805736280084) (lf 105557411520528) (lf 127555697705016) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 756690504540028956) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 864793389479493690) (lf 7047258181) (lf 7047258181)) (node (lf 1056891) (lf 1004421477313478724) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1220741) (lf 3359007) (lf 8117414143935113560072) (lf 1220741)) (node (lf 1035927981128999046) (lf 1135001672419213347) (lf 8707908139066776682552) (lf 1035927981128999046)) (node (lf 1053962173196812426) (lf 6715398561528040243240) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788191944845590572) (lf 1117010363385905238) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537246853) (lf 3195211) (lf 8707854071681992327180) (lf 10537246853)) (node (lf 1071961176664227982) (lf 14227865667) (lf 9003074076237361938520) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 9150368781461153497132) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 801722103908155412) (lf 16443662549) (lf 16443662549))) (node (node (lf 1543675913) (lf 3482023) (lf 107763548586026) (lf 1543675913)) (node (lf 12953526441) (lf 95665028186128) (lf 12953526441) (lf 12953526441)) (node (lf 1567320846489067548) (lf 95663954706478) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8389615731) (lf 15570108511) (lf 8389615731) (lf 8389615731))) (node (node (lf 8117414157133615890572) (lf 774704900767768604) (lf 120959433146436) (lf 8117414157133615890572)) (node (lf 11806492703664705568800) (lf 774704904257503260) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 1135009369001033786) (lf 7047274535) (lf 7047274535)) (node (lf 2105535) (lf 1099000917913403462) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13355901063) (lf 3244331) (lf 7231790286609372577804) (lf 13355901063)) (node (lf 15637749897) (lf 1116999921649516590) (lf 8117477222917199183932) (lf 15637749897)) (node (lf 15906414733) (lf 9297978760649094119464) (lf 15906414733) (lf 15906414733)) (node (lf 7449960495) (lf 122608834625599) (lf 7449960495) (lf 7449960495))) (node (node (lf 18143082815497) (lf 3473751) (lf 107762072190996) (lf 18143082815497)) (node (lf 16443187379) (lf 13087146080) (lf 16443187379) (lf 16443187379)) (node (lf 103367511432038939215151126) (lf 864785691690139692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896983) (lf 1062972117538930708) (lf 7986896983) (lf 7986896983))) (node (node (lf 10330573028833030733832) (lf 3187075) (lf 8707709972986590625834) (lf 10330573028833030733832)) (node (lf 1548349) (lf 963875879145439248) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 1116988373153480750) (lf 778319) (lf 778319)) (node (lf 68727732084845) (lf 1004410481391730744) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1564827) (lf 1135014318951071772) (lf 120960775323736) (lf 1564827)) (node (lf 178127595151426) (lf 7084387479601361141788) (lf 178127595151426) (lf 178127595151426)) (node (lf 62129454243881) (lf 1135023667215827008) (lf 62129454243881) (lf 62129454243881)) (node (lf 8658034801) (lf 1062968266563772504) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1812045835) (lf 3359031) (lf 120955675049996) (lf 1812045835)) (node (lf 837765199746654346) (lf 981891933633462330) (lf 9003056046445689634876) (lf 837765199746654346)) (node (lf 102158438020456222074355730) (lf 116559507472424) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 1004410478170505224) (lf 1990771) (lf 1990771))) (node (node (lf 5570453523) (lf 3318163) (lf 7305757411287486660628) (lf 5570453523)) (node (lf 2007189) (lf 85768349646864) (lf 2007189) (lf 2007189)) (node (lf 8120901719) (lf 116559776186412) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393817) (lf 1004410480452206634) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12550627467) (lf 107214061027363) (lf 101167015591986) (lf 12550627467)) (node (lf 106115557187741) (lf 117655261069328) (lf 106115557187741) (lf 106115557187741)) (node (lf 942115) (lf 116560447143990) (lf 942115) (lf 942115)) (node (lf 139105067245805) (lf 1004413780195098684) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6509830161) (lf 92365419733032) (lf 8117414167024857743410) (lf 6509830161)) (node (lf 14430036103) (lf 85769423798300) (lf 14430036103) (lf 14430036103)) (node (lf 15638241449) (lf 117661971955790) (lf 15638241449) (lf 15638241449)) (node (lf 3285391) (lf 8117197971152999383048) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 8117233999950018412552) (lf 286725)) (node (lf 352291) (lf 1116985074618007587) (lf 8560172053591711318066) (lf 352291)) (node (lf 13356277897) (lf 116558702313500) (lf 13356277897) (lf 13356277897)) (node (lf 8255283307) (lf 138552693194830) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033517067) (lf 3391803) (lf 6936777489418304241676) (lf 5033517067)) (node (lf 1417261) (lf 105558351282211) (lf 7969903274725300846660) (lf 1417261)) (node (lf 120410819158163) (lf 1134999473396236328) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986896947) (lf 1004418174752014344) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161240211) (lf 3490145) (lf 7453367392674450538516) (lf 14161240211)) (node (lf 93694038668630720082395158) (lf 783718697226534928) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711885015) (lf 9150548925446248644652) (lf 16711885015) (lf 16711885015)) (node (lf 66528306077753) (lf 1099000916034355242) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944730714125) (lf 13087146019) (lf 120958225186866) (lf 15944730714125)) (node (lf 103916399599773) (lf 7516979216) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876163) (lf 9150548930943806783542) (lf 1876163) (lf 1876163)) (node (lf 141304224719037) (lf 1062952873400721468) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 872488965) (lf 3293461) (lf 134149546344456) (lf 872488965)) (node (lf 96218610196615) (lf 116559775817772) (lf 8560136028093227171896) (lf 96218610196615)) (node (lf 1663051) (lf 6715389554328785485864) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1117012568583372890) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957921293) (lf 3227973) (lf 7305793435686459179020) (lf 24740957921293)) (node (lf 61026049777679) (lf 1135014321366990912) (lf 8560262138778398425162) (lf 61026049777679)) (node (lf 117112149942421) (lf 1134999473396383784) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936103172250681444) (lf 1004413776973873164) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 188423) (lf 3195245) (lf 129753513033766) (lf 188423)) (node (lf 8120639543) (lf 116559775629328) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029675162) (lf 837765195719196718) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956185305) (lf 14966931530) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88521223348365) (lf 117660831105040) (lf 111063291478076) (lf 88521223348365)) (node (lf 516151) (lf 756690506821730332) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 981901279482298426) (lf 16443580645) (lf 16443580645)) (node (lf 1007727) (lf 1062957271447494724) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 9002893888271801679880) (lf 4764803079)) (node (lf 57727112241161) (lf 878307492130979886) (lf 7748515319844572790844) (lf 57727112241161)) (node (lf 14832722117) (lf 8043564134837543878696) (lf 14832722117) (lf 14832722117)) (node (lf 16980484325) (lf 1117012562409160794) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973575) (lf 3359055) (lf 93468420816916) (lf 1140973575)) (node (lf 11289920815357025861650) (lf 136353670520952) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9003002018649834291348) (lf 954863188103839788) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712114405) (lf 1004410478975811604) (lf 16712114405) (lf 16712114405))) (node (node (lf 5972959253) (lf 3228021) (lf 134151828045866) (lf 5972959253)) (node (lf 1531963) (lf 100062001020944) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 981901278676992046) (lf 14832853149) (lf 14832853149)) (node (lf 8255135803) (lf 16375513183) (lf 8255135803) (lf 8255135803))) (node (node (lf 188431) (lf 878304192388087836) (lf 118760544075846) (lf 188431)) (node (lf 1153027620231119008) (lf 954858788983521308) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577798375) (lf 963875879145553984) (lf 16577798375) (lf 16577798375)) (node (lf 2023663) (lf 1044946171204460618) (lf 2023663) (lf 2023663)))) (node (node (node (lf 22541129293831) (lf 3408175) (lf 7231871351402665394188) (lf 22541129293831)) (node (lf 32438747488267) (lf 116561320263734) (lf 8117513251714218213436) (lf 32438747488267)) (node (lf 61028197523471) (lf 837761897184313384) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943791) (lf 666607518017028104) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224996691971784712) (lf 3277145) (lf 127553281785876) (lf 1224996691971784712)) (node (lf 2007219) (lf 138551552344176) (lf 2007219) (lf 2007219)) (node (lf 119311441649815) (lf 864785693971841068) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130803) (lf 1004403883113906214) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107144219) (lf 3441021) (lf 7969876238833885413418) (lf 6107144219)) (node (lf 68723570860077) (lf 1135012667535654928) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471084095537184) (lf 9297996782744185028662) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 70926889558125) (lf 972882535221231672) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1826959) (lf 878301994170105896) (lf 129757136912476) (lf 1826959)) (node (lf 1745093) (lf 9297996768450533867548) (lf 1745093) (lf 1745093)) (node (lf 66528037642281) (lf 9298122889031309770816) (lf 66528037642281) (lf 66528037642281)) (node (lf 8657838145) (lf 1062972122370768988) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 93467615510536) (lf 77978150488493595035746308)) (node (lf 1876137) (lf 1134999473396146216) (lf 8560235103986494619698) (lf 1876137)) (node (lf 14564253833) (lf 963856088607408156) (lf 14564253833) (lf 14564253833)) (node (lf 7449960491) (lf 7516979278) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624254603) (lf 3309885) (lf 6936804511016068513804) (lf 13624254603)) (node (lf 59927477723149) (lf 116561320345664) (lf 8707836088069808390212) (lf 59927477723149)) (node (lf 8929206034056162730178) (lf 1117009267095699496) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577896691) (lf 1062924286098661384) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946329107) (lf 3195235) (lf 8117513229723985657876) (lf 1946329107)) (node (lf 101717107859607) (lf 116559507161104) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 9298140892434703007788) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943320) (lf 12819300408) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 51129505521677) (lf 107213658325008) (lf 103366441533496) (lf 51129505521677)) (node (lf 12953559197) (lf 138546787516432) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 1135007169977778230) (lf 1990891) (lf 1990891)) (node (lf 139104664395965) (lf 891820484734795844) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630618117) (lf 3473689) (lf 6936804508817045258248) (lf 4630618117)) (node (lf 100617059360903) (lf 94564442988588) (lf 8707746009480191049784) (lf 100617059360903)) (node (lf 12175328519692063694914) (lf 954857690277183528) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722712109) (lf 138552693194848) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9887652997286160605194) (lf 3162439) (lf 8560172032700990390284) (lf 9887652997286160605194)) (node (lf 11142328850567594819598) (lf 13087014990) (lf 9003074068540780544074) (lf 11142328850567594819598)) (node (lf 121510599237781) (lf 6715398563727063498796) (lf 121510599237781) (lf 121510599237781)) (node (lf 1675407238955417700) (lf 1004423672578670604) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5838921751) (lf 3342701) (lf 8117414160427787976742) (lf 5838921751)) (node (lf 8120639529) (lf 94565516541968) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057755) (lf 954868685796278318) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360920) (lf 14497079384) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 103914386137229) (lf 7516741648) (lf 127555966140476) (lf 103914386137229)) (node (lf 1564855) (lf 6715389547731715719196) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 963872581281824826) (lf 16443547845) (lf 16443547845)) (node (lf 909407) (lf 1004413780866187334) (lf 909407) (lf 909407)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 8707854069482969071624) (lf 9597689991)) (node (lf 12416524455) (lf 116561320198190) (lf 8707746011679214305340) (lf 12416524455)) (node (lf 1941701) (lf 6863008542915004121128) (lf 1941701) (lf 1941701)) (node (lf 1135037413930598572) (lf 136347495825504) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5301723147) (lf 3162451) (lf 7231889370199221420052) (lf 5301723147)) (node (lf 12550824083) (lf 117660831318102) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587159) (lf 9297978762848117375020) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549845) (lf 945837291984273428) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825475593) (lf 3252619) (lf 7969822195638356869162) (lf 3825475593)) (node (lf 94905178124557991190806554) (lf 864793387331960848) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103053717661) (lf 1135023666007867438) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980598971) (lf 1004410480989077554) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319067) (lf 963877533110681628) (lf 118760812511306) (lf 1319067)) (node (lf 614467) (lf 6863008536317934354460) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 1116998268757852224) (lf 16040911015) (lf 16040911015)) (node (lf 1958079) (lf 1004421478253002834) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2751602697) (lf 3522863) (lf 101164465455116) (lf 2751602697)) (node (lf 102816082665643) (lf 107214598438966) (lf 8560262131081817030716) (lf 102816082665643)) (node (lf 1728595) (lf 954868685393625128) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 12818907144) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1812111379) (lf 3440987) (lf 7453286327881157722132) (lf 1812111379)) (node (lf 16443220153) (lf 774704900767711248) (lf 16443220153) (lf 16443220153)) (node (lf 8191327264458147414166) (lf 963864884029276204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 1004418176765280294) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 3383707) (lf 9002893906963499352106) (lf 6107389979)) (node (lf 68723839311901) (lf 117661971955728) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 864791191529979958) (lf 876645) (lf 876645)) (node (lf 68727329235005) (lf 1062950674377728056) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2214830097) (lf 864783491928686632) (lf 134156257230956) (lf 2214830097)) (node (lf 47834057990151) (lf 8043645193033766928412) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044840) (lf 9298140903429819285568) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 141304157634752) (lf 1099008066416705644) (lf 141304157634752) (lf 141304157634752))))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 101164197019656) (lf 1597573)) (node (lf 1368103) (lf 878297596391964716) (lf 8560280139982768406578) (lf 1368103)) (node (lf 15638143173) (lf 9150566931048665137180) (lf 15638143173) (lf 15638143173)) (node (lf 16040960235) (lf 1135043453861691470) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3408193) (lf 8117396131735627300876) (lf 13624500363)) (node (lf 103915460059277) (lf 981891934036115520) (lf 9003056050843736145988) (lf 103915460059277)) (node (lf 8929206034056095482002) (lf 9150548923247225389096) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 12818939916) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408787) (lf 3342691) (lf 9002983966861419020308) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 92366493253648) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626072629275) (lf 1116987273641852972) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775554777) (lf 13153894463) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 51131384569869) (lf 107214061027344) (lf 115461069619256) (lf 51131384569869)) (node (lf 139101174472861) (lf 6715371533333206204444) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876069) (lf 864793388271534138) (lf 1876069) (lf 1876069)) (node (lf 9445872513899808129212) (lf 1004418178778546244) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1122437) (lf 3473693) (lf 8707691939896383438856) (lf 1122437)) (node (lf 819750800968704134) (lf 1116987273641295907) (lf 8560280143281303289912) (lf 819750800968704134)) (node (lf 15772377291) (lf 774711502401011752) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314408036) (lf 981902372954128470) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246859) (lf 3293511) (lf 9002956940865608237068) (lf 10537246859)) (node (lf 855780147877691534) (lf 117661972848726) (lf 8560280160873489334360) (lf 855780147877691534)) (node (lf 134705007206597) (lf 954858790057263148) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114419) (lf 1004393986301149204) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642887) (lf 3408241) (lf 97867943788586) (lf 14429642887)) (node (lf 106115288719529) (lf 95662746484752) (lf 106115288719529) (lf 106115288719529)) (node (lf 1567320846489067610) (lf 9298023799943902789678) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445854497302006923448) (lf 14764728412) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8117414157133615939732) (lf 756690501989851164) (lf 111063828348996) (lf 8117414157133615939732)) (node (lf 11806492703664705601592) (lf 954857689471877148) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449944167) (lf 981886980865081402) (lf 7449944167) (lf 7449944167)) (node (lf 2105591) (lf 1004423676470984774) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208351879) (lf 3457321) (lf 81373255860236) (lf 11208351879)) (node (lf 128105521160359) (lf 95665028186147) (lf 8560181066288524214332) (lf 128105521160359)) (node (lf 1941645) (lf 819747497601056808) (lf 1941645) (lf 1941645)) (node (lf 7584211023) (lf 122606687084582) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 3359063) (lf 97866467393556) (lf 11745222795)) (node (lf 12685090995) (lf 119859854573658) (lf 12685090995) (lf 12685090995)) (node (lf 65426781003847) (lf 837764096207568940) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147495) (lf 1044940126843371540) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330573015638220111880) (lf 3473785) (lf 7969840210036866383914) (lf 10330573015638220111880)) (node (lf 9224227824150620029082) (lf 1135009369000722448) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794719) (lf 95665028595758) (lf 794719) (lf 794719)) (node (lf 16846250171) (lf 1004421476105519154) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826977) (lf 107212853477404) (lf 118761349382226) (lf 1826977)) (node (lf 1663171) (lf 819740900531290140) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 116561118232640) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658067569) (lf 990910671653404760) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 92368171745412) (lf 3277107) (lf 111060070252556) (lf 92368171745412)) (node (lf 129205167038635) (lf 107214866595898) (lf 8707854098070271393852) (lf 129205167038635)) (node (lf 63228026183699) (lf 864783494948585512) (lf 63228026183699) (lf 63228026183699)) (node (lf 1657395039200723052) (lf 1004403881100640264) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5570224147) (lf 3244381) (lf 8117396136133673811988) (lf 5570224147)) (node (lf 1548437) (lf 116558701756432) (lf 1548437) (lf 1548437)) (node (lf 1777753) (lf 963886880033259564) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 12819185706) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 3506559) (lf 8560262121186212380714) (lf 14698127515)) (node (lf 11658900736126696767516) (lf 136353669906448) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 942183) (lf 1116992771199713334) (lf 942183) (lf 942183)) (node (lf 114852675792889672658288700) (lf 1004410481660166204) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 532513) (lf 963877533915988008) (lf 7231970451485188653106) (lf 532513)) (node (lf 12027736546106338197510) (lf 9298023790048298139676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257833) (lf 1116998268758130752) (lf 15638257833) (lf 15638257833)) (node (lf 3219847) (lf 6936606350433440595976) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204363) (lf 3490065) (lf 118756383326216) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 878304193461829676) (lf 7453331383668640809016) (lf 88859811120685952419553314)) (node (lf 1777801) (lf 1116978477548830748) (lf 1777801) (lf 1777801)) (node (lf 16040943819) (lf 1117010369560117334) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740152582155) (lf 3522881) (lf 7969840193544191967244) (lf 24740152582155)) (node (lf 1062952877763674252) (lf 107215269527616) (lf 8560262136579375169606) (lf 1062952877763674252)) (node (lf 119311307530389) (lf 9150566937645734903848) (lf 119311307530389) (lf 119311307530389)) (node (lf 9224480056519836713138) (lf 882782499154460684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408773) (lf 3309929) (lf 107763280150566) (lf 14295408773)) (node (lf 4362543159) (lf 819749693805658128) (lf 4362543159) (lf 4362543159)) (node (lf 121510733439131) (lf 954863188238057518) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283625) (lf 13289119814) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280076) (lf 105557613084688) (lf 129754720993336) (lf 85837127663781805736280076)) (node (lf 139100905906333) (lf 954855490448588828) (lf 139100905906333) (lf 139100905906333)) (node (lf 7852630117) (lf 864793390553235514) (lf 7852630117) (lf 7852630117)) (node (lf 1056879) (lf 990899676537126980) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1613957) (lf 3408159) (lf 8560136001704948105224) (lf 1613957)) (node (lf 1035927981531652230) (lf 1135001672419401772) (lf 9003056044246666379320) (lf 1035927981531652230)) (node (lf 1663173) (lf 6862972514117985091624) (lf 1663173) (lf 1663173)) (node (lf 13429788193594314358828) (lf 1135024762163822678) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11611119757) (lf 3244363) (lf 9003001976861882023948) (lf 11611119757)) (node (lf 1466419) (lf 14228676704) (lf 8707908158857985982556) (lf 1466419)) (node (lf 9003002018649834406084) (lf 9297942734051098345516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028069) (lf 1004400583371014164) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3825393685) (lf 3506545) (lf 118758665027626) (lf 3825393685)) (node (lf 16711688377) (lf 1116988373152940048) (lf 16711688377) (lf 16711688377)) (node (lf 14832853205) (lf 95665028448302) (lf 14832853205) (lf 14832853205)) (node (lf 8389615707) (lf 15571083368) (lf 8389615707) (lf 8389615707))) (node (node (lf 270351) (lf 774704902311346204) (lf 127556503011396) (lf 270351)) (node (lf 869299194305118368) (lf 774704905331245084) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7449927751) (lf 1116994970223247418) (lf 7449927751) (lf 7449927751)) (node (lf 2056439) (lf 1004418179181199434) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13356032135) (lf 3260715) (lf 7969660049559096819724) (lf 13356032135)) (node (lf 1044936279962468488) (lf 1135014320159031342) (lf 8560199080687033729084) (lf 1044936279962468488)) (node (lf 15906611341) (lf 7084387486198430908456) (lf 15906611341) (lf 15906611341)) (node (lf 7449927759) (lf 122609103093823) (lf 7449927759) (lf 7449927759))) (node (node (lf 10035172900632860393480) (lf 3490135) (lf 108861583835156) (lf 10035172900632860393480)) (node (lf 1548467) (lf 136347495694371) (lf 1548467) (lf 1548467)) (node (lf 103367511432038939215052822) (lf 954868685662060588) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986896951) (lf 1099000914557960212) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269787) (lf 3219847) (lf 9002857878166480322602) (lf 1269787)) (node (lf 35738222026797) (lf 981890277923356688) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827035) (lf 9298276001523035996206) (lf 1827035) (lf 1827035)) (node (lf 68727732084829) (lf 891813887665029176) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1826971) (lf 774711497837576227) (lf 127557845188696) (lf 1826971)) (node (lf 178125514752004) (lf 954865386053386268) (lf 178125514752004) (lf 178125514752004)) (node (lf 66527500754985) (lf 8043744292016778559552) (lf 66527500754985) (lf 66527500754985)) (node (lf 8658034785) (lf 1062972122102333528) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2885787659) (lf 3424567) (lf 127552744914956) (lf 2885787659)) (node (lf 1053944579064430763) (lf 107214866743354) (lf 9003074060844199149628) (lf 1053944579064430763)) (node (lf 120410953392339) (lf 963862685006020648) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255348851) (lf 891787499385962504) (lf 8255348851) (lf 8255348851))) (node (node (lf 10134659219) (lf 3375457) (lf 7453331363877431509012) (lf 10134659219)) (node (lf 1098981675520901268) (lf 85769423388688) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8120967257) (lf 1117009267364134956) (lf 8120967257) (lf 8120967257)) (node (lf 66528440393785) (lf 1004418177033715754) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14698111115) (lf 107215269134371) (lf 103366038880306) (lf 14698111115)) (node (lf 139101174472891) (lf 1117010363385823248) (lf 139101174472891) (lf 139101174472891)) (node (lf 106994141370981130044981282) (lf 116560447275062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245757) (lf 1004418178241675324) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6510092321) (lf 107213658783784) (lf 8560136024794692288562) (lf 6510092321)) (node (lf 15503777927) (lf 1116978477548552220) (lf 15503777927) (lf 15503777927)) (node (lf 16712016041) (lf 119860995244110) (lf 16712016041) (lf 16712016041)) (node (lf 3293443) (lf 9002641686692668473352) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p39521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b6c11e85cb0849505e15b80d900ed20fe41f81cca82b00c41f1541382264e2c1f1485592aa215246fc90911bd21fe4aa887ea823467c3b691a0a81f09bc1a9540d80de405aa05c175036550260379018a80f1ab41f194059156252aa01c20107895006413894a8e73014c39c53ff80be175420053fd81b2035c01143e387960f8a9fdc0170b0e08529fcc58d003a08ea9fbc5570fce159a9fad0e5235a064483e449387b2124a9f9c03727824fc62c08214a7df172c9b8801104794fb60f8836127d705940ce53e983e6242c0ce883b914220ea9ecc1ff27b143163a783548ad7155c2b55069a18a44b40c89068a7cf240c4a9c95512a5401e197832d064e31427fec32f065a27c27fbcff71ffa06540cb8ff09ffb401c0c88ffca07b172c3004ff7a00a3fdc0c9903c8b67014c01a8076807f16cc01f53e58f6e1efc3c844938d3a124a9f1c3d907a6130a9ebd3d713b54f869dc8bf517ca0d7c5e053df8ac21bcc1fd84f28927042424953dd991e01bc5bb53db94160ca455253d98aae1f9c2b3934b25a94f5e552836115054f561eb86270b294ee69dc8ce906c233629e9c03b053a08529e8cca500de2e229e7c58d003a08f21abc3ad06ad4f3601b805300ed35c6305807f0afe09ac48b88639126218a62dcd7106520c7c62d4d7198f20c8c6b853cb820612529e4c017003a01da9e3c03502424f1600d8076a787158428553c180a608f29dfc55f0ac2123a9dec5d30b9e1f429ddc26f06a90b1610482c4a7730d941b58da0a76f0f640818492a76b1d3c1ab53b38fd60f0a9d8c3d90925202647e8808a60f172c11c4865a60e21922e0c0c9055d0c162e08687060a15fc1118805122d0d661d68358a75f0eb43a78358a75b05d40dc53ab8c4e025c14142bd87620af29d4c3ab04020efa835d06b20e20a2c84053a78b3a17b29d2c2b9274719a43338594a743081c03f826c87cb0a341f2539f880210929cecb89014e306a9cdd39b02a6052c82d539ba12a052482f5399a1b2405c0a59198a1974044865814b229d4e5e3df87b50e6d4e563eb8776a5ef0f3c30992f727250f8601783e0a727081c043826c87cb168430583cb040e01fc017826d10b20f92455c8fd1155209e47e8826a7230cbc356538f8796064c990938da68a4e2e4568829912620a201fc03f04294b6e2ea92da90bb1fac3cb481d83fa1f8c2ab8659075203241a388ff120a25bc49e883d10ca25b440e893b27120abc07280e70cee19e413085bd008a01fc013860b0b3209b4430885d11fa253c3ff8911109a003c2bf8223025a1b7c0e687b302be1cec1ac53898cb20ea406482ac926f258c4b28936a70f0e5c3f583c487771f641d181ff06da0eea9c2c7db07714e0e2ab87e30ad14e061e583e18b420f8297ec59f25f94dfe9ac87e90fa14df61ea8561080143d60a9814b21e94dee38d87290fa14de6043826a90e325744385377a1ba052c8dd53758212125a184c3a706114dce40388a4a6e316a410a534987464d229b7c02b07c101661ea805908014db601192df05a60c5a9b5c5a926d30a4c9b3c03b04294d9644a936392de21929b0c5570ad2066c9afc901106b259441a535d8cf24d6e98388c6a6b31d2c3a48594878f0eac3f68339078d4d5e1d583c6a6ab059c28d53538cb219e29a8c65904320aba9a7c751090a149a9a6c55703fe4d242b4934b913a241e4848906a69307fc1de53478a1217cc39741bd8d821e520ddc1bb039e06f299bc57f266e18f29a2c0f102254d0e2e1804d07f1201e4af8806a68310942c3858100be100239cc05f08491cd639c87b70e694cfe46b896f10554cf63b5863ca6771fcc45153398afe4cde492895d12194cd63b586aea667182431c5331830a044a997c60b051a18e2996c0c10342069c0f4532b87c218f4994c8a71253253c49441a383460302993c1ab01814c8e3b686ae90b34c8c42c47fd8ffa252435753258dee04e418b48bb91764c8e4ae88a2a643168c01883e4a63f03cc089531d8dee04e4278531b83e607342b3883d12de23fa412c93310494c660e688ed12ca20fa38fc8bb12ba203238ac7150e3e1f4298bc12b0db2056c3899315906224244ac531383a6074415e87c706314c463a685268e4f023406047198e321c9c3e8430f8b96095c187863f80b608f231dc63f0ade18ea987c6090c794c363ab8354800f001c002930ca607040407f81e8909321c44ae89428f374c0c42442bb87620aea3ccc7990f6a1e6a986c6830589214e17e91c2900b2014429530b90a222de47e88b6a6131ecc33c896d260f25bc49a48af92ba22ea3f9c7f3115d4c16457930392ba2462980c95d10b14bfe45888bca5fb1db431e48d38ffa234a97dc5bb07ed246e2f687f78fee246a97cc5ed0aee1a9a43bc7fd10ed22c63fb88b09097212c4af8872a5ef10cc97ac80110c14bce3eb86789187257c42542b787620ada400c80111854bc63ee8710a5df257442452ed90ea4bae4a7885ca5d316f42f652e781d24b9648292e3927a2072970c133026e008a96fc1350262008a1e2c3ab07894b7606480e6a5b7017c11e52d986fa08041e252d7910a25bc4b052d587460eea969c1d103b206e2968c59b0e0e1a9a967c01d0b1a08fa966c1d303b606e2965c7bd0f6a05d41ab52c980ae016c0f443df87960f7a963c28f051641aa962c1ff0771) (ReplayFast.packedGroup 6 0x5346482893b25c623fc9b180c90cb24d4c2e0824701cd533e13794cda92a1f041ac54cb82ca53263a0834ca98f187413f54c58fb6530e96a87792983252444b54bf821a0552a5ec8cb122d52ee05885ed101f1fdc40754b9a8a619daa5bc62b08c152d62b5941b02b552ce05e811b036950de3f19437284152ae05394aaa9271f94a4954b1856e0af43338282a95f20b440d54ada5ca15aaa55c0c904c603949c494a9a6c6205aa53c2730c515296a28815aa9474b7c18c54a181aa11b2a4fc535293552763ac852aa93707cc053942128d624140e292e301c95266372812f09bd19863a08165074a14d43ec81f30aae23fc4808885106a25241a6834b033a067c3bc8777263601fc305868301e218e4492930110e2243413582c50dc6198448954618cae5182a4bd2d528e60392a4ac26f0575524ea3b9491a8aa19daa47c1810a5152363bc948b907625aaa44c3e7097d521e0b7851aa90b50dc2b45483a8e64b52a40c12b02b551fe0bb8528a8fb195c235547b82ce14cca3cc73f0a3551ae0f9946a8f3f06043ac85288cf71f1c27946758cf61e7c33a547783e251d63f292d4a8e7207c44e54718fce4b52a37c6470d961e42a36c42707d611a2a35d42128d34d7c0cf5467920e21b2a32c7e725aa518e9a58568a8c3032c235545fa8a619e2a2ec93b0cf1516e0b2819ea8b350141ee5457a80a1ac2a2ac89f1281514ea24856aa8a320c444e544fa04e1dac812544d8cae19e2a25c5692893241c49f5447918e205aa22c663055d510e463846ca883039ca1fc8210cf150f69718836a8771cfc28c54398ace50de3bc943592922402a19d42128634b94073542f91562112431c863108d50b640188fea85701bc05380e8a85308049ab5427809e01440f454258ffe2112a07c5a50c014b9e9739420a7b7073448b53bb81ca19dc410c82112814e9601980c1271f006403b53858b46501a9bcc5a520794dbe39f8954a6db032c07353618fb24d5629a8566a69b3fcc812828d201d4d1e83f91eb051a450a9a2c12b25f54cf60189406a66b24ec33b532d911a242a995c88506954c9e81285a120354c6e3bb859f0ef120761d6881ca62f00e49964d71840e35c2989c3af26d94bee2ab931aa5f30f2c99552f78b364be2182c20506094b161d893a4a00f07cc9b04ffd89fa4c5a62dc59f266925e62cf933c92ef0e8c9a64975875a503a4b9c08725ed25c67fe93da8b830ea42e0496f87624eea4b6d00718b525961d1938492c70f2c9b7495f80624e3a4aec61326f125562ac9354929f0754989493d879a4bea484c033264d23f6018934491e31ba49a341bd8fd206f2161c20905850ef61d183bc855b0ea4156426d840e09b2135c20704d515a62ab856887e70f341f943f9879a0fe2185c3a70615088e1028222843f081410f4221840a0882157c3a9055d0aa61d482a888670f3c2194307874e0c1a158c3a905610aae1d482aa858f082416348a187464b121dcc3a307710ede1d183b6876b0e8c1da43dd87960f7223cc3d108f10fd61e683f487ef0f341fb447d87a211f228dc5590a3511ae2ae846a90832284420489f9142227a446c8a11119220e450888290df22844374821914220820e6c909039920e64848838919724244654893921223c240fc909103d20c64848830801f224c00748919126224240ac8931029202e449880a90f7224c43d47ff91fa1ffa474c8fd11d1204e47e881291ab23f446a493b927a24ea464c93d119121ae49e886a90af24f442b48db92aa236a4a4c96512c523b64b288ec910f2594443491392de244a401c96f100523ae4b788ea91af25bc46b48c792de231a442c96f110921f64b7887c926724cc4a448f9926623e2473c93311cd23de4a788f6917f253c45f4811929e2042332c95f0cc924364ae890c8fe325743f848cf92ba233a3d9c9750f6524c64bc87b2924725c43d9491792ee1eca48ac9730f65244e4b687b28ccb24c43324615924618522bfc9130afd2446488857e921f243c2bf490d921a15fa423c9170afd211648a857e839b21140e6484390860732420c847039920f642081cc900720f40e6400f9006003a3ffc7ff001d1fee3fd800e8ff31fe400747f58fea003a3f8c7f1001d0d3e1d2834e86970e941a5434d874a0d3228cc5590a3113762ad84dc89bf156c26f44698aba11a2236c55d08d910c61e78430886b0f3c21a442f879e10ba23dc3d108f5159e2ab85668ac7155c2b145658aae15929fbc1ff27ed4fce12893f2a7df094c9f750c5875a4312988c55f2621508e12893cca7670eac9d953b5875a4ed29e5c3d9279550860fe9382a6931f9c9a453938c264e4a9bac69d26e94c861e59320a6870f349a1534f8abe4d3a986c3ad26190ae61d882b88a47157c291443d87ae10f218ac3af06290c661d7831886370ebc18d448f87b2123a1adc3ad06b50d561d6835486a70eb41a9449787b2125a248c3d9092113d62b084f489e7158427944f18ac213c2189c3af06250c5e1d78316a5b30eb496c440187aa100224ac3d9092913b62b084ec89df158427743c187560f021e1c3ab07850efe1d583be8a57157c29545278abe149a292c55f0a4914a62af8528a7ff0f549ff53d38b5a4f4a9dfc3d9277d4e1e1009386a63b158498e5325875e4c92a0fc9430d5950760ac941b920620b64aa882ca833)) (q (ReplayFast.packedGroup 6 0x596e18f8b1eacb30ebc77083b104a64c1ab2bc6930b294dce01583e326e601c2b18c8b71089586612488a50fee0c9c9d353f1864e0cb46614fed875e0ec411b8011075e0ec49f882389f47004410a4f6d875a0ebc1d8827f2c6209f2745d6571f46168c7f682f31d153b5e14a96189d17595c7d185a31fda57f47b68e8b05fa052476b56578b3a3c62afec2512bf9237646488dcacab03f43f85653825656d4b28d31502b1593eafd88650b81593649986acac9754d4b0a5641875a0ebc1d882370472006cb20564980fe02b2b23c627012e0a12487c90f0bd95916305890cac87184c21954e5a9ca2202b20c58b05a958fe079868108f1589e2cd9626ac7b234c45a4b7b89fa13fc5bd4b7f96fe13ec5c4563b8aba03540e6563991621fd2b1bc6c90e5d589e3419626ac6b0ebc1d896338baa017c11f56318b12006411f562f8b760fcab16c0870c2610d2b15c081016158a62dd890cac4f1c143564831910220c40ac56258d261b42b11c3ad075e5886084869d05a9587e97682c69adf37dc1938d6eac3b21bc498561b875a0ec4b064ccd99d20c7c6665619875a0ec4a6356178d0603c418f82c510e2250c19686aca7231a0c0788323058a21c44a19390ac2b01fc05856138692182c9d0561186920b1ab07c8ab07c55836046827cac1716ecb04c04707f1581e2dd93a6ac0b1a3407e8478ac07033415756018d061ab2affc693279557f61d783b100a608daafdc6590ced575e27e95d6abf30e943a08912a92f1f9434dc1fb292d1a5e34d8696abef1d043bc554580464ff4aa246cb8d721b2c9d155598bb2556421255f581aa53c2abfc1fd019655fc2b555f383f257c60ac882d120615aaaf7c1810eb2149aaf6c7e90d821ccaabbc7d92aed51cea3983bcabd70594af4c7410695579e3ec852f0ad157961c983c4abc707f4a8755e187ce1312aefc6e5025e0c2aaeec3432b9d4b6615e94b10f724b62aedc37104c6532aaecc535033d575e09586d909b9575643f8888aba714d464855d1867e573e3f69356a91b0da4a4655cd920624144a9893b0e261eac33848839106242aae5c4ff09f6390aae4d2df00460b2c18b55c7a06e052c87c55c58a6638baa34d4690acd56ce19395b2ab870c9c09486db06155706250852aab7f56fc91e8709258556fe382870d2481417e27e8e1a9a1f06540cb905e97772eec687853117852eee2978535177551362f3944cab7b0e943a08657122556ee09c84f4a96b07e4a5a55b98e7e5212adbc1f902b556d636c8710ab6704a4ad74105820e04140f455b188fe13b2ad7c7df03f213fca5a4db78e821cfc6db55ad875a05d40f455ab82ea0d62ad4c177086e14a2ad3c7e30c6a1cfc2978778ab4b08041cb833d2765568e05e81190375559e0979566ab430d344438896aa5f54bc1f1541b8716506aa38c1ff28e1521e3a39486ab3f15443cb559d82ea4ed2acdc1fb27121f949b188950779566606581ef2b2f5354acad2e501c94ebe0ba93aeaa1b1f8c0fe950cab27036411782bca9fb53f4072559183fa155c073881725c6200c48281410ad5563e01980c0ab1b11fc278558b8aae13ec095942d0ad556260228222ab0f1894141558583860d32ac1c73f0ef15606a68881caaa355440ce557f88d655f64648904aaf704e427955799292219aabbc567286a1ddaabac883126155ce06580c91a8155c624b84c4a90b1f64a42556fa7fa0af2ab2d56508fe1efc293556d87b20f5c292556b84c64e22ab4c1c701cd559e3728308aacb11fc29284f108724b82ab1c4392ac305fc294555f8fae07bc31a955d814e4eea466c8411199556e09786e527b5556603180e6aaaf511c073543d81ce50f40ce5555866e4d5c3db87b92a7d554ea45819eaaa320e4445554f910e219aa46c1650e8252340cf554d905a20f299ac6350fb25084a1b89050f4e4cd2aa5c0450b7a5092aa4c0390181551e0379430aa8b09c415d5543874a2214401834b02460afc18b554183b614a2487c7f7121d54f611282b9056e1f1ca9e54e388da11ac2dd94e3086954fe11282bd2a7b078418c553b883e4062a9cc47f263953361bd94ccaa6f02b4a9ac815115954ce13680452a631ffc430552f8bda54b63fb88a4aa5705843f8552980c6085c2ec825eaa4f1d5c13b8358a84f509c03b5525a86a159aa91c36b2a25133e44981670e7e07342678518aa4320d40cf551f83fe5192a47c28104fa189ca47551d8b060a02a8dc8db120554664768900aa2f51cc9a4551580de039aa89d2d5033e544641c889caa1f032c072550d8cae534e06593baa99b534c13783c5039e074ca66550b8f825252a84c1d30789541e46b88ff0ad54ebe13793aeaa0b049c09282c510ee1feaa64c1652991540e0b88173004553261b494c8aa0304a40ad54ff82ee06e2a7ed2e31085506e0ba93ae82bb15aca0d815ca9d7196406488ff120a4d8c971893b271253ac07254fb8f6e1efc3cb54f9902a24baa7bc8c708d553d6131913aa9e71bbc3e854f18cc611aa34bc6970fa153be33182aca9db1db484154eb851a19daa74c7b90579539e44e94e5920e15aaa67c175299d538e4008844a9c300bc05854df88fe149c3df84f0a9bb0984315829ea9b7032432c93baa9b30dbc3ed92d4a9af07bca6a866186d21982a6ac5350fb215a2a69c26f0f6a1ee41ac81db2929) (q (ReplayFast.packedGroup 6 0x16ec77493ff1f211fee1e7972301fa1fea306cf392e4a3cfc3dd87c90e5e18347ca8fab1f3a1c147318ee910de202c7ce486f8b7a0814382859b079e143c7cb96d51c1619f44374e639f563e74382859b079e15842af93ff1f2216ec405850f1f2e0f649ba96d51e9e382c33e820910df2434a0f480b8ac2157cb96470ba7fe1092306c7c92e4a1eec3978f391e7e183438587070e0a0bc47b5470bae5e584a308c5611de24ffc7d9460d9e7e18342de85bb2e55183679f8fe1005e16741f188a3115e3f34b9488a50fee22b440587f307961f243dd872f2c261c2c380870d1ee65cccb6a858b0c1a0fac3088ef5084a09542d9461189fa4d0a306ce6325de3cfc2aa972b1f7a081448686130c1a1844498886f26fa10340208e93048e17ac038938904415cce7f085610abe12fcb98cfd50a1e388c27c8e18ae5f16742bb85bd0b765cac0179406ae57158477a93ff1f79584e017859d079615842af96131f9a3f841f188a3115e5ca4b9583d926ea3d6c104890d1c165cb671c84fb1c8d382e2b084291c2213ec705572b8abe12fc7ea850f1c4d5b562b0855f2da95ca62b0855f0af219f478f96d51fa9584e017859d0abe0f8c45489332c2612fc7138e2d0a5e1ac2b09c59d0ac2157c0819613092d3ede38294069de715842de85bb1de64ffc7db57278c3a193a30ac46b11961852a5bc09b296d5c9617e8ebaae47143cb425721805e0f8c45188af1e3e3caab65c3df2d9622b2b8fc28d2c2a54d49c0571d8e1e254c48a571bae2e1584b8cce1f09f638b2b8bc56120bf13fc82f5715809a170c1fb54cb89fe382a3fdc8d30ff51fe63fc88bf2d4523ce9f3871291df1a049c240498d0620a42d183cb11fa03c435786ad03da059cb5f82c7058a14cc28c8369025223bc479887f111a2104ae1804929955c4e24f96ceae231a0c357570f825607e427d87d9283a159ab86c32f1ff95c2e45d938091a3182446888d3117e22a421a800327015c262c18282ae0f16841ee5705808a1fc2b81c76b1c515c0625293beadff1ff44544c058136075c0ef855f021a064c0da850f1809129e25396ceabfb0a34afe56fd8abe303471485311c5d5bee17b8796adf3168497c56f78abe5bd604b862708795bce26c84d708ca118c9ed40d380320302067c0cf01a61fc2b78c9490ee95bbea608774addb15842af96c8a803500435756eb862e0c6416696e9845a1652a77c0d529dd583e017960eadcf07ccb6c8568adcb15842af852f1c315b8e2b08e20adc303cc3409424adbf1f9432b81fb2dbb51741de56db8fc65084b6cd4490cf15b5e40887f8a8bb517444d56d58206125ab69c5610abe03ac07980f11d523a7434e8496ada3583c48f56cf8ac2157cb6653bf8d264efab66c10309215b2e4148112ad1f1a0c07883e3114622b4454887110525a3ab64c3d926e95b1e18082c4a9a722943fb88ad1016228c3f985bb2d42011c2f580710cae07d4a69477b8fb21deab62cc0d2d8714bc60256c18eb206041ac40078b46250c4a588711156001c1f154c38fb61cfca6156598c121684b2c56bf8d161d0416356bd870a4ed2b5dd52d0bd55ae62ce96b78e1a09142f64b7b96f62dfab5ac34705055ace0268220ad6315e423d48d5ad0a21e646a8878ad5f11e400583f8ad5b064498f56ab8e9a148ab54c7050bd15a9e04080ac80fb0f4407d807d0fe15a960bb852aad470204b4f56a18b76011c1fb569f8c1210cab4ed3230322252c413931ea743182c14693a0ad370c3411e56998e9e1e4ab4bc5bd2b115a562dd85ecad271efc3db86cd0f2556ee37b95baad2309d40be8352ad1f24ccb46c2c711fa5a2e1b486aead131f841dc967facfe1c42b43d4d910062252a89c1f12a255a1607e868d08f558eeb1d8916ad07003416356818c1618f2b3fc89f12b536e66dc8dbd0a622f9ab3ec933125559ee163887b108d59e63f096778e22256c44f83bcaceb1f841de567386de336a024c2050106012400756718b0659be2c786d0acdb143c23d4805900a22b2b35d60f10a1598e3f88822acbf24a497e5641ac8224b431e53b9acbe0b7c9dc82e52cc6588c78c8eb91e523c4c991964112954ee61738f451e324ee47a056698526586a9dcd6631d2e588c17282df05b23c3c789829d27a61a841d687bd0f960eac75c8f2900621a04079966704ba1cc479d870727721ab4a008112accf3ae4b32c1491cdd598eb2f85a31e31597e1738f44acb30f8c9948638ac8322ac99053238d024c8ab1ac7070d59584e33e86acabfb182c4bc4f1f8102143c21a4ee1810210ca745cf1f1d163b8412795fd1e3239bc787815308223cba97fc5bb0bd53c7e7458f1e9fdb4bfc2194861ac26218440996149e3f3c7c7708fed07620ebc1d682390b1208dc00c82852cb258d42278f18ac6b1ef41d787cb07560a7c17c82eb0e6258464b68f0e9e3f114478c4e8b9dc257f473796112c823a2c1248f0f05e23ae2745d6112c823b841ed96591d16258c45287f72c6a3c7c75c96072cbe1c1cb30c2fd1e895906b2c8f3aac233b841ed96591d1659847378963114621c479d83ad07620ebc12082390b1208dc00c82852c8209247878ef71e120bcc17580f11e8a3c4c3419610acc339bc77096351e3e0524b2fcee107b659647458963114a1fdc1d783ab1e1e093c1a286fb2c0e3ceab2ec6932761) (ReplayFast.packedGroup 6 0xbac7bc480b8ac239749ff8e56880f1f2427b85d90f763d4c39786150b7616f42da971b1f6239ac086814b1016130c7b184071dd60954029969a9f6315842af85d907b24dd4253880b8b7616f47a9972b0e0a15b42bb86ad128621c430a85b502963d8c7d8880b080e3bac7a88f0101e25b1a7d8c7050ada15dc99e4f5385e61852773c8a7125218da30ac5d9094e16f42dd8ee70c2a05343084eef8ac23bbc9ff8fb08c2b1854735cf531d7518562de85bb1dce3efc2de85bb1dce15b42bb8f530c2a3f2c735972b0e0e1064a03880a9cd70b9c7354fcb806210644054e6b8b7a16ec7738f530c2a39ac77581e50f920c5c2da8fcb04a24f027e5c5bd0b763b9c7a986151f7f05247b14fa18822202a735c5bd0ac24ffc20781491cd53d8e2b08e8127fe39aa7a9c5d91e0704342534ee78ac23d849ff8ee69e0309549e04eff8eb6193a77dc08d05013bd625496ce894f3bd422a84a69deb03dc74d4ef383fa4b9a776c2070b325912253c7c30f76129c75d96fb1d76129c77682fd1de63fbc7f487711ec53bce779876b0ede4df2779cfe70eda0bdc7c24eed9d761eec79f87c90abe0bf417887311e723d2478887071ca639342988e35023a308a774cfcb0a1e3f4a25cc4b91841129e07b84571d3503de07b8443094d3b761448ae9832e02c2253c4a71d751a9e25093be894f129c07b84410d4d1da6a9693a68d4f10fc79f96f70ed22ba477e802f1e0616641f188a912663b7435382fd1e0d1a9e3b586a69dbb19f4b6a8eff05fa1a047a44ae9887e3cfc574867d2daa3b7477a4ae99dd21da421f8f3f0b321f0c3dd87c905fa1e443978ae92e5e3bca574c60b051a081c2cc880b1f423eac3b58ae9266d3ba621f8f1d1e7e10fcb898edd1dda166477982fd1faa1a347744eed9dda3cfa779c3cb0c16081c77d4edd8c16081c2cc8edd07963efc7798fd10d023beea1783e09dbb182c14682070b323e5c4058edd1f411da621f8f3f0b325bdc780971305fa1da477e8f9710163e847d58207051a182c76ec3d10ed61a0499b4769adee109c3b48f070e0e3bea3b4cfdf1ea6182c146807f005e16642aa855f25f23b741f187690ec61b5445188ad114e4c0440a8929274209acb0a96490c720e942998535019219b470694bd29e13f7e146802f2e263efc7e886811db93c06b7b8f3f1dea1c147808f9d1fb23efe1e595fd26520f827a9c2fd1fd13bee1788efa9dbb182c103859907960f8c45188a7121a24a42ed8638894f3cfc76e84a70b363d4a253c0f72dee3b7404d84a7005e3efa253cf3f01ee3b74b7b809b094e0f8c7dfcfa9088e3f9c78287c30f76075c0ef855f05fa3fbc3c882f705ca0d647c581b91eb23ede1a48f718ede36e2253cedd094e3f4c454893305fa0bc47f78f710d0258d2253c4a72d9e5c4cb6a8fa909523f7c33e859d005e3edc7f74e4b88e2509225cce4b0a62394207bc0f7097211340178f1c897312e47df8f42a6fb0bdc7c54fbf88a603da7d7c0fd058d3d8e17b8f8c9ea70bf47f744b99d7612e477ac2fd1e913bb62de85bb05fa5caa25cc0f709723bd47938f3f0b323bb42268f3f0b320f8c78e4eed8c1202042af88ad114e20547764ef59ea63aea25ccebb1dea12e47a9c28f05ee3c5277ac6091e4d12e679380f71d7612bc25c8f3f0b32387c29680811e3a0f8cb2c8ef5114622b4453866d00c622bc40a89291e565a8c21a96a701624bf428a80cb01ba10940ce83eb288620ca77ac0810b320f8c45188ad114e22bc40a89291e565a8c21a96a701624bf428a80cb03de50f2776c929016218f4765c1851d6f1d6c2a94e858b7a011412382209cbf302c0538b769c4f18741414e1f89465b3a437c1ff0fce0ef49a593f688ef1fc423b890c81ef03dc75d46158ac216f42dd8eb727fe3b2a306ce271c5a14c460540f7ae4a3ce407b860d08221eec3e4872f07ce1f0c3dd855f1c4e38b42978e35089e1e42306cf392e4a03dc30684a708220f9c2b0855f0c2a5cc47f046159e7e1f0c3dd855f0e0a3f3c287844f0f225c0c7ef460d9e7e3f3430a860d0e0a3f0c25993c28c2b1eec3e484110e5d183630684111f8518362538fbf0ac2100c7d784cb07ce387a07bcf392e4a3cfc30697131e3a0f2c2ce802f01ee18547df8fcd0d020f8c451886f121a08241728f5290df15842de85bb1dda4ffc7d746159e7e1674b899720831f22ec1f140f78c1a03dc0c745119056056a0c7d7131e5503de2bc8f392e4a183478e802f1e7e16742aa83e3114622b43f988cf102a21bc72f8fcd26fa3a14288847b001a002c07b80fb0c2a196c0c788cd01b64dcc12482f11ec52336466846a831f00bc0c780dd01551856b5096128a23397c017859d07c622943fb88a325de1fcc2ba85610aaa1d1428886152d423ebc9ff8eed008a091cb4b82210bda4dcc2f586db0cb204a438180db01ba4f6a30ac745005e16741f188a3119e1fcc456857b07963bd4239941f019e01fc30a4ef59dea584e2048faea83f15842398ef1001e3ebc02293ff1dd9185604d8614a6fb107c30646158cb6118431586149deb15e42ba96ae9de311cc1f787f090df3ce4b928f1d005e3cfc2ce83e31146233cb91886f1dd30b947ad4e63819607f4705d4ad01cd21be79c8f1d0af200bc79f859d07c6228c46794071e7e1c1cb9182e505e23d2a405c5610b7a)))) (q (q (ReplayFast.packedGroup 6 0x387209dd30302755dd636d83270e255dce27f8cfeaa9b55340ac5315a62a056a91dc7710eda48eabb8c75d12255dbe1968cb2aedb2024038576b89fe1f7c0ad93150e215d1609c8318ad67170cb594d07ae8a341abb4c1f12ecf0dbc4b2576591da225aaa9c1672aa6560abb1c38f28055d8643f830880b34ffc02c82b6aebf393c27d8e40aebb31dc18f8c588347022c0d1575b83f256e2bacc48300455d5e2a28790aea75d4c718435b83020d6abaac05f04755cee06b973aaea713fc715575188de5782ba7c53f08fe12faba6c4ff1a215d2e36d812927b55d26029805106355d1e3ef81f909fe15aa069c01101a55d1627f84fd1a05341e68984fb1a0d201640296ac916f214445b9342ae8700acb7c574189fa5202b99c1ff2e655cfe27e88a30fe60fe2b9bc1f72e6d5cf630596f8ae77023415b57398a063412b9bc4ff2e655cd69fb934b11415cce3f394e711415cc6017972f8b7a5aba479c01f01812136479856a902320444264c31986a13ec61840b38db61c4a057c0b3000602bab96c2db03655cae9f3856aae5305d41ab46718ce21c4c4a98938acc7598c089572580625c863419384ae2f04aca5a571399560db463b57038d0603c41635701805e5beeb5d83e2adcb31ec1b88b9aac1f583c49656e38226003405856c781e23012b62c53518695ae661d8b9306de30aa4a8c9510e215ad65778b2106d22ccab58c3c5039e0d5a3fdc2090ff55abe2ce952e90c30a3c430565389fa594a0aec1f902b9562e0fc958aa85707bca154d71851a35c2989c5932625548e3779522ac6b166cb1a4edd80fe3b72b4ec59f2d3956e629795b8ac9f1964b2755d983e657629bec5c526f93f7e0f98fde9fa307f47e84ea78a623a9a25ec4f909795ab62ce9414ad3716f4b5c5697805a5ab2b36c02f07c55966b7296e2ac93168498755c58a625712a67c387299d52ce2a694b2a8df152ca37549f86e2527aa32c1fd28c94d461d4935084d70a34135533d826a4cf2b22c36b28ed584e1239696abd70da4af553af87124ebaad4c5472b5153660f894d8a9ab07cca6a43e187960f824aec20712b922863f388a0a83f00dca0f55ff895257faafec59d12c509ae03f860b04d557962d183e2aaf752c413e55238b264b8401183fd09e5541e37b957aa9e317142e387d0a86f14d4a1b54bd84025792a03c543280d0c2636d8308a8870e1ca1ec26f2d8150be0468089057550962b4957d08d9501e23f9406a83f09749b852b7a54e4adc28792b0a80f05dc29353bf8ea24efa9e0c1d903a206d29dfc1770916151c293537d8c2e16942ca53758a9a151c24a533d84560c62973c5bd04413fa616d82d7036d3f9e0fb81589fbf14c42b34e6b89f239aa7eccd5901922e227e8c0c92b2a50827e5c1f30fce548a4bbc7e712ed3f0e31a87d70ced3efe065865708d93ec604682829f431ee43e087909f0b1fa43974f79985e01bc5934f6384020f0a7aac5091ea71b2439a4f518cae5b6a753c1671d4d3c060f9819c9d5f07f4af34ea783e6067a735c7df2b69301634182c4897b1f7c0fc95072bad051e73581472e023c0425e8eab1f9e11342ec83e701ee3f64602843f1f8512f60a39701097a3a9c2268fd09d4f12f478081470bb23a9c08680f7089a3aba753c611028e132c2268ebb028e3c0425e856103ae077c75781b51eaa064417c8f84897b184478081470bb23d4c265852d0ac2075c0ef8f631eaa06d408684bd01ee3d44287843f1d4d3d8e1f384cb0ac23d442988e1a9eab0f9c6014f539e02051cb8085d91d5203dc20a814b1d0d3d462b0855f09963862780c451028d1856079966c828f17640a384a68bd303cc0788f5484ab1a4c24b41479dc6185478e8e6b0b3a00c41f188a50fee15842af81470d26125c00a8f33029a014c2ce830d00ee09049d385eb09fe13f412a41479cd63ccc3088f011ea2053477186151e3a18442ce803107c622a44738561028e140471d82558ac2179c64982551e21051e2ce803107c622943fb8063028e228c3f9830d07f2012c7a984ff0bd21f8c2b4890525c6039c2b086c916fd3d4e2ce830d0ac25c5c70d85e90fc615a448292e301ce2dba7a8cee30c2a014c78e8e6b0c22167401883e3114a1fdc45488e7021a15840eb81df0abe14b426097172c0e09047a885011c3214c460181b5017a01da7a8c6111e03132c79546159cd618441f586149ddf107c73e4eebad8a301a772c8d712a139ae17985d9094e3c440a4841f1ce5237e28796b11e3d22062b087250a15202e0d987930aa51d863dd85610f921cc428546158bb21092308c5611e464ffc77145b990e2082448682c70c065ad22dac3e70849101e1f384c2861b16ec2de84070c223e8473585bb0b7a101c3088615063a16e42b685770ac21d84b958725061a4ffc2078f6310160b74772430d9cd600c42b686150b7616f420386110ec25cac39283e3114621c418e85b90aee16d4775830d1e023d8c40582dd1ea1202e01883e31146233c43886110ac203c4162813d0616142c440849d11be3bbc26f8478861b0c041868f5101e20b123b0ce6b006216ec2de84070c2218542dc85b70ada15dca0387030ec21024775476180620f8c45489330d5e501c40585610aaa4ffc3b0891510fe395c72ec2d91ea1395e01883e3114621c407895c305891d862b093ff0ec2) (q (ReplayFast.packedGroup 6 0x37522a4d3cb0a925d7ac64c1d90a4d631e47b88a68a4302542908182b18b2f5410c8bc6a8af168c0189456b18700bcb9058c18b5a0852c5fcc3509fe30e2c3bd877310d62f61918d6cb177431c1a490d690c7184c431895cb10b62146f9544b8fc6512c33b486183222182c5ccc4f06c22e5abc9c4ff2f2562bec579886a18b0b2486258b7a02e4674123911aa8bf07fca2f58b598560cb461c58978b525f82c39d873083a625ac46cc27186a56cc61c541d83f250725f0cbe1311961dea2a9876b16762bca3a58b18e0a5c82c57d4553101590e0439642b15b00bc9c258abb0b6339ac54ccdf176e0d846695457a8ae0f8ac53c22f06896296015972090bf24cc42f58a380564e12c50c49f2ebd627e01c84a32ebd6276499989b8d021abac4cc6c31f09625e3dc87c730dd62560189384b1271a74c1b589186d6617ac46d88d17e14b1e89d828d2361451614492c72289606e0fb981ab11f1f8cb6c545d8fca5174a3b588d9b3a0d946724d69864e35a2c45c38506b1617e196985eb00f601c6ed581b83f2606ac35c1050921616ec358bbf06be2f8ac14c32d30b55fd6bfa98289e03059c2988f00b1131b3c25f58878fca0ef2c42c4fd1bc1620e83f870721055fd619697f4b1031f9433b5449a89219d2c3fd19923be1c1c8f1587d8fc652e2c3dc1ff30f31f9c2b5934b28e161a641c819897c361a45f0835f177961de3f28672b0eb052c87958738f721f1cc38c6c30e6161be3618732b0db5154a3a586b86d60d8466b586986d60d8466a56778fc21b6c18f9676add70cccb7556e9866604e4ba297cb2dd154a686295292769619e1ea83d308496196c32836306de2f82c32cdbd06c23072c31c74102ca522ac30c73f02ce14cc28c548ba9161de2c2fc31f17b5617644f88a0b0b70c7c6c65859863e3592335c66b06c60dbc5f2466b98460d846e145cd8b9a19aab95c7df09f25cac735585795e62d9ac2ac5410f21614ea64888b120e5352c28c66129a9613e0b3958ab09b013411155b5827a200a98ac12b262a56d2c25c11d03755f8e08e97e2a6ab1f5427f9354b093156c36c93da95e72bcc57a8369169d4b5e96b94c8924320a4490582b8fc260aac23c0cb019234f23afc75f12252bce1b1836f15e561161c08358b08714bc5f7584183fe15aa158c261056160fe0ba838706ad60ee1ca983a8c9319242ca583d92921dcac1dc64d10b960e6281931c909b1f7c36c84f9109906ae0d58202b06f042424a5835871a600ac07c2c9301e0d5ac19d833065a0c9c5a1583396ca0c7c5a558318c2e19aac17c53f092e130a6a9c4fb1aa5354627f84fd1aa160b608184be9f5f1a0c7d7582b8faa37d2c14caa5063e29c2a92c5352a49609e1c082c92d215cb60ba972d06ad60963f283b8aed707e4bb558238fc20ee2c10cbf11b3a0da46fa575f82060482183c129060d38eebaf84ff09fa38eabc7c7df0fc237c26f6c5311bd935bebc78d6ea65b4cf4ae4434fa65a0d3a310c6210509607e6fc8bf306d2367ac0ecbf70a6237babe1d3f12f85606e0f68bf0b03316849b95817811602240f458158c420a02bbcd4492ef1604e27c812f3001604616496bd301f076418b580d87b20f4c25f575987b25d62c05c0130501602600f8120b00f13fc6eb58058a7e148a96bd2d72bed600e19e83c0b00314c40b392faafff14fcaf757fd87b257bc56d57958a6a5e54aec53e7867a4f9abfdc01901b252c2bfcc03b0e4d5ca61c182d12e515fde19393e6afeb0c9c53157f3864e2662bf8c1fd0ad55e9e09486db2ca15d860e884f0a67f4cfcaeb4135862e0c5409a823aaa5305f4140483daec220f29f3c1f92f4e4f9c27f87df2a515fbe24084f0afdb073c1e257eb881213d2bb9d77319f54c460ec9310ab3f1f043dc959eafd30f9c26357e78c2e193abf2c17507060b241ab57e38a9a06ea4b0d5f90e820da44b08776afc3171430057dfabd60da40b29550afbb162c2c7866aafb70b441ab57d9977e0dbc68c57d7863e333abe8c333044a5f42515c3d907aa28acadd8a1cafab089419d97449097212c16357d3844a0cec12f57d1859a0c52aaac4530f294fc61ec83d509d933369f88ccc929f0cdcaaa8225129d54a6bbf95b32a5202cabe7c33d07220f02be6ca3b0b2928c65188594af970b3418b57c9864202cabe3c74702de1462be2c69d09855f0e97084f2af830de41e057bf87221b3c3ca57bd83e62bd2bddc5450a5104ce279813309d95ee60488280af6f07e4094941caf6b1cfc0b387772917522c0ce57b3910e20fabd8c36d065a2592a92d5252bed5cde1969736af5f1f64a5a57ad80c652d2bd5c36f17795ea60bb85470a515b5eb6b80b0aca3594438857a789fe5e963ef856aa83b50742b257a385924c92bd0c13906351dee0f687d50a6a13fca92877aaf3f04bc26e579dae7652c2bcdc06f2b655e66689832719914fa69f48568af2f07e40fa8b14af2b4d7c2b3579389f6325abc8c8b72d6555d61d386e52aea577abc7c32d063e3642bc6d33f02b55e2e29a836f2e6919c63ee8670826704cc24a5789825252d2bc3c2c92d79201e09483088feb01c440387f4a8b707cc1b2945aaf0b14a4291817b2761518e3f3946311415e0e3ef977eaf031b6426f577f83f25392bbec7e30ad55dee0948158aef31f8c2b154e5ab8613fca72577789f6) (ReplayFast.packedGroup 6 0x45161ae914520d55e8637b97a08ed31da4afe59c5a3de420c1469146b32f0bcc1739324ad6f16f4b5b4475808e0f443f987f108ea582abffd99727fd576617b829eaaa716c410a547786c251daa8cc31f315d067e0b28369033d54062999552a9e707cc29893832a321462602c31f2a012ba60408ae8843b21c4102868301e224343f8821d180935c62b094f28dc70cc411e46df86f2600a275c47f2ffd121e44285350e820594a6483692bf257dc98d95d90dbe1b8c6b8417b82f6121c29241bf89d61002074d13922fa0d248c740e381c606fc07459158fba226444d89531276645438959c3874e04a442059c18d4a18c43b959bf83b20d5aa89c7db02ce14cca8959bd8196525aaabc0cb2aae3efa166c6f1059a0c6a28dc5692a32146aad0c36128ee0594ad059bb8fda63eac09c7df302566e612182470e2566de10b99b0afb71d4cbed59b5872a6512cd9d901281d575619883be90cf08644335449a8925082abcc6350e82098c3ba95792711219e1b3874104c6219c0e281c7069a575418555858aa264f2433c36704c61d04154886910ce21fc4439585061566c61989744b35f1b0c39a59ad86721bb439b59ab8cb266a63f196d93235669e3f194eb323552ae0f794aa8a3b147424759a5b12656ea125c5e70495651e07e9946b34717d42fd8594827704ec0f459a1aa6a02aa961c5a10b3a168c961599f8b3a168c95d599d865237daccdc5890b061802cccc58d0b0e1802ccbd31d25b56656a8397552e89664e376831685970b2c18959918f820d5acc7c02d032202c2cc6c92f25f9662e27f87df325563b6c769057032a41c2162c3dd280a58d2005c5bd060609142f6891925de21c4111800b0589662601e9370b30f0a54c605985840e01fc3f85983acda5014c4d54518fb618d4a2883b6b3031b047c2597f8d0211eacbec53503e655dacbdd91b2696621acbcc0c929f9236637584ec8d8b23b446c46b58d8a1ad42ca5977876219a43e8546983e651a2cbac2e32649129634984a50da165ce2a29562b2d305fccb4597185d20d5acb7c2f905ce0d5ac1bd837264953063bb94c1304565b60c0875906ad65ae18e83c2b2af0f5c2d59956b2d305ec0115805886e6012cb3d511077152760c0949cb2cb1514291596387220f0acb0c7510eaa1652cafc5071c2160260099808b2bb171c3778594b2b700ec06040038aba156400148c1b29a064c46088f90a71656630c861b0a45655e30d8594831f00bc0c7994cb2ab15742ac85571c1923d6ca788f50a6d654e00d8120b2a315742ad85571c11000e45987f3117e228c218800307c565362ae8559329914de2ac85570ed614daca7c55d0ab21824217562f8aba156cb17594d810210c247ac8af11e9652e3f9960ab293011c1fa4169a602021413681690fe1651e34682c4b1ff1544c7f59458fd60f02ca1c609086965062de88a32c324bbcac454638a6a0dbca324863840e218a41ec1ff28c503b607780ed01e220f2c9fc3af0dda1f42b86c1f500de5c32c9ec39d0f314b26964823eb2771bcc279558786a2561a06bc0d7057155460b2955129913ff60fa806f1ff91a5634c86950fa164e637787d10d3213d206bc0d7050564de2e5823c8d231a4434787d0b26b07bc1b880a7033d64ce0fd836d25a955760f7955cb263045408c93fcb25f07ec1af92d4b25b0d5c08587590ea6123aa22c0d528893dae1b78f009ecf3dac7b381e8a9cf1f9c0ff94e7077964ae44e89072fe164a637486e70b2951463d387748c930ca4a2846438c861922c93c7ed067e50a2c92c6570ced51ce0fd9472b24707ec06587e50cae5102c90c6d909fa1c4ac8fc1fb00de51cea3980e692432484089545180de56dca289348af0304ac27e9780b23b5144c4359198be66462c8dc7e32fe164662fc9358b22f1fa43c848658bce1f74064935310ca4d42c8ac7ab0cf1644e1969348b2231bac279590fa642631c29d590d8b4623f43419400ab570e0cad5590ba33664268cf876b2341641e01193fd00a60af2c82c3d707a6118212ac4c704aa1302960c1fb25a94ad695692c10a1e4ad2b0ec55d0752198cb0e82aea907193c23040df83f6520c06f566f8b5659bc32759038cb2244ac80c5810b12193ac7fc39f0c9a1e62c7ec6190c9d63ee19f83c0b1f30e44c7bc6cf31eb152c3cc58f3817e06eac78c6c331df0e6c3cc5491821a4fb20a3c1471e7d0ede3f29491076d5b9e3f196e697330d8c5cc58ed8326065c86d4d9797d2365c1b48dd0b1d72e6c63d836918bd61961b18c20b0436194c1058e98fc61f646fc58e797e237d42998de8b1cb391472885331831638e653853317494c8e2cf9322ad3b00b4b4e589f8362627ac15c7df3055622e3a7988aafdf1bbcbf7578f8fba5e3abe7c7eb2f9d5f2e37897caafa31bc4be857d58dda5f52403c327100d528633194a0b1c300acaf257298ea65ca2ba2c6f72e895d562ea9754ab531d54ad4559d8716567223bc3d108ed5bce2ae96f2899f156426748cd8aba2332778c3cd1de159ee104967aaacb55b4ab25505825254129cfd867273d623ec47977cb1bf1f7c2b358dda6520f72c6dd87f0e121c348f658d9806e6302c6bccfb09f633dac6ad45720ad634e65284fd192563461b28c1ab19f215c41758cd83ee61dabbbd7771c5560de98e82cd306d632e6eb8beb0a62))) (q (ReplayFast.packedGroup 6 0x46b2a6bda3514ee2ad455683692b71261e1e48ae7130e2a04a6b8adcb4730f5c1ec956d0a46073cd1bc7b5078968d632b944b0a6a68ce2988adab463207c0735a2d8bce5c32a41caaf0a622ab29dac391320a1934a4187eb078a074cd1693b50f2968b601085910f821d3c14182baa76b6514d1682dd276968b63f583c503a6651400e80210b1a1b8ca5856ab87ae0f64b5558518cae61f2a41c3d307ae1184a4185870b2268b2a41d4833462533414383c915ba261c4ec8a8130a22b9ad18c64d3209520e4a783d307ae520cd1894cd08c268c43268ab513ba2a14539855d019607bc0b283a515c6670c3f1958b12162b4cc8d974709ee52e45755a318b0e1644c829a2daf9e193a9dac7eb06fe5fb49da54838b0e16441e983d70eb6082ca4157b595aa29fc1b497b4b45368a4299853515a968a64eb852f13a160364e68535157d5396137829ea9731bac9f84a6387aa0f6436d86d914c656ec548542d823a1312725d221152d27c614795e292ff50b454f8a8b13420a84c06806313e225fc2ff98670a122a3a4bfcaa515321f8c0fe865701960f4c1ea83d707b25d1c27f806500d623fc48294b92afe231c971893b0c5618247df95e30cf2026c04085bb0b325564230897f099256ecbc894e514c525fe5528a9912fe0f24548850b097a14fc54b84731c9560365458a9f13426034d148aa6b01b268454f8a8b1532032c0fe80e725c62414c8d942109ee14b4547980d0d825d1c552542d95162a7c4d09a2d154e50b4d145a2f86d257daa16c241285968b64d08241285a2a7c545865701962a640fe87e301ce4b8c40f8905127e646ca10867909ee14b42f38a8f154a1b04c06596587ae0f643a69964b45368a454c5a2b94ea1cfca4e8a96b453032c0fe80e725c62414a108eaf29aa14b454b92211391689e0ec81d1036d50b64d0806f13e148860bb956ca43f273455f921f02ee2ae42ac817514f20e940af89a503fa68649108a8f270e2b242978ac5344650b4a105a1b8cae2aa2910d21f134a6864d0d990502ee2ae40ba8a7902be4884d13864d1591689e3f381fd0ab229e41d28a29325e2274d1181cca44307fc1b19220b44b07fc1b195b8b437487c4d29a19157e05d453c83a502ee2ae40af81fd01361564d1194fcb433032c554521fa43e2afaad2d6bd0e9e0ba43ca521f83f2686cd10921f14f25af4ad28a8f34322b14d0fd97b134956963f58201343d487ed109a1b03f2688c90f8a8f2b4a649cd0789f5158e043419787df2be1487ed10921f0fce02fc51489a5325664bad10c4ff09f6688456386eb156d688e1ea83d9025204acd0a5a2189ee13ec9f88ab6b43755b455c8ac90a5e686c53c9a21158e649c547836328ca2692d10d56d15722b2429781f909fe637c4808949243e02fcd0d8a792ada2ae45648a2906ce569c5625a1baada2ae4564852f03f2686c5479927158e13fcc6f890310fe68849659402b4430afc164880714cd687e7f49428b4372b24ab68ab90a5e487cd0c80bf14520db441e5a19a43e164418e832d063e0ca45638a6713ea1bb4164831506a6089405f8efaa43f55b455c92d3037606e408681eb04022a3c4d28abf243e29e4d0c8ac90a5e686c18e832d063e2b1c5339a1d8592664ad0dc3d507b25c3c55b84ef09ee21bad0ccabf07aa0f64bc396bd0e9e299c174831f0f2a1edc3f484f5158a2b1c82f997ab42f168ccc1522187a60f5c910521f83722afc0f5956d15720f4c1eb9a17243e2b24910c4610c5656e290fda1703722afc1008a8f0fce26940dd92d32ada2ae41ea83d9243e63fc514992f113a241cb9b8ac70fd21e543df84f5156e13ecbf8521f87ae0f6436182f5158e13fc19697352442143c90f5a1783722afc1008a8f0fce06ec0f5810d07aa0f641af836314522b24c7f86a10d862b1c27f832d2f4e594cd0aca672b762adad09c3390781684619c86ed062e07441e3417182e204540db4ee58db20cb4aeb8ee50e21683e100838f036d220e0fc93551106201ad06c3352f45682e2a584c4b4130da496b5a078d8e1cd2a05c3872815521629a81f32909025604a843caacb14fcab25657871a63ea30cc3d507f6595ccf246178c2e18643e85a0589fe04a419395b6b407678c1e25a0183a20784a7483c4b3ff192c3228594b3fb31e46348363195967ee9d185950c3a0aeacfcc399037567de6048dd91c565e2c71958658fd21cdac0fc4ff191d2f8ec0f986517c60dbc6e0586586c26192cfac1d30f720aeacf9c483098167c63e387b90e6d1ace35986bf0b2967be1c993a8b35b1fb4cd658d385d60a7abc9d79331a567b63da8358ad331facb4c59eb85260a02b5dc3dd0b7a5aeaa9bc3e1005e54dacf4c76d28ad679e2a584c6b3cb1bac27840918c3a0242cf1c1d3057967861c793a8b3bf00dc1058076b3bb094410a523f8b46167491f59db8d060b1ac17d82f098d5d863db9760b3b30a4c77d5117b3b2445c17b9272b3b30bf417c9102b3af0a84baa59d5831203bc08959d3a5760be493759d185ee49bab41c3492d0609b2048ce2704fe024415e59cf85f20bdc26359cda5b64c949ff54138062504abc6c4fd02565e34bc059cba5724aec3b6926ea9e7059ca7959c983e614c42b457a583fa5e92ce3c6d909fa04ac32b80cb08d6237426e4937874e1b6c48b4673926e19ca005c6830015) (q (ReplayFast.packedGroup 6 0xf14be794409067005c4bf82970e8614b44f387eb072220cc4a7833128820f0a4f3c3d507b2279cadd894f06625c744ec8a05159e649ca14806f02562b943e984fd065e52d456e571dae3a5fcc4e58aab13e6649cd168ab2afe75c74aee99e11375577606581f500de039caee92e3120a15a2b8ec7d30fae50a44ee55dd95ce275cc938ae0a88307d410089cb1376275cb8e89d893cf07d44e28a6514e6649c1c78a710faa4ea419e89e700de29bc573c0cb0cae179ca204a6183fa512a419d38713891d1610095dc802f25fc14b87430a5a1d1400b8833299a0f541ec8a61156a2a145398ae301960e940b295bb15a62b9c3f1958a94c30e3453083692fe629944a793c9281227cabf9ca6102ca0e941c681ef0aba032cbf98a6d2b4e253c40189ff102e5452bf9c3690e8207bca4294d530a618ac4808261106a0a7c04d819e94c353340f78a7714c229fc065894f2fe627aa419c017299a1d0c0f7852d003a16341eb83d906020e9c094838d30ce20cc53b8a7f0aba032ca6a88ff1006057c0b38a7d0a561ed43e09835078a08f4cf1483382520e9c0f7852d02ca0da44198aaf0fb263ec97d979501b654ec8d558fb89fe13ec5598aa9297a2aaa419c36902ca04a41d381ef0aba032cce18803039a25ac419888b033e532404d8261053e18acafb87d70fb22b72c33c1ef156a2a14571855d01960594ce1890b28422b9a511c5570aba2aba50ec7c70571005e3a181ef0b26161c2c8858d002e288c520855d0196619c4a78a1d1462535448599c307ae0f640b38165145a527450f58678e86005c52085930b0e16442c68a3113c6288c06581ef2fe7551ca6a57ed82565dfe27d94b4802f1d0c05381850042005c06081ef0a5a161c2c8864f2efe420431a8ab501960394971890528422b8abbfc0a715622b9cacc8adc8e8b25fc3a297cf27f55c76065954728411d164bf94cd052e1d0c296854b15521d1455f55a787aa0f64094812b14da20deadd8acc8e8b29e406583a502ca2b14d1187e334424bea3a1c9ab136220dc4c681f3134614b432b87e30ad2240448389490e8626cc3f68745132a5dfc4cd95a706ba63eaad3c3d907ae52744d495a72e395dfe3f1852d06ca5754b8ec9b50a962692aeac6352bed1d163f689a30aba0f541ec94cd13360e943a289170da60e34d0983c51332074437284f5134d3f6e48b86db0db224de4cc95bb134d1d161eb83d90e761d043a389b513521fac1ca97ed0a551d0e3a1899b074a1f8c2968837131a07cc4d185691202252441a890711fe195c2ae82a107921d144c7894f1332121c36d89b5122e15143a389a88e871f8c2968837131a07cc4d18569120e195c2ae87430e8a263c4a7893713311d162f396e68e870f641eb949d13520d1c296873f0e8a1d0c4da87eb06fe3f6cbc383312b73073c1e14fdb93321f8c0f985691206254c43f83c92fe613fcbdb977f2eea201c08785bd0bc259ea41bc9a30aba0f5c1ec883713320e9cc9389b30fbe1b6c4d886572e8e23fc489873b2d4a26a439f8551136920de1008836852f25fc14b8fdb346a26927edc9a31362195c2ae89b30fba3f6cccc894f133256e41d386db122623fcba389aa9fb726cc4d889a31fb6179c4c7894f135626cc3ee855d13320e9c32b86db2b72244c47f9746ab730f5c1ec873b0a4626a439f97cf13693f6e4d98fdb13494ade1c899449fb726c43ee89a30cae15741e983d507b226acaea84bf30ce1a840318fdb134e56ecad989989fb70f5c1ec84f90db24adc7ed971d2b7226a2aeac503134e07e442697f3065e253c4c744d1931a48844d4429792fe134414b55cfab9e2b843f18ae4ab9f1f743ef8adc9ffb27fc5708add159a179c7fe54d7a5ca578aa5ec5052971520e1e983d9023a13024c3c2012b9d0e5e1008397276513463718201003a1634268823d106f0e3caea44d189a208040108591130e4d5c1df87b906fa20da4c3c4d100424b640ed82010b225d8c1c78fe90f724b2c41bc28305711b8e100833d071e0efa268c20107260efc19e80bf297a1ee41008393077e00742c692cd0dc50a5e4bf8021002e134404d80c1299a261c1058297290620dca6b8ac8acaf1fb4b2b54d7803a16343f5983b336a0e541e287c103a61b8e37182bca90725fc2688021002e030414b898703de026ca6b9a392906032cd1e80e525c62414d1f86cf346768cc5715a3f87a60f6425f84f732362b8c32683950f3168f656e853115ad68e64bf84d10136008400b80c1130e082c14b94d7346a115cd1c839534771b3c3cc5a39b33228445738aeb0bce4792d1ac5092a1f0f4c1ec86c9097d535ea668837b45220da14bda39052e535a41bc1ef106e067c53f959914ed20de0f78837106a4b8c48094d52a1e2aba4c3c021002e13440608987129e27144eb93b513b64f9e3f69834a76b0c9c9f34987930e1342757c9c52b76273a4c3c09b1396276432b83d307aa275c3f195e325c6207c482893f323619e427b85d927921092268c5870b2264149da898713ba193c4e5855d0c560f54a6689c713b2195c3eb8677127e24d448388cb2bf23efc36989d703fa3abcc3e856913a213dc268980d2b62273aadcc73b0a45261e9da99050c56161c2c8864f299a0e344c354d787ae0f64ab6852303b61f0415d4987850e07bcd1c898729ae2b8c53f9a2906d2) (ReplayFast.packedGroup 6 0x1a34ca3887310ee230c2bf897f043e0994150828122e110ce9f18ac6803b0f4c8dd8a970ae6260401783e314ea10cc289801d283e0a5455385731302020401783d9114622b4980881523ae478c89f939301620da4cc14a758866144c00e941f052a0a6c12e8aa70ae626041e483d507b249cc932925522ae1a0410386132cda228c980890d12ba170c15093f9225900765538573086626041ec966d115224cc53a8ab10e6a007408682f733a2445c93292230d0258d200ed3e31452082c14d801d24dd2ac62898259279129d64c08081005e15cc553966d115a205405680b103de22a449988a3331e2ba41ea83d9238e477c8eb91e321c61a0453a82e505e20b148be4aa785f21a842b98981010200bc04d851307920f541ec82e705fa2a9c88b926524aa47ec07994150412228c45688710fe220a4ca3804d02260c048348251279d2a9e17e8573130202045538815115a59b2553c981331e438a552c0fd06920b1c97693928ae726040178081154a16742b9856f07920f541ec999f25624a7c17383ef242510ce4c08081005e0f241ea83d9086615bc2b985a30b424af495092b305ce0fbc90a4433a3c218244c08081005e144c1f196f9114622b445387f3115e20544948433328602b405893330e7e059c0f787d72792144c1ea83d904a2471c8eb8f2d22425bcc9a149818a2610844c04a35adfe0f724c0caa7146a4fec83d829927a626041e983d707b24a3495392b12572672cccf92bb2c9262744954aa78b0e28d483d936913020f5c1ec86a105fa0b9c55292a72562674c8bb9113242603cc1a493930d1a587a552c4210a252a7e0ba8352940b51643564981a0f6298c2c38a3507920f541eb83d927a64da454f8a0505e60bc416c93e31302471c8eb91cf23c244fc87191850c12021c01883ee940b4664890824513fe27cc502898f29ae646a54fc58726d216741e483d507ae0f649fc82a1238e475c8e7913f0b76218c340868d23c62a661739184946b082c28980630b26161c2c8858d132a07d407192e3120a28c4bbe8a34952f0f5c8e7447d8ab6156423e4a91901a22bc78f4a8f92525922545c7d930010fbe07e83df114622bc46787f108660fbcb024a758d021abc46788af10e2082407e9685058e5814778968b2c865542531c3d3237529863f683c0948f094c11e49e785920c5418987bf337d27262dd876891df652c451451387a60f5421285130482407c8dd802b33321bec4779199048644849fc8329002d23be1ec91d707a646ec17988ef23c51c3e037901e8c73195c559451387aa0f4c21289e70bfe17641ec95cf0a262b744d88ae52fe207f448189530c725f2453795bb159e0cb4426463987aa0f4c21289b10bfe573c5588add2fe2241497188ff118e4d8c00b8a5b2bea0f4c1ec901f2376475caf194ef0056184c31c91e108a6477478f88bb07bd18e62d0828d0c724ca44b1451387aa0f4c21289e70bfe573c2ec85130e1e005c4cb8a4913922952387c3d513ce471c80f804707a646ec21285ff2b9e1764523870f134626acc0c865703fe61f2523cab315c2195ca2f470f87aa0f4c21285d90e1e07ec196997a8e1f2abc19696de8a270f544f391c7203e011c1e991bb084a17fcae785d90cb219e449c89530a2626cc9b98a470b461c3a289c5d90cb219e449a936307ae473c1ec91d71e623cb42c985870b221634cd5938915c2082c518826314fe527456a851326121b4c36c93f11599291e36986d927e2269a4f3c3d507a610942ec89ff131e28144f389f294431efc3da873294171fa4c3749e78fc62726c8d86572db12686287962c92ff170cc26483385f20bf40dd4743ab762b4228aca732b762b4a268c52d0a6a14bc26844d5874e0ea452144cf9532133c55384d52d562a5c28a809b002e2a7c52389a1019200842c881fd1fa20394298881713924d8c05f93890502288413187428a2b2a6426a85148e87506c53a4515934207f400b8a47153e19642678aa707a60f64c82862b30fa13dc27f8a8f097e1b0455244d5899e2a9c2a58a8e899f135454c84cf139214b42978e4a89ab2a3c26789c90a9a13543158a990fb2005c52399050136268406484db83fa56542b444d5953e2a6426d852d09a9136e54c84cf1392488454b852f09ab005c523865914c22682267ca9909aa133c55287d514c6005c52383a907ae0f642ab81f30a6a13fc2b388ff120e245cafc9a2a89ab005c4198a46899f1d0c00b8a4707522a642ab87d903e614d454794bd1522145454b81670e7e136c2678a8b0cc6245c26684d52632146226dc167297a2a440f98557002e291c1d48567300223fc475851909b6244c419c659153d1d0e00b8a470192268228aca8f297a2a4454c85350fb2005c52383a907a60f5c1ec949d0a7e29d40b28a8b01aa1b2425f84f726890a5ed149a3313b900764fa8ac50bce2b1a00bc97f052e005c41989e70e8614b400e89cb13ba27643eb85152bba26ea28ac33d13ae4ed44ed87ed078260d4a20401d8e8614b41c79927025207d41d38301003a16341ea83d707b24ea4a0195cf063a0cf43db87b50f7208f4b529a01057a13d40618ffd0aae15a447f8905118e200c9718515140a5e6c5724515a96a27cc4fb89f9141651f428a84bca96b07d4a8a544186ba4cd44e049e78e8614b44f34ae78fba2b9a4f3c3910fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfcc8144d18d4213443ec863903f2159c481895313ca276c4e08ab1306a1c4419789ba93cb1344350877306ba1f64010859106d206244f2833d306a0f0c1408a1f039e0d624f2c63927922b5c7fe898f13ca03241d492fa9ffb4f2456b863903f2159c481882d1ffa29744cb832f00de056a7fec3a90c724f2456b92fb01923abe06a89a295af04fc09e82f3206529d653a956d052e1a8439d8ef106ba1ed43ec85570c7207e42b388ff15ae0dbc26782f307812b5e39d89db13860ea455889130cb22762558c3d507b21b6436d8eae94eb1cec3df87d90aae0f541ec815f03b213d453a853513b6270c4e789cb03f20ea43bdc12b0db21dea53ac3d50f7e0f640ec84f5039e1ed439d86a10c723bc453a84cf27ee0dbc48189db139e254c1968e6a94eb0d7417983c289a31a840108591050e2ac42688017099e0be417982e705021dcc53a835306aa073c3da83c295631f642ab863907aa0f5c1ec85353452276ca4e956d0a4607e44e3815f03b21efc39d83a509ea272c4e7812b0db21dec4e180172f620cb4b3f477b8cc658ea3b9c3d307ae0f64778873b0e821cfc39e852314fa2b644e883790ef6043c925925d24ce234423d44d18c720f5c1ec81ff06da4fdcabb890112161cec4a4889f0a462ac2070c2e30d421534086922101c214bc7fe8ad909a20db4b9b44d19ffa488429787d9002e133c5299a0f02ea29f426883672af22b5a070c10d0fb218e451680e10ac648843ec89011216252444f81f91562133cd0781750ee618d488b877706ce2a02558c36d2f6225c456c4aa582ea683a516c10d1e590386910810d0fb218e451d8a2d03f21cfc2b3957711fe2414485835d25c6227c0dd809b03f2155c4ca9913021a005c2678a17341e0ea4064815f2b6a0382171c8d505c604745528ab11ffa0be48824ffda44214bc5168f2d817e67e2558d2210fb21a840108591050e2ac42978ad903f23cb41968017099e294c1c79a0f02ea29f4131828121993cb631c83d507b2594cbd38ec3959656ec5354ab18c7244141c793d9099d2a9691087d90d4218e40108591154a0a1c1b3836d002e133c1409a0f02ea29f439f852f03f243542b3828b307a2402552c2e706ba06ec91080210b220f5c1ec8ab1147628b429782f3221e443487890f70d1a2a9419690d5002e67aa558c35d31e5235631c84ad043d0b8e35083d910e612d4558835d05c60bbc7618297221e43c407e8ef10e7e2354b5f4ef18c7207e4abb4ec38fb218e41ea83d707b255b429181d90f7e1cec27a831732fa273c4e289db02561b6419381f92ca12ac63ec83d507ae0f6455890ff21fa3b0c88091050a6a68a4ab6852303f2057c0ec87bf0e7613d44e796f313952ac63508ab1052e4392558c7d90c720f541eb83d9293a55b429181cf03b21efc3da84f515620da41b189db139e133c09581f90db20f0c18e965095631f6431c8a83138e29ec36c812b03f20dbcb28996b099d29d61b88367138d21ce10f863987a60f6427b863910e66884476c4bf05fa1302439c4f707b218e41e98873097e23b43678ae291db18e41ec83d309ee23b41ea84ef27e252e45708873097e1304174810d0d420f5c3df852303b21d6c3ea9483052e275c17d81ed06ae5ed2531c657316523b65318acd0c7213dc476950f1ff9298e27d863909ee3bc427f950f15a127de3f387db15c523263468aa48c73232427f8639119227dc27d8ad093ef232427d88c90c7213dc89a8f2d15621b241ec83d309860bc439a810d0a5a17fc4fb8acf14ea07cc834832906de298cc1250698fc607cc00b8a51134e5344a6a4ab1a0d2273a31cc8c909ee52e427f8ab10c72276a89ada2111913bc67fe8ab69483108439a48ed89fa2b82464cabf0a9a275c29f8ad51de22b8c5208acd0a5a2abc47688c8948313dca5c8ae10c7229023b9c773222f1d0439f8a7c9de3152c55f4e4b87460ea400b8a54954f195c5574a4189fe21cc2a689d68c730f5427b93f10f8e0f5c1ec84ef03c207643df852b154e0e9c36994b91c96573c5208ae115b22bac57286390aae1cfc7788916948307b41d384ff064e2b545578add15c615640b386570e7e5d2c48980d5112a290452a4a63aa22298a889c54d0a962772834c4fb13ad3ff627d8abe9e5b047436493e29de3241cce4496591fe6722476c36f03e20e8c0b38559025623b40e6883f113a20d44b2814d033923b606589aa91931cfc0b38559002e29541d480d5025607b441f884311da232428c84cb2941392e2a58872956313dca5c8ae10a9a6882520c0172ed2608c1b58361148252545424aa789ee0f541ec94b92b7629c427f8a6c94eb152c5694a6387ae0f649f6898114f65274565498183e2059c0ce49718e7e1f6c3bb4873b4422afa2b9c31d12e210ce376831484cb0c0c4399946843f2a9c219821f04ca15cc4c0421f88662a9c5318513003a0a1ca0f8a75333e4fec12883d507b24ac494f91350b86087a219c513003a0a1ca0f93fb04b229d439a987f230a0b942194aa78a26007414393fb04b2466254bc017149d29d600e82870a264fec12c9199003a0a1c9fd82410a26507c1ea8265153226041818573328e4a7c439c873118625fa4c0c513003a0a1c9fd8251224115ce531859d0b7a087e181821e84cb0f648eb421f840a007414393fb048200842c883c907aa) (q (ReplayFast.packedGroup 6 0xde419882c905fd119e31c85350fb207cc2b38901106a240c41683d507b20b8c53e846702b25c3c0948ec288cf0de40108591063a0cbc4fc820b077e0f0414081cf33d90b8e1b493ea833b18e429a87d903e6159c480883507a60f541eb83d9293a14fc262956d0a4604340af81cf03b21efc3da819d09ea0d741b48a7b07860c74b8742218c7214d43ec81f30ace240441a83d307ae0f64bc5832d15b2527429f8a832922131209fc6390a6a1f640f985671216227c09f94d9099d04fe0b386390a6a1f640f98567120220d41d98017027e0d741bc838d05c664d411042e3932a14d43ec863903e6159c48089490e7e1de40b3979511fe221414694c9133504fe1d9801702ce1cfc31c85350fb207cc2b38901129200842c8813f050e0dc414097950ef20a3489d413f8766005c09f810d27c614d43ec816708ce088423882e308e703240658a4888e30ecc00b86390a6a1f640f9856711fe221419882ff057e0b2410595eb150227aca688a4485c707cc31c85350fb2159c48585573386135417144678766005c4cb86390a6a1f640f985671216155c1d48eaf25f6670c09583d507b224da216c63903e6159c485855707aa0f6497d99c302561d0c538413f8c7214d43ec81f30ace240441a83c91ed63c0400b835d06e20da409f898914ba2a0c4d98297ab022b9209fc6390a6a1f640f98567120220d478083711ed6005c0b3873f120620b409f8297085a04a41938158885b135431c801d14860324171d2fb025629a214bc7d90a6a059c31c81f30ace240441a8f6b002e3c041b8873f06ba04fc0cd80a311fe23ac9b7808106d214644a4890311b620b41e483d507b20c04add829702565e04238847302ae019406d92fb07521ec44be8a5b2db6512c3ff99c10b76182442242978792260c53d8acf2b02287a110c63903e6159c4858557142e0ea406492fb338604ac515413f936218e43ec8567120e155c1ea83d9132e0ea432c8fda81df03841e983d901de08844ed40ef81de20b4481974681df034407083d307aa0f6407795bb052e088409f416b82d650ea09fc1f90fb218e41e483d307b225ec55889cf025656dc0ac810d005213142968567120623fc46d8953118e5e04aeb813f0e221c4c2dd804701e61a9498f88230fe6233c48687f1127a65fc21680cf0cb611aa14bc1f901a20c74196832f002e133ccf0898d13862ac431c8297071a2704cd389d8852f25ec3ec85570c720f244ec8659334e646c40e88ff2bf2271a077c0ef063a0c9cbfa99e1138903be0fc87d90c720f4c1ec8297098a14b42b3890312a603bcd02854d13890a5e31c810d023a056409489c481df07e43ec85570c720f241e983d910fe03bc09f829702521b6c40397752b860564388820901e2166c12385bd008a0434014931f098a208c29692ef10e224342b392e705c623fc32e95f8852f0f4c1ec89c5044304742a684c4827f1a14351871081df21fc46d863900c6144c0fc95d701de05640948a6881df18e4031851303f21f642ab83d307b2043401484c50a5a159c47f890b044203bc089882310e20a5c09f816f14d20b8e36d880733b61c4214bc3c907ae0f64a4e8543138e25ec4e2816d2e0a570a110c8eb0a5a00a431c83d707b250ec09f949d0a86271c55889c52bf21c4c40399c32b860a9c2db80f10086091c1108113104e214209fc63900c6144c2818aca81a3034488983d707b204fc0b3816515b65274542413f8c7207e457587df01a214b42b3890b113e23fc2338aeb03f2155c09f8a5f3226005a09fc3a909a103462338aeb0fbe07e44c580e10aae18e41e483d307aa0f64262810d023a2774ba38903120220b446d8835027e0a5c0cd82e302b2055c196832f064e009c00b8a7314be56ec1d48ad33002575c06680c901a211cc3fa446787aa0f6409581290a290b8e09f83d507ae0f6456d97fd2ada148c54281d90f7e1cec1d293ed09ea005c5698ab50ef6297a14bc9dd027e5d1c48188db11fe1f7c2ab83d507ae0f6429882972ffa55b42918a8503b21efc39d83a509ea2b4c55a86d92f02562c2338912827f057c0b3956d15b5038635080e115d604fcba3890312a60b8c1dcc31d065a6784267413f81c22bac35089dd11aa1f7c0fc85570c720f541ec813f002e297c1d483b912b20b8c1938a732b762b4c095974711fe1dccc0080c913691dce1d48adb2ada057c268c9b50192200a1dcc9072e8d0b8e3ef863907aa0f64171413f8fbe07e431c83d507b20cb409f82e38e2239ac36d8514827f18e44ac895b120e227c7ef83b92ffa0d8454240e18d4218e43ec80e111aa04fc00b82e309a22ac4196871112b2241cc2044d18c720cb4bc542e387ae0f644ed836f0a6a3bc439d873f0a462b6209fc2e301c223543ec86a10c720f5c1ec8a750a460a5c09f84cf03f24fdc48189011216254c4a4889f09a2276c56c836f12e1134631c84d115620cb438844d1865a5d9a09fc6a10ee613441ae83d907ae148c08683d309821f642ab863903f2159c47f89e506d206440c4813f14ba2b947e889b2827f18e40fc85671206254c3db813f1cd61c4436d8a5114d3140c5344a5187aa0f64add8331301e29ea50fc3d507b2290cadd8a50827f1edc18e8327027e287c522980f1485287e3db863907524bec06a8a77301e29924f2c9db138627444ec8ab10752) (ReplayFast.packedGroup 6 0x297c077820b142d161e06886ed302227dc1648433042e164c2c385910b1a2954571944526c62254c99820b14611a96239819d06520c7435281f70e851dce1d181672d0d1d0e06886ed30222ad43ed8a49059210cc10b9a1d03b2048c1d18aaf07b20f5ca4e8aad0c7215ac54588ff13964d8c1c182a904c20d4a352c74301a111ce0ce8329063e0c7406884730d4a032c532874393e6089416484328d4b067418f8999033a0ca4239831d01a20b242198225131d11ce2398eaf132d15ce31c89b5151615ca32dc6ed063111c63ec8566852f0df47b1419d863a133c1bc8a6101a3067406889cd0d4a067423880d10716154490f419d833a034453c83d907ae527432d829707461d0c3ef80d10c722ae4d1198013432269232dc3d907ae527414b87430fbe034431c80170cb62ae4d118a4f30020354554474381a22afa352c19d01a229e22b9c3d707b226a4a4e899a8a2b4fe44f582c90ae511c60688aa901a22afc31c829715920f641eb819d14f2527455c852f0a2a15643ea88ff0e7e11c432d89130cae2b1232dc3a307522a5a28ac7df0ac510b636d83210e210f563df8794833b067428a80d1139906760688abf07aa48842168515052e034431c921f157214bc0ce8a670cb60e3c26743d58a5a0a5c21687d50e820e9406886390a8e06742388abf14ce155c1ea465b86c60c84b9a43d595521a9444e89170cc6293c00b83630cb5067614b842d0faa1d041d280d10c720f541ec95bb033a11c455f8ab902de2aa4352888b113a245c3318a4f002e0d8c450832b069a0c744fa82612a791a964838562885b10b40688ac88cb70c84450451581a210b4564818501a26034068851503e62afa28aca2301a22aa423882970faa145452780170cb6195c0688ac48cb71f543a083a51262258441d889f111a1a9417197692c2e57aa28ac741074a18e43318917120e159c55f442db2ca10b226ac32d09a307dcc434471852e03441ea83d909a110b60688ac501a22ae40688abf2b9e10b423844d18db21b6cd0a447181a22692216c7470ab20e9414b80d10c72646c47f84710db210b2238c639323623fc2ac829701a20f541ec8ab72b76299c36d842db436244a1e9d3052d290f2636e960a852f0344563415f8fb20db49fb94352b0503460af8ae102be0a5c00b8a5d136618e40688a3b07722b92068c0d10a960a5c26783950c9a68ea14bc15f1366034426a8ad90c72164c2c385910b1a0e8c23883d309a25f3457087e71566032cbf8829714ba4ebc21689da852f057c4d98ae10fce11c426883d306ba07d44c483c9052d11c60af8ab302be26cc0658ae107460ecc0af80d109aa2b6431c83d507b21f9cb9997f52b7611c4568984f13b513461d9815f01a211c49eb442d82ce14c421643d382be03441b5847113b5057e0af80d10a06152c1ec80d107a662220afc4d102be034456781f90fbe5d1c48292e312760f4c1eb854b134e2aac06580e5296e6492268c15f01a22b341ea83d92b7629b4193812909aa2b5431c89ab03ea1344415815b00c6140c28944d1935603842ac8e4b10fa200c3a1830902de0afcace8a7e88cf1f7c7ef415f89a2034426a863907a60f6409586cf02be27440f68467105623fc32d84c5021a14540ac465b89aa18e429698df15a9119e06884d509a2057c4e888d72bae135456a84d50eb618e42338515865e0cb428a89f888cf1f7c0f6812b2be25cac426810f32fe166c46789433135057e068812b09a2156c31c815f0cb6119c3b9832d02b61d0c415477388ce04ac31c84cf07221dcc415815b063a65123b9c4670256156c3a1c9d71c9626ac0b380e11005196e0af84d101a2196c416889908ce1d0c3f0832d07791d0e095855b0e85196e0af80d1025613442ad865b0e87005c26783910fd6119c2c98587004216442c689d71c9626ac52a816701c201bc42189ff10d60cf4c1a93b3050228c40e78add31164e241318a7e8cb71b3c31c83d307b20cb47f3810d3415057e26880d103f21f7c367812b0ab618e432d810d2e8e12f4af8890311fe057c18e832d105a236c47581670a62401c9f48017099e055cbc0835d0fd64ecc03181cf0a2612bc3ca95a50e7625543a198012de6036c4d14743874a0ea4522465b8d9e0f4c1ec9a0a82bf240c43f88ff131a196c0af88030196272a0afc15f02de271cb5e9787057e201c4e2465b87460ea400b89c28a2b5f3c26744d58a825aaa268c0d108e3153c1e983d90d9e50b2233c1ed03ea26321dcc1fd334d099e47795fc844307f4a1840ef8fb264acc9940d181a203bc4eb854d01a203bc4eb811d15ba2a9c5718ae10faa392c31c83d307b2520c91084c50a062b543508acd033a1cfc36c891512a60ee4388419d8ab6156456540ef81a22b8c0688ae1135603840778aa715b904fe196976881df1f540f695a71c960f541eb83d901de2b5429f956d0a46057c0ec87bf0e7613d4c248acc81df1f540f695a71c960f541ec85590e7e059c0e6974b122e29b436c883681c3032c55740d181a203bc070813f0442005c26786390a6a1f640f9856711fe22142ab83c9033a2b644c28a530752119c086811108e2445c53e83692bd653240b28ef10d06099ca828803019226a2238c6390a6a1f640f985671206254c43f882d06f211c453588832b866814bba82bf048e0bfc19e89f888e3))) (q (ReplayFast.packedGroup 6 0x3df43b7836706da3f346d48dd705ea0a5a757c52d03ae077c0dc87c30f76115c3cb4e4b8a1e388a705c11d341d2bae09595f295d307fcc594ae5808a011c3084ae38d021a0c7cb96ed1e9d26562a586c127c9212e24a86930e921e5226fc6e52ace265426f868d10965aca177c2ef32e90b2e11297d1041a083c1658ae1945229a24cac6e52f3d20de1988837301e0c5c3da899495bb1fb44ca999295b719043238a5295b3004c9c74ad78066509a363c6c70d6e165256ac4ff1a992b4ec0f8c8a95a35d54a834acf89f6532a566c54b152d2a463098a9115d12b2e341859f0eda182c3578943260221c4b4143d3ac1609241e94ac981e611e2563c5a30ed65bfc9c04ac58e0a0f7445488a512661fdc97b4701913624ec3eb865928c657ec3808678957f029cacb4ab98e9a5d5a55bc80d2c292ad6375873295671f94a394ab183fa039253cc7e30cf11d8e2998a788e0318c431a865903fa03243f185570752227444a8907103e4d8cc8d856901ce03949c482af0ec6009c123807f0b7a244c38094ba955f04a409585f0955b1b043c84aab906a64d2554c3e708c12a9e2d2864e952f417cb8c4a8b8bf217cc2ca49dd87ce1d3436087e913ba23c425f946f0c8212142ca4a858fd65efa541c0970c4e0a024d1d7e5059228444d1430790fe0c1a540c1c702b529fe1b5951e8c870e1432182772d26165253ec0bb016a27fa53dc47f2b1a15049884a7794ee57b253cc16728765d94bb44a77b3021b049bd8a3b1f4129d60fe943294e758c41fb4a7181e611ea537c5cb0b92018401144718e7e14bc48988ff08e122de25193b68be322dc4bf45ef8be215b42f74a6da6165aca00bc01733f51ace00b86b294d7005ccff4643802e190a534c0172add299e00b99a28d6b005c35a4a65802e6582531c01732b9297e00b996894bb005cc834a5b802e540a52ac0173231294e00b992894a3005cc984a4f802e528a524c0172dd5291600b96e89487005c9964a3b802e4df2365c0170d9528c600b95449457005cae44a29802e4e8a511c0172589287e00b937e942f005c9ac4a11802e4b7a4ffc01725c1008e00b80228b2b005c2ca49f982561f9cbbf49f78a0a1cca4fac5e7322927ce07886832cf526ee0f989ba926f1f6c49b48d586de2352446c367111927ae01783de93cb0dbca8949e3848665024eec74d30a9276e0ff997a93b30cd4d0e49d78fce610234cc7ed342506fe2e881be8a3b1a6428e49d18e9a5eea4e7c5a32cd927360fd9886859704c416549cb8fce63a24e4c3852189271e00b93fc8093156402449c5874e5d2a4e1c36930c527060f993e893771f64a9249b5841254122a4c4a30a9126ce18e98da93630e0cb9649ab8ab655d24d4c6f12625269e0f69354934b07dcbd849a38f7e0c6a2c6c7e30b19266e3759980933351c49b282ae84d30d2c134834c8ce71f5c3394997862a0c4c3db899583a20f0a4c7c34314c119ce3399582860b0804a7f426984d20c124c6c5e70cf106760fe806f0339262e3dc95089313032c4984985856e1ee40e9935693071f8c32b943f2bc525f6c6383dc92f71f6cc994975819651ca4b8c657315d258629a951e92b307dc194801c92ab07ec531493786c64b02498c329323d245632b988091df153408e97e891ab14cc4b847758fae18d43ba48a183ea01bc0aa488d8fae5752439c353039e68dc1aa483b83da57ac29a888b2fbe241c0a68470906f1efc3db83792b720d5a3fac7df01651dee2d1802b060659ac4bf47438d06001c35647218b464e4238bc0170a121b043df99191f091ba61ab83530c4a3bea352c657003918e638b87210fa1164e3e387b90e5d164637485d6899f63b49fa40e183e607c40f78b6081a3322c5cf8c6f2f163242010c149029a407a00ec7e52db9005e2c9863901c2133c0ff8017003a0344284802081c318e400b801d01a214245149a2327ce27d44d2806f01c1161e0fb991d1fcd005e43980d10a12269443980d10a12164400b85870c72164c1dc8a4e8b2721cc0688509157d164606888730a1207dc55f80218b0e008431c9a1e81c3161c010863903ea056c417882d25c6240c073977d01c116360fe94da8b0f21cc0688509158915ce4e491928a2b0b9c398451388aa06ca239c7e930e10f662ff825e8043008418e83d9099e0ca40688639050e0074284820b13e90f66068821f8fda0e341e0419d8196382a010c0210c72107c10f4021833a0c7406886390a2614241ec85ff04be00849678473099e28a40fb85730a2a266a2b9c63903ea14545228a7f07722a0228ac63906be61e455f44738fda0f0416f9a108043034431c851307b214240ce80210b220a0c18e80172a7a0c7c53343d981a214244fa824127f50f5ea5485c085631f043ca419d863a067418f82b114ca29bc4cc80d10c721f9432b8a6d2fe2241449d867914ce17647aa42b18a2a268c18e819d065211cc28a898f07b20f5ca4e89a901a20b242198225042e68740ec81230dda60441d183470c7226d44cb89ab0a5e198c2b993f7131a23fc1c1936305620d4a28ac0d10dda11cc0ce8329063a1454d0e82c93022048c0ec8433044a28444ff87db07b20f5ca4e89f9074618e4c0080ef1376278c1c189748a2b1a940ce832907660d1c18e851501a20b2421982170dda604431c89f70b0e5fc447f9363288a) (q (ReplayFast.packedGroup 6 0x3d6c7f78eb510c23c1a6dace7d270a3a4a57dcf1d270a3d22402c80512fd2816003844d1e7122060038f39095a220225bc0071e7212b425b8f9c91db1db4b7c449b89363b7a412ce7302963cca24dc2f11ee5001e00388ed1e0506be39c823c800f06bc29688252fd2126c47688251b6a5bb475d8afb02923cfc2ce96ad1dfe001c2078e76893723b44128db5035e126cb768ebb15f6052479f8fab1cfa3d3c2cd870700163c12412cafb140a23b40a383031d76052441282e71ce9209620f8824940b06bc41284b111da051c57d8f3f048a3aec0a48a052d5a3bba502c8ed028e228c977897f083e1024740482595f623b479f8ebb029a06bc29685610abe20947ce82552d5a00c407588ad105228140894f0b86060b9c7a74e77914a1fdc45192ef061a09142f687071eb63ef4181897e800f23b479f80071cee3a4c73a870700153bfe47684a71e06001c0d7852d028e57847828eff1ced3c16a118ee291bf22bc46788de9deb4c8445188711de93bfeb768f0b1e0a228c9908efe9e17052473a4f0590e23bfc77ac6831dea5b1a77fc1491d253bd62d1932111520c9cb264e699dea00c40158e689deb3b1c0148e7c91db10744764ef1832a3b0a476cef111da2bec0a68153084239a2523c5cb148d3bc62b081af07ce14b42af88ed04aa03acbf48f9d1da63b0c502c19505f23e02476cf3308423bc447696d50cfa3bd457d8a0502a63a4a77dc70927093bc60d783e71e39281638485a3140923b60d783e70a5a23b257dc0071e210bb62658eaf2c7a5812003c1af05e60f9c00381af0a5a0bc42634257861a5aa2003c1af0a120bb410b8007028e095c2d3903c800f3bc40d7852d2bc25bb428483e70f76075c20e8efb05d60f141a2830115f6115c7a48f1d1e163d0c341800718b52bee0d783e715f53bee12782ec9de310747814ba38a5e2e8a774c3dd00624e32761c0312d953abe26593429d37650c006997e9c97045c0114e499f2a5bdc77e4db5835e14b4af04da78d062b1a17ac6af0af24bf2176c2ed04b60bcc41282f515f73d242538f03035e14b426296ed1d363c744af8f0a85eb0bb412d87cd04b20bcc78184a7104a3b8c1028afb005214b43e481af098e10242eb82eb035e096c781852d104a1f3422b844500761314b7687c303ae077c0db820b041e1c9c31485950cfa0bd47a48ac71e390bd63dd87c30a5a1e4417a8fee95f73c0c0d7852d098a5bb479f830d094e3a4c73e8e750b360f2c01896ad12be1a0c45188a91cca2b1c48689331d22180c35785ad053a3bfa412c3e7035d1e8e5818afb0a5e2bf22f4ce7902963e02176c2f30f92079416c831b05da06bc2f48509068918367c696011e9917a629685e91e065fa40d745e9835e14b417882f30bd21cb4bf445e98f92079416c831b05da0d1217ac7c303be0d5c2af8f8b1eb23edc78242ed8f76075c17583c4835f0bd40d782ed0ac21b0c28541af8ac217a454b882503ca079c0eb81df1ece20942f4860d05da06bc3dd81d70abe1e8a67cc5f70b2918360d7855f0c19209617982f48f470cb4cb198ca8ec3301c60184f9181517a617a86c305d90bee4f195fc85eb1eec3e1852d05da0bd43c842ed835e0bb4b7e42f58c5606bc29687c30f76157c17696fd0f2a0d7417a8c0717f2302432b8ae90722632a17ac62b0abe0bd429881f31c4a1f8c2af85611c320bec49f890709f615aa17dc55f1bfe195c3f1867685eb1f0c3dd852d035e0bb4b7e87950c5638ac700865706ba0e44a498dd685db06bc2af82ed2d86301a176c55f0a6a14cc71142d7915e58b214bc0cb0cae18d49dd41af852e0be40d78ebb05da0a5c16b803100520bd42f48e7c85af0bec1768297030a0b5c3d182f5882e0bac3b042d78f7615843e4855f264222b44148113263e142c07582f509220b5c3988f650846052474347a3830a15842af87a3104a044c98f80eb09223e5a3d1c5e91cfa0bec1768297071e0e7429681df03ae06bc0da809b06ba22d4495844508ae10742048f951f523cfc7c886090b321dacb508b791bba66f431b45e9883e0bb217dc2ed0bd2209445487a305f60f7c7d547a3806200a47d584191d2517a62f48185022600c417d8faa8bd315842af80eb01e612447ea42ed85da0bac14b42fb8a5a077c0eb81af08a206d217ac5610abe03ac24885e885db1eec2b087c90f4506be14b87bb0ac21f2408681af05da0bec17a841d0f471ccc54b8f3285eb1eec2b087c901ee1cc454b93c31d550b6e27c8e34852f14b40eb81df0abe06e405f8eaf052e0b6c680852f19f10b6e0ef852d03ae06e40db80bf1d5e0a5cb2c82f505b614bc5bc8e07019607f40ef81d70372026c3dd84fb0f463d8c6ee89d7120a4b8c55847a383be04ac27d81d7036e04343e18555063a3fa457583570f4636b40b7954c85b71f0c3dd81df0abe38a41b683671baa0b6c6d342f5ad9e157c7bf844508ae3df47c5850f1c5233e431a8e24852f077c29681d7037202fc2af82f519f60a5c2228e4b1ef90a5e75782f51c5e14b40eb81df036e1f0c1b683671b6a143c14b8da92dee56aa6dac7c30f76077c2af8de91b6a0b6ea1482db06ad0bd6757852d03ae077c0db96cf037202fc7bf82f5088a115c77487711c5d0bd63dd855f1a1239241b6876f1bd23f5417a9428852f077c29681d7037202fc67d81b70f76) (ReplayFast.packedGroup 6 0x5ab445688a9114a20a449987f71cee0fb425b86a7028e0bccb4d8f64896f058c25380311e063cfc2ce84f70f761f2439785551faa5bb47ad80f1029a044c27e84b71ee515560b183db0b3a13dc38298952c4e19f42aa84c32e3515560b180310ac2157cb76849701d605340898f4b096f0644175860c87db001c79c8ea90d4e5bb475a96271d3905060038f3902820fb422a8ea287db10340a241418f9a05142068f3f0c22058c2ce802f07c622943fb969b1ec222a449982f31f7a589c72e413f828204fc2f58f26828313dc00387bb0ac21f2470483ed1bfa1b24399831d067e25dc6e3413f800e3ce42b0846508c612dc54b8acd0a9a04fc37e87030282535447f890b110a07cc0f285610aaa1f242af84ff1c72059cce18d87062e0afc16495eb1b611c0e27f8c128dfb13fc7214141863a5354485889f2ed207cc2b085550abe13fc71c8de502ce0cc4ce18d86827f001c0f285610aaa1f242af8e3d1c6e38fc607873f0faa059c0f689c51b0a050418b831d066237841d1813f06de530444a86fd122505060f685610abe38dc0b380070aaa0afc1648daf074a5f7caf581412f6512ee1b7883c896f1c0c27b81450f7615843e484b71c3607e425d85611c36001c79c87c303ae077c2af86a10d86154c71099272bce1f6439f8dd3120225243bb835d06da0d8c67b8da5017e65c4a0544b7828a1eec3e484b68e0713dc0a287bb0ac21f242af8e19096f1b2425d43ed8ac212dc7044163940a058c7ce8257883e05120b1c25702c613dc0a280630f7615843e483ed1c1213f470887330e5e17fc19f831d0bb2383c6418dcb0fca07dc1de889910aa09321f6c25702c613dc7d58ae3028a001c79c87bb0f92157c210840d1e7e1cbc7c8859b0e0a2b7c1f68e47085211047ca43ed879a1ab44a1894b121a23a41f6850084af058c27b81450f761f2412b84bb88421cba12bc1450842095a25bc561159d095e0b18fab15c6158479f859b0e0a1ab44a287f704ae2b3c0b18fab1e7e1c142b08b7f028a018c00380cb14e9058e0038f39140a058c22a8ea082c71c0c25b8a05000e3ce425d8ec705e6058a381c70301ee1f3621081448e0728143818f9d10161f343918162901728147ce8561152e1eec3e482f30e6d1f3650287032e363e72381ca0510161c0c07b802d0f99202e040807f1c911f360038f390d4e28147cb80f3028a103c7c88703028e01344408f5d1e7e091410283d10ffe2144785897e8e07108c0a245eb800e110479c44ab8d1a0b1a23bc5850c0105160a28f111ce611dc20e81531e6511de25381491ce5116634183032d8e2124b1a4163829a3d720a2c4770482096c253824f1dc6116479f859d00620f2c102830d063a001c79c85551ce639644128ae511023d24af29373114622b445488a525de233c41489330fee4b9cb0985ed0bd6196406486db028a04f437d870301da4f0c3f881130932058c79593db31361cfccbf445985e63c7423b825b094e116417880071e72209422d84aa89375f6c2ca447785e639dc23b87cd09360bc4255c2eb000e3ce440584ab09323afc7d544779cee1f3423b82f105e60bac405c0071e721f0c3dd81d703be157c405447795f63cfc253803107961f3424d830d000e3ce4256849908ee3994b698eb51d663aa4afe8681114622b40a28eed119e20a474a997f02265bdc0b38ac888ef11dcb7b8afb1e7e1f341e5849b000e3ce425684991cb6228c7348ae5094e00c46da80f3330a3be2734c30d1d263a1c7488e6d0d023bb272dd5fd07c23a4223bcafb094e3cfc3e6849b000e3ce4256849905d611da564d5fd115224cc45188cf0fe61674340989b312a2b243ea875d08123c8c7938e592de65a826dac0071e72126c24c8f2a88ef00c46da8ae52bfa228c4568829102a11dc0c88113001a03cccc7828f1fa511de46788af0b3a00c41868e5b1f163df47c68f7f2d460204304868101e6660c98f997f159211dcc4a87d50eba07b40c382052de618426dace791d0e5a5c9c596ac8937126c3e6c00708a63ce224dc2eb15f61eec3e4849b0bd30bcc397449b85e639dc0eb82f103be06cc73a8afb094e001c79c87c30f7615842af87930aa617a4c17858b093517a679f856101d63b7cbc9842507d618441238e791b6a39f224dc7c303be39d417880071e72157c73b81d703661eec3c9855309865bb41ab8e6915f6129c79f831d0ac23bbcc17867d0b1e3bf43e6849b0bd203c477f47cd80321f340f387bb03ae0a141e298a705793bfe7a78f570e0a625277ec561273d3bbe2b0801b273d3b7e7c08db51f3939de00384551e7139d617880071e721f0c3dd82f305d639d422cc00708b23ce273ac1d703be157c3c98451036639d2430c0f11d8517a62f48db51e9e3a847d488611df936d676181911cca052c755449b9f1a39dc24d4afb85d6075c57d82d90b521eec1e28db49d7f3ddc7638ea11f525a747cb4db583ca1f241a2903d06352bee17582d905e60bc418e872d1d7e39a457d8db51e292bee3e6936b27a6001c79c87c3089618a437d8a8b0cfa2bea75fc0071e72116c0038f3903ae077c0d98459000e3ce43e187bb0abe1e4c73ac3e70aa536d66da8e7509363a4c0a58fe09ceb1a0c75f8e7502963d5a6dace690df636d476f8f9d02963b1a76fd3851eb6126c75a8ebb81e23a060c88ec29cef)))) (q (q (ReplayFast.packedGroup 6 0x8527d7ca1106893eae2c0858b0da1368e197832917e92fde1fe802297cf189413f4bdd9b462f9c5ee836717ed012e4af804a9f5318940b14fa3994e61ec63d4f9d8dee04e418c82d92f413e5e2c08fa29f2b44c4820824724f53e4689c919f0516463a7c6d06f233e0a3c8c74f8ba28a4b1c8354be786be0db45f34da386d60dc41b28da29cef39dcabd4f859dee0a2c7a04f81a0fe0a3c8f54f7f8f3625fa7bed93b047d3dde89e9073051a47027b9c59d0b3247027b6d139233e0a348374f6b83ea2bf24e1c1ed13853d9e197832716113b1e7518316906304a441895c29d6b3b1c75a41a380664e3c0d1430f83c20c3c15e49098816541a0d1c90903453bbe751831a8abf157c7774f65a64a58ca7b1c6290b29304e60999b298e313ec6384f618eae1d4c5454c139826503a7aecd511ab13d6e6328741194d3d662d493668e271f743894f578fbe1f547284c158abe158426144b9897214d42978c149e9f1f1c3dc87329e9b1d4c3ab8a6683c71f2c0f184f290f33ebc43c96049e871efc7a14d1d9a3a0c9c69a4f4b8a6a610a7a4c6170c9d3d0e3148ea286b71d641ad41a38066068c3534f3f8fda1c6279cc6470c823a8a799c56127613cae3f684b69e4f1edc3dd4f23867a097a2aacf6d03a65ee42c485549e3b0cd436387309c2300647084f15811a563a788c6ed066a11ca785c7e9096d08f618f8c5c83d307a411e4f0783e607bc58a4f05aa36575a6f3cde71be938460088e109ae335c4379859482bf14bc0af4de789f6379a781cdd309f6375a77fce591bf53bf66b683271be51236244848d0a153be622984c696872d845a1978316c93bbe2b084c49dc7302c716978b1c693b7e2cd83d38e0e0f4a769c5090e693b2e9d584609c7b38f4804814d20993b1e9cd8ff1029a3fea74ac59b1d293afe08293b09d6b4e6c7fa4eb388221182755cdd9063e35fa754ce2d1c6a14d46054ea38dea1bc42ca4ea194ca3a7652f85289d3719a433386b50b25188e31181628127024c09d4d778b7635da74ac68305893a4e20f97e89d23042c4e347818f021e240b14e87b3b2160c9b34e7d8cce28a4b9482829c73054c71c4d9f97e60d946cf4e6d9cda39f493e870924dd39f6383870d24e5348618f8d209cf350040894e7782ea397273aca530e6139ce1df83c103a653a2736d22b244e1c14911400b8e0e002a734caff16aa2e1c4dd8b8e89370d643ab849a9ccb387c3df84729cc31d3c70f4e5d811a1ba413e408b8116030272dc3cd079e494a72cc3271ae529460ed81d314a206ca724c5ad2e4d390eb10962505fd38f60a98149222938e60a4910287db40bcc3a92228623085c74583ed0622185c2ca4e378b2a1efc3e386289c3f1b0c70cc7e90f2509e613c849b841e126a708c01b14b938260ed81d3036d37f63df87b50e613786015859d2bfa16eca6987690fba36126dac5032ae136c66d8836d06d630326d8cddd06e22faa6d7d6e506d60db45d541e594a607926c3c5bb1b0b1674b7d4d778b3a5c02644cd691b9d32063b5877123650d461d6838506a21fbc2534c138f02129a291ca650a452dfe016882710265b8a57dcdcf063e35da572d1ab20f6478c8f0969d23ad11ee8cd819320dd03de07b85790c0611ec286843c95c7239c2804adf8f961ef43994ad7a3ba1dac8f14a1fa38e44842e18a1e95934d3c21e4a7794ca14a2521c609079e167c34093392665237e74582051e823c9479a8f4511a63ca2411c0f3032600b446f8823022518563408614943f47848eb91cf224247748f1820511a7167c30483cf0a1e1a04488857f117e234c74d4a058fda1cca0bec17d128b05e401148fd86be61ea474d7472696644a41bc06f03ea0ca4a5289cc8ef30b241bc883680b711fcc02405780b6015c0a3404b8b4600bc34183cd01e24c8440588a3115207b49c2818710e224ccb6382c70d5e04a43a087d50ef24b5c4a49985009620fa440c44d249d21262cd92e88017166c005483d80a2013c12b4825806e554a405c8fd271657923e8c74f06fe1e523e6c509098d1f26baa963306764c9208dc9ff02364f023e1c74106d265f23ddc33314851c6637585070e6d1c56206841f09e51c0e06581fd25c624ecaac8a788dfb32042978c86800f001ca1346a7800e2b5a34bc00714ed18e600386388c2f001c30b413b800e04ea34ac0070e311a4600399768c23001cc35460d800e64e22f5c007302d158600386948abf001c3484555800e4b2225bc007327d129e00394f087db001c34b430d800e56b2082c0070209095e003931683d3001c9de41e7800e4dea0f2c007143d077e003871483af001c9814163800e1f420a3c00703d105160f8836132ce4fb20a0cc8b09f6322209fca530e6503de00680050159001e09f8163028a079c0f281d703be095c20684211f663cfc18683ed1f9e001cb5688a3114a4bbc3fb80f7028e0bcc7b38245274e0c9c4bf40f782823f82003c0071e7203dc22a8eaa8283058c2ce96ad115a22a4414893302810fb60a2813f04ae108479f8e6102c6018c0038f390ac2157c23786a71c3e5bb47f08ed31eae00c4b568683114622b4454989510e220a4499870700925b1c47e95b3025207b471b933f02b505060b18031021a0f6c0038f390abe11bc98f989b09863b2a09fc14508423cfc0a0813f0996058c0038f39094e) (q (ReplayFast.packedGroup 6 0x167c3b6934f12961ac2970d081238243a4970918a9c87290487886fb25d20a1c16c82eb05e210541798e931c863aec7b99354a5d3105421082eb21e2290420f840d104a0bc416c92e90b2600dc10a8585104a2b64967807714ba01442c499111f1660bcc6b472f8f7e1ed4397536187ce635a9a2d3452c8d4d6636d81292ed543c620a90f0a6732b6403b804f2af543c617590f105b20bcc178841f050e290497484211c863dcc99c8ebb0e0a4d569a7894b0d6258043b6918aa69f22ac1ee907321ba2dfe0c88b7e9d77420c875918d1d76470a99cd1b30e0a3a4a974d1ab20f646ec8c291e321c64b860c8880a91db46ac83d91bb23c600bc47650f1883e4ce419882eb148200dc41282f126e20b649f982151c86160c0318ad9259e01dc02792e905023e2c937887325c2623496397730a5a152c2f390f1166255cc53a52e9a5d252c299cc41f26720bac52082d9006e08542c1834515a220949a78ad905014d3e7c58d0724dd4d16cb696f4a6730d1401b82d926714cfe8d5828f20f54ce69678ad900ee29743e3974888ef162c23b4c5398a60c7c636532986c6319298cc69f14d53f3e7e78329064635aa891cc6318de0d8c6484e1bac021ab434091829483107c5204a91a24647948f4800b230d29065488a410d6e636498c8a9114821adc70d98d933e24ce4a119328a673636402a99de94832a4470d8a40a65b41bc8d09191318645f2749d1a32366436cb92917e9c370bcc210840d083e113c548833531b21bec2c9803728460a6c1788295282e1644535867d1c36114c7498f2d099e63145cf53298b2229aa98cc5f314d54c465ef8c0d06c62faa985cc0709f6300a982cb5b10de2dca97bc5850c9d3b765d292f71751390e98291ae95233b7498598d9071a0efc0e881cf07821ed43db99ef256e2b6401b85ad2846677c56e8a4f00aa0d642109311278e390c27a850b152e475c8d590e320f644fc2298443005a477454891cea6236364cef8055259e3b74985838d07821ee4a11803714d20efc0e881eb0f6e1f4c31580630bae107c227871514d619f435e89b326224c5c8f191df058a46ea98bce3b16f655cc073881f127e6494afd8d40a62341bc734d1a1315a46424d9c9b330fe467438291a096ab2bfc734836916a94c2e98598d933be014401b998705b20bc4179829b28464b3c56c8421083e113c221931126272a5c9465305a0fe439c0c89304a623548c9ef8a6aa6170bc41798e9388a63a4a984c5e7260b46fc8c491ed1016439a981cba71956328c4dd8c66a5ef56cc5cb52f594520af2976d073005a4372974ca5d0f721f04b5852e7865a32a2518d59314614b860dd84cf177e2f042f38b929dbb108476e52df8462165276ec44f1db93ebe8cb906f232a466c41190d89dbb2b647d78037330e63642d694230536191422992d712da41bc8c8919d231e44e48cd859d005e0f8ca9a8edca5af3a8c52752cf802a4f127d7d8d90c8a192c7d752c9aeaa175402c52c7ae9a345a962c7db12e94af64ae92f52c594a368e79121237644fc8ef91e321c646148d583cf0c26667c2de928ca56707440d9483d803220f2575c4fb15d50b2e19982ca95230a24548477383e21dca2aac1f725650ace1598554901700c4405442d8fc210b2772c7e11dc9445e017971e948b1bdc5224753a22e3c3a168c75305a13d5e14997f89d0f1f747ab4e4983e64d823aac2931d0d016e3aa805a95bb0a5472447d18fd61f420dfc33915b9017602e81bea57701d40398022809321ec02452b98ab6556a30cc61932210b162d182c48ee715643b9457d8fba573223ac57d08e94ace32c9518a5630db4a284169840e05a2076c3a701d905e60bc992ca54f1f74a264ee589fa3b9294fc3a73025218e1e788628d4f1274b1241a5835a0694353528d869227ca7d7c3451d460d1456c803728463ebc7d9527d865e2d92803d007316949be8d59267a3c246148f18acb227d497626182ff2c425b04b6452538986131c2a18496a44f60bc54b5221b0561f646fd517194220c5a8abd17122ad487e1308628a4270cb45cd5177991e0cb4637517186520cbc6f9515798ea0cb46524efdb0523bf28a7c31f1b1d451618f8d7ca26b1acc3995131af262b4cbe184f107fa5d6288bce8b048639ba168c2d106a9445688e8245235d2e665cc98eb06de0d846354b9997562e645cd5113979203545fd510f9c5e36a41b18dd6a20b591cbed93d4a20327fc27850ff8dd6619287ecd13065a33926b8cd7102c526ee1b489baa0d341a46724f9784723e5c11b4ac995921652878cd13199234546788cb919aa1b6c3ea80d504321d04b0e50d58a6a346a668c36919a143361b09672a18b0ca4a735095a9ce344a835c7c10f2d41a6bd58d14a0bf045408c8022a09b4d8ca225033adde4b52803c32f065233a27fecc2b063e309a568cad12f413fc66cc836517d53fbe52f85249fd3574c5cf4fe783b202645084fe1805e66844f54fb78eb23eda7efd223212a0a248a74d7398f60c8c6b94fdb8fb250e270dd0c3223e625489448679c3638bc6d48d7d1a921b944334fd591b652627e9cc75063e315a7e7cc6f063e3152638cc7118e93f3664c84fb194d3ef63ec97888c1b1834c9d85949dc73b8c6ed4fb78a5214ac24c93b09f670c6416c831a8b13004400c951d042916062c085893016) (ReplayFast.packedGroup 6 0x13ec710421f8fc61f5c71741ad80ee42b40ca905c835719ac5fa4077832e0644884405183b24aca027c64d31ed001e21080068067666c2d28c130f12193a003c41f009e00cc003821f00660cfc0034033800e0144cf883250066013c05f93cd00ee01542c893970e6a115c2228f570c521b1a028c2f1064a115c22a804f017e105418e803300ee0154003805132220a1c37d809b00c60bac1798f570e5e5fa43cc82d924de3a4c1aa8f032eee07dcc43889d103e038c5bc836316a1051e36484c6809f001c0a3841f009d068e63794e71915051e56c83252b1e0eac3f6820103460f12027c007028e0c9456c958f009e06b400380330356069c0e78077279a015402899110df6018c18e865b034a00fc17993d3042a0b642c9872f327a3a4c2c184451c220d5c8918ab3050620f494641a58d9223ba027c007009e051e4128734809f001c02787cb0f7a17a2027c325006601dc028804f15b2563c186865b063a4f34bce8055000e644496786fb00c6051c12b81a3034a05dc2288457088a095424882f305b264f47498a1f1566448c41ecf0310ce0d7c1b689f91b65196e192803300ee4f340038051066a196a003c415000d16263e38f428943669428542cda4ce4784145913e80a746248e991431192476201ad85b1b3e62aa003c325006601dc16683ab094220f400393c7071a0a1c029805100aa4b3c56c8063083e115422b844534760bc41df8e73078207ac0e787d30f6e1ed429480350e2a0bf41728f57136649bc98b91311c7616245488c8113470c8c6ca453b8ede4afa250c2cd064a00cc03b8051259e2b6425099e101820e341df83c1039e1edc3da841f08aa111438a852904aa124454b91d721c646ec8d591dd01e63bc2250c325006601dc0288055259e2b6417582f327a60b64250828704260a4c20f926f08aa11142638a972a465f0cc9d8e3689430b3419282eb05b20bcc1d5803300ee013c029805115b2563c96c8e772ec606943db841f088a1c542639312859b0b34192803300ee014c02884a10a7620f4003828705ca3d5c17e93d305320c4c4b6917d227246848cf8acb231d14ee1d7961089430bc41664007806606840d38006859b268c20f8325006601dc0298055259e0b344b691991e1e446c86c919d232646442de83cd2d5a228c45487f311f23abc9a1919709924f4c8cf925305320a4c8c791391dda19f49d8849724ba1434250919b032a14ea929c32527a600cc0d18825042a0bfc2c29252859b268c192803300ee014c02883af06260c64ba282cd0f8e38449e9875505ce494c10992dea4a7107c192803300ee014c02a92cf15b2563c0d29253088a124c54b8a1e93470c940198077068a014402989a31f664f4c109829325c31f1c96fc4451e85268e20f8325006601dc02a83452a0e014402982cd075e4b3c56c958f0346268c222933905e60b64913928ca233436c8d191b3101645fa888c7cb0f7a1cc2882c3930375041626184c7020a14fc24b46178b56185c3be864e8a771dc429d4291852239ca311c65130ed187e30f862285a70b4c18d50f1a5da00c40179056a1731dfc3974ffd89f6371a33dc3af0dda185a306c67b0c1939d63f48e749dbb1fa43ca4e4382662a5a559ccb719be2c9c67e80c9156515565ea8beb181215545e34d75a17206448884721a1e246fc8f690e70e42462254cc32f0646360211ec23d1ae5297675c8ef51e112906c298c5e92eb09cc96f46b78dda28aa2d9c5b31ff90c9620f841506490f961f292e718ed0f96197999c864b108472186b7064a1fb439a82f907810c9672186b707ca0c9401b87c70f724d5c1e08ad92846074417b82f905be44c44d9932d21e2445a1f2c40d1c8629048ef907b238e46ec7b9802f0b760f8c45188a525de1fdc01b91df2332508c03b9121008209142f6822313660c0c54c4325806e103472186b71482018c56c92cf284601dc52e805107ca0e3410983c1053e0efc3db81eb039e175c38a8a4f2262441454b8b7b1c762aa4296853f0b1225d45738325159e35d24bad57314ea0c8c6c64589a33e46448ce9193223646541e585a107ba17741028609114622ac42287f30cfa3abc24b919687cb00dc03b9423259e2b642068e430d6e4adc5208063104a08542c489b30b0a0f944ba95072f861edcbb183c105ee0b7c88b90f1187232946548cad1632527c76e50f1848a43c288bc14d21cd43c688c911f21861c8489449759a0e489c17b8f8a87cb26cc8cf906f23224cb489c8f6d05be445c1f28d1b06d2463a35bc6b71482390c21087c733e200dc206806300ee508c02080511f6625b44ba48edaf8a60ba35bc40d0842390c56c92cf006e508c03b8a5d00a223b47aa87350d6e644432d93b105ce3f3c8cc91932236465c176917c91db00dc03b80510082508c9678ad9081a10847218a4100c643c4143821312ea25b4a8383132f964b5c17282e705be180c91388ed23c125d68cf906f233246448ce9193005e16841f185bb11461fcc49e83f909922decbc98e3b0cde179c4ba84fb1be543c602884211c862904412858921e225b4803831305be3e2a878c9b3233e41bc8c88f6d22724cb4674911707ca0b7c1b0918e9d770bdc1729345053d16ce1948323198500d656c80350b66293a721ca4125d20bac17882f305b20a1c87886fb1c86106c7498ebb25c2))) (q (ReplayFast.packedGroup 6 0x53419186ab0ce60b8417e900285c31bac5108f4f0e66314c3f68df11ada18d499282c91c7a0b846ce8367208119ce1918329077638f417e8a211e9e19ca355d8fd2fce077c33986eb0e661fb46eb46739e061fb425b8d7c828b4e6417e81448b23627c8804145828a4e621ddd777061b18d47174145828a009408f8413061a132471586fb1c5e140431a88e711522812186c6fb2eee095c18686350fda40dc920922f0e66628c3738681276e48ca186c257061a18d49149037248248bc17081e5b1461a0c8fa41458bf2047c0a8875331fa5f9c0ef9399023e00947158aa712ae18ac2ec81450dd61ccc3f68e011bae195cc664145821a186c31593b7043e095c0a295a932b25274985852d138636a20a2c257043e388c39f8145324e4c2c0f695c506e2059ca4541459e0607dc2c886571c01047e012815114161bb408f83231af9047e0128a0b0dd65ddc3df86c30bb2054408f99171c3e14b41ce83850722606c78187e5310e226442a8145029609320a2d30b028a36a208fca0b0dce190454540258d923d3c5108151004a047c0f28329064637c47958d8a83cb069460c83e71ca21b2456f8f4f03ca051c261853f08de39143b18df10fda1ccc60a86eb0775009608f80248ae31ac42b886aa823f282c37389951515009636485d90df605441f381a512ca1324375974f0a021ccc47387ed115200941948df51b962fc46f486350cae0dc42998672804b0f9c9b88025023e0f7c87a9030940b40dc92098e1245d25963648f4f144205444b28635140a0ca41918c539bea3cac6c74a0582a2259431a9399034a30740868e3f02562e2c03780a701c652bc4504965834a1b247a78a2112ca0ca40a98323140a2fc47958bd6940b0c8c1f386c90df6281471e904520aa168c1ee8743115240b449982e10d620dc48204a0586460ca42ec8aa70cea24fc40f942b16c22d1c3f6867a92cb06943648965140a40dc607c06f15f928161f385d912ae0eec0868c0f025619d449c882d11422bf24b2c3e70d921bec4b29037248248bc0a598a331c2168c87c8683115247d449982e10d620dc4914496587ce1b244ab81e5077760bc00a937082a30eec50281511d5e13fc6298ad32f261b3c3f183e71dc623bcba788c71752259464f4c53940a13fc1dd81511d5e1f8c5698cad0c6a3b8c4638935324a32121ddc151140a3abc56984ff0776054c0a68c13336632b431a81e520110eee50284ff02a23abc56983bb18271b3c2a581e52fd10eeecd98cad0c6a0eea502ca0502a232945698c130d9e26ca609ca051946054465287dd15a6329c31a83e7084a2c541f58c83162764949ad8fbe940b05446528ad32f2611dc50286cf16261c248ab832702a6053480583910fd6315c08f8c13263a15243cc4b1382a22b4cbc98a050d9e328c1f388ef0a965d3c5d297e9193607b40868167162618ac3cc835d070a0e446328c750e8e2a44ad0889d051a61a2589ca050d9e23bc5d281ed194632943ee84c90776503c2e585c9162a029c22b94db20ca5e448494a0599463294cd98ca70c6a0eec384832702a638f462b8e7720a90eee81b814b21f2079608f937082a336cc0a887350d92050437587370fda1b0c3648c9102a605347e781e518dd05466d98151140a323436484fb14423d3c56f8c950dd6282c0b18cab0fda5d7463b9713341a54e499283bb18ce36dc64e82bf112a05bc9954a058bf228147498a0a940b17640a88db308162c4c27d815320ba1baca838c53192208f43648a0498a707f4a4f8b6f127e207c9b68b9d324e314a0a8cdb302a605340a887350d921b0c0a08ca70dd61cdc3f68fd318ea079699282ef06da0ba480241518be617e42ec8db302a605446518c831626648c7088c75194e0eac3f681e49c23328c641936d10422dba6d9d0130e6a1a8436486c30282323437587370fda36cc6488e1118dd36ce6468ca718ea07dc6d99886a0271764589901309f644246468c950dd642b2884c4fb162641743758a0b215a31f464896df293e31bc4c38b9ea15b282c36488ef0e661fb46d7939905ee463a82ec14118fe1b244778983014e2e82809c5f30bf217646518c830cae032cb6f8c7507561fb4a148ba52abe329c0f2d87307221b0c52a81e50c821e4a589cb15162e07e427d8b11161e1bac36488ef07ce282c399974f15da2c6c3f68b1306e214d431a94c31619392e08f8e4a9ff701bc5964f4389fe2cc2778c52f2bce29d447f81c511d650ea771c3e7084a2c641f58fbf19093abe27f8ca898270eac609940f078607449ef4e938dd605044ca8a529cef12a498e4e378f4e5bc2708d3491b67225c4a492b0932b19044ca463fa5b618fcc884db18a662e02352c6a51c01367e01e939896ff4c7496d84ed09de174c31f4b6f8c6a19d211bd995046e5d5411c813732752d4632c987c911f3fec81d828920250dce5bf888f06e52ace6038dd706c236a2548d887077a5e3c7274a1f9ec20d520d5c1ab1b420da46fd49f9b04e25141a949578b1e4bda433c867262237741b48d9890cf4c441b783611b59013e1cd804e90af36a4a438e2281a33b8ccfb85e701a120f628395068497092c2f3885712ae1c4a3c4cbbd02ca335232dc507322117a632c865717891646bbb98771e050f165b78b7309f64c12192cdb11a02337c1b78bb6861b3c0c1b682579c5e) (q (ReplayFast.packedGroup 6 0x2cc242cc8592725239e91b8d772461223e615987b18691d561b28dc28e870dc41b38be48e4314cc723466b8a6a2e8a330c5a11dce4e022ead17706520cbc6ed45b3865249f22c1c27730891526c4982fe887b608427f81ab8cd606aa1ddc03d318108f66b98329047900869cc86ab0041051e05390708067190476340258776009461b8c35028e00cc582991b11fe231c4b283eb1f7e30b21ddc033028e466480f824923bd051e0198025028e0eec39a86c931ae30bc01f9997084a16cc96d98b6828f00cc01283bb0e6a1fb436481470e6d0eee0198025317e00fc21283eb258e0eec21e854900de40d221ec3eb065e10f22a4c5e7087b33d403781f52aad0f0e3308e48828f1bacc6b4033878600cc0128549007e66242058583087a635c2298146887b541c21e458387564adc3f689c308a61bac0a398d68a9300cc01299b318265dca019d989006600820f2d199203e090c890402180424662019c02500661bec01f8f5926e2662400a81e531ae1b2401298d711da1aac99641e5806617cc2a4840b03c91526cc48033004a5d14205991103a2574421ec5b3273110062978976806717640128d072ee662fcccd8f5926e216a4009860114c61724ad8803287773d0c5964033a58e5dcc21e8aa90a5a00cc6898b2d1ff60eec67840339e8613fc7a88cf4804b009401986fb0a921cd401f901f2332477c12491bb0b3a1da420085bb22420b9cce691c68a9300941e1d19933120082019c03f004a00cc1e19199318200f401043c3a3320f0c17b80218042438a1e1d1e123560a2c147913f20f64dac9b485831f62109439c94192f464ffa019c0251e5e0f0c2ea80330a91175601291212376407c8cc82fb23bd15261e18025233211dccd9940f14764adc2e3896d062a6044172809108ae15221e1c025203e466489091bb23c216842ea83c31eb210048ef43c385ee0f0a2ead1e1233246ac145828f227e41ec3aa93671ce6160c4b689e71f610c6675183188a933f7c2a4888e8b0b61445ce45499d6a38e40a4828921a5130ebcb98508803278c4b143c3a1c641ec8dd91e1051e46ac17c82df23c63bd48c2435996320cb458641518a9a04742634145aae62afa08fc2df231d009608f802506b205441e18a9705f218fcccb896d256e59bc0a243c3804a1d0c01f955305ce00442008433332e0f0a200c11f02a2009417c8a611f9d0f0e2ea842482a3009417c811f06b218fc0a8814582a605340a28eb5051e40120a8c025023e1b3c17c835915ba05421acc2fd004905460a893d3080105460a9814d028a40041459004804b0094355811e804b009439087430e6a047c0a8835913ce5d14172803d152e0c541898215318204743db969303a20f0c5ee911486b300943a1803f05ca00f499293410429009639087430e6a047c0128151140a00fc2a488e715320bfc01f873512da130cb10835933c216121acc5ad15ba63f41ac81cf077d239e39a99e7153115263a18151140a009408f873512da1c8401e8215318215242c2811d1531161647384ff06462f6c6ca863506e23e522a4c5850e6a1e649d996930a9207442788acc940b4b6c3a18965807e1092390c743023e05444b2803f05ee0b7c39049c38b5a3d224b2c743007e0b7c4b28995a5b610924b2d3250e1517562ea939e91cf13fc42ac3231b211d8e75183148e87047ccc486aa8e6747048d1828f20e51ac681390031dea4052355c153029a400a339c135260d10060a9814d08023ad231fc5b126cd165e2ce85a1247916462d3860083cb20f431f411fa73200fc01284ff02a20bf417b82e5007a4dc410a98c10e6a1ac40f2828b051e1d8c08f808d0b22165cba986351c69165e08e8f568b231e64b4985911599047e7fa909b212242140369720804b05440128673023e455c2cb832f02a6053419181451c9e363431a87791ca636ec1c8839731a240122cbd157007e0bf417b82e5007a08542cb832f02a60c8c6c68779264a36ec54b811d18360d9482190390e8640a2186c54b0d9e131a08fd399023e00fc339802502a20bf417286ab0e660c340f2473385ca0bdc17e811d03ca1ac41458763051e3d5c7fa90992122426c39990848ec740448a8914d22a64524399c06d31611ac690e922b205e39b4c5291f08d5700f410a858505ee0bf408f8673004a05443cc8549159a2dfcc5b41e5ab7e40dc91781e524810c3618697528ce700940a8867322ae630401e801327a60cbc0a9814d06463ad46c687791c4e40041449005071e4e72339cd9f31810fb603783bb83ea2b9a1a8c8a90e0a2b8a08fc0250b5218042e3903d26e200f47ac811f02a20d4475a8145065e054c0a68323051e363480282df06290d4601285a90c024dc401e80131eb2047cccd8eb5028a0a3c14683ed21960a0c1bc835085c3394c27e8e3e823f009423b999b02a21d4ccd9940f0b4a28ec2e385c9023e00fc9b88015007a110c77c922727be04cc0ec89d0823f1b3c3be87831ae22a5a012c0250e6a1b0c3648151023e0b841dd86350dd61cdc3f68df106520bf49cc4401a0020a2480242e1804a1cd40a8803f05c20bf40a242e1884a1cd43619a070c9e5c9cc80845308ae630417382f900224c342008719264a1fb4a0c98b7222a20cc5f041459c7a571a08fc0250e6a1b0c3648e2e804b009408f81510ea617e40a2832902a6) (ReplayFast.packedGroup 6 0x2f6e89886232196133c10c8bdb09fe2f5a511d03d08ee288a87ad15707ca2d44bbe8905127619d487a85e7065234d287acc4b065a3102869c24923c91dee121877a97ab07f4bde432197aa302c1908beaa197188c71d964f16f542ee7518a488b9b173427650ad87f613b2579d85715e62d5c1b08b029fbf0d846044b8194222e047ef5099a0f6052c7f950938d021a0c8c1509188061044a834bff96022fd460f895517fd421660f85e91ff62fd2834c44f20b90bb68d2911d23520bb48bf5065a31a476c8a388c923a91fee8f291d923121fec8e9505d846240d612c80069f671dbc5624f618682001a52fca5f0a553d76c04975f22013be616792ba9aa75d4c7fd98069aa343ec0a5903893174ddc80d42b7856e262c15c423188ae08c2311cf5d1aa2354a118c62304620bc4179841d1df1188e311833f0462188c7b085a526f25f8422982f1052a0a6c15c9105066221927b0c33d0c4708c420e862295f33d841ab4623853608c47d987290e4640d4326831d0c8a0bc414a82d920ba18acc0d86fb0bb22a2c50f867d21e22be48328b9917c6219c4ca806f182a188cc2b5065a3664e148d14fb3a06a08c4a0784430b8e4de41a282951f6608444f1505d88a663ca81ac25b046140cec1684c695f33c649c28f4490cb133c432423184620e3457c50318a1210927facafd18320fb45fd4fbd83fa2ffcc288c1e95f3115c57c49f993f2404a244ca230912271c15b4e918a0654e2390c7211ca535eebc18d7a95f31934118831d2cae0cf4198829505e60b64178887315f2114cc798e911fea131c27b84cf17b62c046118c1b00de3ef27fac4cf18153a46326862b16e232b46528c6913762ea257cc45331e619347438af91fea13dc74884c50a0611bc26789f89d23133c7488af69feb131c7fa84ff099e301a7fac4c71fea133c6044ff58bce477a57cd8f31fea2be4262850308de133c809cba5097a2e827fac4c715f3133c5cf40538bce014a4fccaf9261227e460c4af995f212f457e4e91980e5e6c5ea4c0f96162c6c4dd8b1496e313dc5699793084a12fc2748480968b32b46528535175128765a2978316e527e65d38ff5182119de3ee867690231f7c3884231852a08c21dbc0b50176008a118c45704610b4e267901284630a6c1184059a5920162118c2f104620edc27b831d05a5157e0378c4885a7193422999f9099e67dc57b8c0713b62faa02cca230b160162118c2f305e20b64105829b076e13dc18e82312fc6606c3158453099e1c3c8098c0f174908c610583b70a120d141d7821105e20b6414d85ad0c560c741698231045e27e4229864d2fc629ac3f7855f0ca2133c3878811223201bc5cc481195ea3fec57f43c5902258521dbc2f3143a0a6c32682f1076e1bec397856107891c3e801901b202a202c81343c585b20d5487888672366468cb90917e876f0bc450e83b70536193418e8b71030a06ec296820b05b20d145688a9f22320f1454b870f22452dc618e820b05b20d145688a9701a2477a4cacff3203662b48134481a7be120453543b7853619341788a1d076e158622981ba876f0bcc1db448b856e076c0f08e90876f0a6c2d6820b05b208441db8593066a265415c43b7876218ac18e87ef068a1914169822f046216544fc8425273e5ffc245856110ce19441db4a1d85e60bc477c42d3943a0b4a1dbcfdf16e25d6c6eb83b71c552dc66ff8b711baa2554712502f9922322c5878c6f28c62e7a722c9c705750b4e51182b703c20b4c4e34de9842e593a5c0c5350a6639146f48e0d12aa2e0271ec35303b238f2814c659122d404ea738bf3202317a4c3e4acf9c762dec5678675308e4042567cacf1c762dec0658675202324fc805c81f2969401629a8b90a0033a1c3ec87e31ca90ac63dc82b087ab1edc1ea4ffb83ee62ba7fac06f2e2d35965ed8d9506d235927f4c09913fd129e253940e942330245f58af712aa2fe218dca1106353f9e0c890ba9fbf37747198e0712aa2de26bdcd7b0a5e360a710ce21310d3ede7f48c8a9f63329c9948c749f53179c33a4f958bce4d4a7a1c1770a4915f62f3857c8a430044ca94107820e1482795c3a932f13886a2a86749ae300bcb25437383220dca3e5c7bf0f8e1f2c6b84865981630245ea8bc715ee21945cf42db9c420b6c7174d8d9b1a35647ec935089434c9428184a09dff0ca41978dce9dcf3374a228cb291cf425c473922c9dc7301c0538b729d6b5c2410a452b94ca14aa757c18132da0b3c7db4e779cee41a2749cb670a6a2bd273bce771bea0dc45f84e7786da0dac60e4abf83fa2afa723c60b0c12455271fd5a9277e16523c9ca170f2538f6b48835303b629ba479c01511e516ce2f5954884c7353c1318dac86b316cc1ac4d819b020c7c6ed4d6b864e0cb46b545138a2606da71cd7d719d5384618f8bae9b6f33aca738d149b6748ec920876f24711f6e3ed90329b3f453c6fa4d9d86520c8c6b04d8b99ca0c7c6644d77acb62c8a6b9cc3529ce30aa6b6d1b323621dac8d64c9da1d2431c1469056992b406c629c14921b9304e58a8aed163626ec5854be5a0de44e4144918e97472c34b998b1494db29b4b8a4adf961a2bb41b78b1a959b586c7d48fb09533029c531d85f17a20c9c5fa4a059646539c59649e383c23f9a4b2c37106d63bfa4b1cba9064e2e5a476cb23065a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf04cfa83be814306742c240938cae34f2020c09302e213dc31584530822107c204841d0886115c118804104820eec267819c808313dc31580410776133c042d7970b0901062d684f70c560cf4be79803041a097c1df8add3202255c32787b7039e074c301849b013234ec3dd823f0612010400d8be5028a0b5404282ff3142620c05480a10ff61c1c8f48197236508c622b844308a613dc31582870c9a08c414a83c1077e1edc3da87b903d6073c0e998450a520aec1258525033a0f94869902084970844105864d09ee18ac2c282b3099e085c17298a10bae4c62059d85116490216743824b0bd219dc49c893f126a250449d887f12a6241c46593630afa27545fd911317922f5c57e89d303ea1574a3e99c3055a0ea436d8327100e02cc3d980850a2e1c4434185e129c515f60fc856a84973a1c6108c1917fa2f645e585572e8e198c1d386db064e23fc473875f0c3905168a8824b03da271c0a287d716a219645c48fd92ab90516727814517190c26315914f0c5615f40f68e870c9e212c30189cf13f21b6c1938a1d19722cb45178cf12bf61964b278939126a19c42de882d10fe254c2f0871102521574afc815913e60c2250ecb5130a232d24fcccc916a232ba4e7cd11199614d419388e68afb2ef45df9109175906764fc8ff503f21f7c2b587df065e15f457f819d17f9271e70b8e5530a2394a2c2cba50b0a2e9a261cc35098630b2425cd15197e442468c43e5865e1c82159d14d1d0e303c9818f072c9e3124c288c428127024c42598d9007e0eec9e9817109ee18ac229841d099e0f9415985032bc2271c23782d9139e27e660d8fbd1601273ebc789f8938f389c86c919120de405c00680f31fc201bc809914c87cb606c1f2915730a23bfc5ce484b889e212a43cc1d903c23fa2425c211052a41a4322864d050e024c9e985ad02e213dc3158453083a110c068883185ca12844b68525a31e41bc8cd81971ae11286751914881a3606c17f82d3094257842ea80d123391286084869d21f10b4e87a84cf1ae10ace27b84530919024e22b809285630d7c5ef41d785625f9a080d0f3032e065482d4093812605c427b8453083e102420e8443041608342508101063a0bc424641018a161324101825f05fe4c9410b98090242628474589ff0202075c27a852505660f541698878894305c40498453083e102420e8443041a16b428584f705ca0b6412f84a1091a1bde2678a6289431bdc250933d106112362678c0729ce2faa169c2d31dfa35ec75442d3999a298cc198efd1ade2594a4d409387ce140c0b8981b09ee18ac2298409083a082c2d6820d01260c7419982f105b2093caf0884b0c820ac41ea85d70b2a12345349529099e0b4c5f09118909716b4c8089570fde5f9cc7e86f902c63c6475c8f451e12133c4054093841a16b41058443083a107c22983e70a0605c410184f704be085c745884b021a127c1728117143a190415883d5139e089c16589c70576024c01149cf8eb618aca9494c72292273c83791972342685c8c84a1d8b5a606c315990112ae2b74327852321f24c3450e978f17fe2f946704bff97fe2f748bf91a323663a548d74bffb03643f42b588ff26c60cb47734a1da7c22ffc8d6484b8a060bfcaf081092d921a7475782d5045620c61168ea08c3b426c915828922a5092e6ae8b3f1a8235640dcc1f530a105c622b861d22aa142c79691a533c20cc418e820109ee114c20f84092b4606ec96692d302e206e4086884b00c21b4c1ea8217106246a47438a1d00de092c0ae8e2aa35338b49ee900102b94696371861c9097114c204830525a6212c27a45618776158230ec4570c3a0bc42b051839966539c65c461d8c3a3cb422995a33181187622b844f0c39273e8d28ccc8c3b4554285845303760b9499285ad022a4b34ad18f2d099213dc315861d1a7619041588a6927de508c11382290372165420481eb0cfa460c8c8906f234246748c989cf202d460e77e98331ade646cc28987d120a194c32a893b0cea2bec38385e1239a409c8c683cd008e08245394d3bb202255c00b461da2aa142c22981bb05ca4c94796818509ee18ac69d861d23062f948d2cefd306635bc0fe83b930a234b41968d409a773cb48aa850b08a606ec17293250b5a13240c284f70c5664044ab864f15ba38fc98693cb230634ec43cd19722fa468407488789a773bf4c198d6f03fa0ee4c288d3b1a5a348cd128d42a30733346b849cfac164cec4e74f2da0d2678410580bf050e4554285818520d2114c796829505ca4c94227917792da35c28aac4572fc53936875918d01e243ac76191c290974f2c4ab87eb109506e652d81b899c333846788ce512e23442670d4e715d633825ffcbff0e431c8429a85311c99454660f8c1b16020ee45e6514f978233d46898b311a2e07bcc2850f3a1e648940c9908e81ff03fc27a514d990a32a42618ca49c4f4644837918f1d0243623e8c7d11c4d45264f18316a28732941938c56906331545878c8f03ea20c2562c59b1589187630e9529298d44c64188cc329ce33227fdc6571ff544563839456a21319640fc987ca20b33ec663978319fd43ee112974490931c1c424458b8b161bc409a50f9938e28a415d4a4fab2608bc3e38a4e9193465c8c79139232a23248be47cb8f6e1f2a6b8d13920de46848c88d71139d) (q (ReplayFast.packedGroup 6 0x6ec24641af84720cfc02983353202115c229848b0b2606bc25082eb0c560bc456e81bb099e0ae42aa44a185e21f32245c239067e001c18e84f70a12122c7458e6f1e76091c0d1448b84721cac38e805313850c4e65f8bad196226ec65c429596b6539c5b9423985d60bcc020414787960f34940413583c25f2a029c29b00a5034643c991080a7193402940998d66294c348405985da46aa029c0d105fa082c83480070042014c068850709ee082cb2b82fd053a0164229864880a7113c10580d100b23eaca0785ab2c4a1b4417e821105ce0a548348053013204d424599cd0626677c212413585a2162c11c800712da051a04cc053052a03442d580590da21a3c105962505fa0a7417390690c5667bc1df80a903a2162c22984f108860262029c135052a03442d580590da20b441058fab281e589417e829d05ce0a1c229844333f212845cc81ab00a62f8a250c61d2359051ec5b80e918c504d606885ab00b21b44347962520d20efc28581d12fd50166105805881433a1cb27405988a6110c22b83e7096a034435e86c90b560a5417e82110982051c0508a231452391402c92cf084902862218457096a084414a83e708a6034417e84c1028e19142d5906905ce128435e8a6b000e084406882fd05ce0a54c2584b50d9241a431581350b8e0264c0d896d099e180c05040998422026209ac42507fe174421e809912da04d204cc3c1077e1f4c0f581cf03a2074c04c8bdb014112d622b820b01a212b4c2586c9096a13dc834862b0dde606c05046efb0961b2431583bf03d6028626780a08a4b05248724235846a28aa21ec3532d22251209ad199087a463a068c13501a10c2683291b2826b04d428486fb050e1bbc2ff85f307ce29ac82e8295000e4f4c33e83e708a6131c17283090a4a054c4ca46ef826a142439a83e720b904d6834864d026a1bbc39a86f388420082377c13508a6141c530820b27a613dc324c1bb205e133c6038af718062fac0958648826b1bbc39a84130be63d3c229820b14c20a1c01e829527a60b9409a8fcf0a4904d6376813522e2007c72246ef852a0b94229820b27a600f42088a61050e149437798090a42160c7e746ef94c24b4ccc98fce8d6f297c2a9467180de2bca325c3293179187631584430a462e02301d0850c0613f46084619a4da499484f925b1046440a301c5e9315e13f45f645d78bfe1cd20b8c17115f50a5e3eb829685a714241694585848a21220d2c5090349160e19a86b68afb0a2c56545618de642b22a4c7570b05137e1bf9698825f04bc26f43ef879a0fba243c7d9090d145e32b870284d31e9413444ef8fc65602024c031009111c62ac847089370f3453944818dda3c721fece7d302909e613c849a85a715144ee42b389fa4c52125c3a72571075e2838618828b194c32a890c8083115c22781450082001c068802505a6114c12584810b5a0eecc6083fd03ae0cc4008941905722192125c041028a001c22980d1004a0c74315848104960b64159448180820514068800708a6009417897e885a703440a2856081a3115c14a844f0082417422980d107824ea43db82d3007a0b942408f5d152e0aca240c14505a60104003844320ba034417283bf039e0f043da84530a521f4c0e880a9050e18ac25f90330902125c23b82b316e22b3c86582450a490b4e82e8041028a001c01040d180820514325844308a64174322864d050e18ac27780d1007a20c2068c2872fd208440688ad3300e0ca412540d1b0360b4c51180d089df0514325845320ba1914143818531e64b4c1728ec722ed0ff6c608add00261f42189d3790e7108fe64f8531194908c668a8d090a662ef20a3c87909010516227809188a60104048820b028a051c54b833d0b5a65141df83c112ae193cc7e81cf03a21edc30d84f10a524f2c2a44147a356478c8ee876f067a65141df990115ba34040e7849b0152098c89f41458b5a114c105804101225fa481984bf05e24adcc0183bf12ae2b7432798fd0f6e073c0e881d30c3614a424b84f307fa392c22b80988123024422980410c56051418e82d904960c220a2c04108a608fc0488145041a082c3158a9704620b940908f5d264a23cc1ea8147049508c6048804108a608fc0a285ad152e18ac22b824b0dee133c52297a3142219049884145861246ac8f191dd23764664172876f21c60654a2b832d17d502462d68453008208fc10581d7041a40ccbf482e506120bc4315844308ae05141298a6901220c4c8c7919b20de065c11884ff21090c4e3158ccd14c63bf4c198d6f014e5434841870915f5051622b84430b5a114c020823f0416075c81997e905ca0c241788241136605148c8918f233646848ce923f1f6505163158145264a33345318efd306635bc053950d15f50516106862b1a0e38ec5bd83e5284602445348a631dfa0514053858c81230c4c4f3809113c50f96385825e861346ac8f191dd237646142d1876f0d0628d211fc6e3089e115c22981bb05ca0bc4969804111de16b431582b3152e5d4cc03932527be1f9412598331c7e08fc58983eb09e613bc37793ca856746ec83d91ab23c647748c289eb0b461dbc34196fe84975d4cc038d530cae08fe70088e91c0908c65f88c191ff62fea0cec7211836308c2978c16828f298c666983312ca051a0b8c32d1ad105166908d348153) (ReplayFast.packedGroup 6 0x1e4a490c0e515621bda241d7c309062fda412c02304560b523e7c1f707791cae52a8e1e873f0e7c05f98ff05fa28d238ec20b12d91b96c6383e28dbf37f43c84649b316644a28bc19d09fe13b6193871c89ab06ec4ee80ec896f466c86c906f232245f44af91a0878b2094012412d9f7e0fac1f3851681db03b427683c5178212dc19d86ed09aa54fc09644d589da0f145e084b7067613dc2eb86c9176d12de1e28bc1177a12dc5d784d5176638444bb94e70a5a2eec27b84fb0c91135627683c5178217fc5de8bbf096e2f0c3ec81f90aae1fb41a18719177213ec372977d11fe1b7c5d895bd176904b65de81f9177e2bbcbbe890512764b8c47f936312160f142768241096e2f0c3ec89bf137a2eb432c812d33550f165de8bbf09da5d1c485889f09aa2ecc19e83c52fee2eba1e2cbbd09da2efc57797471216227c26a8bb3120a4b8c47f936309fe07e4180894f175a1f3c32c93890b820324cd5806b2c260f140724649976e2ee423f805b07ce158439544ed977a07e425b8bc317261f642768bb30d2e227440f8afb15dd13b65c9864917822bbc0378bb5177a2efc25b8bc30fb207e406586571cc64db453a84f709f6205c5dd8bb9176e231c23f86eb08da0fac276464997262ef43248baf2f362bba324c007096e2f0c5df8b930bce2ef427f832f176e1f64324890312a664845dc850306620092324c4b717862ef40fc864889033d3424047c182561f043ec84ff03f215ac48188db2f02254c25e9717109a2bac735806b0b364bfc07989208f8313fc037832f2f5d12de25b8bc10f822e4c1978bbd0fbe266c0fc856b1206254c5df85e70e261eacc4744b793361f045c98bb7177a03b43f487170a1212dc7978baf02520c8c55681e7177e00943f197ac955b2edc360854b0e6a0bac76e499b8f822e4c5db8bbd01da13fc27d8bc117721fa438b86eb096e058c5d783b11d1608645d647c1976e2ef43e084f709fe13ec5e08bb90bfe266a3e0c7c12f9e2eca3e0cbbd0f82539a407c68301e239e23e0c0ed065a38445e087c11e151f3e96e8bac8f831d243a58a671e211a5e19483bc8cd307dc27e86d9065a59e2328c007203d17362eb81af800e0092076cbbd01da2efc5e08bb70ca21424577880f17720f9c2e686690cce3a6c35a85d90bfe3d3cba796db035e2ab22e6cbbf17822edc2848aef101e2ee43e787c10f8e2eb4bee8b13284214b434b8bbb00b611fc2e64b138fc607e432889bf137a23fc482890b16264d8c971893b0cf204b609695fa81db2ef45df84ff15de646c4828bb525c603b4af14b718fc6514c953480f89f6203a076c4ff03fa2dc49b6802701961f7c2ab8651137e26f4bd2957f11fe02049b188c708da011c474806f176602c440692ef0fe204945bd832701da57ca5bdcb930ca22ebc4bf894f0b822eb25b8d2e3120a5d1a407c1f90fc61944c8d987d11fe241446392e3127619e42cc8b13176a398cabf8fbf2bc601ac0409695101e02c2096c59903f2155c1d480c90b824e2455880e7008a16f4305802700fe17b448c92ef0fe205a4ac4812d10812c4e48292e315f701bc9b68bb4955b1f043dc852d17762ab45db4acf8bae0092553c46f307129ce52a8e1884db182c1364a6b9e9e5f8252fc7e915b6190489a413b840604ea31bc7b920d515fe2cf887510ee21c4494857f128618dc52ec5db0d5129165228ba5194e324c23f86b2948b291429a8531193211fc6504a4597422eac23f866a9483109ca304a358aa206ea517c4130121288e227809093f32e6c5208c7a93e715443cc49d58fbe2752312c4af09661182140c625050127764ee8d0f1ae92776881909f032649b24eac7e31a2d274e72e81752c19274684a8ce8939f0824469c5bb11a5271ebec8ce693872744c808a7689cb139475f49958ede32048f74965a3ce1db48f44945adea0d4a49cccd119d5239e0c890b090f3167c2cc91ec844716f4111477ba4e6495481d91fb244649243bd912c847f08fc5d4486f9e1e29747a248658606313a425c08132852126cd29324906348948fe912f24f2002c93a482385ee1e623fdc74d2f091f4650b8edc8f9b33ecc3d8cde8f4b1f2c27a44a1894240923afd2c30ebe4a5c2cf92948ebf16642cd929885a34c3416847558b3e59023a1c5311f95041e08384608e571ad425f47218b465bfa30bc7bf0f6a185a38ecd8f17ae14cc6c442d185a21652118cbbb04611c2e6f68bf48e0719b4bb846f783ee07d45b046efa38247bc8c5880b21d11b46b628c3a8d6714cc29a8c9a8d2340145c4468fa35a47a48f391870afa450233dc7430eaa308a324c7d90ad518765af8b610a5e2d9a301cc33186a14bc61d45d185d63e2a2c5cf4b30391556661886f19910936037824d319e056a278c1f51e5512d63388b988943403c80c90270afa4052246d24d252e481c8b5857d2529120e00f8483220102460d7834105e60bac048423986da53120d7c2391ec206ba102d1d523d2143c8ed41af847206bc391871b0e52081452a845305d61e52245c5511db908162d286fb00a62a9c4ab8f492e4e186c33d83ad1d163c6410283cb1e8a39bc77b8f250b460114c70802b010e228c45487f1126603ac16a96011e1106be17981ae87ab114c76e41af85d608e424581af3132114c1ea448b85d608e428484f7067e0c7417893d308a6))) (q (ReplayFast.packedGroup 6 0x1ba43b6862f0b3e11443d986830afa1abc86890cf151e251a3d9c2f305e243ac374876d0c5e167c16c90ed219216e6c6e9680800b00142dc46e985e20bac86d462f85e20bac31790da8cc31abca0295fc8c5f0a1c374803f05e60bc4875876d051e0b6486b905721ba08243418f5921ce18bc00390028c5f00ac3178ac721ca112c33090e08dd30bcc17890eb0eda0a3c3d9828705d60b64120824f04b6083c12c90d72006439c82b90c304121a0c04685bd1eae0ff43e290dd08b63824abd82bd02ea1ba23e2c02b0c5e36123d9c2eb05e21e5686d828b218d18be1e5859f0c5e57f445188a9121a24cc52e46618c1219823bdd009205a415440590448def528446e97808d8b5d1c481895309fe1f7cbc186db337256ca34bc659055d1a3e3ee898c8cf7405c8c8919304ce4672306c3410e690f461058b9882770f4409d45fd83ee1a5a140c281291d0f1617983c48b6707e437b4147879e051a2c6c1ff17a904be09795de890f155c24345898eb62d52277c1fd09dd153e9a48a908a7713dc72141e383c61832238c7d908e106060c0875930890e2e28c86c52bad06f63a7854f071606f2276c6c1322d1396213947e897f0e9c3ea86db0f6512d62fe8cf8820304048799097032243da259c25f004912360768d010a6a33ea244c0e7104229e21f7c1fd295a2482188caf3304229d45f140df8fca037a166c69503ce0092103c0472c72582a074c4ed0339034e39f852f1fb5022e0ed81d30369022699283112e89017634984e480af12e4c7240398a6a36c200dc0390036015c479805d02421424044801b00ae552404780d300720174c5088f3024212bc7f784b300f20b9417b808b1eae0d4c17882fd008263d420e840901d20b34926927b24ae456c81f925f23fe49a4723820700560fba166c48d25860f7445188af096a122416691f8896b457c9359263134249e2246d2512486491c92791f7248a273c92540e981d2123425f8209096a14ec8b0916522d2458c469916c8a770d242be8f71252112d68b7929325320d243b88db8891b4b0c1ee84b511460b3445788cf091a45d48bc972322e512361a4848d255e4aac1458a16891b0814b1640e9891a4b0c1ee80e9114622a445789330a7645ec95692b52c5914ee3418b810eda14ea074c0e9231912fe8c691f3240a1c1c0ce42cd87ba22a44998683059a1aba25ac3dd114e24a48c684892422452c906828b0eda4c3a244c3dd115224cc340989b059b0b145d6413b84125952074d20f2056485c90d86810b19022620f805d8036015caa4808f0072022c7ab82e505e20bdc17e809b0b121f1402e941f04a23d4cb9d845506a60104c7a808907821ed42948831136619ea044c9b304c606ac68d8dc329ea357a02ec5890f2a006c17e8455097e0bc402b82f705ca1f141079549011200e40458f5701a6117c07484b5040616cc02e842504a6122202ec05d09d204ec9ff831481d3006c178805705ee0bf417287c5041e1e54aa4808f0072022c7ab835308aa115c43988c90bee102c53b82630f321a3c2508db901d2054c166877a91930bc417287950036015c3e2887304bd19ee0ce867b197a344c68b8fd1166120c6736819d106121ce12984251eca0f923e2d3a500491ef61df976107811e561f385898036015c0d8d8092a91069eb198f7c834311543cc40578342006c17282f700ae1ba472e82f103620bf422b993d023a4ea41318dad1bba34041af81a684c735b44ca8964834f098c89d40578036069c22f81a1022a0b9417b803900ae02dc011405780ae5feccc88a68896b0bc4054401b8416006a21ed1ad230e0d248a0401b85e2084c172801b05260a7401c8445017216221aad03d33361d8a168d2131751006e17282f1000e0bf4149829d0532026c00d99e12cae4adc43980a905a20c241aa832f06462d2c6b2940886ab258c8a1853506aa32a458c8fd118950d561938f67187a3f4462c4309861231741938cac86130cbc4d142d1a31e46848cf80e90eda31ac5ab8d671b7a5e6c6e1401b817e0b9410982f105fa0a4c14e8299050e006cc77844b313e0c241aa82d1231d0d56109829d05fa0a6414982f105ca02fc00d8a7312d9006e00d823d231e4684168d139233e15f48be401b800e00e404d84b5087a0b441aa801b1c7a37f44b694110f2912d614384b50896627c464896d1f9e12bc39a8a6b144218a4529869f151512d600384a10d1e320425a91b08f2b40648c791af236609243838ca918f22c64cde8c848b1316248b8458d80562b1a22fc2f70b1a026c22893b92cd259847848f131dee15f422f8f408b1b026c22893b905fa59a417b87bd0f8a1e541d683b11e8a3c2479a8ef71e261dbc1a4857d1b7a2d5c6e0858d1a552ec674583ad075e0eac7848f13060662e46284bafa7c23c4a5d6cdb3245648943b5922897431db45624b93832a504a412cb732a3e2d6a0bfc18102fe20925c0c5a30d5d2dee2818424962710748d548e791ce442a57dc58b31cd2ba632b8ae892df542c4b74aef8d021ab2539c6c314e63992556c76d222929f6b4a92ff2d42671cb0549a9866a664a4bac213042209c44d48974942f18ac3b8879919b526fe3a08369290926f6040964929f253824cdc4f7306e2a5a4afd4672711014653e80508f27082c0034621942e3d8a2fdca290c4117d63f485f50bf6) (q (ReplayFast.packedGroup 6 0xb6c16c82eb23ee1a0c00280f1041240d481c859b088249141e786090102552c895824f0636253442396270b764924204924283c710fc22681e283cf288c00282eb06ea2204175800514460dd4178844d11cd02ae16d90351446001417582d905e60bc405583e70622100c21f844d0f3206ec25090bd209e486495492a3005a082407881e689431db4606431185d611348d640ab85b6041481a8a23000a0bac16c82f305e21d7c0988311207247dc927924d249642746a8820901e21a0c92484410812491472d92430c1202042dd80ab108d0c4600290350262288c17981050ebe0b6c16c8311211242c43b6880e8623001481a813105b6041451182d905e60bc418892950ef64a44904820901e2110494483cf010202ac4a69627251e102494280472cc50c4600282db09420a3c51182f3020a1d7c81a81310eda0b642c084412406082407883108b03203c90244a1851e182404092fd29f2663a16dc2f305b612848e140778a5a1dc43cc8461037601dc21384f71606308460e8c010cda19bcabf44a185e60bac8d982f3000a0b648c680f109423a0484144a185e60b6c8e1845514460bcc08282db0ebe47a400282d905e6463407882eb172646ca1efc24f25b50b6e51182f307be0b6c22890c085b70bac51182f307be49fc00282db00520b648c680f104120644201843f254a4abc0f3c3cd03cd0f7e00282f307be1284228844d1041128622882eb05e60f7c00290a50326113493c43df800a0b6c01482d905e64634078820905d60f7c22890a5080610fc92c92631cb6079e02381e687bf0f7c179844d23d10f7e22882eb14460bcc29687990ee20f9c17881bb18190b6e16c82f3231a041481a8a23000a0bac178904320aa0b6c82383e708a211343cc8ff720a206ec3b88c0c85b7414c2cc80f1282a22b440a8b9320a211542208fff05b64124147808129c109b61458349010e09b21bac375032a064485e4375a146064c93b4373841259ec1b29336863703c4104887b001e5b1c023830125b6490a188d1b7203641cc1e780810c126634055c815001e019405542db8322420a142d20103224232141c5b72bf1096ec86880f0052406a126c193032a04c484e90a52146369c84341e39446001416c82f3049a064441081e3216a42f4845859b079e182410486830afe1abcb81894706ca597a126c2eb2359085610a81950326428210acfe724e9078e0c88214826300b409841058816096c51182eb05b20bcc178810503c60cfc20e85a90c02171c9b49367050e02e401d97c308a211543cc84c70499078e12d85a9020a4d9c05f9369206a288c00282eb05b20bcc17882830e5a1cac50f845108aa131c43381e285070b6412d85a9020a00ec9b380b90c0240f42e3831b06890936937826305b504162098104842b42f43b690be83cf0204b314131805200c47fc410582621cb419f86fb020a096c81a8a23000a0bac16c82f305e21cac57c81e303ce219c5ee8b9915e6131c14186710a5a031418841e7830a1bbc3878e4d33d24dda098c24d04b616a4ccd90351446001417582d905e60bc4098841d042a0844143841d076640f423b999b31a60a1457080eb21e2079c4c581e307be3b0c45384cf03220da449484412102592483b4285850a01e4141d0f11316078c1ef88ad102a663c84c4215842a004c1418f8b0942052c937430fb386256cbba413184b616a481e999b1446001417582d905e60bc41a28eef1f3a04c423b841d305e2a5c9d88ae4849b096c2d4903d312e1804ccd810505d60b641a983730b0209341878eee86e7096c16c82eb0b5218042e3903d04225a4418d824d9446096c17582d9020a40d400282f305e20d141d983570f6a0d4c2d48601207a625c20e824d34061602126c347050e079e878898b07be22b444881e306e60dd4a76908083c740640a591aa820b07740ed81d9039e096c2ec8a2305e60bc418e81e7067e1cb438d872903c613cc30f858f020a09320f3c1dd03b607640e785a904b6288c00282eb05e60bc423b8601083a4f7c0828ebf152e2b920f1c1dd03b216a412d90351446001417982f1063a1bec19f872d0e52078c41881e7151607742ec8c150ea20254126c5b308c214b412689770d4a38aa126c5b318de374c5ad8f0302560932352c9770d4920c62d485c50b2a19f44c59895204e052c8f14821832a064485f42f58eda167c17a47fd8b4603c4341968c8e431c84af247c583223c4a3d9c59d2d7518be2cd862e8dd31674341862f8ede1982002ca23000a0bc487440058f660bcc17890eb0dd21db431780050afb167c357940507c100163d9862f0afa001417982f121d6167c220906128b2316a3d9c57d087e0bc486e407783761e6403b84c7181918be17982f121d60b64341857d0c5e10fc876462f8af218bc17982f121d6167c374876d05b2001434190592c1e18f22bec2f305e243ac374876d0c5e15f434187c521d618242cf87b28f8b0bc4870457d85e20b6486b400588aa111417982f121d61ba43b6862f0b3e18ac17582d90f3215f4149808d147e1f142ba85790c1243bc8868451220e1abc563800512851f1617982f121d61ba43b6862f0b3e0b6431e892d11561f1434187fd08a243b23fec2f305e243ac2cf83dc8f8b18bc17982f121d6167c374876d0f6718f43fe892a8afb111417982f121d6) (ReplayFast.packedGroup 6 0x237a082c1ad05fa04120d6c1ad1d15041675c81052ccd06b60058f44820b037c20c814d1e5d037e74583ad03aa07741d783ab035a001478781b327723a5c784845f2cd20c0c75c8ef701be11647a282f91e260d246b0820b19823e141b5836d179e359c3c581b681bf085403181b31d2e59a477b8e8b000a3c3c9dc8f09060606b412283af07620eac0828c51187a2c241a482a301be316210ac1b31d2e117c12d41b3849a3d1417e8e8b000a3c3c1268f4505ce085404d81ad048a07540ee82f903660a0c10e424d9e3200bc0028f0f035a167474596d10b0908560028f0f035a3a2c14382151e8a093400582e51e11085604d80051e1e3a2c1d681d503ba0ebc1d582e705f20bf478481b31e2608541818bd106be2f3a126ceb90136001478781ad0bb23a2c1d681d503ba0eac7a291110e0e116478482df03662eba10ec09b03aa077410e41e78db620420d6c1e7035a3c6474583ad03aa07741d783b11e763c4c77b96471e4a0934a63961b04fe09f47a08e970b1e007c14782d51e1209b41818f0f05e20872136c28f075a0ebc1d58cc119860d841b189bc849b0ec41d696471e4a3c4c78c8e8b050e093422f8e97005e020413681850162203440a8871115e24bc17280051dae3c247878f4106061824ca192fd328e14347a295ff1e5109b612682f1049a3c3c136875305ca0a0e1058bb084db3c3c126800704820b9412e8bb0849b093412dc0052cce3c3a126c25d000d079e0f3824d1e763d040298eb9000a3c3ca0f9664849b06b40f382e508be3a2c1d683af1e263a5c7848f41000a0a241a48f0f0606014c66041e784c206b431581e708be3e2c17e82e51e263d145658f08843b06cc07682158f8a3ae20f3c005035a3ae47898f0f03ce3c24b1193b905ce3ca4b4e8f4483cf09843158f131f0a3c642d08e8b075a0ebc1a4830301e233041618b93053e21d479a92eb089609b479241e38a1a3ada0d6c2f705be3c6417c800510dd041674583ad075e091443240eb8b9619ca055c70704925a52041c261053d01ee2d1968e80ef28140378d728087167c34180290e424c84c4a87670eba228c02188a4809700c41e5868301e215f41f094130ece1d7445188a903da061c43889332d8e5c0cb00812929921b6c444888b110e21fc0e68923061601ec302821c809316845c94005800a01dc16d80490106041451182f325865054454893305b20c7417590350096229c49482f5051e02ac8c3845520d902ae3b69457006250544548933170219fc453892905ea0a2c456882933aa23e444881950a7a23a4ba3834f06ed020e18e82eb000a40d408282db00ee288c17992c30092012c16c917e809750544548933115a20a445188af10e2229401886830ffa2b1c0258f83329e11047bd404b8d062e043ae96010faa21c4b6386db0252202c0f6970302ca1ff41e58043207e589c025815b069a20ac1418eec8087202c0f688712e060594b63868301e2082401883cb0296012c1a6860b121a010c18785b71389010e02180830fe1012e36d83a7025203c4104803107962224445888710fe254c0e689231cae5dd406785b70cda181415386648093041451182f300ee4b0c0029415115224cc451887105b600c41ed83cb206a0bac16c80ab1f1248047c3904101e2202c34197032c0207b409e818517021f54075824d00923d5c8ae404985e60b641758005144640d403b83db05b602ac900880b079600c408292c3282a228c7c48f87208203c4438970303da04f445489330d062e04b0087d501d6093445688cf2d8e49ecb13804b009222bcb16844524c103ae0b295f7291a68244b4998500860732025c80b2c7e5a1429995832a02259c0258fd48157041451182f300ee4b0c0029415115224cc4568829114621c416d903505d60b643fe921b205a02ac0ca828508aa4862055d415115224cc4568829114621c43fe87f300623b0c0a5931f01d6485490880ab243212640d681e3312a1bec28584c909c2582c90541e3893219f435193752762141c60541ad8cc219f49ba84950a8a3032055cec301d61dbc317990f0cfa14340f1849680ef0b6c08290351446001417582d905e602ac03b81ad0ebe493c82292090ede065410a41ad85d6288c17980ab0a5a1e6416d800505e20f9c0f3876f03590856014880e83cf1144002807705d6288c81a904100520b6490080f1020a49ec16d80ab0a5a0dd408988271296589c208927080ef0bac51182f3015614b43cc82db000a40d4178876b00ee0f9c0f38451037630340c98ff70296104484f41e787ce0b6c3b582eb14460bcc2968799000a0bc40d6c195181a04c622881ba80ef0b6c055876b0b3e0014082903514460bac16c82f305e206b41268131101e481c8fb80772111078e2818494835b0b640029035020a0b6c055859f05d606b40ca876b04b646020d6c76b0b3e493481c91f700520824341880f18b6052c0c28943249211142048f572486051c7239628815702ac22891bd08aa02ae082800505d602ac0d6821503c6113492641e3800a0bac08282150322113485741ad815640d400282eb05e2078c0d68411089a27740a58ff6835b0b6c0f3876d000a06442cd82d905e206b4844820901e21a0c22090a9079e18241b9857f0b7a16ecb639067214e0c041ef41e38156079c81a800505d6078c098924b213a)))) (q (q (ReplayFast.packedGroup 6 0x14dc2ba43b58aba156c7dc8e8d008e0fd445a88b311f222fcb518537076915d67d684471f690ed6226843f1f89063e0c7841d0769063e7a3859f0c0a0a1c2ae855b0c223e9401785cb2702063c7dc88a3114e3f1c3f9892907e615d44bc85d28c23134478d46058c0a18442088f1a8c2318142db8f470c223f747d3840308263eec7f5962f0b361c143f989192d2a090401f46118c0a15742ad86110c2e3c6c20984151f723a3402383f5116622fcb51843f1f8d185e201840b1f491846302861108063c6a308cf470c0a3cc4382855d0ab6155c3088f8f0a02238c45796a3087e3eb2308cf310e0a156c2ab962f15c622d2302c60509a3172c7a3802f0b6e18442688fba8c23168c0c7802f2702228c45487f311f258bc7d684410a6e3ed2302c5cb005e16dc302841d083e3ee47f58e8d27024cec0df460587b60ed22f5c1bf1d1d0ed62ae85590aae38341da99508b973d1c2d1818f005e16dc20584092bca172c4548feb1f8e23e429b85d388823f8a2e5cf470b46063c01785b72bca0d444548fdd1f8223e429b84411fad16de029862b0f5e15742ac81cb0f42155c22184531c1a383cca88b6b19e255745fd8f430b1f11fc70043518ab6155c1a8457f8ab2155c74188c11d1113962d195e5270a22942bb891a89a3579499d962e86a30d44af243b5ae9e38020dfc55d0ab665220cccadb08e504be1da81bf1a5e04bc1948c450bfe06621dac1bf1a5e352c3f2812f063e347c59c81f503323c446a784d1196e0db44bd8635076a225cc5986a11c6d134609781bf1a5e0ca42c743b5833204bc0df8d2f063a1cd427b987b1a9106fe097831d256e06643f6812f063a50a46a7831d03322f1c1da8c450646347c3bc8d251a9215fc41d838d057e06fa1dacbc71a9e352c6a481991672527c9f38cb6825f35240cc83b51a5e1fb459c81f509ca13dc2838d45025616dc2b2941d1206240441688db10fe20d4a40806f188a13445e3810f306a32dc053945b1a4a04bc3bc8d1e8b6f13dc0cc85d3178e35140958b39270e353cbd7806f0e8a3112272cd4903320ed469784e50b6e2f1c69c8d4b0b96195c59c80cb1a92155c1da8d2f03ea066437d8a4b149a15a47a88a752896509447f8905121617642dd859900de01ac03288c725c666b42f694612bc6347c48c80812a56670a2e9c1990b9714d42458d4e8b6f0ed46979927033113963f18d4a89a31d140cc448b867e4ada224c46f30c10ed66a483b509a235121dacb391a9207d424583b5113a232c40f8907112a0664375850713ae547c69c852d0fce155c1d18b3903ea066406595e326da24c40a18c45100617fc2248341031a353c9cb8bc70a5e352c6a384e528c1134627d94e689170d740cc84d1196e0db41b5835f1a9e2f1c69286c30e9e122a268cd491a961f94268889b127622744838b3903325084296805331e2353c3b899251a7113462688d4a8b03102c13e41999672352c0cc8d2f1a9a0cb46a48ad513b506666a58d4d03321604197858f841631122c0cd4916722b54c8d89051276240c4a98d4d0b0231142f3868f0f561c4a2c0cd4915aa0cf42c041999a96352459c8ad53236241449d92e31202252441a8d4d196e163c1938d1f0ef234940cc8bc7270e353c5b783670e821c1c3ba419983ea029c0b2836501c605240cc458f996e352c6a48b3915aa646c48292e30b1e2f1c05395e31a71163e65b8d4b1a922ce456a991b120a24ec48189531a9a292c526838f270e353c31a8b6f1f863ea42f087ab188a204419e86a10d4601040a292351146104420f922f2bfa40da2c0d19908221074204850b083e099e8c8919d2326132413390168aff352c59c8cb733c2527c5e344e18bb209f225dc31f198d0ac61d998a906d60ac2253c38129c9128631a944a892b333422fca993065035e11480d688bb1934c77445b82ca0d2a0f8c0ed03e207bc5914449868211ca06fd0eb0e0e439a02ec0df00b9106e06f84a687bf037c79943b181be3d221d7c0df0c2d0eb606f878083d3037c0f443ab81be18e21bbc0df0d290dd606f861086e7037c2f541df81be077a0b1c0df02c50d860b38742869f563423f98c8869305d4cb7431b9dd6571471485351c450c4615f86a1061f043412d43018a6a07cca6a935f033d035e06b92f485eb2f7417a42ff83ee301217ac0ed219a24e211ac5d304690bae812814921d10b3606f82cc85b707b4bbd42d5900e10b415f86a104b50b0e35d86cd0b290a8e2ff8718850b14d425d428390be580213fc5050dd65632098c1310a5a09fc17c901884ff18ac1ae828b051e18dc3cb94fb201e3fcc3a78acc82631e0c3c287872042406417e90030262406c99382e7172603c480a413184fe1e14810878720320bf480181950f06409409880ed051e11447f9427f8f0a40843c3901905fa400c0ca87e9073e1b3c13f8411203d09fe60584ff180d09f6120800704db09f413682490486449213ed00d20460914136c005316d096e00282fe849b094c81e421d8a0a236210ac3a92051076e137835303b625ba0eec2531eb107566b58d808367032455841ad8e0e43aa082c3cf01021fe206fc0df000a3c3a06fc1051e76037c20d84171cde054c7974105820a3c2417381051e120b9475c96231e523a2c2de80df1e8a166c3838aef1296209c16f8f132d2e3a5c22d844908ba) (q (ReplayFast.packedGroup 6 0x8e229bd41f0049148e18f8c4e8a035de453c44f19a2261ec67344d191b21a4c09944bf987230d427f8d7288fb082c17c84d480132cc458f8009165900e63d18039170a14c45c5441b886e148a0aec1fd0fbe01bc27f832f311e56bc0ae87b1038e070cac841cba5ca646a0e0c77d0f06106a05bc0b7073e072c17e863f038102de0e580b70f161e3417e8457037502de0e586cf016d0856c4284fb09fe3792000c001042910c600084be80870004021404b8002012a217c00109e110b6000870287eb00049ed43f38002670a1e9c00113890ed600095f886bf0004a7e43498002550a199c001107d0bfe0008842839b00040e642dd8002200a16ac00110810a8e000891684cf000448941dd8f0e1dfc0b140c3884e026c55440bd8546635a05bc551073a53ec16e80c306664cf405b839f066615441ce94fb30220b54a9f960d03961b34d138a490e9618a404780bd0f75030e0e586c3073e030cbb99387199a337ca738cfa826343648c8886122f9030e0e580c30e9e0d22061c0050aa20e74a7d81cb01860bf41739a27062d030e00282dd03961b0c1ce8551270e16cc1cf80c3026207548c74131a9f61a841af81dd152e07547c8919f2336023417e803b13fe436438a814b026107760ee94e711d261620eecdbb2cee358a061c00505fe0b740e586c3073a15441cf9387300e077410b80c31f22023417e8e092af5030e04d8efd1ade60cc1dc87e307de030cbce8d1c83bb1b0cc03809b1686077477e8d6f0fc60fbc0658c8883bb1b0c8cc911b03ba0944285840904cd0bfe22882dd8aa220cc0e542d5873a567a00bc5ad002d072e0e582d5073a56140cc804085ab0e744f9839d0b4a01042f985510fa1072e511958483830e7451a40b7816e417a0dfc3411cc9063e02d87ca801313fc0fc8009031e240cc6f852d037e2ccc9c380ed0a622c9c595874d150906fec6f852d1c9214bc59380ed1656064e0bb8e0a831f002436d832702521f7c27f882d10fe254cadb830b2eea66e403182170bb23c8c58240098db60c9c09487df09fe07e45918009031e20b443f895305fe0564403830b085a5dd4cdc804500521a0c2cd86af2eda252a0c7cb2309fe240c4eb4009864e13fcbc58b2701da04740048b2b0a5e5cd49fb835d120621fc4a982d480130c9c27f978b01da2c9c0bb8543031e149ca03800908de2ca478293f6831f1d6459083632e6d002627f978b01da150c0bb8527280e11bc5948ee52bae1dbcc2e88e080071274b2e4001831e002400180011ed214040a48ed08003063c00480010a02102476481491ebd063e0018f310002107c2048e7e80130bcc0c74003800600240a58e708013064c004850103810026caa83d300021404764840d0a020004764800908163b62004c5011cce3b3c00481531d8100260c795fd1146233c23e82dd1d79000e000840d1e4100060008f3d2c5e14dc00083b51f4a155cb174001876a000426888bd1162072a000c193088a16dc00087f31146002445988bf0aba1564001856f085d0026b838fc88003064c222855d0ab2156c0df83f507e60024000856d07c6228c457843108423a0a2abc8b3117e13460c98457088a13447d3453791661fcc45f88a30a6e16dc2ba994f0aad15d60c782fd1db5155e0c7855705fa3b322abc445032514de2ae8559282a15bc2d0842f0b6e064c2228fc8876b11440c941cbac5e14dc7d241c188a23b120c9c5590aae1574706855d0aae064c29f8e0083276544280819307b615742ab83d31c02140c26041b5875e5f9c1d5966e83273a64280857532a2064c762818f0d421eb42ae85590382072c3d085571c1a05dc5b58547037606d41ae82011b964b0444e881f01ce052c0a48f9b2d12657a0c9cec50aba155c5fd818f0d4206443d487a1032615742ab8f9f1eea1e3c709877712d6227c2298fa7076a5364678838d1b9515d6280844d0aea063c17c81ba8aff1c7cb1545759d3211342ba857f03263cda2bfc55d0aae2fea2bac575087e3b34ca688bd116206fc2018ec88aeb15d420a8e668aeb113421f84150afd14de0df84211cf5140617e818e88fb1a3407e847c86a316741f1418f86a2063c2db85011d623d1c226843f1d5a23d4752450188a20d42268d94f1f250d46268850106a200ac2e5801b09a214041a8802b0b963d1c29b814b0ba6163c22284090ae9163e2db8f471f6a163c7dd45378b6e3d1c76a858f1db51406268818f0b6e14047a3435189a2063c2db8f4706a2140674f8fa71f3e23d42228f9286a3181426883510a02006c76a45018b6e13447f280310a0217aa1a8c5b71e8e14dc018858f1d1e18447a380310b1e16dc1a886168a6f14dc3024617883e3f7229bc5b70a6e006c76d461188423faa29bcf470b4614da302cf470b4613440c785b71d623ab429bc97d0a6d17ae2228fc48b1f168c2c745d3837e4cec99045cb9e8e168c0c785b71d623ab42c7c6e50a6d15d62db8fdd1da23f040188501ae16653a268c18f08aa3a621e9c55d0aae163cca843b58c6a029c5c3418f8b6e063c1da8fa7005e172c7dd83d31fba10742688fea87a716dc7a383512bca3fac45184210fe617aa1dac5b71e8e156c2018413082a3eec7f58e8f0b360f4c0028f6e831f3d1c2ae855b0aae063c20184130822105479883b50e0a140447188e50fe622bc47b962f2d46) (ReplayFast.packedGroup 6 0x24149718139186e0cbc03795692b5d04e668881931a2e23a4673833d1a22064c68b88e919ce2cbc09c8185072e3464166868f19f90b3668881931a2e23a4673974711fe4d8c1938ccb21f632ec67999b72889064e0c985ff000e064c2ff81391a221bac28382cd0d7e0092166c2cd0bfe30dc2fc8ce7065225dc61b8ce706522cbc0378007016e405c68c83b10e46513a166c5ff0f6a1ee400382cc832733f437585072c6e1bac28399811a32344409c87b50fda501c6738d0b0a5e25dc18e8f54827303b40c98d190a32339c09c8ccb063e0a14688413983263464076851919ce536444e88930272167468b8cfd0a0a09fc224459d83263464076851919ce536444e8907134e3442224d31d0892342a28cc1931a3203b468887d919fa146468b92c7134e240c416887f12a61674198833d199630dcae186db337268122cec1931a3234440768cfd0a32345c4d388ff110a240c4a9887f105a4b1c3ec859d1996570cbba86db340a085c2ec80633372097c61b459d8d4a4c9228cc6eb0d921fb419f89f6832703b40c985190916339a28cc6c30fd2344467e859d0cc2342c18e853112ed064e6888d17032603b2233c32705b5064e67e86cb1996119c47f890b11d6227cc898ce70ef2064c66b8d0b02ca1d1c2988aa70a31119e27f84671d22342a365c503064e13fc363c00523311afe1a1833903d230da352c2bf059257ac66b46958bfe3d52347d74d0f825ce48cc403599ce00d44e3868f2f0e0c7c665468f83b20cb418f8d1713b2332a32fc5ad07610c165298736836f08040bb8305003606da2cec5050b391366a6c976528f5124e2e095330559081e06582dd0926195c7df867926da136410344938d02167c52193330cbe249413388cf0dc211e21e1c5350786029c0cf4179a762124c0bc467f9a0e120cbb946738b6628144e8918301922484971890511365e94b3a8ce48ce307fc0fe8b648c871f9c91045fd996232fc1b18cb28a9f46fc86e91c3223e11648c04095812a251204cc7e901311506193935882bb179c0ae44d38022293a254c7dd1f2902ae2cd80aa849b16a4126405d893a0172216c7e50bf90ede17b82f921d5081e1e68206871329147db43678cde10b211fc3b30a9d08be0fe8ef083c3001411741dd8fd21b7a02ec1e100b904b6c41906e810732940418ca881b32afca6a81c515562402041c12d195a03645d4808306e230e2041c0d9175204b46568b4503ba31a411f8ca916321d040b2836928d650dc04d862b30a60e34041423f825a036433941dd81b204b4339837b140e282406c812d168a0a1c0ee8c4b163219c465441dd825a0364a668672825b0d9c63c812d03ba30e406c8389076e50f411f897704de27244b643b7825a077461c8ca916320e2406c8ba91412281c625881d28421934296823f0f3e57bc3cc8c8f088a12a42674367963204b40ee8c3907121d3c6548a09140e5334625881d284214b4c1d435fb022272437a86f10c8507760968ca901b22ea40ee852d047e1e7c2138c851632029ca30830ba88e578a0eec12d195203645d48b19293629fc1ae8c79191e1b3c185412d825a323a0c7c005336904b606c8ba918d2013c61c8365031e31e40968b18831f31a458c8c85195203645d4804f187252ac62580a70fd6152c1b3823f0e9a51bc0b283a503e6032ca8695e306be18ac40b92e310ba1e4446389050d963efcc8d81dd09a6063c64b436781b22ea461c83651952526c58c412db0f651c427b889d1136232c654812d1909064e3a6854115090366654819318f2036461c80b7195a0db431a8ae91909064e654867f163207f406c8c390326026c14b8c8483272c641b3852d0a5e323c0c98c9e86cf080406c8c39266a0d741b39403275231a43da89b081b32c640ed8c79016e0edc62580d92a3e14b405f84a1191d0ede0ed8c7903fe32a405b8cad0e0251d41ae80bf2fc6323a0edc00533dd03661ae99fd03b6533c16780d9076e294233fc0b7195919ce6568c7917523294a318b1889430e64c25437186e207cc29a863509421e9ca42459d8dd629ea1a8c59d06a119c640e94208ccf467c80b9191232a1824ba145239b3a148c62f46658e2e152c27640998d7e0262330c5051569192e7b08f5280ab1bac28397c300aa008a0b1c7e915b6058a31cc7e915b62ae2317d2db14625d5230fc39904b5185e8ca9643227101f603e88cc8b6f16dc486461197ca0be47b68be505ee184422782df096d18462298f6c8beb113421241bf8d8617d40df46058fc21f7467345eb8e6a0102158c2b13151174e38384e485ff0bfc43582ac8b9f0cb472c4351ad6e54b41a845cb89de646a117c22f12e900de01b99dc8b6f1b5439e86a30faa099c4a8458fa2fa4684b9291908aeb5dbc65e456fa00215aa158c2b11fe115b66d796b8891307f4244451186de25821bbcfed2d410c2e02084de85770b74288426d870a398210cc2190b821eac18541e983d20cfc1208007004a0904003841d04d907a61208f970482001c19f80252ba2074ccdd83790fda15b415d837705f237f40f4801100323ad21bbd93706ee0064ac3456d8482001c19f80250fda1f1c2e786670d8e1074398455d99ea0cb466e4089ae8a08b4044455ba3de1c1c8f5455987320a7a2abc32f065a31ea2a8c64b1fa50c5611683148667548419942398c6a))) (q (ReplayFast.packedGroup 6 0x119c06a8c0916ea2b046bf83051bb20cc43bc8dab06d205943a082b31c3a4c9415f834b1116241c07742b382ca0e94197806f0faa07bc36c812b09fa5d04b86978d05660aec41585df0bca1a8c06380cb110a0ed424d860f299106fe18781d708ce0c146ec81bf1afe075c2338e310d8a38aa0dfc391066206fa187c35f1bb20cfc187835f1bb238ac5ba80d518120364b2b8cfc86bf075c1828466861f4adc71941d783ae0d041af8e3301aa30245ba820b006a029c715830f1bb20d8471281d70d8617fc31c8472861f0c3c1afce2b01aa30245ba820b01b200d20ebc20b03ae0354604803516ea036471541d79c665f3c0eb8dd8861f5f3c71940ef934e38aa06ace2b01aa6784c938e3101de1b8c23340ef8d8a0cc46bf40d59bb20c1423380b71c6637645ba81d706820354bbb94e701de13a467e42ef8192545216dce3116ea2b045618e2b2ea60f0c4d38dab12061de41bc882d1afe220c19382db05d30afc18742a78db60c9c40841d79c620cb45ba81fb1c6259d444e89072e8e38aa06ac5070bfe43fc7198e2b1bb2075c8cc8eab264a5d14bea8e030592085c0978dab0cc603541b1899883af141c2ff90ff1c660a9c6ec81d709d23aac0a68035264a0bbc1b682e921b5075e2ff82a70a0e43fc715835f1c66141c2008e25041a075a1afc5070bfe681a1a1c5ff06863cfa0ebc5ff0a8e56a40eb89ff06824e5cab1430596ea01bc19481fb1c564d2444e881f16ea4db470141bf8a3206fc233832906bd06fe0df8e31065a0d7a0dfc7e90d8606fc182955486bf02dc604850f231e36ac1b5835f19f9146695b8dd88a1f02dc7ef918e89d30c74cf78dd90652082c23344d58f3a1e9c33c44c189b2618428794c2897f2bb458a8535163512cea10890525c607f49b682491ea10bae31a82ea87cb07b40fc8f6a81331df404c43058e961d245338dfc827f085c270405f944604fc1df82f700bd095666c8d1b137e344a0d3c27d0105017e09f83bf05f2069c02981af00be01d403999e1256e04fc9ab895732021fb43db85ad0c9e186c2298ea10636103429d91dc834f114cbf4413f80a606bc02f813f00a606bc12e82f705fa17aa09fc053035e017c03a820103a607440e781eb256e18ac09f83e708a65fa426085ab0d266404b938d3b32ae29dc17c825105ce29841e089970f6e069c00f88f304aa184426782c300ae067407484ff20210b0e8a0907d051246b212ac67f09a9069e1f3871504a904fe02992b7027e59bc17c8a60827f014c95b8201035e017c2e6845304ba26cc75491dd23360534872405faf9e014c227813f0b5a114cb9382c3060a5fa42608101084a12cc1f2805f05f2665c27480a9034d0c1609f82f705fa0102161c0532cde01040ddc2f7004104fe2d68a61027e191417c8ace827f06ec080813e83771fb4182413f8fda04fa080c45705f2107417e805308a617dc2ff8a2f0b4e0b0c367972702021354589907b051244fa080c421037612fc076810102a63fda25fc6ab0c210b0e029966f0c820b0a05dc201154a006c9d640b5817602d42c14481acae020a233c46719190f0e0f78e4926be0f0a233cca3097e020c27f8ca3090232ac28c8e49120220d44818953105a167425f80830fb22c5c0fe8a0314020f0c633877906f2316436d8883064e119c18887108a3314642cecc77097e020c6518649162d146600299e1174d13c6350861e897f13c463b9657097d13c625f84f1174e14162a680bf094113c62408cab0a22328a25fc481006a2c5c6518cab01b206945d340d98a6a0362240c48101231b043f485090cca23c41f3809114bd12061f3854b0106328c58b8481012268ec1c8864918ed12066518083162e192495b8c7688e30cb46e244498a5a0d74a8f43978dce1a7a1c5c6570fc655fa19ec1650e820fd2169d415115a20540c8998f001a504a166c5bd0b7644ca153c5070e690a9680384be83271964c5941738d061db45c041398706279c16497e5045a4b2c3ab8480806b33f40c98d191a2200d43ef81391a0a1b6427d81f914660b3467381730a5a153429f98df01da342c48188ff0e7e059c1c5882d11b621fc4a988eb2f0251ec1528ccb0ef2335c3e189bb076a16fc52142a582ce1cfc3ef86d909f607e41d38327253e6814ae187f508e25bcc12382a714d905ce0028173059a339c15299e101d90a960c98d191a2214d48cd4173859a339c0c98d191a2200d43ef81391a0a1b6427d812b063a0c9c1978ccb186e1de44a78cd719760e940b980ed134e14d40b288ff25f622141da82a5299105ce7059429071e568c0b98f26832700d40c98cfd059a339c169831d064e0cbc6658c3707222a14d1d8f3927661d2c32381d114910b4e67e8193006a344409c8d050fbe13ec0fc812b2be65cac25e810d0d425d42166cd1111d200d20c9c54b19f900d60c98d191a2e122c01a41939a2e064c07680350272341468884fb03f21f64724853511fe2404442883512920b341b487412bd61f0c4dd819f29924c6c34186ad2cfa4cba166c7ed19ae0cfcbe04193b24e00d609c8d051a2213ec673803509e2539c1ae831d016e0ca418f8d19186e332c1b186ed19ae5ca4c0789e7041e1d5c1168594806b344407680350a6a14c467e8d1905a6342a01acce70272341427d93d9006a25da09ccb2f0326345c68881f92e8e) (q (ReplayFast.packedGroup 6 0x139686190e70016435a271d84506a60b9c6fe42818d0a1a2413340c18c5a16da03cc79f05022f9cab0400d801a01e499880c089bf07f4a8b936c89a3462c836828d226d130626381d485a3368c16844b580561392187c053096a1694187860084ff05dc13f84abaaca0744a5942ff87520bfa246c36d032505f60be996e890f41bc8c8802f090d0b5e28682d6891747948de9021005647246c391bc891308343dd4487a32646746c3919088eb374418f8d7888e72d3418f8b6688d7288c95b445d84825aba121d0272252090c17891a08027007c0098a68824b049409387fe886705940e643df8f6e138c1ef442d83be1642200c6b912ad0fbe1968e4e87ab61b433a43cd800a467a1d6c61108ae467a1d0c3411ea50e0e364815086c717fc7a9411d823a37721b0c23d06c6148a1aac43306a90d7e28698e30cd614c45d5434d96a2614469640938326024cc59434b9ffa372a170d5cb05c10d1e37584d082431f943028ce881ff0484baf80ff0a1503f607e84aa82d718242dd83cd0b32243402383cd115e1fc423a816b32850d0ebaf85210d6d0c3e2e385c5075a6402182c07f2a6209aa174d4612afa508216dc0c914e90b0651185d08577107401042b9930a0ae2159c2fd00410a6e32c8a6c84371d34cb941c183826402103c659019212220ebc14b21b1070e2d082d2837f1e94285408f811e656a0b6c0cb02ab195c9ae947c828b032c1f740b18dda4c1a043c087016e03ba043c0ef030a021c6d480d5017a375c3f28b7303f638bc8878741126e227444b881f119625240a281c5038605bc0b68e23037e055435087750eee14e447d949701ce205401380b0837f0d04a5a8c8a82ab56a40aa97a9084e518470041558ea237f45108a6709ee20dc6454145817a021c887814516e6375c06a809b040d05160438da91c5e02f48878dd716e624dc44a88852bd20afc44c882d01de1bec06a81bf021a05140aa839903ad055696989a91afa45140aa8129211e22841a08c8a828b36a43a08937112a22141a695e9112e25249b1889d11261f940fd8abb157a14b411c95f7272a4c6c67d862d0d061ab42a3894310ae082c9808145121a322c4ae821b0b8106fe6eb8b73126e225444295e9057e225c4a4874103f603540df852d04724e542788cfa837f375c5b980d533f2075a077c0bd1bae03540438b731566081c04380bd1bae03545b98ab301de3b8c67d809b0536301c0438da9017a375c06a9477112a22140df8e2f29ba532214dcc07010e36a405e8dd701aa51dc44a8885037e38bcaf594c9113a1d0444b894911962acc3f2829b0a5a154cd17931b0a1a18b406a87e507462dcc55d8abd05750a6e06a8b73017a375c0438da9156606fc1d082b3180e51dc44a88851c5e5324af5889d0e82225c4a488cb0fca07ec1d18abb157a0a6c35088d50fb618c431682bb9c02195ccde80cb28ba099c03f868729c50ace603947703f60aea14dd477112a2214af58741112e252444e88390fca07ec14d82e3272a4c6cb0b919a82ab07ec1d18d7d228a04a416e80db02a90a6e14d82b28577227440f8341191601bc9b68e008567082cc848329191506fe05e8dd701aa021c6d48b73180e51dc44a8885113a20e455981bf19f63b8c103d9bd1c0106fe36181650736193422e8e1f0a5a1cec9f682e90695021e05e81bf010e38bc361874f070a0f5470f4087980e2dcc6eb80d506de021c0ebccfb0c6a03be4aa8e00810f301ca6c889b1276225c4a4889526c622744658893103e20e41b7875b068e1f940fd83a315760a1c1c080ef0302388c18d855302ce1364c3089e50982235439f91591302021c07980a3040e25ca0dfc0bd16e6375c06a817507065ca405b8e2f037e0db467d85491516075c44a936301de56ac54f87bf0f6a001428a41d7885a082c64541bf96e6380406580bd16e6375c0fd80d528ea226c49d889d1196207c1c181850fca1bec70089310d36039c32b89551f7e11ac6458081004e19e431585992d2a0d04539891f1c5e204c31a80b081df09841379389025d02f605e80ef2cae33ea077d927017a3b8c0df83e501aa122c71782971c0102f619f87ed017a03bc375965703ae13dc29b873683af0cfc05e80ef01aa1fb4c9381bf2cae0acc0eb87e3323624149718e6301c6029c5fc42b380c6141c01241d78fc63de40eb86eb09ee282c39b848d0bb23d4467640ef817a06fc06a87e32cae03bcc6b8f7903af398c67640ef817a06fc06a87e3324e03bc5cf930b00de398c5fc40ef867e06fc06a80ef29360d7453040ef817a06fcc9380d50916527c7db8257039650aa05ec1bf01aa649c1f287ed306a075c1a180bd025e263c4a7835d07220de4077949f04ae360c6d6991b02ca242c1f980cb1c0d02f63f698350fc60cfc1d480c9056602f467b8a27144a646cac5816519a60de427742b3819219643f1949f2aba0ee4a5582570c5613ec6d286c309bd03be66980ef1a01075e1a187ed306a03b4985991b120a24ec4c78391181a3f0c32b8bf8837f06fcb2b8b26837f649c57b8b7309162de41b880d481df1d040b294d506e25214180985311fe24045128a27198e18b4318826b110a20d44a4848725d657a432a82c1122103560eb8467060a37645ba806f01de06fc719830f1c6203546048e2b05b61a842a040ef837e38cc1878e3103ae) (ReplayFast.packedGroup 6 0x640400a8a230c561fbc00b9831010a022c2d680352e4e02246b783ac811701d4042850300a6288c22b85ad08a6193cb93805b012618448cd808b0461024e00b8053320260c400a87ef1446004404280750a0616b4044845308ae18ac77e81713066543424a808b906623ba042c01700ea014c1f380150c56022c04c85ad2e4e027c0498084813f16cc68382e1042a12343114099811601d402983e7002a00d471d8add012744fc22b845320f60a24ce791aa811700543f7808b012613dc03a801100a60f9c4ab9901002a09045118457083a110c229841f081216b4106865f04be122c24398fd0df208ac74e80572fc60d74c3d83ee8127022c27b8085002e00442d980150482288c6f88dcd1bee34cc5b18a9b153a378c321856f0196398c0a286f7014a027cbfb88ff00ca03ea045c4f7002e00442d98015144618ac045834d083a107c6f98d3116c2097c7438de88117021400b80750b66014c315845708a6022c5a8985130f60db46a1408b81260d74c258e76810b005c2d9801500a618ac01a8a1d21fa33944b88cf0802f0044511805300ea005456e953d0fde0f9c4ab99010b5a083432f90f90df2045c281845333e50056008807514461a52008c07500a6288c00a8401002e3d54045801500a601d4200990132ae16acb938017144618ac22b845305f20f1417e9553106613dc24e84cf002202147d7827d05a202a411d408b802a1b3c03a4017875e28ec21681df0381005602980751446005429b8509008211dcccd830e802b014c03a8a231da600fc9e998d907760094281804105be026413e8453098a12dc20480150116040200ad8c1002a00442d6990112ae63f4221823b092e550400b408ba56e022c803409980a64f4c51180751da6020c096804105be0eec01f84532bc212dc23380751446014cc6c80250a0613dcc6080150b5a18ac261808b12ae2b74327849706b656a460980a70109022e05b92b705a2029c1ac407580ea102406a809900ea13dc029862b0166022c3df87b50cbd02ce5938cfb037233b2045c0990166110c03a841f083a115c06a821f089e13dc511862b0202022c7178ee31c0238b4bd48657324a388c285893b0e7e21242188d7c811707e431580d501de110c51198511c0e37141b88bf92f524ea40458dfe81df07fcc3d985106da381a059c0530132114c2218075083a0354059895709ee288c3158507017a021c6fe85b32f0a61446ff8e0719da057c6e240b38b5606d204cc0ef0132113c05980750c56115c20e841f081204040538b8716d6195c23580e116c20dacc594101944618ac837907320fe3fcc83a82491bc103be04c80b700ea288c3158afd183211ac5f881fb083a2fec32b98af03320cb460d4099816e0264235858d00ea13dc31580d530a22fe204cc45714464adc03a84f70c5607cc05980d530a219045118b69014e0ee4837812f083a026423840b380a603bc03a84f7006a2cb405b80ed0c5607cc05940ef816e014c076803500ea13dc31581ef01de014c67d40efb0a233b2045c35d01a501d6045844f00a6115c511862b01aa01d407782410bae04042ec840b084219d449f890702fa017c0c98cdf01da07c467d83d5032e4e0a0c9c6751282227c49f89071dc6397c3f1858d0ad613e40c98beb18063884a838320832759140538b5a82fb41bc0b1d07b02a63fca080c9b316ee302c7168cff01b2029c839907b20fe2b1484140ef94466364012407580a603bcb37878d00be0ebc0458a23035e0404159807500e6508c17e817d05621162077c0530116114c51180ef035e02f41d780d5144618ac08099f102c60c9450881930a6a2de46ee89551c0d064e17c91ac8117115c22988331446114c0298457016e017c2d980d50b5a18ac2e6804106ba14840458d3b025e064c6eb9807069914860298a230b9a0bdc020451f8c5616245c741838a3e2e2459681831282227c49a888508ae2e2c56e8a230c222694197832716c22c545a399e105961de457e8b3b2bb62d4a28fcb2d1716147c2848b728a3f2e1c511862b0e6a017c2ec8b6106da16cc1ea40999446191c04c8e74830718ac5c386770cae2daa03cca8300f1041e0c1851f020d0c4619899ee83cf5d1c481895310fe13fc3ef83270252201c0f383112be509fe031846725aa547cc3d889d113614b427b881f119624ec13f8657122a148453c862b097e2c6c2ec8fc3161e2c141f380bf08c251b4212427f89ee1bf45ce8c7d09fe13ec041827f18fd1486a8f852d0cae578ca3089150136009c213862b0a422aa46484521810214bc7e1857f328506b60d690d885ab0ea406482d48a332d340028b8b17221464bfb8b1a8a331b145c541b78a8606da28ad0d51a250d7e1af8ca10cd6326a287d1af04924062258c5a90c010c66109824d063111c62388e0488670e9421941bf896216bc2529671037d13c6ae0852889cb109ca7b4459882a436c88e91af231e46ac8d1803106a10dce4d983730b1e43621b9c54f06e600c427290ea86e709f41b990e7029a477a1b9c37306a2174c8944373a1c644848c2845923c5088e6ed8cff181629fc71641a793661cd40d341e3810258ac0c286091146229c4578929086a078cb2440eb8606013411140b1816203aa101c20306e503ee1d4936311ae51142f8897f155e575c42882dd01f61ffa274c3292819))))) (q (q (q (ReplayFast.packedGroup 6 0xa6ca3918c8007000c02781448007082c228800300520a74110829300360a1c03090eb0eda0952030c287053a0a64149800300c2115411080a70af2182c89e9147228202e60188ac6814f098c11080a72386168401892f8814f001c11087552036052416c919080530a741108299052644ec305801b21b605141438007203200a41f391a308aa088413196f880c3000c14c801b04b500e601c919a80070a74110828705320a4c0a280bf0172000c01d86c905ce0bcc2d883e700c24b848b840618036111422a823b12da00e68c790d922fa46440788048800700ec17382f30b62006c00383bf0782073c0e881d30f6e1ed43dc844522e2088435e86c909e218a42ca8197004629bc1ff806107ce029c39c800308aa065411d835f01d212e40ce815d0071065e085849d004106568c790d92336465c8c880f30091051622280bf08a208d414e822103420a4c01d829900360a1c04d84550172093c3ad809f29f609540a28195237a4504018973c828b03546038af717f2051406583eb006613dc0cb4255a1ba431c2d085b8849f0b9c11d877106363034b608195317636b211dd1bd228210f48e890e5006221649c0423588a20a741108299052644ec305801b21b60a1c8d185a100624e0405f88a3114e22bc494863d0eb608d48d6831b0a1a58b422291a6846b154c225850d2c5a469a0d0c29d05320a4c0d080d5013611541318b79046a02f471a8e2f09fe00cc0ae80c9192208c40974235853a0a640d0845504c62de41058ddd000e324400284e884630adc12780a884573d8439a42218456409420a842123d63dcc0f99035233e107c8f0870d003642048e0802f05fa47bcaf288a912660882115c1f305fa08c4115855b079908c611d91ef046208ac8f591c12bfa22943fb8235233e0924b0391cb03e6006c84080272d5e15dc77d840923c108ee17e81f2846b0bc40f94231879a10440a991e08457104c8e0841d23c20f340f982fd23de6384a0281f30b461c24110d60105ca462a0f9c00503e643a48128149233d07ce20a81f323c208848e041f3883207ca110d0e90062001c81a919f04a20974893835123d507ce00391c121d2108c8f5822123de0964128919f224e103c8e5822b10a222ac0f9422b81660b9c8c54221a64222943fb800704b209448cf8585224d07ce8e090e9006210748f58f7307c507c65328527088e14aa0f7c211042608d42ca41df8736027a0eec101335d072e6728b2d19e2345403792c48383032449841b982560cf203bd007004a13dc03b9016836b031c07341a38196136a0bfc6c302fd067e0468ef92c1903fe53083c10f6e03fa0ccc76d05c1064e0c99190832f5f0c3b04193882a405a0c1c007203105a632c80c9075207f4bbe801507722d44cd5803311fe242c032806b26c64e242e0860b00fe04940b48161156d04961f982dd2c2604944284161819205940b0849282ff004404f991714aa42e20bdc3eb2aad05e605f8aa882bf1c5c276414586163efa096c535284224044a4883511fe221448587d9074a68bcaf58165033e1d04c29809d0eee1a0c4da82d5025a0b7209cc53128c904b60638304820313dc008809f06ba14241c8839d020204b41a080fb0a5a209406a808730f6526c5f5412d8202027c1c8839d0a1213dc1ae841d1e223f3c0d182950b660354043977d30f624145f592e32855040604f839b0722142427b835d0f9903ee36187e90f2229540ee409f800a027a077d51508cd03ae277856880f74edc0bc404380f6010a06bc55f167502ee287918e8167091407540a78a06120a052c37d01750256cb6809481430cec09c407b806201ea04fc01114e502663e383de812716bc25240198032134a02ec1d100b9022e1dc85ca81130bf423e408581ae1652025c59f009501d600d8eba80bf0f4417a404183e607bc596403383962ac200bc0bd19bd0056110991a802301d41f38075002e1b3c0088a23002e0054020807508a60bdc263841d08ae16b43ad8385041a0b7c25b803320e604b4c6a90828067005c05b80112f9e014c22b80151446125416594c70066110c4f14057a036409c1629022802f288c00b99e100a601d41f384570886114c56e8057232218448379195233644e44f5823105ae228a02bc05700a6005c02f84f71446678400880150c56021407681ed0116253c0448a1d1659022ebcc985119ea0c9c66240899446005ccf0805301da015c008805f083a005420f825f042e13dc315894f0ef20c4c0508254810b015c511801100a6005c02f841d00ea005420f825f042e083456e85ad0812114c221845709ee67841f399010c5604040448085129e08ac7508039033a029c74383e52c9e40445e44089a0420b0c17b8524810b005c02f841d00ea0f9c22b8409002a107c080805709ee288ccf0862b010a03a401c819d03f26144053832717a5021602980111446005c02f85ad00ea140c00a895732021be41d887d3083a0f9c22b8409083e040402b825f042e63f4327820d08a6110c27b99e10c563a744e1817b0836089c0bf849f000602140c1851903f214d48084085814e593c2f4870f17920374c3e405780a60044511801700be16b4c7e841d00ea005420f825f041a1024229844308ae13dccf083e7048200d424584870202015c3cf8e9d0a3e08ac0538bd9064e307a00bc01100a6) (q (ReplayFast.packedGroup 6 0x1ee2cf86fb00165c1c454893300bb58042b88e1b0c6a1dac06a8499230d002e00582f700f5002e14381250016017405c8415000a0be416f91bb1366478c8c2972505ee438a05cd07b00ba004411091df0b32407c002919904920be403089b323c646ec3b483e10aee22a445289330fee17bc31a86a880f7002c02ed33f017101260088f8c803f002c83d805705f20b9c836841105fa415c07890710c563e2c2d8841d20fe166483990f1009241f400f907907c603c445188ad10e220a407e83650225007e256805d0d261a9c283965d0a3a01ec00f85fb075504ce0378b8681f718ac39982fd01f6420c83882e520da05cc4a588ab2e0d03ee31582fd04c61ccc2d0828f005e46ccaf288a912660b94b88917e801704cc27b8287002203ec003941f2846105481a82411366002c8379191233a5cc488d400b82e2068c8e191bf223e0b7c0059180834708840d1907f2106418c56286350f65068e1108879005e0f840d191ed2e5e44a20d1c8a50fee22a449982212c02068c16f9188834717bc31a8ac482e31ccc0b89071235e4474017835082e308841478f811742420a07dc011000a088407d817105ee3e340a9817b9fe60a3c80c4171a006054c86c413381f60bf482b801104420a3c17c90da81f704cc07d802d021a13dc0a6814b000a0a1c0d7802103260904a0f942313664674b97911a82670534008800505f23e32092c005023b507c01040fb800a053483740b98022088205ac0050171015e05a800500ae02e617c841300c1015e05a8057023a004400280fb256e02dc3cc86bb05fa02e42678f8d14c610fc20890910ff62a5c24781710c3102e622880b5823a004405a82fd104502d60028011023a02e414381251d96004405a811d016e0e143a794fb04da133c7c6980f14c504960028f8b05f20b7c09240b980ae04740088221016e0a1c0d880b90d861b3435d80050c7e0b9c17c8f57011e4adc01c94fb0c6e188418a81d4817304740088799050e02dc02b81b111e6088405c82df32b6023c10d84910266476c8758205238647548c6868d11a229c2099c057050e02dc47980b9002204740d8995b04361244047879905be088406a86330eb6424c35789431296233c45583dd237a46dc86e8615237102e60d1811d00221e641c88287016e015c0d893e50442001416f995b264a086c0bd8a0b098204cc8cd90d92322468433e80b882f74c9420f850703aa43648c891a102f6405a0d1c11d00221e641c880b7050e656c0d184e70405068e002811d00221e6416f93251f4202dc143995b285e58cc02b81b108160dca092cc9d09a23ddc7b68ef53389015e08e812500ae1b3c00d97e880af00140928011023a107c36783e70036015c81391a1029243aa02bc41f003668ec367822100ae43648c8901705be05ee021917c80af08842cf841d050e02dc479841f0eb6656c10d8db50cfa1abc4a588ab07ba43740a48056824b004408e9a3b070a1b3c143812515520f9c20f841d27564d349a382c1338a3ddc01586110492174a092c011023a68ec17b811d0d9e5fa208ec54b002202dc22a80b50a8a047404f80051f1a04940b890712356266c22f41718022088405b828f20f6266cc489806824b11342a280b7050e115429680110442107c204841d0a1621240bd8d6f1dfa60cc0b884951f0219bc0d1411d889a151405b80b50a5a0d7408e8125083e102420e850b000a05ee26488490cf635bc77e8a63293660ca092c11d0f1e02dc14380b50a5a001417b82230de626ca08ec78f050e040400285cc816b001495b407f8fc6672448292e311fe4d8c48581670a6207f41d4865901921a5c9c481b305b65b6c03f80a30249028605b831d014202d4cf08dfa816b02dc050831f1b2a0ca404182590596357c05a820b1a3502d67298e5503ea0ee427b82e102a6385c0bd950681430c7412c80b7130e02d47288df50fca0ca418f8ca71b1e02841658dbd0416356c68a992f26ca55aa05ac259016a02dc18e8987139608f40038c7b00de04747318dd0823b02dc08e86aa847b02dc4c385ff1eaa377205ac31d016e0ecc18f80b509ee095c11e83631b05095e18e8329016e095c0d28c9084af13dc2ff85d709ee02dc7a9999704ad02d6194831f04b20c741d981f50fce15ac48292e330f602d40088221016e08f41058e3913e211d205ac25d04b207d43f3856b1216227c48292e330f6004411080b7016a0a244f8992f29d60a3c0718063190e17fc05097d31a5502d600880b70416283450780b502d2313205ac019016a1564139827103c2084c10892d685130964c3d83b3016e28fc61d8a3d01420b2c0b485fc84bb02dc2338d930142370410588fd0069096605b8b91034a2de212ac54d02f1093e0fb83bd113220b4540947284770cb427e812b0cd2575cb708586846b139441541a1a02e46748c8919b22fa463c37491a0823f047c8be419da006409c01885d2832f000caec41958a22320a0b1c65705350516839844d20f903a60028060814f47b43b691ae80c301841f3844f08a211342088403087e1cd44d980a732164664074906e814f10540b18221082a029c0a2815323c647748e391cf1dbe02ac30484c912320084457884b1e3e1434b6691d6828b407c074ce35016e397cc779772814f2b5c0a990270ed64082030c411233a1054811815323bd) (ReplayFast.packedGroup 6 0x1f940fd83a3113a225444d881f119624ec9b6846d324a01942dd86310c5a243c2f6873d1232099c3f986dd07f103fe06f810f138103f632c886d127e170433c82170bb203ee015825e81e30ea4c8d99ab120623fc1b3895325e1033e067978281bf5084480883503fa04b408882e2819f1b6c1d3942112022524481895310fe20b447f87e309fe0c9c4039a052f6e0a9cbba868301e201ac2f08e8510a2213c413893310ee044c35782c706ce68ba05ac62d0c6250844808949106a23fc47588c71e023a9c39f986128f600b4087809d272a2bbc3408943115e233c48687f12d3e11e41f88fbe81670e1c059406780ce06d2059c26f0099028606587e305d2030c26d408d8d862ae203dc3eb0b6901ce015901680bb0e5404f4057b1264c941ba8135091d0136001829e8097376c0258dfb16ca37dc6f9804d17ea5354482893b11fe22149b1853501b21f8c3388aa31542017469a865901920b6c7e894d10d2e0ab4afd8027013a011430586310a7e058402b8da1035609a41da405d809637ec6fb8df3009a2fd4a6a8901129223fc44285350fc60a8429f80571b4206acc2989bf0e820c0422d826b0c620a0c3bb4057809637ec6f9804d17ea14d45b28df70f3e373c21382e8809b376c6e78547009637ec6f9867100222d946fb804d02f22aa4674809b052d01366fb86570a8e05dc0258dfb16ca37cc21384390716518427b88c7126a3f0c67480bf042a046ca6f404b8096013c6ed404b801633a2024c6590a6a5b6a01fd0d9231e41bc01dc191026100de1918b4a8057001c105802a80630a4415c402b807600ac20f83c5048216c401b82fd283e0bcc0088063007e064c2cb919d223643642de80312a5d00fe01d802b0b62107c1e28241006e0b9ca0f8415007e46ec89091df230a10342de93a706063dfc8e3403f805616c40088221006e0b9c17e941f082a103401f814d21b900fe2d0814d2186437c86b90e72d6e1e6c059403b805616c420f803705ce507c179841500c610340058035078a090417e803b233246ec89091df238e438c8c28303100900ee01d870d222d00ee0c9919d223643648c985db2d5a0134b9f402b80561e4ca0f8005083e26ca015c7930056107c00281ae8057107c3c98005283e1cd40318251001600d4598802b1a265f3c68d86e301da1454a6a82db11fe32f444282b91ce609841bc94c919b100ae20f8793000a507c39a800b005610540088d13007663d417b830c807733a4598841f1a36518c0a880ec8057107c3c98005283e1cd40058cfe803f002c01a400d8b6644c44e8400b80160034008801b000a0bdc7c6400b801a0bdc18e800d05fa0044110802b01d2006c005803d007603ec257803f001a0b9418e801b0022007c005850b264a075201fd3a901fd00ee006801b00b900ae006801b01f9003601f805700560a1c0028f0d21b246848c885a3079600c499088a3115a22a443888af105224cc024809b00760034025835d05be45f4104868301e2202cb819711136a06140f68165011e3d5c8ca91390c2e184c21a80cf0a660cca025c049007600fc01580052342436402b9191264222a447c8933050e463c12d80111f22088439393230eda06148cb945702121a749ba919b321e14f428684ff312636d48cc4049805600fc02b8005232241bc024803f005600148d090d91e1a0b7c8be801104420a34025405781d2114420b800a807f00ac143800505f20b9c0088f8d1f2200ec393818508a204c2015c01100e6107c02b8451192a015c01f82f905be08843588455029200ac87590d71b4e4392039c31d050e047418e8057007e0be422882df06e6508c010403f80e60c7403d803f0e6a096c02b822100c20a1c0d7820f004200dc22c828b016a3c540cf93a902a20b2c0ea4073807e01cc8d5814d21b501ce02b803b050e554c110803f014201cc2d8803705160b9c05a8f15011a0a1c52d83fd13a60af40e98512816b1e540a6913e81430c7401f802080f70c7401f8287023900fe20e805704420a1c050841f00f6090401f863f016a0524811901b155a409a05ad0030492439a03dc41f04420284145840900ae00ec18e828708a202d43938185016e4ea422a807b2006437c86e90e721ca0bec01585bb0ee2430cb5785cf01be155c11282e713a501ee02b8451024a08842d0814920460674774807a816b1e540a4900e8143436c20f8149203101ee173901480bb102400540578442015c02e800b029201ec147841f1fe501ee0a4953b0015017686d828f20ad015e03d805d050e018ca0f805680bb0b7c110831d01fa439c17c81ad01420174875405780ae0884801902305fa0b7c05090270e0e0172050c31d00c2406c17b8c5280f7052405a805720360b7c80a8ef505f2409a02bc41f0015007e005841f00ae0be402b82fd0016015c3928f8d0442007c14790190292436a02bc05700f6002c28480bc80f7002c20f807b05be00147c682e50df60884005828702f6142406a82eb0292028419290da80f7001437d822100160a1c0b8807b23864684841828f005e46cc1db8149204e507c2078007284647b4166845c82e300141438415007e03a412983d880f7001403d873323220bdc86e80fd0a9e508c092c149203501ee03d822081fb1074005405d8b3e002c02e894b115602e61f083e300563fca02ec59f00b9))) (q (ReplayFast.packedGroup 6 0x18b4220928321664a6c09897068247142402540d3816a012c2848051005a606c05789cb002a162c2b388ff118e3efc05f88eb17d2618423797ff0b0201ea05fc07b00a200b405789cb303600542c58567120a4b8c037936d1ba102d66ee80151baa00b45f58051139600b4c0d80150b16159c47f88eb28f60f3c057890525c6240c416804b0df601ec06a8a8d00de52d477981c702ae064405a80d2815f2d6c0168af500a2272cc0d80150b16159c47f88eb16be2d9cc30846f28f601ec025890512762d8c019800b1646240441a936316b20f9c284865708566144b7385dd027e0a8405795371f320a04431985322ce09bc5a740af82ce066c08686c9080d00b600a80511396004403d800b024600b45b38b5f0c3a158c47f890526c6231c475893b006605ec5ac8657085229e42ee813f03262c8c05f88eb133a267c0c280b3169e0e94be38281108e20540578144827f01ec09f8b34832700b40058b23017e004402889cb02462d9c00a8b5f0c3a158c47f88c711d605ec21383db08c215345ad417ba8f20714a3e8b58805b00b4091805100f63744c8d890525c6031606594b4805b048c00a805100f600b429780c4805b01ec0918051002a00b4062c17b01963722016c12300a201ec00581fd32362414971806711fe23ac0c2817b038a071c06280cb28762a24543991b120620b40fe806f02ae3bcc01680f32dad05eec8d8179920a4b8ca5a4123802a01445b18df91bd607f4af3890525c603be6e680cb01dd00ce2f186310ce90056025800b002a00cc0ce8b2315ea02fc0bd907a8067005402881231bf22d9c01980cb1ba1048e070801500a2272c03d8e49024656640bc8dcd29a234b20bcc051002a048cacc8535001606144e58cdd02f2136c0e29468824706140c94015802a048c02889cb033a16cc5b18b350cb2014403d856b311e23fc123904d16b1067600a806f00f5048e091801500f601bc0c9c05100962d8c57a8e9316b2195cb7385d916b600147aa4123802a143402889cb00f6002c0c2806f0b66267c4ce8b6316462d9ca218b4f074a1d040578b59101a15ac32b98510fe622bc47f988f04ce18c4316884b118e177448683c908d1005602889cb0326398c6e680510246064c0ce89cb1cc607f4005991b002a240c0e3882d0a8e33745168156833b272c7318be88327012c003901f02f714245ad412380a2048c5b38e49120a24ec0c28e9316c6012c5ac865714f217645ad85090a7e192c825413f827e5112091c0511396398c6e880e1009601444e5856b120a4b8c07380c91cc601ec0058d2d1396398c54485350ad6241497180e30146039c06281c7038a019c49d890311b606146e68a8719ba05e44e0817b311e512426a87ab0ca61954318997d2dc213746e3850702461a841ed974f1b8905ee29a856b120a4b8c07381c51382398c5438dcd1512038c05180c500ce178c09183e31146043c3f8417986ba50f46cb41239cc614d46e2850907ce14fc945405180163394025805103be37d2028cdf10fae01ec025805116c2372c06581230cae038403794b52aae207c1f5893f0cf2176404381718d920f9c1159030824714240434051801633945f8839902e237c40258b6103ea01ec0378dcb26da555c40d83eb105a0694781883d0cb6154409194bf00a105c60258b6100f601bc043804b0a121942025c04b1bae012c0b8807b02f205745ad41799bb6012e03d8171009605e42f385b309fe0cbc0ae884d16ba140c363417996c20fb46e5404b8b6605c4008807b001637cc5b28ce900de373c5b2804b01964db453a88170a5a1c2c463946102ef109c0bc417381423d447df936d0bb20fac03185f482e337dc5b1807b065e01bc002807282c3000c9b341358bf22a2c51494a680f731d40b8807b02e631ec29a8177173501ee2338b0d00f6109c1748c6c80f701ec5cd801102e202fc09a8c6e80f701ec0b0818502e62e6203dc16106ba00440b8807b0099036e06d813d05b905860b8816102ef1414637416182e20584008804d00f609844fc817382e2013c637407b84c205c403d8b0d08ce09bc62084ff011d05c60058c2a82c30e042338b0d13da27bc62f839b073231ec07f8b9a80f701ec04181a518dd01ee03d8c5f02c231ec4f689ef161a119c5cd8b9918ea03fe0b287d70a6a03fa0b0c083012231ba03dc08300f6058463d87e90d86004455c416180f6058463a8759161a119c2a397a92bde31b4213838b18e211fc637416188ce2c3463a87d700f614345cd94d50a6a23fc48288c725c624ec63682e9324a3d447df95e3109618c445e87f72d2901ee6398c6f18ea119c6368657161a032c0fa80830fc614240b08b9b0a623d4453a94250bb2018c03d416188ce2c346368011010606f463d852f0a9a0282047c95f32350036080841d0822002c07680110eb6107c27b807702c203ec10b800d044a19cc11091910cce281405196f91506182c89c400d81da00443ad8667001a023c23d854b2209058601a84f702a343f4476991b120e23b4666803502420b2c07e8574801b3334006414986fe027a09ac54d155104c645d8ee0806f3d9c01b412d806a346c61d815d1a2904961bd99ba823b53544808949106a23fc44285350e820da4af582e3272a0afc08686a1071a096a08dc1770a8612aca6f411382ea138a084c0cb0cae) (q (ReplayFast.packedGroup 6 0x5d7c1cb40bfa0e246ccc5691a2817317cc2fc801108264f541a18460816b1f2c27940af82a6075a055c1e7195d0266233808f865e2152040c2a929de0aac064865916d901f6041846722863d9c193808f187901c63b6857c805f5184641401b8a12140c0058011003600d427b810d005e2cb46818cf1025607d43128657019608d40ac402f803613dc08689d5005e109c312402f95d600d4594838b19dd00a6040802900220bf417b82628053001420e80af0022006c0408eb3084e00a424f82e5016a00ac002840904423dcc05c810301320bf401e841d09ee628417b80b733c24b4c0d0831708e6367c1c584748053001400d802b016a002c0088221005201cc80d8ff3005e0f84b7c88a90af224cc96882fd204d00a600882210812001405a800b0052464c8da95fd2e8622a42bc893325a20bf48e640298022088405a802b003600142048f73017219b4337841d001600a4786906f2322465c333867b2bfa5d0c21384d7114622b4303860b0fe6233c40a82a322725a84465809728c203da014c047016a16ec0088f730442002c12480712bfa5d0c3b4981911462294b0c86090e0e1fcc43887f714fa0b9417e802880e302d412480470b7600447b9801b0442002c78b90732372009c0558919123e24743f9880912525a84b0480710c7a4c3c065812b029e15ec03e40ab816a02ac42940b9801618ec496892711561fdc05c9191203646d412492fe816b107c008841d082246fc00d82210b4202e4454893305ca462420e80810442168417b82fd04c65c448f640af85fa0182040c4af089a006c0158011044210740058081237e41fc2d080b9015e11048e94081889a102422080111ee6006c0158221095e051c05f80810172228c05a87f3203a5a848e24081a36e406c83991b50c1202041bb40bf828e00447b984af05ca006c0158221001602fc78b91b7203641cc8da91810c12009c04085bb008e118c2328209018a203449296a72c564ccc31e80dd030a19bc3ad85530a1a212c4628801001e211407c80f50d161a1c1fa40c58412011c2dd87f3121a04ecb05867d2372132445b40bf895e006c0158011044202e445280b50fee471405f82fd23a902fe015901d015600148ca40b58022088430482e5003600ac00588a30fe602bc7f9906d20ea08242dd960b121a132433e86830d1a0bf445b90b6815f22b440a802f03c5028606a8ddd16f2381c3f2816c802f12ec00b407b971a2c045c48691270501de23380132e662e8c7df8c8280cf012c05b8051068a002c1528067002600d409087cf113a241c0fb81cb13ae23a4af384f72ee6341ca9c8d0c80cf04b45994051800e002c03b404b8baa002c2829006806713dc28280b70026002c0d7831d12ee046c301402d81aa00b4005803508ce13dc00987e703fe00cc194839f0f9e2e3c44e89070236579c5c140338026119c3f383290f9e227440f806f001600d44bb80e30a5a026c250402d834a38ea00ac4fb16f9004e03d8051005a00cc0fe8013002a3774af3890525c6019a00ac01301aa004c019801509ee012c0578dd52b523c0c05093bf102e371454588c728c2109cbd48005272d02be009802d1bba01440198013005a272c00a807b001602bc48292e311fe231c0fe94d109ee2fac29a8dd503fa37149b694611f7e3d440318427257a0fac2ec98530bea1e7c6cc40afa9aa2faa050c013006601ec033c0c51b89004e0338013005a00546f3803300a201ec03784fb1bbe378c2978a7501960d2a009c0a10a5a014401981fd005a272c2b4890525c6019c00a84f7009601ec037936d01ce37246e88dcd019208bc696846f33ca2dfc10e86c9026e102c2c984070026392a050c067006600b4025807b000e028403790208143069457d40678a7e00cc016801509ee0144025801100161b240508de71ffa02bc0d2803500ce03b2057c53f0d92522424280110a0a02bc0b885d9151610dc554809b2b32260c5f940af881600147a940a18a7e1bacad8974f069e101439740678a6a0282019c01500a200cc27d8b5c8067012c00a803316be13dc5ad86eb2b620fec1f3974f00b61ad2019c03315ea00b45b380510a5e002c5918b63002216ccaf388ff16b6231c475854d02ee05ea019c051005a2d9c07095e711fe231c39f89cb16c653cc23789070a5e005427b807b16b2195cb73803316ba2dfc27040338996133423681c9054500b6025800b03be024466f4015802a012c005802d03be2c8a016c015009602dcc0d805100f600b401980670a62551c2b2406781222faa019c04b002a002c06581df19b900b602580150022002c36187e91572077c671401580a201ec00589cb002a00b4c0d858b0ace240c41680af006637ac5f78def19c62a4c54a8067038e01bc0ab8ef30322043c06f8d9b070200ac80c40679396162c0bc8566806701444e5802d303600542c58567120a4b8c05780ef016a012c28480b5015e01444e5802d303600542c58567120a4b8c47f88c7002205cc06980bf00a2272c016981b002a162c2b3890525c601ec0578067024622cc3f988bf114601ec02889cb005a606c00a858b0ace241449d803323ba0044226845508820f74943928f2d465c1c855412387ee24f42df850081a702fc016981b00a2272c00a858b0ace02bc05a88ff118e00447df80d302464a74950844d08aa) (ReplayFast.packedGroup 6 0x1f94127806b30f627ec4fe81f728ea226c49d889d11960e8c0058077190600bc4aa99bd00ae195cb158631021216ec0484033830a001c02a804b08ce004c0fb9475113a232c0088255084e00bc27d80331622029463f402f88ce00bc58a4055809e2b4c37d8467002607dca3a889b127601546538b1513fa27ec04d8c8280ab119c0fb87e504fe2c3c26f8c7c8097001c0058d73186a30c40198c2e800f002c18e804b111e06bc00380290d55012e025804f0a0a0e64069814d02a6050486d9019022a046456c805481a7004c1cc804b065a0c7423381f728ea61ec7d18b1513fa27ec01e91af0212320a04fc04d011b0984137938900b901460058c34809f02dc00880d90016004c027809f03be1fa4046835d186a03b461981391609013e06c80510106004c005831d08ce034c27f89db009e2c1206cc05100220e44c7c8c8b067e020c19881e718a9035e5d281e7172d014606980d901ae4adc06c808309fe119c009805113b6013e0278b0e81b3077c08081ae81af020c19692b70025034e0058c35009e322a062c46715da26e44db8168817f0904b2b80131eaa021c05f84f7218902fe01582b30e6902e61978e4e816b46848be90d90056291c030901700864642058cb27012b0254c8d40ab93b633ea04ac90701f90246060880c80fb4e24aa794c880eb46640a5807280bb017403a800b012901d603a809080bb0174284812e80bb01f402e85ff074204ba04dc10900ad024605a8090812b026c65c40918122357a03ac12f00ea025402780aa80eb23a403a80b0816b024404a88e91a6d025604d80950122002c65f409580fa5f3c02e40918122026c0058b1c812301f402e80910dc60252058c00b19790256058862315aa13dc04a8d351aba02440fe811b1aaa14bc39f82390a0a32f2058c0951a6a01f402e987b06da082c65e4095812a23a404d80ab801632ca04ac09100fa1b8c02e4091812201f402e800b041603b2048c091012a026e03e820b00b9025600594631965024603e805d0122082c04a809b293e28545098cb101430da407f409b94ae296469384ff0785024603e805d06f21de41058091012b3574a4f8cbc8123002c055407d848201f4048818f00ba025403e809103b6028406b81f900220e340269657016a0884058800507820efc3da81cf03a2074c05c809b0bce14d403e811d2dce195c69140b98422084c031827704ea0d5cbed82cf05ce165453780bb014e1db412491a0816b01bc59e40b180de2d02050c06f15e10256048807d071a025204dcd5d167e2f346948d5f03fa047204ac09b0122025403e80072032028400299b50162400c0c880031fe502c603e83bf03a20f043db8007202e2984014901f15aa188cac687bd332a128c28b9020814301f402e8bcb15e20574b2b8bcc813701f40ed8090812b02540fa8b3a812b01f4b2b8d57167601746ac8ae71a790246005805d012232f400580350fba179c58e8011197232d406589831ea2055404d852d084e2aa409740918016284c50a8b1d006a01f402e81e919720f1c34c833904020d740d780ed02021de465f80ff196101f609783e700fa0254009805d01222cdc32b800712b217642709755206102460088221012a0174009812f00fa024405080b5016202e40d28bc4817302943b884b312ed02c63f280b0816b028403e812f0122004c04a87e500ba1444058cb411312350a052d47128ca66f444e852d0136232c5208aa88143004c04a87e500ba2cecc23893080fb0254009805d00fa2cec6ac85e706565b7c69e407d812a01f4474801280fb004c02e8329000e2cfc27489db068a13dc03e8622812b004c6ab87e7167a01744c48d3e80fb0b64568405d80ba312203ac04f025d017602e801300fa23a4041405d825e004402e98f91899017603a812f00ba020c04a8b95160e07f42338535023a30fc3bc80cf1879025ecdd8082812b04bc282807480fb01d402e812e80eb002c612405d812a01741c981b700f9017604a805d00ea313203ec07d012b002c0098c25012a3134288850517290256008809f0892057a03ecc47160e07d403e8c3f012a0244626409582de1d1c00884670fc6579c29789010a362524213888d184a047412a8b9480fb052462680750a9a029203acb0708ce2e54288801301b230940fa811d024a30fa038cd8d00de081a02fc0c9201621b2018c5a9007a666c12682e50ec60bf40158413096217240b0801108ee66d401883bf00ea07441108461016a22dc02f824303ca0664176405faf2601f48cc4059a2fa4684341807080af195c979403d88420aec2ff85f30bf20044209841d004a058417282fd032e0bdcb2b81df1442004c01e8383022e102c02b846109460e5c545813504ee02c402c805f09d22bca02bd3d50c4e025c04a8441072e041c564403d8bfe107401282fd007a077cb2b82f70bf2058400886fb0826102c05084410172015c05f40b98bfe045420e82fd14420b9401280110cfa4dd409a9093016244a48c691a123b64734121826480af00442ff841d0bf2058417e82f7004a595c0ef803d0142110451082e5307e004c37d841300ae0e5c09a80b106aa0d8480b919131464682050c4130bb2098c23084270141015e20e80130826151c0d4805706c239a40be403d8bfe107401282fd1442077c008819705ca17e40b0803d0172)))) (q (q (ReplayFast.packedGroup 6 0x1d6054805c80db39cc02e406b84f20172034c2a10f91019e165805c80cb253c02e406384f6017202dc22700b9015e119805c80ab08a402e405184e60172027c27100b9012615a805c808f0004a7393d113ea04ca016cccd005900ce03a90d8803307d400c402fa6c20fa41f380d12ee500b6bb98009006a02ac66f402781920334056401face258943d2400f9696003c5a3401987ae0bba00ac015001e006400f8b8c8033005400c801facae007a00cc05d002a006400f800f00023904095802701321de46df802d183e141406a402d81920ea40fc816505ba205c1774027803238ec00780011c8204ac02e806f03f2056c41792e305dd0056009801900ba00043f390c50382005200cc05d03f20004013802f0032004c3f3832912ee43141de852d113a00b440f817f05de2e3c1428afe803300bc0138001067e0062017c507004f003c01385031c61009e02e800f000207e45c682ef103621fc40b9363004e231ca8383eb29423852013cb8d000202646c881290431006601e823704f9003e00c81f90fbe009c27b856b120a4b8c47f93631206254c46d805d00020cbc17789af135a00bc5be86d9097a5cacbf6884d15d65e0407986810b3601b403499b90bbe51141fb849b11721974b01800e805f0004362801900ba07e43ef802709ee15ac48292e305de2d24474801311fe4d8c02e99b1042e51145b64027803201740fc8001065e13fc362974711d24664482801325c60bbc1988b48803307e402e86590002179c27f988e800f09f4000c007003200bc1888027000e000400c9657010613fc01980c500b900ce0038019005e0044019402f8032001cb2b808300320004003838d03b6035a013c007003200040ed8ba4803301440008007001603b41c78001000e002c0768027324e00646134027800e0cc4000800700164ea4076401983ce020a000c04f030a00040138c6b074a0594017804f0002329c58d84672842242c0138c6b008e0d740b2800b141a283cbcb8011000e00640b482d502860b6a00ccc3b00ba595c0268083042209c40f38c5d06620f0400c87b71455011e0278001004e31ac0b283a5001630ec0c28007005e0e34023402f805e3eda023c04f0002009c6358165074a119c58d8ca70fc65e5ca10946b138223fc06d8182805f0f9c2338b1b194e1f8cbcb835f190e032cac58c990712140cba7805b263a158462e86b507e6020c4859746804f013c0008b1b001630ec2338ca70fc6283450781852f2e001ca66837b00ba022c03f80eb1f9a32842758fb680035e5c003846700022c54013811d16160dec01787791612079c041833f009500be0008b0e804f002c5824001800e013c233800b000230d436889df13c202840178c29004e020c1bc99ba804f119c0678779184d000623387d72f2e0044003804f004e27f4023805d0cb2032402a80570092326c39f800118ca0dec3bc8c5707a6025a000c0c90cb20ea43eb83690002039c40b881926c622141da82dd12920abc093806a809303241d489fd2f2e119c0318c651eb60004073881705ba0124645400186d2032432c83a90fae0194033886d111625a400082af00d74c6c13440679072073409e82e280c7032423386592f2e0decb60826105fe04a43bc8c5680af0324bcb800708ce059c0b28c9b18ca0deccb696c1011a21b440f80e5030e062c17290da80ab03242338659030a5e5c008852d06be3edc641804900aa05940c68c6501ca0dec40b96c126c6023202ac0c907522334061842e809304a4095804918ad011e00380112f2e009c233804f299a3d6c64186570196011a024ce911925011e24094cd18ca059423387d72f2e00441e98c5700670e340028032804f119ca6a8535023a23fc48288c711d64b8c017805d299a08844f4863118c256647a882e91f7e4db4013809d02d616ec48c85ed019e0e340028c4f006701340f08e72805f5354482893b25c623fc9b185350fae196402482db036603249c495fb055e16642de93a110b6230c3fb96130bda0c9c36d84ff01e1001e00981f7009e119c003802f194e2c544fe89fb174a53641b78899113a226c46d881f119624ec019808319160f9c0ca8955337a3efc9b680570c5a18c404e80a307d616ec02380630bb22dec11d8c928067013c003802f194e004c5d294d9112a4d8c44e883906de002c61a89fb162a07dc233803318ae04a402a808d03021acc64d89e509b226043b994c30146043c06380cb0209015665394d9113a2c5463284330196320a019c02f066a012c043402f802607dc2338033063a0cb418f808300aa2b7c017934b28e9015600981f708ce1f9402a856928ca23fc1ae8b990ada4d8c046806718ba518c5cb4067859227640ec835280ab3edc025c03d1ea900ce00981f708ce621c44e8907005e276ca1088e909ee13ec29683891f6e020c3649488805f004c23381f70fca12fc2b440078022004c005804f08ce001c1ae8033162a30d47d8802f139a22549b1809e805f05d4a939729063a00bc2a84033801600cc03381a5185d00ce003804f006614148914033802623a4041800706ba004423380330a0a2c3a019c01303ee1f9401994e70ad60c7447f803d26c602340894033802607dc059804d00ba098404680c92b3621b40a99a30805f609c0f789e6800f0614027800700663e8c5d184670026) (q (ReplayFast.packedGroup 6 0x18400790d9231e140c0c487650496005200cc00d001600d400299e100ce083c00887792176122400c843b243e01f200ec00d001613dc020800533c2019c1ae837905be00cc0188065083a0034005800533c2019c0208033000e00bc007c00b001d001e006800b00820014cf080670a0600bc01a800b000e085c3eb80190036018400a87411356195c00e4031806a002c3eb806700060ea40648659012a006402c874107a6006c99280150db206e2017c00b006a14d40678047006200bc0504041801a001402580bc807f13fc01bd7f7012a019401f4033801600d40198037007603fc00b4035801600d2012c01903ce011a011c03509ee00043f1806f02ba398c0114013865e405a006c013001a00ac00280248027001420f800d09ee0004006800b002613a4194805a8007000c020400980060022039c003035d01c6001867e806b000c01a40698006020a033c00301d90186001979880bf000cb5a405b80062812012c00300490166001878880af000cbb940538006341a028c0031325013e0018990809b000c582404980062cca023c003198101160018b2c8087000c68a403f8006333a01ec0031a3500ee0018cd88073000c5984037800628e2019c003146d00c60018a1a805f000c50c402d80062c82011c00319e9007e0018b24803b000c678401b8006332200cc00319a9005e0018d12802b000c681400f800633ea006c005001e005c0068413048200548cc91910056094c88d80110442168400c82b323410066001802b0826464480b80450bb2002c01a98e126e6102c45181f523261fcc0b185c32c12007427e8ce8802b003c00b800d0006002c66685d921fa00544848d06802f107400640158006002c47680353352195c2ae400f807a0036120800d001e4664039801905fa02ba007c00301f6085c0058035001e23b466680670cb21704436881f0006002c47681f5006a048487e809502a64b72007c04b0016003c001800d0c1a012c0058015002e635c226843f08a2100c0178079068d005e306800b089a1144044401580060034005860d009603ec00a98d700560b9c0348424802b003407d8739335e183400d822d332e0122006c00d05ce0be400b801f005213dc208801500ce000c0088029001607cc01684ad0071005600190d90016021401d918e801b005c00f8073005213dc07d802300ce016c0088029001607cc05a82df001a0052011c00300160044110808b0109007e03982410df61044204919d0ae6464200bc00309ee002c01a81510016012c00781dd0096005a00dc0030016006c01a401789ee000c0058035043e005a007c067001d006e6bb8e391b161f5c04a401980c246748d09191136600ac25a9016802f000c00580350162021a006c003016e003200ac00309ee27442d98011002a00b45d6801b0a5a096c2aa82bf03ce201c672887d112a08fa00ac0031b6d003e00b80038416001400c838d0006003c0298029009a098401840038032003c002803d071a082cccd824d0002000c1df806d03a2005418c8057006e0002001c00f000a00641c680030826014c143801e8033003c002803d0416084c1268019083a0bf417383550e3a00ca00cc20b001e001401e824d0426000c00c841300a6008c17283550e3a08848c8906f00b2463a011c20b0002004c00780050006014c00c82870652104c00fd0d90442464483781c3231d006617b820b05f2003c002803d3336104c02982130442093416f87630e3a01cc86c917d2322010c8d0400f8056003c10582fd000209f40078029000a0064ceb8061084900660238005071a003c03a802900c2017a007c047000a67bc015820b008e00141c683bf03a2001c029804d2cae66d40118213007e017c285801925b6003c00f825a8033011cb2b80050046014c1c6804d000e000401f805f0a16132410b83bf03d60984cda807733ae020433d886d26c60054483893500a212a403d400f857e011cb2b8053071a0134003800100be142c001821707821edc1df81d104c24b6c27a962100fe013c32c80190556003c4348323060d017e39c84252832675c03b403f800a011c109838d07821edc1df81d1039e001cb2b99b5004603a41738fab2c4a0c5c0f892db0aa60c6c0df801f152e4772011c20b008e0e3400283bf03d6014c0268261000e085ccda80231eaa000401f80150cb20aac4369363120e24d4254801900f5015e0288245065e017c03840158002005405c40518cb20062027c001011e00540998072804700147aa8047071a66d40368075077e013c02881cf03a200ac1058213042201dc96d808d05ce1af42ca80570046042c04986a708490236002802b008e0e341058001017601b403a8077336a3d540298221007e0c243b680a70492409a024c02b273d011e023820b0002001405f4047808e082c00083290025001e07d8006808f001403980490416011c17e802913664f72023c005041601cc86c814b008d022e04590d88093014c002802b0422082c01f82fd0052045c0248196807f014c001906f00e6088414390d901160be417383e7007d022e8ce8599234201848c8804305a6047a024c061034e1094ceb80490c5d011e2d98013008e08fa00ac2a1002901c61508070801f0a84007405d8462017203cc2a100f1021615086728107021402e407f894e017203bc1e100b9) (ReplayFast.packedGroup 3 0x5fbc031806880230034005800533c2019c020801523320184c298024801f002c0068005000e0f043db83bf03a2000c020802b0022003c02980570f7a563401084a32bfe098a007c00d006a002c002800707821ee43da87b7077e07443eb80030082466404a801900c1001e0018005005606ea001c035001a002c0208005256e13dc0018043007a1f8c01b4003801a002c020800533c2019c00e83bf039e000c032805d00da0984129805500d60054003802530a6003a00ac00b00660da401d4003801a00d40058005003a0f043dc87b50f6e0efc0e887d7005213dc02099e100ce000c00880c90cb2025411080190036))) (q (ReplayFast.packedGroup 2 0x240413394690c6220d436986d70dfe0b8c1a480c1022220340134001801600ac0028041000600040398023002e01bc0094003801600d40068041000a4adc0018043007a1f8c01f4003801a002c001820d041e01040028007077e0f040e781d10f6e1ee4007806500ba01b4130805500d60044029805700e2) (q (ReplayFast.packedGroup 1 0xe006803500160004020800900ca19641d48337008a00e427f81f90fc6013c02886e32f9e1de40338049005a017c4d385350e8205944dd87c311fe) (ReplayFast.packedGroup 0 0xd40058001008a07e4020803909fe000c0268b71003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39521 : (runProg 6 (evenMask 217) (s39521,get4 s39521 0) p39521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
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
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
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
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h24 h42 h82 h88 h90 h100 h102 h104
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s39521 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,Z6733,(R u1 Z3 1)⟩,⟨(R u79 Z787 79),(R Z4241 u120 120),Z7586,(R u79 Z787 79)⟩,⟨(R Z1817 u103 103),(R Z5171 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2695 u120 120),(R (R (R Z5819 u42 42) u103 103) u112 112),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u1 Z201 1),Z3578,(R (R Z6957 u24 24) u88 88),(R u1 Z201 1)⟩,⟨(R Z1072 u81 81),(R Z4504 u120 120),Z7733,(R Z1072 u81 81)⟩,⟨Z2112,(R Z5287 u103 103),Z2112,Z2112⟩,⟨(R u49 Z2920 49),Z5996,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3759,Z7122,(R u65 Z437 65)⟩,⟨Z1341,(R Z4766 u72 72),Z1341,Z1341⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5402 u42 42),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3079,Z6332,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z660 79),(R Z3946 u42 42),(R (R Z7491 u24 24) u88 88),(R u79 Z660 79)⟩,⟨(R u90 Z1531 90),(R (R Z4894 u72 72) u112 112),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2525 113),(R Z5636 u42 42),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3212,Z6516,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3399,(R (R Z6802 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z940,Z4272,Z7637,Z940⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5191 u120 120),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2739 113),(R Z5842 u42 42),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z255,Z3620,Z6989,Z255⟩,⟨Z1129,Z4545,Z7789,Z1129⟩,⟨Z2168,Z5306,Z2168,Z2168⟩,⟨Z2965,Z6064,Z2965,Z2965⟩⟩,⟨⟨(R Z507 u76 76),Z3800,(R (R Z7315 u24 24) u88 88),(R Z507 u76 76)⟩,⟨Z1401,(R Z4787 u72 72),Z1401,Z1401⟩,⟨Z2339,Z5441,Z2339,Z2339⟩,⟨Z3109,(R (R Z6367 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨Z702,(R Z4008 u72 72),(R (R Z7511 u24 24) u88 88),Z702⟩,⟨Z1550,Z5067,Z1550,Z1550⟩,⟨(R u49 Z2547 49),Z5661,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3235 63),Z6556,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z88,Z3463,Z6837,Z88⟩,⟨Z970,Z4312,Z7687,Z970⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5211,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u102 Z2787 102),(R Z5860 u120 120),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z294 u72 72),Z3666,Z7036,(R Z294 u72 72)⟩,⟨Z1248,(R (R Z4661 u42 42) u120 120),Z7850,Z1248⟩,⟨Z2184,Z5340,Z2184,Z2184⟩,⟨Z3003,Z6123,Z3003,Z3003⟩⟩,⟨⟨(R u12 Z569 12),Z3832,(R (R Z7407 u24 24) u88 88),(R u12 Z569 12)⟩,⟨(R u90 Z1435 90),(R Z4812 u72 72),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2380,(R Z5486 u103 103),Z2380,Z2380⟩,⟨(R u63 Z3128 63),(R (R Z6394 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4128,(R (R Z7529 u24 24) u88 88),(R u15 Z730 15)⟩,⟨(R Z1654 u88 88),Z5086,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2609 49),(R Z5706 u120 120),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3254 127),Z6611,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z139,Z3524,Z6897,Z139⟩,⟨Z1023,Z4424,Z7710,Z1023⟩,⟨(R u102 Z1975 102),(R Z5250 u103 103),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2824 63),Z5934,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3724,(R (R Z7087 u24 24) u88 88),(R Z375 u40 40)⟩,⟨(R u90 Z1320 90),(R Z4716 u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2217,Z5367,Z2217,Z2217⟩,⟨(R u63 Z3035 63),(R (R Z6238 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z619 15),Z3873,Z7444,(R u15 Z619 15)⟩,⟨Z1503,(R (R Z4855 u72 72) u112 112),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5587,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3184,Z6460,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z751 79),Z4191,(R (R Z7559 u24 24) u88 88),(R u79 Z751 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5134 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2658,(R Z5739 u112 112),Z2658,Z2658⟩,⟨(R u63 Z3271 63),Z6688,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3357,Z6746,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4247,Z7595,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z5175 u42 42) u120 120),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u49 Z2706 49),(R (R Z5824 u103 103) u112 112),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3593,Z6961,(R u65 Z221 65)⟩,⟨Z1084,(R Z4523 u103 103),Z7746,Z1084⟩,⟨Z2119,(R Z5292 u42 42),Z2119,Z2119⟩,⟨(R u49 Z2929 49),Z6015,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3763,Z7133,(R u65 Z452 65)⟩,⟨Z1364,(R Z4771 u72 72),Z1364,Z1364⟩,⟨(R u100 Z2282 100),(R Z5408 u112 112),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3087,(R (R Z6350 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z677,Z3966,(R (R Z7498 u24 24) u88 88),Z677⟩,⟨Z1535,(R (R Z4899 u72 72) u112 112),Z1535,Z1535⟩,⟨(R u113 Z2530 113),(R Z5643 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3218,Z6527,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3420,Z6807,(R u1 Z37 1)⟩,⟨Z950,(R Z4288 u42 42),Z7641,Z950⟩,⟨Z1885,Z5196,Z1885,Z1885⟩,⟨Z2750,(R Z5846 u42 42),Z2750,Z2750⟩⟩,⟨⟨Z264,Z3637,Z6993,Z264⟩,⟨(R Z1150 u24 24),(R (R Z4624 u42 42) u103 103),Z7813,(R Z1150 u24 24)⟩,⟨Z2172,(R Z5310 u120 120),Z2172,Z2172⟩,⟨(R Z2987 u26 26),Z6080,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3813,(R (R Z7319 u24 24) u88 88),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1411 12),(R Z4793 u72 72),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2345,Z5452,Z2345,Z2345⟩,⟨Z3115,(R (R Z6378 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z710,(R Z4032 u72 72),(R (R Z7516 u24 24) u88 88),Z710⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5071,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z5689 u42 42) u112 112),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3239 63),Z6564,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,Z6862,(R u1 Z100 1)⟩,⟨Z990,(R Z4340 u103 103),Z7692,Z990⟩,⟨(R u102 Z1957 102),(R Z5218 u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2797,(R Z5865 u112 112),Z2797,Z2797⟩⟩,⟨⟨(R u15 Z308 15),Z3684,Z7069,(R u15 Z308 15)⟩,⟨(R u90 Z1262 90),(R Z4672 u42 42),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2189,(R Z5348 u112 112),Z2189,Z2189⟩,⟨(R u90 Z3007 90),Z6135,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u12 Z579 12),Z3847,Z7411,(R u12 Z579 12)⟩,⟨Z1452,(R (R Z4835 u72 72) u120 120),Z1452,Z1452⟩,⟨Z2384,(R (R Z5490 u42 42) u112 112),Z2384,Z2384⟩,⟨(R u127 Z3151 127),(R (R Z6400 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4148,(R (R Z7535 u24 24) u88 88),(R u15 Z738 15)⟩,⟨Z1659,(R Z5098 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2623 113),(R Z5727 u103 103),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3258 127),Z6623,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3539,Z6927,(R u12 Z149 12)⟩,⟨Z1038,Z4448,Z7720,Z1038⟩,⟨(R Z1998 u40 40),Z5256,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2850 127),Z5960,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3730,(R (R Z7093 u24 24) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1324 90),Z4731,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2230,Z5371,Z2230,Z2230⟩,⟨(R u127 Z3049 127),Z6256,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z630 15),Z3878,Z7449,(R u15 Z630 15)⟩,⟨Z1510,(R (R (R Z4876 u42 42) u72 72) u103 103),Z1510,Z1510⟩,⟨(R Z2478 u40 40),(R Z5600 u103 103),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3191,Z6475,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z757 79),Z4205,(R (R Z7563 u24 24) u88 88),(R u79 Z757 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5140 u103 103),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2668 u36 36),(R Z5743 u112 112),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u127 Z3291 127),Z6700,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,Z6781,(R u65 Z19 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4252,Z7621,(R u90 (R u82 Z907 82) 90)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5180 u120 120),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u49 Z2717 49),(R (R Z5833 u103 103) u112 112),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3604,Z6972,(R u65 Z232 65)⟩,⟨(R u82 Z1107 82),Z4532,Z7764,(R u82 Z1107 82)⟩,⟨Z2131,(R Z5297 u42 42),Z2131,Z2131⟩,⟨(R u113 Z2943 113),Z6024,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u12 Z470 12),Z3769,Z7163,(R u12 Z470 12)⟩,⟨Z1382,(R Z4778 u72 72),Z1382,Z1382⟩,⟨Z2302,(R (R Z5412 u112 112) u120 120),Z2302,Z2302⟩,⟨Z3094,(R (R Z6356 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨Z688,(R Z3985 u72 72),(R (R Z7502 u24 24) u88 88),Z688⟩,⟨(R u90 Z1539 90),(R Z4903 u72 72),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2535 113),(R Z5650 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3224,Z6536,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3437,Z6819,(R u1 Z44 1)⟩,⟨Z961,(R Z4300 u112 112),Z7656,Z961⟩,⟨(R Z1893 u38 38),Z5202,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2764,(R (R Z5850 u42 42) u120 120),Z2764,Z2764⟩⟩,⟨⟨(R Z272 u38 38),Z3644,Z6999,(R Z272 u38 38)⟩,⟨Z1155,(R (R Z4640 u103 103) u120 120),Z7834,Z1155⟩,⟨Z2176,Z5315,Z2176,Z2176⟩,⟨(R (R Z2991 u26 26) u42 42),Z6095,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z550 79),Z3820,Z7351,(R u79 Z550 79)⟩,⟨(R u90 Z1421 90),(R Z4797 u72 72),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2352,(R Z5460 u112 112),Z2352,Z2352⟩,⟨Z3119,(R (R Z6383 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨Z715,(R (R Z4040 u72 72) u120 120),(R (R Z7520 u24 24) u88 88),Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5076,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z5696,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u63 Z3245 63),Z6580,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,Z6880,(R u65 Z116 65)⟩,⟨(R u82 Z999 82),Z4348,Z7696,(R u82 Z999 82)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5236,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2806,(R (R Z5870 u112 112) u120 120),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z317 15),Z3701,Z7074,(R u15 Z317 15)⟩,⟨(R u90 Z1268 90),Z4688,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2197,Z5352,Z2197,Z2197⟩,⟨Z3012,Z6151,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z584 12),Z3858,Z7431,(R u12 Z584 12)⟩,⟨Z1482,(R (R Z4842 u42 42) u72 72),Z1482,Z1482⟩,⟨(R u102 Z2394 102),(R Z5495 u112 112),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3162 127),Z6416,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4172,(R (R Z7542 u24 24) u88 88),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5116,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z5731 u103 103),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3263 127),Z6660,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3553,(R (R Z6948 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z1052,Z4464,Z7725,Z1052⟩,⟨Z2095,Z5262,Z2095,Z2095⟩,⟨(R Z2880 u40 40),(R (R Z5975 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z3739,Z7103,(R u1 Z414 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z4753 u72 72),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2238,(R (R Z5393 u103 103) u112 112),Z2238,Z2238⟩,⟨(R u127 Z3057 127),Z6276,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),Z3882,Z7456,(R u79 Z645 79)⟩,⟨Z1520,(R (R Z4884 u42 42) u72 72),Z1520,Z1520⟩,⟨(R u49 Z2511 49),Z5606,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3197,Z6488,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z761 15),Z4212,Z7567,(R u15 Z761 15)⟩,⟨Z1785,(R Z5144 u112 112),Z1785,Z1785⟩,⟨(R Z2673 u36 36),(R (R Z5747 u112 112) u120 120),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3317,Z6713,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3393,(R (R Z6795 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z922,Z4261,Z7628,Z922⟩,⟨(R u100 Z1859 100),(R (R Z5187 u112 112) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2731 113),(R Z5838 u42 42),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,Z3616,Z6979,Z244⟩,⟨(R u82 Z1119 82),(R Z4540 u112 112),Z7768,(R u82 Z1119 82)⟩,⟨Z2163,Z5302,Z2163,Z2163⟩,⟨(R u113 Z2955 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3793,(R (R Z7307 u24 24) u88 88),(R u90 Z502 90)⟩,⟨Z1392,(R Z4782 u72 72),Z1392,Z1392⟩,⟨Z2318,(R Z5416 u120 120),Z2318,Z2318⟩,⟨Z3105,(R (R Z6362 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z692,(R Z4000 u72 72),(R (R Z7507 u24 24) u88 88),Z692⟩,⟨(R u90 Z1543 90),Z5061,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2542 49),(R Z5656 u42 42),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3228,Z6549,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,Z6829,(R u65 Z66 65)⟩,⟨(R Z965 u81 81),Z4307,Z7683,(R Z965 u81 81)⟩,⟨(R u102 Z1906 102),Z5206,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2776 u38 38),Z5855,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z283 102),Z3651,Z7027,(R u102 Z283 102)⟩,⟨(R Z1177 u88 88),(R Z4656 u42 42),Z7846,(R Z1177 u88 88)⟩,⟨Z2180,(R Z5323 u112 112),Z2180,Z2180⟩,⟨Z2997,(R (R Z6114 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z557 79),Z3828,(R (R Z7399 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1427,(R (R Z4806 u42 42) u72 72),Z1427,Z1427⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z5481 u42 42) u103 103),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3123,(R (R Z6388 u24 24) u88 88),Z3123,Z3123⟩⟩,⟨⟨Z721,Z4123,(R (R Z7525 u24 24) u88 88),Z721⟩,⟨Z1629,Z5082,Z1629,Z1629⟩,⟨(R u49 Z2596 49),Z5701,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3250 127),Z6591,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,Z6888,(R u65 Z127 65)⟩,⟨(R u82 Z1010 82),(R Z4359 u120 120),Z7704,(R u82 Z1010 82)⟩,⟨(R u102 Z1967 102),(R Z5244 u120 120),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2815 63),(R (R Z5898 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3718,(R (R Z7083 u24 24) u88 88),(R u79 Z343 79)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z4704,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2204,Z5361,Z2204,Z2204⟩,⟨(R u63 Z3024 63),Z6159,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u12 Z588 12),Z3863,Z7440,(R u12 Z588 12)⟩,⟨Z1497,(R (R Z4851 u72 72) u103 103),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5504 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3166 127),Z6444,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4180 u120 120),(R (R Z7554 u24 24) u88 88),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5124 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R (R Z5735 u42 42) u120 120),Z2647,Z2647⟩,⟨(R u63 Z3267 63),Z6676,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z194,Z3560,(R (R Z6953 u24 24) u88 88),Z194⟩,⟨Z1064,(R Z4488 u42 42),Z7729,Z1064⟩,⟨(R Z2107 u42 42),Z5266,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2884 u24 24) u40 40),Z5988,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z423 1),Z3746,Z7116,(R u1 Z423 1)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z4762 u72 72),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2248,(R Z5398 u42 42),Z2248,Z2248⟩,⟨Z3068,(R (R Z6296 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z656 79),Z3886,Z7485,(R u79 Z656 79)⟩,⟨(R u90 Z1527 90),(R (R Z4888 u42 42) u72 72),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2518 49),(R Z5631 u103 103),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3201,Z6500,Z3201,Z3201⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4236,Z7582,(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z1789 u36 36),(R (R Z5165 u42 42) u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2687 100),(R Z5751 u120 120),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3321,Z6721,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,(R (R Z6734 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z4243 u120 120),Z7589,(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5172 u42 42),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2700,(R (R (R Z5820 u42 42) u103 103) u120 120),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z206 1),Z3579,(R (R Z6958 u24 24) u88 88),(R u1 Z206 1)⟩,⟨(R Z1074 u81 81),Z4508,Z7736,(R Z1074 u81 81)⟩,⟨Z2113,(R (R Z5288 u103 103) u112 112),Z2113,Z2113⟩,⟨(R u49 Z2921 49),Z5999,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3760,Z7123,(R u65 Z441 65)⟩,⟨Z1343,(R Z4767 u72 72),Z1343,Z1343⟩,⟨(R u100 Z2270 100),(R Z5404 u112 112),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3082,Z6336,Z3082,Z3082⟩⟩,⟨⟨Z669,Z3950,(R (R Z7495 u24 24) u88 88),Z669⟩,⟨(R u90 Z1532 90),(R (R Z4895 u72 72) u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2526 113),(R Z5637 u42 42),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3214,Z6519,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3412,(R (R Z6803 u24 24) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨Z941,(R Z4284 u103 103),Z7638,Z941⟩,⟨(R u100 Z1864 100),Z5192,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2743 113),(R (R Z5843 u42 42) u112 112),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z258,Z3632,Z6990,Z258⟩,⟨Z1141,Z4547,Z7792,Z1141⟩,⟨Z2169,(R (R Z5307 u112 112) u120 120),Z2169,Z2169⟩,⟨Z2966,Z6068,Z2966,Z2966⟩⟩,⟨⟨Z512,Z3808,(R (R Z7316 u24 24) u88 88),Z512⟩,⟨(R u12 Z1402 12),(R Z4788 u72 72),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2342,(R Z5446 u103 103),Z2342,Z2342⟩,⟨Z3112,(R (R Z6368 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨Z705,(R (R Z4020 u72 72) u103 103),(R (R Z7512 u24 24) u88 88),Z705⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5068,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z5662,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3236 63),Z6558,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3464,Z6838,(R u1 Z89 1)⟩,⟨Z978,Z4320,Z7688,Z978⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5214 u103 103),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2788,Z5862,Z2788,Z2788⟩⟩,⟨⟨Z300,Z3668,(R (R Z7054 u24 24) u88 88),Z300⟩,⟨(R Z1256 u26 26),(R (R Z4663 u42 42) u120 120),Z7852,(R Z1256 u26 26)⟩,⟨Z2186,Z5341,Z2186,Z2186⟩,⟨(R u90 Z3004 90),Z6125,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u12 Z574 12),Z3842,(R (R Z7408 u24 24) u88 88),(R u12 Z574 12)⟩,⟨Z1438,(R Z4827 u72 72),Z1438,Z1438⟩,⟨Z2381,(R Z5487 u103 103),Z2381,Z2381⟩,⟨(R u63 Z3136 63),(R (R Z6396 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4132,(R (R Z7530 u24 24) u88 88),(R u15 Z731 15)⟩,⟨Z1655,Z5087,Z1655,Z1655⟩,⟨(R u49 Z2610 49),Z5707,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3255 127),Z6612,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z141,Z3525,(R (R Z6918 u24 24) u88 88),Z141⟩,⟨Z1025,Z4428,Z7711,Z1025⟩,⟨Z1989,(R Z5251 u42 42),Z1989,Z1989⟩,⟨(R u63 Z2826 63),Z5950,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3725,(R (R Z7090 u24 24) u88 88),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1321 90),(R Z4720 u112 112),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2218,Z5368,Z2218,Z2218⟩,⟨(R u63 Z3036 63),(R (R Z6240 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z620 15),Z3874,Z7445,(R u15 Z620 15)⟩,⟨Z1504,(R (R Z4856 u72 72) u120 120),Z1504,Z1504⟩,⟨(R Z2475 u40 40),(R Z5594 u112 112),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3185,Z6464,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z752 79),Z4192,(R (R Z7560 u24 24) u88 88),(R u79 Z752 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5135 u120 120),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2660,(R Z5740 u120 120),Z2660,Z2660⟩,⟨(R u63 Z3272 63),Z6691,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3359,Z6747,(R u1 Z9 1)⟩,⟨(R u90 (R u82 Z901 82) 90),Z4248,Z7603,(R u90 (R u82 Z901 82) 90)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5176 u42 42),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2707 49),(R Z5826 u103 103),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3595,Z6967,(R u65 Z225 65)⟩,⟨Z1085,(R Z4524 u103 103),Z7759,Z1085⟩,⟨Z2121,(R (R Z5294 u42 42) u112 112),Z2121,Z2121⟩,⟨(R u49 Z2930 49),Z6018,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z455,Z3764,Z7135,Z455⟩,⟨Z1366,(R Z4772 u72 72),Z1366,Z1366⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z5409 u120 120),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3088,(R (R Z6352 u24 24) u88 88),Z3088,Z3088⟩⟩,⟨⟨Z679,Z3970,(R (R Z7499 u24 24) u88 88),Z679⟩,⟨Z1536,(R (R Z4900 u72 72) u112 112),Z1536,Z1536⟩,⟨(R u113 Z2531 113),(R (R Z5647 u112 112) u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3220,Z6528,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3432,Z6815,(R u1 Z39 1)⟩,⟨Z951,Z4292,Z7642,Z951⟩,⟨Z1886,Z5197,Z1886,Z1886⟩,⟨Z2753,(R (R (R Z5847 u42 42) u112 112) u120 120),Z2753,Z2753⟩⟩,⟨⟨(R Z269 u38 38),Z3639,Z6996,(R Z269 u38 38)⟩,⟨(R Z1151 u24 24),(R Z4628 u103 103),Z7814,(R Z1151 u24 24)⟩,⟨Z2173,(R Z5311 u120 120),Z2173,Z2173⟩,⟨(R (R Z2988 u26 26) u42 42),Z6084,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3814,Z7343,(R u15 (R u12 Z519 12) 15)⟩,⟨Z1412,(R Z4794 u72 72),Z1412,Z1412⟩,⟨Z2347,Z5453,Z2347,Z2347⟩,⟨Z3116,(R (R Z6380 u24 24) u88 88),Z3116,Z3116⟩⟩,⟨⟨Z711,(R (R Z4036 u72 72) u112 112),(R (R Z7517 u24 24) u88 88),Z711⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5072,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),(R (R Z5690 u42 42) u120 120),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3241 63),Z6568,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,Z6874,(R u1 Z101 1)⟩,⟨(R Z995 u24 24),(R Z4341 u42 42),Z7693,(R Z995 u24 24)⟩,⟨(R u102 Z1959 102),Z5220,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2798 102),(R Z5867 u120 120),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3686,Z7070,(R u15 Z309 15)⟩,⟨(R u90 Z1264 90),Z4676,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2191,(R Z5349 u120 120),Z2191,Z2191⟩,⟨Z3008,Z6136,Z3008,Z3008⟩⟩,⟨⟨(R u12 Z580 12),Z3848,Z7417,(R u12 Z580 12)⟩,⟨Z1470,(R Z4836 u72 72),Z1470,Z1470⟩,⟨(R u102 Z2391 102),(R (R Z5491 u42 42) u120 120),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3152 127),Z6404,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4160 u103 103),(R (R Z7537 u24 24) u88 88),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5099 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z5728 u103 103) u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3259 127),Z6624,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3540,(R (R Z6932 u24 24) u88 88),(R u12 Z152 12)⟩,⟨Z1046,Z4452,Z7722,Z1046⟩,⟨(R Z2001 u40 40),Z5257,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2855 u103 103) u120 120),Z5968,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z406,Z3733,(R (R Z7094 u24 24) u88 88),Z406⟩,⟨(R u90 (R u82 Z1325 82) 90),Z4732,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2235,Z5372,Z2235,Z2235⟩,⟨(R u127 Z3050 127),Z6260,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z631 15),Z3879,Z7450,(R u15 Z631 15)⟩,⟨Z1514,(R (R (R Z4879 u72 72) u103 103) u112 112),Z1514,Z1514⟩,⟨(R Z2479 u40 40),(R Z5601 u42 42),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3194,Z6476,Z3194,Z3194⟩⟩,⟨⟨Z758,Z4208,(R (R Z7564 u24 24) u88 88),Z758⟩,⟨Z1765,(R Z5141 u42 42),Z1765,Z1765⟩,⟨(R Z2670 u36 36),(R Z5744 u120 120),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u127 Z3294 127),Z6703,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,Z6788,(R u65 Z20 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z4253,Z7624,(R u90 (R u82 Z908 82) 90)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5181,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u49 Z2719 49),(R (R Z5834 u103 103) u112 112),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,Z6973,(R u65 Z237 65)⟩,⟨(R u82 Z1108 82),Z4533,Z7765,(R u82 Z1108 82)⟩,⟨Z2133,(R Z5299 u112 112),Z2133,Z2133⟩,⟨(R u113 Z2946 113),Z6028,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3771,Z7164,(R (R Z484 u26 26) u42 42)⟩,⟨Z1388,(R Z4779 u72 72),Z1388,Z1388⟩,⟨Z2312,(R Z5413 u112 112),Z2312,Z2312⟩,⟨Z3096,(R (R Z6358 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z689,(R Z3987 u72 72),(R (R Z7503 u24 24) u88 88),Z689⟩,⟨Z1540,Z5057,Z1540,Z1540⟩,⟨(R u113 Z2537 113),(R Z5651 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3225,Z6539,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,Z6825,(R u65 Z62 65)⟩,⟨Z962,(R Z4301 u120 120),Z7676,Z962⟩,⟨(R Z1894 u38 38),Z5203,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2766,(R (R Z5851 u42 42) u120 120),Z2766,Z2766⟩⟩,⟨⟨(R Z273 u38 38),Z3645,Z7004,(R Z273 u38 38)⟩,⟨Z1167,(R Z4644 u103 103),Z7835,Z1167⟩,⟨Z2177,Z5316,Z2177,Z2177⟩,⟨Z2992,Z6096,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z551 79),Z3823,Z7369,(R u79 Z551 79)⟩,⟨(R u90 Z1422 90),(R Z4798 u72 72),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2358,(R Z5461 u120 120),Z2358,Z2358⟩,⟨Z3120,(R (R Z6384 u24 24) u88 88),Z3120,Z3120⟩⟩,⟨⟨Z718,(R Z4044 u72 72),(R (R Z7521 u24 24) u88 88),Z718⟩,⟨Z1606,Z5077,Z1606,Z1606⟩,⟨(R u113 (R u82 Z2577 82) 113),Z5697,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u63 Z3247 63),Z6584,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,Z6882,(R u65 Z117 65)⟩,⟨(R u82 Z1000 82),Z4352,Z7697,(R u82 Z1000 82)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5239 u103 103),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z2808 63),(R Z5871 u112 112),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3703,Z7077,(R u15 Z318 15)⟩,⟨Z1277,Z4692,Z1277,Z1277⟩,⟨Z2198,(R Z5356 u42 42),Z2198,Z2198⟩,⟨Z3018,Z6152,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z585 12),Z3860,Z7433,(R u12 Z585 12)⟩,⟨Z1494,(R (R Z4845 u72 72) u112 112),Z1494,Z1494⟩,⟨(R Z2397 u112 112),Z5497,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3163 127),Z6420,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4173 u112 112),(R (R Z7543 u24 24) u88 88),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5119 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R Z5732 u42 42),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3264,Z6668,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3555,(R (R Z6949 u24 24) u88 88),(R u100 Z177 100)⟩,⟨Z1053,Z4468,Z7726,Z1053⟩,⟨Z2096,Z5263,Z2096,Z2096⟩,⟨(R Z2881 u24 24),(R (R Z5976 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z415 1),Z3741,Z7107,(R u1 Z415 1)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z4756 u72 72),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2240,(R (R Z5394 u103 103) u120 120),Z2240,Z2240⟩,⟨(R u127 Z3061 127),Z6280,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z646 79),Z3883,Z7467,(R u79 Z646 79)⟩,⟨(R Z1521 u26 26),(R (R (R Z4885 u42 42) u72 72) u112 112),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2513 49),Z5607,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3198,Z6492,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z762 15),(R Z4224 u103 103),Z7568,(R u15 Z762 15)⟩,⟨(R Z1786 u36 36),(R Z5145 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2681 100),(R Z5748 u112 112),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3318,(R (R Z6717 u24 24) u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3394,(R (R Z6796 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z924,Z4263,Z7630,Z924⟩,⟨(R u100 Z1860 100),(R Z5188 u112 112),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2732 113),(R (R Z5839 u42 42) u112 112),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z247,Z3617,Z6981,Z247⟩,⟨(R u82 Z1120 82),(R Z4541 u120 120),Z7771,(R u82 Z1120 82)⟩,⟨Z2164,(R Z5303 u112 112),Z2164,Z2164⟩,⟨(R u113 Z2956 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z503,Z3794,(R (R Z7308 u24 24) u88 88),Z503⟩,⟨Z1393,(R Z4783 u72 72),Z1393,Z1393⟩,⟨Z2319,Z5417,Z2319,Z2319⟩,⟨Z3106,(R (R Z6363 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z693,(R Z4004 u72 72),(R (R Z7508 u24 24) u88 88),Z693⟩,⟨(R u90 Z1544 90),Z5062,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2543 49),Z5658,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3229,Z6551,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3458,Z6834,(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z966 u81 81),Z4308,Z7684,(R Z966 u81 81)⟩,⟨(R u102 Z1907 102),Z5207,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2777 u38 38),(R (R Z5857 u112 112) u120 120),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z290,Z3661,Z7031,Z290⟩,⟨(R Z1179 u88 88),(R (R Z4657 u42 42) u112 112),Z7847,(R Z1179 u88 88)⟩,⟨Z2181,(R Z5324 u120 120),Z2181,Z2181⟩,⟨(R u90 Z2998 90),(R (R Z6116 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z562 u76 76),Z3829,(R (R Z7400 u24 24) u88 88),(R Z562 u76 76)⟩,⟨Z1429,(R (R Z4809 u72 72) u112 112),Z1429,Z1429⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5483 u103 103),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3124,(R (R Z6390 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z722,Z4124,(R (R Z7526 u24 24) u88 88),Z722⟩,⟨(R Z1630 u24 24),Z5083,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2597 49),(R Z5703 u112 112),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3251 127),Z6595,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3519,Z6889,(R u65 Z128 65)⟩,⟨(R u82 Z1011 82),(R Z4360 u120 120),Z7707,(R u82 Z1011 82)⟩,⟨(R u102 Z1968 102),Z5245,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2820 63),Z5910,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z354,Z3719,(R (R Z7084 u24 24) u88 88),Z354⟩,⟨(R u90 Z1317 90),Z4708,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2205,Z5362,Z2205,Z2205⟩,⟨(R u63 Z3025 63),Z6163,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u12 Z590 12),Z3864,Z7441,(R u12 Z590 12)⟩,⟨Z1499,(R (R Z4852 u42 42) u72 72),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5505 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3177,Z6448,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z748 79),Z4184,(R (R Z7556 u24 24) u88 88),(R u79 Z748 79)⟩,⟨Z1712,Z5125,Z1712,Z1712⟩,⟨Z2652,(R Z5736 u42 42),Z2652,Z2652⟩,⟨(R u63 Z3268 63),Z6677,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3561,(R (R Z6954 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z1065,Z4492,Z7730,Z1065⟩,⟨(R Z2108 u42 42),Z5267,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2885 u24 24) u40 40),Z5991,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z424 1),Z3749,Z7118,(R u1 Z424 1)⟩,⟨(R u90 Z1333 90),(R Z4763 u72 72),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u12 Z2249 12),(R (R Z5399 u42 42) u112 112),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3071,Z6304,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z657 79),Z3902,Z7487,(R u79 Z657 79)⟩,⟨Z1528,(R (R Z4890 u72 72) u112 112),Z1528,Z1528⟩,⟨(R u49 Z2520 49),(R Z5633 u42 42),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3203,Z6503,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z766 15),(R Z4237 u112 112),Z7583,(R u15 Z766 15)⟩,⟨(R u100 Z1799 100),(R (R Z5168 u103 103) u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2688,Z5752,Z2688,Z2688⟩,⟨Z3323,Z6726,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,Z6737,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4244 u120 120),Z7593,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1847 100),(R Z5173 u42 42),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2701 49),(R (R Z5821 u42 42) u103 103),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3589,Z6959,(R u1 Z211 1)⟩,⟨(R Z1075 u81 81),Z4512,Z7739,(R Z1075 u81 81)⟩,⟨Z2115,(R Z5290 u103 103),Z2115,Z2115⟩,⟨(R u49 Z2926 49),Z6000,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3761,Z7124,(R u65 Z447 65)⟩,⟨Z1356,(R Z4768 u72 72),Z1356,Z1356⟩,⟨Z2271,(R Z5405 u120 120),Z2271,Z2271⟩,⟨Z3085,Z6344,Z3085,Z3085⟩⟩,⟨⟨Z671,Z3954,(R (R Z7496 u24 24) u88 88),Z671⟩,⟨(R u90 Z1533 90),(R Z4897 u72 72),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2527 113),(R Z5639 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3215,Z6520,Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z35,Z3417,(R (R Z6804 u24 24) u88 88),Z35⟩,⟨Z948,(R Z4285 u42 42),Z7639,Z948⟩,⟨(R u100 Z1868 100),Z5193,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2744 113),(R (R Z5844 u42 42) u120 120),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z259,Z3633,Z6991,Z259⟩,⟨Z1145,Z4548,Z7796,Z1145⟩,⟨Z2170,(R Z5308 u112 112),Z2170,Z2170⟩,⟨Z2976,Z6071,Z2976,Z2976⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3810,(R (R Z7317 u24 24) u88 88),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1403,(R (R Z4791 u72 72) u103 103),Z1403,Z1403⟩,⟨Z2343,(R Z5447 u42 42),Z2343,Z2343⟩,⟨Z3113,(R (R Z6370 u24 24) u88 88),Z3113,Z3113⟩⟩,⟨⟨Z706,(R (R Z4024 u42 42) u72 72),(R (R Z7513 u24 24) u88 88),Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5069 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2568 113),(R Z5687 u42 42),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3237 63),Z6559,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,Z6846,(R u1 Z91 1)⟩,⟨Z979,Z4324,Z7689,Z979⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5215 u42 42),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u102 Z2789 102),(R (R Z5863 u112 112) u120 120),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3670,Z7063,(R u15 Z302 15)⟩,⟨(R Z1259 u26 26),(R (R Z4664 u42 42) u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2187,(R Z5344 u103 103),Z2187,Z2187⟩,⟨Z3005,Z6131,Z3005,Z3005⟩⟩,⟨⟨(R u12 Z576 12),Z3843,(R (R Z7409 u24 24) u88 88),(R u12 Z576 12)⟩,⟨(R Z1445 u76 76),(R (R Z4831 u42 42) u72 72),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u102 Z2382 102),(R Z5488 u42 42),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3138 63),(R (R Z6398 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4140,(R (R Z7531 u24 24) u88 88),(R u15 Z732 15)⟩,⟨(R Z1656 u88 88),(R Z5094 u103 103),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2621 113),(R (R Z5725 u42 42) u103 103),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3256 127),Z6615,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3536,Z6920,(R u12 Z146 12)⟩,⟨Z1027,(R Z4440 u103 103),Z7718,Z1027⟩,⟨Z1990,(R Z5254 u112 112),Z1990,Z1990⟩,⟨Z2829,Z5956,Z2829,Z2829⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3727,(R (R Z7091 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z4724 u120 120),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2219,(R Z5369 u112 112),Z2219,Z2219⟩,⟨(R u63 Z3037 63),Z6244,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z621 15),Z3875,Z7447,(R u15 Z621 15)⟩,⟨Z1508,(R Z4857 u72 72),Z1508,Z1508⟩,⟨(R Z2476 u40 40),Z5596,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3186,Z6472,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z753 79),Z4196,(R (R Z7561 u24 24) u88 88),(R u79 Z753 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5136,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2662,Z5741,Z2662,Z2662⟩,⟨(R u63 Z3273 63),Z6695,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3372,(R (R Z6765 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u90 (R u82 Z904 82) 90),Z4249,Z7606,(R u90 (R u82 Z904 82) 90)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5177 u42 42),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2712 49),(R (R Z5828 u103 103) u112 112),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3596,Z6969,(R u65 Z226 65)⟩,⟨Z1086,(R Z4525 u42 42),Z7760,Z1086⟩,⟨Z2125,(R (R Z5295 u42 42) u120 120),Z2125,Z2125⟩,⟨(R u49 Z2932 49),Z6019,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,Z3765,Z7148,Z459⟩,⟨Z1369,(R Z4773 u72 72),Z1369,Z1369⟩,⟨Z2295,Z5410,Z2295,Z2295⟩,⟨Z3091,(R (R Z6353 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z680,(R Z3980 u72 72),(R (R Z7500 u24 24) u88 88),Z680⟩,⟨(R u90 Z1537 90),(R (R Z4901 u72 72) u120 120),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2532 113),(R Z5648 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3221,Z6532,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3434,Z6816,(R u1 Z40 1)⟩,⟨Z952,Z4296,Z7648,Z952⟩,⟨Z1891,(R Z5200 u103 103),Z1891,Z1891⟩,⟨Z2755,(R (R Z5848 u42 42) u112 112),Z2755,Z2755⟩⟩,⟨⟨(R Z270 u38 38),Z3641,Z6997,(R Z270 u38 38)⟩,⟨(R Z1153 u24 24),(R Z4632 u103 103),Z7816,(R Z1153 u24 24)⟩,⟨Z2174,Z5312,Z2174,Z2174⟩,⟨(R (R Z2989 u26 26) u42 42),Z6087,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z524 15),Z3816,Z7348,(R u15 Z524 15)⟩,⟨(R u12 Z1413 12),(R (R Z4795 u72 72) u112 112),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2348,(R Z5456 u103 103),Z2348,Z2348⟩,⟨Z3117,(R (R Z6381 u24 24) u88 88),Z3117,Z3117⟩⟩,⟨⟨Z712,(R (R Z4037 u72 72) u120 120),(R (R Z7518 u24 24) u88 88),Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5073,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z5692 u42 42),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u63 Z3242 63),Z6571,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,Z6876,(R u1 Z104 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4343 u42 42),Z7694,(R (R Z996 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5221,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u102 Z2799 102),Z5868,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u15 Z314 15),Z3688,Z7071,(R u15 Z314 15)⟩,⟨(R u90 Z1265 90),(R Z4680 u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2192,Z5350,Z2192,Z2192⟩,⟨(R u90 Z3009 90),Z6139,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u12 Z581 12),Z3849,Z7424,(R u12 Z581 12)⟩,⟨Z1471,(R Z4837 u72 72),Z1471,Z1471⟩,⟨(R u102 Z2392 102),(R Z5492 u42 42),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3153 127),Z6408,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4164 u42 42),(R (R Z7538 u24 24) u88 88),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5100,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z5729 u103 103) u120 120),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3260 127),Z6628,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3542,(R (R Z6946 u24 24) u88 88),(R u12 Z155 12)⟩,⟨Z1048,(R Z4456 u112 112),Z7723,Z1048⟩,⟨(R Z2002 u40 40),(R Z5260 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2860,Z5972,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z408 1),Z3735,Z7097,(R u1 Z408 1)⟩,⟨(R u90 Z1326 90),(R Z4751 u72 72),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2236,(R (R Z5390 u42 42) u103 103),Z2236,Z2236⟩,⟨(R u127 Z3051 127),Z6264,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z632 15),Z3880,Z7451,(R u15 Z632 15)⟩,⟨Z1515,(R (R (R Z4880 u72 72) u103 103) u120 120),Z1515,Z1515⟩,⟨(R u49 Z2509 49),(R Z5604 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3195,Z6482,Z3195,Z3195⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4209,(R (R Z7565 u24 24) u88 88),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1782,Z5142,Z1782,Z1782⟩,⟨(R Z2671 u36 36),Z5745,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨(R u127 Z3297 127),Z6706,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R (R Z6793 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u82 (R Z913 u81 81) 82),Z4255,Z7625,(R u82 (R Z913 u81 81) 82)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5184 u120 120),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2724,(R (R Z5835 u103 103) u120 120),Z2724,Z2724⟩⟩,⟨⟨(R u65 Z238 65),Z3614,Z6977,(R u65 Z238 65)⟩,⟨(R u82 Z1109 82),Z4535,Z7766,(R u82 Z1109 82)⟩,⟨Z2134,(R Z5300 u120 120),Z2134,Z2134⟩,⟨(R u113 Z2952 113),Z6044,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3773,Z7165,(R u90 Z491 90)⟩,⟨Z1389,(R (R Z4780 u72 72) u112 112),Z1389,Z1389⟩,⟨Z2313,(R Z5414 u112 112),Z2313,Z2313⟩,⟨Z3099,(R (R Z6360 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z690,(R Z3988 u72 72),(R (R Z7504 u24 24) u88 88),Z690⟩,⟨Z1541,Z5058,Z1541,Z1541⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5652,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3226,Z6540,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,Z6826,(R u65 Z63 65)⟩,⟨Z963,(R Z4304 u120 120),Z7680,Z963⟩,⟨(R Z1896 u38 38),(R Z5204 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2768,(R Z5852 u42 42),Z2768,Z2768⟩⟩,⟨⟨Z281,Z3647,Z7012,Z281⟩,⟨Z1168,(R Z4648 u103 103),Z7841,Z1168⟩,⟨Z2178,(R Z5319 u103 103),Z2178,Z2178⟩,⟨Z2994,Z6100,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z555 79),Z3826,Z7389,(R u79 Z555 79)⟩,⟨(R u90 Z1424 90),(R Z4802 u72 72),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2364,Z5462,Z2364,Z2364⟩,⟨Z3121,(R (R Z6386 u24 24) u88 88),Z3121,Z3121⟩⟩,⟨⟨Z719,(R Z4048 u72 72),(R (R Z7522 u24 24) u88 88),Z719⟩,⟨(R Z1627 u24 24),(R Z5080 u103 103),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2594,(R Z5698 u112 112),Z2594,Z2594⟩,⟨(R u127 Z3248 127),Z6587,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3510,Z6883,(R u65 Z118 65)⟩,⟨Z1004,(R Z4356 u112 112),Z7700,Z1004⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5240 u42 42),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2811 63),(R Z5872 u120 120),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3704,Z7078,(R u15 Z320 15)⟩,⟨(R Z1287 u81 81),(R Z4696 u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2199,(R Z5359 u112 112),Z2199,Z2199⟩,⟨(R u63 Z3019 63),Z6155,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u12 Z586 12),Z3861,Z7436,(R u12 Z586 12)⟩,⟨Z1495,(R (R Z4846 u72 72) u120 120),Z1495,Z1495⟩,⟨Z2401,Z5501,Z2401,Z2401⟩,⟨(R u127 Z3164 127),Z6428,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4175 u112 112),(R (R Z7545 u24 24) u88 88),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5120 u42 42),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R Z5733 u42 42),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3265 63),Z6672,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3557,(R (R Z6950 u24 24) u88 88),(R u100 Z183 100)⟩,⟨Z1057,Z4472,Z7727,Z1057⟩,⟨Z2099,(R Z5264 u112 112),Z2099,Z2099⟩,⟨(R (R Z2882 u24 24) u40 40),Z5980,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z420 1),Z3742,Z7108,(R u1 Z420 1)⟩,⟨(R u90 Z1330 90),(R Z4757 u72 72),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2241,(R Z5395 u103 103),Z2241,Z2241⟩,⟨(R u127 Z3062 127),Z6292,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z647 79),Z3884,Z7478,(R u79 Z647 79)⟩,⟨(R Z1522 u26 26),(R (R (R Z4886 u42 42) u72 72) u120 120),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2514 49),(R (R Z5628 u103 103) u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3199,Z6495,Z3199,Z3199⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z4228 u42 42),Z7576,(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z1787 u36 36),Z5146,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2682,(R Z5749 u112 112),Z2682,Z2682⟩,⟨Z3319,Z6719,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3395,(R (R Z6798 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z937,Z4264,Z7633,Z937⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5189 u112 112),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2733 113),(R (R Z5840 u42 42) u120 120),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z249,Z3618,Z6982,Z249⟩,⟨(R u82 Z1121 82),(R Z4543 u120 120),Z7787,(R u82 Z1121 82)⟩,⟨Z2165,(R Z5304 u120 120),Z2165,Z2165⟩,⟨(R u113 Z2958 113),Z6052,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3795,(R (R Z7309 u24 24) u88 88),(R u90 Z504 90)⟩,⟨Z1394,(R Z4784 u72 72),Z1394,Z1394⟩,⟨Z2327,Z5432,Z2327,Z2327⟩,⟨Z3107,(R (R Z6364 u24 24) u88 88),Z3107,Z3107⟩⟩,⟨⟨Z694,(R Z4005 u72 72),(R (R Z7509 u24 24) u88 88),Z694⟩,⟨(R u90 Z1545 90),(R Z5065 u103 103),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2544 49),(R Z5659 u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3232 63),Z6552,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3460,Z6835,(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z967 u81 81),Z4309,Z7685,(R Z967 u81 81)⟩,⟨(R Z1923 u103 103),Z5209,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R Z2778 u38 38),(R Z5858 u112 112),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3663,Z7032,(R u102 Z291 102)⟩,⟨(R Z1180 u88 88),(R (R Z4659 u42 42) u112 112),Z7848,(R Z1180 u88 88)⟩,⟨Z2182,Z5325,Z2182,Z2182⟩,⟨(R u90 Z3001 90),Z6119,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u12 Z567 12),Z3830,(R (R Z7401 u24 24) u88 88),(R u12 Z567 12)⟩,⟨(R u90 Z1431 90),(R (R Z4810 u72 72) u120 120),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z5484 u103 103) u112 112),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3125 63),(R (R Z6391 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z723,Z4125,(R (R Z7527 u24 24) u88 88),Z723⟩,⟨(R Z1631 u24 24),(R Z5084 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2598 49),(R Z5704 u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3252 127),Z6600,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3521,Z6891,(R u65 Z129 65)⟩,⟨(R u82 Z1012 82),Z4364,Z7708,(R u82 Z1012 82)⟩,⟨(R u102 Z1969 102),Z5246,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2821 63),Z5918,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z364,Z3721,(R (R Z7085 u24 24) u88 88),Z364⟩,⟨(R u90 Z1318 90),(R (R Z4712 u112 112) u120 120),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2212,(R Z5365 u103 103),Z2212,Z2212⟩,⟨(R u63 Z3030 63),Z6164,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u12 Z591 12),Z3866,Z7442,(R u12 Z591 12)⟩,⟨Z1500,(R Z4853 u72 72),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5506 u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3182,Z6456,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z749 79),Z4188,(R (R Z7557 u24 24) u88 88),(R u79 Z749 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5127,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2654,(R Z5737 u42 42),Z2654,Z2654⟩,⟨(R u63 Z3269 63),Z6683,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3572,(R (R Z6955 u24 24) u88 88),(R u1 Z199 1)⟩,⟨(R Z1070 u81 81),Z4496,Z7731,(R Z1070 u81 81)⟩,⟨Z2109,(R (R Z5285 u42 42) u103 103),Z2109,Z2109⟩,⟨Z2912,Z5992,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z426 1),Z3756,Z7119,(R u1 Z426 1)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z4764 u72 72) u112 112),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u12 Z2252 12),(R (R Z5400 u42 42) u120 120),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3074,Z6312,Z3074,Z3074⟩⟩,⟨⟨(R u79 Z658 79),Z3914,(R (R Z7489 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1529,(R (R Z4891 u72 72) u120 120),Z1529,Z1529⟩,⟨(R u49 Z2522 49),(R (R Z5634 u42 42) u112 112),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3208,Z6504,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z767 15),(R Z4239 u112 112),Z7584,(R u15 Z767 15)⟩,⟨(R u100 Z1800 100),(R (R Z5169 u103 103) u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2689 100),(R (R Z5817 u42 42) u103 103),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3324,Z6727,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,Z6744,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4245,Z7594,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1848 100),(R (R Z5174 u42 42) u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2705 49),(R (R Z5822 u42 42) u103 103),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3591,Z6960,(R u1 Z213 1)⟩,⟨Z1076,(R Z4521 u103 103),Z7743,Z1076⟩,⟨Z2116,(R Z5291 u103 103),Z2116,Z2116⟩,⟨(R u49 Z2927 49),Z6008,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3762,Z7129,(R u65 Z450 65)⟩,⟨Z1362,(R Z4769 u72 72),Z1362,Z1362⟩,⟨(R u100 Z2276 100),Z5406,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3086,Z6348,Z3086,Z3086⟩⟩,⟨⟨Z676,(R Z3962 u120 120),(R (R Z7497 u24 24) u88 88),Z676⟩,⟨Z1534,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1534,Z1534⟩,⟨(R u113 Z2528 113),Z5641,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3216,Z6525,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3418,(R (R Z6805 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z949,(R Z4287 u42 42),Z7640,Z949⟩,⟨Z1871,Z5195,Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R Z5845 u42 42),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z261,Z3635,Z6992,Z261⟩,⟨Z1148,Z4552,Z7809,Z1148⟩,⟨Z2171,(R Z5309 u112 112),Z2171,Z2171⟩,⟨(R Z2986 u42 42),Z6072,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3811,(R (R Z7318 u24 24) u88 88),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u12 Z1404 12),(R (R Z4792 u42 42) u72 72),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2344,(R Z5451 u120 120),Z2344,Z2344⟩,⟨Z3114,(R (R Z6372 u24 24) u88 88),Z3114,Z3114⟩⟩,⟨⟨Z708,(R Z4028 u72 72),(R (R Z7514 u24 24) u88 88),Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5070 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),(R Z5688 u42 42),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3238 63),Z6563,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,Z6847,(R u1 Z92 1)⟩,⟨Z980,Z4328,Z7691,Z980⟩,⟨(R u102 Z1955 102),Z5217,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2796 102),(R Z5864 u112 112),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3680,(R (R Z7068 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R Z1260 u26 26),(R Z4668 u42 42),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2188,(R Z5345 u42 42),Z2188,Z2188⟩,⟨(R u90 Z3006 90),Z6132,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u12 Z578 12),Z3845,(R (R Z7410 u24 24) u88 88),(R u12 Z578 12)⟩,⟨Z1447,(R (R Z4834 u72 72) u112 112),Z1447,Z1447⟩,⟨(R u102 Z2383 102),(R Z5489 u42 42),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3140 63),(R (R Z6399 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4144,(R (R Z7534 u24 24) u88 88),(R u15 Z735 15)⟩,⟨(R Z1657 u88 88),(R Z5095 u42 42),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2622 113),(R Z5726 u103 103),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3257 127),Z6619,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z147,Z3538,Z6922,Z147⟩,⟨Z1037,(R Z4444 u42 42),Z7719,Z1037⟩,⟨Z1996,(R Z5255 u120 120),Z1996,Z1996⟩,⟨(R u127 Z2847 127),Z5959,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3729,(R (R Z7092 u24 24) u88 88),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z4728 u120 120),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2224,(R Z5370 u120 120),Z2224,Z2224⟩,⟨(R u127 Z3045 127),Z6248,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z622 15),Z3876,Z7448,(R u15 Z622 15)⟩,⟨Z1509,(R Z4858 u72 72),Z1509,Z1509⟩,⟨Z2477,Z5597,Z2477,Z2477⟩,⟨Z3188,Z6474,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z755 79),Z4204,(R (R Z7562 u24 24) u88 88),(R u79 Z755 79)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5137,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨Z2665,Z5742,Z2665,Z2665⟩,⟨(R u63 Z3274 63),Z6696,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,(R (R Z6779 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u90 (R u82 Z905 82) 90),Z4251,Z7620,(R u90 (R u82 Z905 82) 90)⟩,⟨(R u100 Z1853 100),(R Z5179 u112 112),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2713 49),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3603,Z6971,(R u65 Z227 65)⟩,⟨Z1096,(R Z4528 u42 42),Z7761,Z1096⟩,⟨Z2130,(R Z5296 u42 42),Z2130,Z2130⟩,⟨(R u113 Z2940 113),Z6023,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3767,Z7159,(R u12 Z460 12)⟩,⟨Z1375,(R (R Z4777 u42 42) u72 72),Z1375,Z1375⟩,⟨Z2300,Z5411,Z2300,Z2300⟩,⟨Z3092,(R (R Z6354 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z686,(R Z3984 u72 72),(R (R Z7501 u24 24) u88 88),Z686⟩,⟨(R u90 Z1538 90),(R (R Z4902 u72 72) u120 120),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2534 113),(R Z5649 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3222,Z6535,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3436,Z6818,(R u1 Z42 1)⟩,⟨Z960,(R Z4299 u112 112),Z7650,Z960⟩,⟨(R Z1892 u38 38),(R Z5201 u42 42),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2757,(R (R Z5849 u42 42) u112 112),Z2757,Z2757⟩⟩,⟨⟨(R Z271 u38 38),Z3642,Z6998,(R Z271 u38 38)⟩,⟨(R Z1154 u24 24),(R (R Z4636 u103 103) u112 112),Z7817,(R Z1154 u24 24)⟩,⟨Z2175,Z5314,Z2175,Z2175⟩,⟨(R (R Z2990 u26 26) u42 42),Z6088,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z531 15),Z3817,Z7349,(R u15 Z531 15)⟩,⟨(R u12 Z1414 12),(R (R Z4796 u72 72) u120 120),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2351,(R Z5457 u42 42),Z2351,Z2351⟩,⟨Z3118,(R (R Z6382 u24 24) u88 88),Z3118,Z3118⟩⟩,⟨⟨Z714,(R (R Z4039 u72 72) u120 120),(R (R Z7519 u24 24) u88 88),Z714⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5075,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),(R Z5694 u112 112),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3244 63),Z6572,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,Z6879,(R u65 Z115 65)⟩,⟨(R u82 Z998 82),(R Z4344 u42 42),Z7695,(R u82 Z998 82)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5235,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2801 u120 120),(R (R Z5869 u112 112) u120 120),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u15 Z315 15),Z3697,Z7072,(R u15 Z315 15)⟩,⟨(R u90 Z1267 90),(R Z4684 u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2193,Z5351,Z2193,Z2193⟩,⟨(R u90 Z3010 90),Z6147,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u12 Z582 12),Z3854,Z7429,(R u12 Z582 12)⟩,⟨Z1473,(R Z4838 u72 72),Z1473,Z1473⟩,⟨Z2393,(R Z5493 u42 42),Z2393,Z2393⟩,⟨(R u127 Z3154 127),Z6412,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4168,(R (R Z7541 u24 24) u88 88),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5115,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z5730 u103 103),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3261 127),Z6656,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3543,(R (R Z6947 u24 24) u88 88),(R u12 Z158 12)⟩,⟨Z1051,(R Z4460 u120 120),Z7724,Z1051⟩,⟨Z2083,(R Z5261 u42 42),Z2083,Z2083⟩,⟨Z2870,(R (R Z5974 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z411 1),Z3737,Z7099,(R u1 Z411 1)⟩,⟨(R u90 Z1327 90),(R Z4752 u72 72),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2237,(R Z5391 u103 103),Z2237,Z2237⟩,⟨(R u127 Z3056 127),Z6272,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),Z3881,Z7452,(R u15 Z634 15)⟩,⟨Z1516,(R (R Z4883 u42 42) u72 72),Z1516,Z1516⟩,⟨(R u49 Z2510 49),(R Z5605 u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3196,Z6487,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z760 15),Z4211,(R (R Z7566 u24 24) u88 88),(R u15 Z760 15)⟩,⟨Z1783,Z5143,Z1783,Z1783⟩,⟨(R Z2672 u36 36),Z5746,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6712,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,(R (R Z6794 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z917,Z4256,Z7627,Z917⟩,⟨(R u100 Z1858 100),Z5185,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2727 113),(R Z5837 u103 103),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3615,Z6978,(R u65 Z239 65)⟩,⟨Z1110,Z4536,Z7767,Z1110⟩,⟨Z2135,Z5301,Z2135,Z2135⟩,⟨(R u113 Z2953 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3774,Z7166,(R u90 Z495 90)⟩,⟨Z1390,(R (R Z4781 u72 72) u120 120),Z1390,Z1390⟩,⟨Z2315,(R Z5415 u120 120),Z2315,Z2315⟩,⟨Z3100,(R (R Z6361 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨Z691,(R Z3992 u72 72),(R (R Z7506 u24 24) u88 88),Z691⟩,⟨Z1542,Z5060,Z1542,Z1542⟩,⟨Z2541,(R Z5655 u103 103),Z2541,Z2541⟩,⟨Z3227,Z6548,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3455,Z6827,(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z964 u81 81),Z4305,Z7682,(R Z964 u81 81)⟩,⟨(R u102 Z1905 102),(R Z5205 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2774 u38 38),(R Z5853 u112 112),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3649,Z7026,(R u102 Z282 102)⟩,⟨(R Z1176 u88 88),(R Z4652 u42 42),Z7843,(R Z1176 u88 88)⟩,⟨Z2179,(R Z5320 u42 42),Z2179,Z2179⟩,⟨(R u90 Z2995 90),Z6108,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z556 79),Z3827,(R (R Z7398 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1425,(R (R Z4805 u72 72) u103 103),Z1425,Z1425⟩,⟨(R (R Z2369 u38 38) u42 42),Z5463,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3122,(R (R Z6387 u24 24) u88 88),Z3122,Z3122⟩⟩,⟨⟨Z720,Z4121,(R (R Z7523 u24 24) u88 88),Z720⟩,⟨(R Z1628 u24 24),(R Z5081 u42 42),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2595 49),(R Z5699 u120 120),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3249 127),Z6588,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3512,(R (R Z6887 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1005,(R Z4357 u120 120),Z7702,Z1005⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5243 u112 112),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z2814 63),Z5890,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3716,(R (R Z7082 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R u90 Z1315 90),(R Z4700 u120 120),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2203,(R Z5360 u120 120),Z2203,Z2203⟩,⟨(R u63 Z3023 63),Z6158,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u12 Z587 12),Z3862,Z7439,(R u12 Z587 12)⟩,⟨Z1496,(R Z4848 u72 72),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5503 u112 112) u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3165 127),Z6432,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4176 u112 112),(R (R Z7552 u24 24) u88 88),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5123 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R (R Z5734 u42 42) u112 112),Z2645,Z2645⟩,⟨(R u63 Z3266 63),Z6675,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3559,(R (R Z6951 u24 24) u88 88),(R (R Z188 u72 72) u76 76)⟩,⟨Z1058,(R Z4484 u103 103),Z7728,Z1058⟩,⟨Z2102,(R Z5265 u120 120),Z2102,Z2102⟩,⟨(R (R Z2883 u24 24) u40 40),Z5984,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z421 1),Z3745,Z7114,(R u1 Z421 1)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z4761 u42 42) u72 72),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2242,(R Z5397 u42 42),Z2242,Z2242⟩,⟨(R u127 Z3063 127),(R (R Z6294 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z648 79),Z3885,Z7480,(R u79 Z648 79)⟩,⟨(R Z1523 u26 26),(R (R Z4887 u42 42) u72 72),(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u49 Z2515 49),(R Z5630 u103 103),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3200,Z6496,Z3200,Z3200⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4232,Z7578,(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z1788 u36 36),Z5147,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2683 100),(R Z5750 u120 120),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3320,Z6720,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3397,(R (R Z6801 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z939,Z4268,Z7635,Z939⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5190 u120 120),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2738 113),(R Z5841 u42 42),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z250,Z3619,Z6987,Z250⟩,⟨(R Z1126 u88 88),(R Z4544 u120 120),Z7788,(R Z1126 u88 88)⟩,⟨Z2166,Z5305,Z2166,Z2166⟩,⟨Z2961,Z6063,Z2961,Z2961⟩⟩,⟨⟨(R u90 Z505 90),Z3799,(R (R Z7310 u24 24) u88 88),(R u90 Z505 90)⟩,⟨(R u12 Z1400 12),(R Z4786 u72 72),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2328,(R Z5436 u42 42),Z2328,Z2328⟩,⟨Z3108,(R (R Z6366 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z695,(R Z4007 u72 72),(R (R Z7510 u24 24) u88 88),Z695⟩,⟨Z1546,(R Z5066 u42 42),Z1546,Z1546⟩,⟨(R u49 Z2546 49),(R Z5660 u120 120),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3234 63),Z6555,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3462,Z6836,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z969 u81 81),Z4311,Z7686,(R Z969 u81 81)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5210,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2779 u38 38),(R Z5859 u112 112),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z293 102),Z3665,Z7033,(R u102 Z293 102)⟩,⟨Z1235,(R (R Z4660 u42 42) u112 112),Z7849,Z1235⟩,⟨Z2183,Z5326,Z2183,Z2183⟩,⟨Z3002,Z6120,Z3002,Z3002⟩⟩,⟨⟨(R u12 Z568 12),Z3831,(R (R Z7406 u24 24) u88 88),(R u12 Z568 12)⟩,⟨(R u90 Z1433 90),(R Z4811 u72 72),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u102 Z2379 102),(R (R Z5485 u103 103) u120 120),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3127 63),(R (R Z6392 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4127,(R (R Z7528 u24 24) u88 88),(R u15 Z728 15)⟩,⟨(R Z1653 u88 88),(R Z5085 u120 120),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2606 49),(R Z5705 u120 120),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3253 127),Z6608,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3522,Z6896,(R u65 Z130 65)⟩,⟨(R Z1021 u88 88),Z4368,Z7709,(R Z1021 u88 88)⟩,⟨(R u102 Z1970 102),Z5247,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2823 63),Z5922,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3722,(R (R Z7086 u24 24) u88 88),(R Z374 u24 24)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z4713 u112 112),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2214,(R Z5366 u42 42),Z2214,Z2214⟩,⟨(R u63 Z3031 63),Z6168,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z618,Z3868,Z7443,Z618⟩,⟨Z1502,(R Z4854 u72 72),Z1502,Z1502⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5508,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3183,Z6459,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z750 79),Z4189,(R (R Z7558 u24 24) u88 88),(R u79 Z750 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5131 u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2656,Z5738,Z2656,Z2656⟩,⟨(R u63 Z3270 63),Z6684,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3575,(R (R Z6956 u24 24) u88 88),(R u1 Z200 1)⟩,⟨(R Z1071 u81 81),(R Z4500 u112 112),Z7732,(R Z1071 u81 81)⟩,⟨Z2110,(R Z5286 u103 103),Z2110,Z2110⟩,⟨(R u49 Z2917 49),Z5995,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3758,Z7120,(R u65 Z434 65)⟩,⟨(R u90 Z1337 90),(R (R Z4765 u72 72) u120 120),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u12 Z2261 12),(R Z5401 u42 42),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3075,Z6328,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z659 79),Z3930,(R (R Z7490 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1530,(R Z4892 u72 72),Z1530,Z1530⟩,⟨(R u49 Z2524 49),(R (R Z5635 u42 42) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3210,Z6512,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z768 15),(R Z4240 u112 112),Z7585,(R u15 Z768 15)⟩,⟨(R u100 Z1801 100),(R Z5170 u103 103),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u100 Z2693 100),(R (R Z5818 u42 42) u103 103),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3325,Z6730,Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39521 ok39521)
