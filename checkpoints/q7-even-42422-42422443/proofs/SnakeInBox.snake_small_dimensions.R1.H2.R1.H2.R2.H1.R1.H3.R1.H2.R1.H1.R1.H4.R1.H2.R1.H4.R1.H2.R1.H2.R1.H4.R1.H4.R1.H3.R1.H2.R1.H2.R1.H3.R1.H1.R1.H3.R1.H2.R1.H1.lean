import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s31539 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3440961) (lf 90119) (lf 90119)) (node (lf 10773348923200854310916) (lf 117658683703382) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1908933) (lf 882810539452432392) (lf 1908933) (lf 1908933)) (node (lf 7584210991) (lf 134150351650836) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885902347) (lf 3539313) (lf 2885902347) (lf 2885902347)) (node (lf 59927477723149) (lf 11543085080) (lf 59927477723149) (lf 59927477723149)) (node (lf 7852417045) (lf 1004418176765280294) (lf 7852417045) (lf 7852417045)) (node (lf 66528306077785) (lf 1098986069003108388) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85771907383428) (lf 774708756574732316) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 1116978477548699676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369947) (lf 1004423676470984774) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719085) (lf 129754720993336) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386186381) (lf 13087752250) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399599773) (lf 12214730806) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047274567) (lf 7748515291257270468616) (lf 7047274567) (lf 7047274567)) (node (lf 3227913) (lf 8560280145480326545468) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 136352529055856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173196812426) (lf 14966423564) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986896979) (lf 9002893894868871446548) (lf 7986896979) (lf 7986896979))) (node (node (lf 24740957921293) (lf 3539327) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 16643981336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 14966784056) (lf 1761367) (lf 1761367)) (node (lf 136905641238745) (lf 103365233573926) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429642887) (lf 774711505823563816) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184567) (lf 11275075624) (lf 136902151184567) (lf 136902151184567)) (node (lf 778319) (lf 1098997069152944216) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 129755526299716) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615939724) (lf 917571) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516143) (lf 136352327729216) (lf 516143) (lf 516143)) (node (lf 62129454243881) (lf 828739301008506892) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473689) (lf 8560280149878373056580) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 13221666949) (lf 13221666949)) (node (lf 101166412513416) (lf 11543085072) (lf 101166412513416) (lf 101166412513416)) (node (lf 15906611397) (lf 14966489108) (lf 15906611397) (lf 15906611397)) (node (lf 8121131123) (lf 972868784883023908) (lf 8121131123) (lf 8121131123))) (node (node (lf 5301739535) (lf 105564055535632) (lf 5301739535) (lf 5301739535)) (node (lf 133603213631667) (lf 136347495825432) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901719) (lf 15571083368) (lf 8120901719) (lf 8120901719)) (node (lf 8389615675) (lf 7748515307749944885286) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378259) (lf 107213658783784) (lf 1946378259) (lf 1946378259)) (node (lf 94902964506261946789871642) (lf 100067101294636) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876163) (lf 9127100424) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 127558113624156) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 107214598307894) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 16643981408) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255283307) (lf 8560117989505461846028) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 9003056064037875679324) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 7516979216) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605092909203) (lf 105015708942372) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896983) (lf 15838576676) (lf 7986896983) (lf 7986896983))) (node (node (lf 5570256915) (lf 107214866432024) (lf 5570256915) (lf 5570256915)) (node (lf 65424633258023) (lf 10469621788) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072629275) (lf 1062954527768805432) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732019293) (lf 120957688315946) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8043618171440365453450) (lf 981891932693938220) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 9298140892434703007788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258149) (lf 8707628889501600137224) (lf 7047258149) (lf 7047258149)) (node (lf 8657838145) (lf 8117513249515194957880) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830161) (lf 105564055650368) (lf 6509830161) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 1135026961187078234) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930667) (lf 7231871355800711905300) (lf 68727060930667) (lf 68727060930667)) (lf 3506479)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 1117010366271782998) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15637979273) (lf 909832137216704520) (lf 15637979273) (lf 15637979273)) (node (lf 16040911023) (lf 7969822183543728963604) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 3506553) (lf 10403029131) (lf 10403029131)) (node (lf 103365704237196) (lf 963864884028997656) (lf 103365704237196) (lf 103365704237196)) (node (lf 7852466245) (lf 12819185706) (lf 7852466245) (lf 7852466245)) (node (lf 113643749955258445950943320) (lf 990910671452045348) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10470203524) (lf 13087506460) (lf 10470203524) (lf 10470203524)) (node (lf 66524816023607) (lf 6715389554328785485864) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321693) (lf 1004423676739420234) (lf 6510321693) (lf 6510321693)) (node (lf 141304224653501) (lf 115461338054716) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914654638229) (lf 13087801408) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472877) (lf 12482887738) (lf 139101174472877) (lf 139101174472877)) (node (lf 16040927463) (lf 9002956938666584981512) (lf 16040927463) (lf 16040927463)) (node (lf 3195149) (lf 9003056046445689634876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 196624) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663117) (lf 1004413776973873164) (lf 1663117) (lf 1663117)) (node (lf 7718199347) (lf 8560235087493820203028) (lf 7718199347) (lf 7718199347))) (node (node (lf 95118293049483) (lf 13086425104) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 963875879145439256) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151126) (lf 14966882372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956185273) (lf 120957419880486) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31337759301641) (lf 11275624488) (lf 31337759301641) (lf 31337759301641)) (node (lf 1116998273120780456) (lf 819747497601056808) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 12986944728738600517664) (lf 76974940848136) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 974959) (lf 129755660517446) (lf 974959) (lf 974959))) (node (node (lf 270351) (lf 16912449571) (lf 270351) (lf 270351)) (node (lf 1564847) (lf 917582) (lf 1564847) (lf 1564847)) (node (lf 13282160193960349040680) (lf 93467883945996) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391773) (lf 8117513257211776352326) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962468488) (lf 12214255632) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1062970471896088716) (lf 1004410478975811604) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104933028069) (lf 11408850980) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 95667109314694) (lf 136352529055760) (lf 95667109314694) (lf 95667109314694)) (node (lf 1089973376620322978) (lf 8043537106642709839900) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526426882073) (lf 1004403883919212594) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599027) (lf 8707773021182350671910) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107127827) (lf 1135014319756378152) (lf 6107127827) (lf 6107127827)) (node (lf 94905178124557991190806554) (lf 117659287601196) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892547) (lf 972852292208590856) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 134155988795496) (lf 1958079) (lf 1958079))) (node (node (lf 1564823) (lf 1135007172595253302) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 138555109113976) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 8117513225325939146764) (lf 7181262891) (lf 7181262891)) (lf 3162407))) (node (node (node (lf 22541129293831) (lf 3309929) (lf 22541129293831) (lf 22541129293831)) (node (lf 8633913990596238000266) (lf 981870486713761816) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1089988771729391762) (lf 122609103093796) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130803) (lf 1044936275599491108) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 117660831105048) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 10469900316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 891820491177246788) (lf 121510733439131) (lf 121510733439131)) (node (lf 68726792364093) (lf 8707709972986590625834) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129505521677) (lf 107213927350316) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738222026781) (lf 105564793733166) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 115457848393736) (lf 7852564549) (lf 7852564549)) (node (lf 141304157634752) (lf 7969876248729490063420) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 1335331) (lf 105564055928896) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 122608834625599) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429734148749317144620) (lf 6789167512429386874900) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3424567)))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 119859854442586) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044953874094915720) (lf 1004423672310235144) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 13577380161132323242088) (lf 7969840197942238478356) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763674252) (lf 12214255640) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6241689621) (lf 990896932791222314) (lf 6241689621) (lf 6241689621)) (node (lf 136905775554777) (lf 1044956066809085988) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3691192343) (lf 864780749122306076) (lf 3691192343) (lf 3691192343)) (node (lf 35737953443865) (lf 9150359772062875484200) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853149) (lf 1004423677276291154) (lf 14832853149) (lf 14832853149)) (node (lf 139104664395965) (lf 129754989428796) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719763613) (lf 14631067738) (lf 121508719763613) (lf 121508719763613)) (node (lf 1135012671898730668) (lf 12483166266) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16040911047) (lf 8707908112678497615880) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 7969939303522319876164) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 10469212176) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906611403) (lf 1062954524816015372) (lf 15906611403) (lf 15906611403)) (node (lf 16443662515) (lf 8707836061681529323540) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246853) (lf 94568939094032) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664227982) (lf 6443089944) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 14966931530) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360888) (lf 8560118003799113007142) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 48932092846089) (lf 878301994170105896) (lf 48932092846089) (lf 48932092846089)) (node (lf 136352328261800) (lf 864783494948585512) (lf 136352328261800) (lf 136352328261800)) (node (lf 843877) (lf 81372987424776) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 118761349382226) (lf 2105591) (lf 2105591))) (node (node (lf 188431) (lf 837769597188259894) (lf 188431) (lf 188431)) (node (lf 11806492703664705601568) (lf 14362083414) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136904835915945) (lf 107761535320076) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359007) (lf 8117540285406610391122) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9597689991) (lf 9597689991)) (node (lf 58827831894059) (lf 14362001424) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 1004421474092253204) (lf 1728595) (lf 1728595)) (node (lf 136355885498596) (lf 12616957988) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1224988445433233416) (lf 107213926793240) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1499191) (lf 94568469331996) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 1099000916571226162) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846315739) (lf 8707908129171172032550) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 13087637548) (lf 10537361547) (lf 10537361547)) (node (lf 103916399583387) (lf 136350985551916) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925283) (lf 91268592222216) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 8560136028093227171896) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830105) (lf 107214866595898) (lf 2214830105) (lf 2214830105)) (node (lf 1663171) (lf 981890278326222912) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 828743699055018004) (lf 15906726059) (lf 15906726059)) (lf 3326247))) (node (node (node (lf 9740061028098481635332) (lf 3309933) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 24741897609229) (lf 774711497837576216) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973368901) (lf 122610311200804) (lf 5973368901) (lf 5973368901)) (node (lf 16577880279) (lf 990895278289027108) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 13087014936) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 864776896805077020) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 1004418178778546244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 103366441533496) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569869) (lf 878301994572759086) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 138550143057966) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443580645) (lf 129751499767816) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 9002893916859104002108) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 119859854393422) (lf 417827) (lf 417827)) (node (lf 13356277897) (lf 105012487553032) (lf 13356277897) (lf 13356277897)) (node (lf 16980484325) (lf 107762072190996) (lf 16980484325) (lf 16980484325)) (lf 3277113)))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 1204363) (lf 1204363)) (node (lf 6715398561535624495238) (lf 13087146080) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328513094792527882) (lf 1004393985764278284) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657395039200706664) (lf 7969876226739257507860) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 61026049810471) (lf 14362001432) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544200349672228290580) (lf 12819251250) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 136905775325369) (lf 93469628776486) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5838921751) (lf 107212853477404) (lf 5838921751) (lf 5838921751)) (node (lf 11511308769138242404392) (lf 105564391079976) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1826911) (lf 1099000918718709842) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 115461874925636) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730829) (lf 786499) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564735) (lf 117660629778496) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 7748299120674179547148) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 9002956971651933814852) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 1116978477548142608) (lf 101716168335497) (lf 101716168335497)) (node (lf 1613965) (lf 122605478903828) (lf 1613965) (lf 1613965)) (node (lf 16846315699) (lf 765703198936973348) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 1597456) (lf 1171471) (lf 1171471)) (node (lf 63225878437907) (lf 119853210615832) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798002144061472918) (lf 14967046232) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854496202495295672) (lf 7969840207837843128358) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 84628054252196339615170568) (lf 107213658636328) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 67624059232299) (lf 92366493712424) (lf 67624059232299) (lf 67624059232299)) (node (lf 106994141370981130044981282) (lf 8117233999950018412552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 120960775323736) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 963870386754863158) (lf 1319055) (lf 1319055)) (node (lf 869299194305118368) (lf 14630649946) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241449) (lf 120955675049996) (lf 15638241449) (lf 15638241449)) (node (lf 3490079) (lf 9003002015344788996178) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 11208351879) (lf 11208351879)) (node (lf 96218878664843) (lf 16643981328) (lf 96218878664843) (lf 96218878664843)) (node (lf 6107586579) (lf 122606686879780) (lf 6107586579) (lf 6107586579)) (node (lf 8121147507) (lf 14093533220) (lf 8121147507) (lf 8121147507))) (node (node (lf 1204243) (lf 1597464) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 95667980976156) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398278219) (lf 1004413779926663224) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 107763548586026) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 864785697394393132) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 981879282807193644) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 8117315064743311228936) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 7969876246530466807864) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214797329) (lf 107214866743354) (lf 2214797329) (lf 2214797329)) (node (lf 1876165) (lf 136347495694414) (lf 1876165) (lf 1876165)) (node (lf 16846250155) (lf 990873288056274964) (lf 16846250155) (lf 16846250155)) (lf 3309867))) (node (node (node (lf 92368171745412) (lf 3441009) (lf 92368171745412) (lf 92368171745412)) (node (lf 59926403964941) (lf 981877083783626776) (lf 59926403964941) (lf 59926403964941)) (node (lf 7852499027) (lf 12819152934) (lf 7852499027) (lf 7852499027)) (node (lf 16577650871) (lf 972885277557686308) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677893651) (lf 138549404860440) (lf 1677893651) (lf 1677893651)) (node (lf 7010591510958326464662) (lf 1116978477548552220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 1062972120760156228) (lf 1810525) (lf 1810525)) (node (lf 139105067245757) (lf 115461069619256) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736230924) (lf 107214061568046) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570745373) (lf 105565330604086) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547845) (lf 8707691939896383438856) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 8117540273311982485564) (lf 3326211) (lf 3326211))) (node (node (lf 10773096719422698307588) (lf 136352529055822) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638143175) (lf 12818907144) (lf 15638143175) (lf 15638143175)) (node (lf 1957999) (lf 118757188632596) (lf 1957999) (lf 1957999)) (lf 3522875))))) (node (node (node (node (node (lf 286727) (lf 3473729) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 117660831187030) (lf 1368103) (lf 1368103)) (node (lf 1613961) (lf 1004410478170505224) (lf 1613961) (lf 1613961)) (node (lf 7449927727) (lf 7231952420594004721684) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033385995) (lf 3252619) (lf 5033385995) (lf 5033385995)) (node (lf 103915460059277) (lf 819749693805658136) (lf 103915460059277) (lf 103915460059277)) (node (lf 6241853509) (lf 1004421475300212774) (lf 6241853509) (lf 6241853509)) (node (lf 66528306077753) (lf 972892974139195428) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10470203538) (lf 10469269532) (lf 10470203538) (lf 10470203538)) (node (lf 1515577) (lf 1134992876326617116) (lf 1515577) (lf 1515577)) (node (lf 6241869853) (lf 1099000917913403462) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719069) (lf 134152767569976) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230797) (lf 12885426211) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021037) (lf 136351656640566) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047274535) (lf 8117450172732132589576) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 8707854098070271393852) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 138549404860528) (lf 1384489) (lf 1384489)) (node (lf 1663173) (lf 882810539720867852) (lf 1663173) (lf 1663173)) (node (lf 7986896947) (lf 8117459186528457113620) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887580933094851559428) (lf 92369916026920) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 16912449560) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 12819333180) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641238713) (lf 107763280150566) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429905047) (lf 878296496611885096) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297257) (lf 11275206696) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827035) (lf 1099000919121363032) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 134153572876356) (lf 1056879) (lf 1056879))) (node (node (lf 8117414155484147122316) (lf 1597552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581247) (lf 138551351017536) (lf 1581247) (lf 1581247)) (node (lf 66528037642341) (lf 846753699786424332) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490073) (lf 9003002007648207601732) (lf 3490073) (lf 3490073)))) (node (node (node (lf 882786900221427845) (lf 3490139) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 127555698237606) (lf 864785690750451728) (lf 127555698237606) (lf 127555698237606)) (node (lf 14832672909) (lf 860285395295158292) (lf 14832672909) (lf 14832672909)) (node (lf 8389599349) (lf 990883183660941348) (lf 8389599349) (lf 8389599349))) (node (node (lf 5301985295) (lf 13086867472) (lf 5301985295) (lf 5301985295)) (node (lf 133602945163411) (lf 92369446043676) (lf 133602945163411) (lf 133602945163411)) (node (lf 5973401625) (lf 15839256684) (lf 5973401625) (lf 5973401625)) (node (lf 8255332443) (lf 7969876236634862157862) (lf 8255332443) (lf 8255332443))) (node (node (lf 3959660571) (lf 92369916395560) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 102266124582956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876131) (lf 828737101985251336) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 129757136912476) (lf 2023647) (lf 2023647))) (node (node (lf 1564827) (lf 100066497790006) (lf 1564827) (lf 1564827)) (node (lf 1597507) (lf 16912449632) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 8707709956493916209164) (lf 7315742795) (lf 7315742795)) (lf 3260709))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6862972516324592599178) (lf 138546787385360) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605361344659) (lf 107764957872164) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896951) (lf 16375513124) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570453523) (lf 105564055535640) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258007) (lf 117658213859356) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357961242) (lf 1062972119954849848) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019261) (lf 127554758180906) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1286173) (lf 94568939520044) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 1116987273641721900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 101164197019656) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 9002956965054864048184) (lf 17249050873) (lf 17249050873))) (node (node (lf 6510092321) (lf 963875884313002048) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504384708614) (lf 136347495825504) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930661) (lf 7748380189865518874644) (lf 68727060930661) (lf 68727060930661)) (lf 3522863)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 1135024764781297750) (lf 100617059377319) (lf 100617059377319)) (node (lf 1908953) (lf 945860934235734024) (lf 1908953) (lf 1908953)) (node (lf 131407344877742) (lf 8117396136133673811988) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 129754989961386) (lf 94564442800152) (lf 129754989961386) (lf 129754989961386)) (node (lf 5973254165) (lf 882810541734133802) (lf 5973254165) (lf 5973254165)) (node (lf 113643749955258445950812216) (lf 1044953867785797668) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237015) (lf 819744752848519196) (lf 1237015) (lf 1237015)) (node (lf 31339772715033) (lf 7084324435803647606824) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057693) (lf 1062972121162809418) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224522429) (lf 118759872987196) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506840682645) (lf 1597518) (lf 121506840682645) (lf 121506840682645)) (node (lf 139101174472861) (lf 117660227125306) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577798375) (lf 8707836055084459556872) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 7969885260326791331908) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 105557411430416) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832722117) (lf 1004418175020449804) (lf 14832722117) (lf 14832722117)) (node (lf 16577896691) (lf 8707809040083765051412) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537246859) (lf 89620666875920) (lf 10537246859) (lf 10537246859)) (node (lf 855780147877691534) (lf 105559559241752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215052822) (lf 13289119814) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956054201) (lf 127554489745446) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 31337759285257) (lf 11274838056) (lf 31337759285257) (lf 31337759285257)) (node (lf 136352328261814) (lf 7084387486198430908456) (lf 136352328261814) (lf 136352328261814)) (node (lf 106390194929471084095537184) (lf 6789032397843495747592) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 909375) (lf 118760812511306) (lf 909375) (lf 909375))) (node (node (lf 221207) (lf 16912769148) (lf 221207) (lf 221207)) (node (lf 1581121) (lf 16643981390) (lf 1581121) (lf 1581121)) (node (lf 13282196222757368004648) (lf 6936741460621285212172) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473693) (lf 9002956972751445442630) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764852231) (lf 3408225) (lf 4764852231) (lf 4764852231)) (node (lf 127555698237576) (lf 12482723856) (lf 127555698237576) (lf 127555698237576)) (node (lf 61028197556295) (lf 1004411578487455764) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135043461982863588) (lf 801734195516096548) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9346855575561) (lf 138549404860432) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089971177395601554) (lf 756690505747988508) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120967257) (lf 1004411580500721714) (lf 8120967257) (lf 8120967257)) (node (lf 16980599019) (lf 9002956955159259398182) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127819) (lf 11543085091) (lf 6107127819) (lf 6107127819)) (node (lf 103916399648939) (lf 119858310889516) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892515) (lf 990866690986508296) (lf 1892515) (lf 1892515)) (node (lf 9445859000902036996286) (lf 134156257230956) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564815) (lf 1135014320695902262) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 7896071254737473241142) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 9002956940865608237068) (lf 16040960235) (lf 16040960235)) (lf 3211559))) (node (node (node (lf 13745036271621) (lf 3178861) (lf 13745036271621) (lf 13745036271621)) (node (lf 8633913991695749628042) (lf 85768349646872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970752647314) (lf 122609640030244) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130791) (lf 1062950674377408548) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 119857706909720) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 136349911810076) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139035) (lf 1004411581708681284) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658419804) (lf 9003001993354556440618) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537050976269) (lf 1135001675037114412) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311931) (lf 11677728814) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564517) (lf 118756383326216) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 8117450201319434911804) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 1116998271643877440) (lf 303139) (lf 303139)) (node (lf 1630405) (lf 860264503768612872) (lf 1630405) (lf 1630405)) (node (lf 13429788191944845590572) (lf 97866467393556) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 119857707090010) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 1062954524547579912) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171752) (lf 8117414150532183326740) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 129754989961356) (lf 12482723864) (lf 129754989961356) (lf 129754989961356)) (node (lf 7852498965) (lf 1062954526829281322) (lf 7852498965) (lf 7852498965)) (node (lf 136905775554745) (lf 1098999263142838308) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838675991) (lf 89620667285532) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023593) (lf 95668786282536) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766813) (lf 1062964973599031378) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104127525053) (lf 134153036005436) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914386137229) (lf 14631329882) (lf 103914386137229) (lf 103914386137229)) (node (lf 1135012671898730652) (lf 136351925076026) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911015) (lf 81373255860236) (lf 16040911015) (lf 16040911015)) (node (lf 3440913) (lf 8117513256112264724548) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 864776894657298448) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832722061) (lf 1062972117002059788) (lf 14832722061) (lf 14832722061)) (node (lf 16577880275) (lf 9002983966861419020308) (lf 16577880275) (lf 16577880275))) (node (node (lf 11610988677) (lf 107214061027344) (lf 11610988677) (lf 11610988677)) (node (lf 8781505959233624260750) (lf 136347495546904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 14094426194) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 8707691956389057855526) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84626873552489231146975240) (lf 837761900606865448) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 9298023796645367906344) (lf 1531963) (lf 1531963)) (node (lf 827459) (lf 6789068426640514777096) (lf 827459) (lf 827459)) (node (lf 2105583) (lf 120960372670546) (lf 2105583) (lf 2105583))) (node (node (lf 86441664369572614215221262) (lf 878304194132918326) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 14362214486) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257833) (lf 108861046964236) (lf 15638257833) (lf 15638257833)) (node (lf 3408159) (lf 8707836095766389784658) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 14630469648) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 1062954525352886292) (lf 6107619411) (lf 6107619411)) (node (lf 138554908754148) (lf 13153894436) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1224996691971784716) (lf 286744) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772796967) (lf 8043555121041219354652) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 882810542673657912) (lf 16711885015) (lf 16711885015)) (node (lf 16846315707) (lf 97867943788586) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 819749701120606252) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393259) (lf 138550008840236) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990851) (lf 6789149491433807593480) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 8707709980683172020280) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214830097) (lf 963877535123947578) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 9298140903429819285568) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 882786895388770324) (lf 16040943819) (lf 16040943819)) (lf 3162411))) (node (node (node (lf 9740061028098951421956) (lf 3342701) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 59926403964965) (lf 11274616856) (lf 59926403964965) (lf 59926403964965)) (node (lf 7852466259) (lf 129757338239012) (lf 7852466259) (lf 7852466259)) (node (lf 16577880247) (lf 1044938474622779428) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 13087146008) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 9298023790048298139676) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 972885284470063172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 107764488110136) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127537679366701088780) (lf 107214061289518) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738221912093) (lf 864786791201767470) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638241477) (lf 134149546344456) (lf 15638241477) (lf 15638241477)) (node (lf 3227907) (lf 8117459208518689669180) (lf 3227907) (lf 3227907))) (node (node (lf 1368227) (lf 13087014990) (lf 1368227) (lf 1368227)) (node (lf 1777863) (lf 122604673597448) (lf 1777863) (lf 1777863)) (node (lf 15906676909) (lf 108861583835156) (lf 15906676909) (lf 15906676909)) (lf 3359035)))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 8486322024707362447522) (lf 136350381572192) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328519691862294538) (lf 860280996711710732) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990771) (lf 8117450179329202356244) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559947) (lf 3383707) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142112669538808283150) (lf 14630469656) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544308438262711205908) (lf 12348547128) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 141303956283625) (lf 6936741474914936373286) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159251) (lf 107212853608476) (lf 12282159251) (lf 12282159251)) (node (lf 11511308765289750265880) (lf 11274928168) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 794719) (lf 1004423677678944344) (lf 794719) (lf 794719)) (node (lf 9445872513899808129212) (lf 118760409858116) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6936696433977169445004) (lf 1597536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 532543) (lf 119859653066816) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 8117234002149041668108) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293461) (lf 8117540277710028996676) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 774711497837576208) (lf 128105521160359) (lf 128105521160359)) (node (lf 1941725) (lf 1004393986301149204) (lf 1941725) (lf 1941725)) (node (lf 16309182643) (lf 11140382756) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973579) (lf 100066497314832) (lf 1140973579) (lf 1140973579)) (node (lf 11289920813158002606098) (lf 1135026961187029016) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798001593970114710) (lf 14765514844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 8117414160427787976742) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210760) (lf 963877533915988008) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 32439015923739) (lf 1116985074618466344) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 8707529810309797806088) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 127557845188696) (lf 2056431) (lf 2056431))) (node (node (lf 1564833) (lf 963877534855512118) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151800) (lf 136354072559706) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16712016041) (lf 127552744914956) (lf 16712016041) (lf 16712016041)) (node (lf 3522847) (lf 9003056058540317540434) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 13355835527) (lf 13355835527)) (node (lf 129204361732267) (lf 16912449552) (lf 129204361732267) (lf 129204361732267)) (node (lf 63227757748243) (lf 122606955348004) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147495) (lf 14496235556) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 100066497314840) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508519) (lf 100066027552796) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626206978123) (lf 1004418177973239864) (lf 67626206978123) (lf 67626206978123)) (node (lf 9298289549712696230074) (lf 108863060230186) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 94568939372588) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 963864884700430380) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 8560036922513145774088) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 8117450199120411656248) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346521) (lf 102265521045562) (lf 4362346521) (lf 4362346521)) (node (lf 1613957) (lf 9298140915524447191126) (lf 1613957) (lf 1613957)) (node (lf 15772246187) (lf 1098959680723779604) (lf 15772246187) (lf 15772246187)) (lf 3359023))) (node (node (node (lf 1812045835) (lf 3457393) (lf 1812045835) (lf 1812045835)) (node (lf 33538124849165) (lf 92365419511832) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241804309) (lf 14966636582) (lf 6241804309) (lf 6241804309)) (node (lf 2039929) (lf 990899676335603748) (lf 2039929) (lf 2039929))) (node (node (lf 1946361877) (lf 138551552344088) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651925158) (lf 981870487116922908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 1099000917779185732) (lf 6510321755) (lf 6510321755)) (node (lf 139105067180253) (lf 118759604551736) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 86322065875085) (lf 12214255651) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187757) (lf 12214452278) (lf 106115557187757) (lf 106115557187757)) (node (lf 1099008067021611204) (lf 8117414143935113560072) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3350935) (lf 8560262131081817030716) (lf 3350935) (lf 3350935))) (node (node (lf 10773348923201055662114) (lf 138549404860494) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 14564253833) (lf 14966390792) (lf 14564253833) (lf 14564253833)) (node (lf 7584211051) (lf 120956211920916) (lf 7584211051) (lf 7584211051)) (lf 3350935))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 117658683834454) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638143173) (lf 891817738707189768) (lf 15638143173) (lf 15638143173)) (node (lf 7449731119) (lf 7453313349478921994260) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 3424633) (lf 5033517067) (lf 5033517067)) (node (lf 130304812884139) (lf 864785690750451736) (lf 130304812884139) (lf 130304812884139)) (node (lf 7852499033) (lf 1004423674323501094) (lf 7852499033) (lf 7852499033)) (node (lf 66528305946681) (lf 990907372917112868) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10000416900) (lf 10940022812) (lf 10000416900) (lf 10000416900)) (node (lf 35737953558569) (lf 1116978477548830748) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605853) (lf 1004418179181199434) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719037) (lf 107764756545596) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730843) (lf 12886237248) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021021) (lf 138550679928886) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986798631) (lf 9002893888271801679880) (lf 7986798631) (lf 7986798631)) (node (lf 3326217) (lf 9003002003250161090620) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 138551552344176) (lf 31338833174565) (lf 31338833174565)) (node (lf 1810635) (lf 1004410478438940684) (lf 1810635) (lf 1810635)) (node (lf 8255332435) (lf 7969939277134040809492) (lf 8255332435) (lf 8255332435))) (node (node (lf 9887652990688889487364) (lf 1597475) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384971431) (lf 963870381587218456) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254343) (lf 12617244732) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641107641) (lf 115459861659686) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 963870385950048390) (lf 878297596123529256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184553) (lf 136350717116456) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827031) (lf 1099000919389798492) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 118760544075846) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615890572) (lf 16643981347) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564859) (lf 14630469710) (lf 1564859) (lf 1564859)) (node (lf 62129454227497) (lf 6272640659568023879692) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522841) (lf 8707908145663846449220) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3539291) (lf 1105927) (lf 1105927)) (node (lf 127554691580040) (lf 94564442800144) (lf 127554691580040) (lf 127554691580040)) (node (lf 15906414733) (lf 860288693830090772) (lf 15906414733) (lf 15906414733)) (node (lf 8121131109) (lf 1044926379994693668) (lf 8121131109) (lf 8121131109))) (node (node (lf 11745222795) (lf 117660831105040) (lf 11745222795) (lf 11745222795)) (node (lf 133603213598867) (lf 7084306414808068325404) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769431) (lf 15839518828) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255332411) (lf 8707745999584586399782) (lf 8255332411) (lf 8255332411))) (node (node (lf 6107144219) (lf 107213658914856) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 105564659515436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 846751500763168776) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 134155183489116) (lf 2023615) (lf 2023615))) (node (node (lf 1826971) (lf 107214598438966) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 16643981424) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 7969876222341210996748) (lf 7315742763) (lf 7315742763)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3228009) (lf 1122313) (lf 1122313)) (node (lf 8633913991695816810658) (lf 10469212184) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1089990970954113218) (lf 122608700391460) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986798647) (lf 972878680487821348) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 13086867480) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 119857237147676) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357895706) (lf 1004418178241675324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558125) (lf 129753781469226) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 15944730714125) (lf 107213927219244) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 1135001672419639340) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 103363220307976) (lf 7315693637) (lf 7315693637)) (node (lf 17249050817) (lf 8560280143281303289912) (lf 17249050817) (lf 17249050817))) (node (node (lf 12953329821) (lf 981890282822516800) (lf 12953329821) (lf 12953329821)) (node (lf 15503909063) (lf 138546787516512) (lf 15503909063) (lf 15503909063)) (node (lf 62129722662957) (lf 9002758786880050085908) (lf 62129722662957) (lf 62129722662957)) (lf 3162419)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 1135024766928781398) (lf 96218610196615) (lf 96218610196615)) (node (lf 1777801) (lf 1004418174752014344) (lf 1777801) (lf 1777801)) (node (lf 62129856946281) (lf 9002839851673342902292) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 129753983303820) (lf 1116987273641295896) (lf 129753983303820) (lf 129753983303820)) (node (lf 7852466197) (lf 1004410480452206634) (lf 7852466197) (lf 7852466197)) (node (lf 113643749955258445145505848) (lf 1062968266563715108) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1677910035) (lf 878301993364799516) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136297) (lf 774711500119310376) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369885) (lf 1004421478253002834) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527069) (lf 120958896275516) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 103914654638221) (lf 14362894422) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905906333) (lf 119859250413626) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638257863) (lf 8560280116893024223240) (lf 15638257863) (lf 15638257863)) (node (lf 3293453) (lf 8117459212916736180292) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 6442647568) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906463941) (lf 1004421473555382284) (lf 15906463941) (lf 15906463941)) (node (lf 16846332147) (lf 9002956945263654748180) (lf 16846332147) (lf 16846332147))) (node (node (lf 11610988683) (lf 92369915805712) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176664260774) (lf 1116998268757737496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748119) (lf 14966898758) (lf 119311441748119) (lf 119311441748119)) (node (lf 136904835801273) (lf 129753513033766) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 48929945329673) (lf 13087604776) (lf 48929945329673) (lf 48929945329673)) (node (lf 136351858475176) (lf 8043645199630836695080) (lf 136351858475176) (lf 136351858475176)) (node (lf 12987084341976450695200) (lf 8707493781512778776584) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 129755928952906) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221199) (lf 16912449603) (lf 221199) (lf 221199)) (node (lf 11806492703664705601592) (lf 16912449614) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860028456) (lf 101164465455116) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3490077) (lf 9003002008747719229510) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 4764917767) (lf 4764917767)) (node (lf 1400875) (lf 12885426192) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339945998) (lf 1004418175557320724) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135043461982863588) (lf 846770192460890148) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 18143082815497) (lf 89620666875928) (lf 18143082815497) (lf 18143082815497)) (node (lf 1089973376418857106) (lf 756690506821730332) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510288921) (lf 1004421476105519154) (lf 6510288921) (lf 6510288921)) (node (lf 16980599003) (lf 8560280133385698639910) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 11544059948) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648923) (lf 11543511084) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990891) (lf 1044909887320260616) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 9003001997752602951730) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627507527822) (lf 864793393975787578) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1614019) (lf 963875879816708160) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 9003001976861882023948) (lf 16846266603) (lf 16846266603)) (lf 3227943))) (node (node (node (lf 22541666230281) (lf 3195245) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 85769423388696) (lf 1417261) (lf 1417261)) (node (lf 8929206034056095482002) (lf 118760074313764) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 882808885621522468) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 119859854393368) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 138548935098396) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 909834889686761540) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419772) (lf 103366038880306) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129237020685) (lf 11678277678) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064438813) (lf 11677859886) (lf 33539064438813) (lf 33539064438813)) (node (lf 6778560549) (lf 120955406614536) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 8560172059089269456956) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 1135012670153392192) (lf 319523) (lf 319523)) (node (lf 14564253893) (lf 1004379691844468744) (lf 14564253893) (lf 14564253893)) (node (lf 16980484331) (lf 101165002326036) (lf 16980484331) (lf 16980484331)) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 119859854573658) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829979639883) (lf 1098983321566609416) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200723052) (lf 8707709960891962720276) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624369291) (lf 3506557) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 12885426200) (lf 1433647) (lf 1433647)) (node (lf 7852302357) (lf 1062972119015325738) (lf 7852302357) (lf 7852302357)) (node (lf 136905775456473) (lf 1062977062656868388) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3691175955) (lf 981874339434151964) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023577) (lf 100066832859176) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980353181) (lf 1062972121699680338) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131228) (lf 108864805060676) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572181645) (lf 786467) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135011022429847708) (lf 138550948364346) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16577781959) (lf 6789068428839538032652) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 8560235113882099269700) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 85768349646864) (lf 57727112224777) (lf 57727112224777)) (node (lf 1810629) (lf 1099000914021089292) (lf 1810629) (lf 1810629)) (node (lf 16577880243) (lf 8560280123490093989908) (lf 16577880243) (lf 16577880243))) (node (node (lf 11611119757) (lf 286736) (lf 11611119757) (lf 11611119757)) (node (lf 1466419) (lf 117654187327512) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 14966997074) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9187586568371679461560) (lf 7231970444888118886438) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 84628054144109948558278664) (lf 878304193193394216) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 33539064487979) (lf 963862685677174824) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 7231790284410349322248) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 129756465823826) (lf 2105567) (lf 2105567))) (node (node (lf 1319067) (lf 864791194952532022) (lf 1319067) (lf 1319067)) (node (lf 106115557171361) (lf 138552827412566) (lf 106115557171361) (lf 106115557171361)) (node (lf 16712016101) (lf 115458116829196) (lf 16712016101) (lf 16712016101)) (node (lf 3440927) (lf 9002984000946279481426) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 786448) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7718232147) (lf 1098983322371915796) (lf 7718232147) (lf 7718232147)) (node (lf 138555110105316) (lf 13288128548) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1224996691971784712) (lf 1335320) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772796951) (lf 774704904257503260) (lf 31339772796951) (lf 31339772796951)) (node (lf 16644776150) (lf 1004410481391730744) (lf 16644776150) (lf 16644776150)) (node (lf 16846250203) (lf 101166478721066) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 878301994438541356) (lf 14698127515) (lf 14698127515)) (node (lf 138001394393243) (lf 7084369473998944649260) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990819) (lf 6936723444023752441864) (lf 1990819) (lf 1990819)) (node (lf 8658067521) (lf 9002857885863061717048) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346525) (lf 981891933633462330) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 1116998268757999680) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 945837291111481364) (lf 16040943787) (lf 16040943787)) (lf 3195179))) (node (node (node (lf 11342520455) (lf 3285391) (lf 11342520455) (lf 11342520455)) (node (lf 33538124898317) (lf 819747494782369816) (lf 33538124898317) (lf 33538124898317)) (node (lf 5973368853) (lf 134153237332004) (lf 5973368853) (lf 5973368853)) (node (lf 16577781975) (lf 1062952873400696868) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 136350381572120) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 85768350056476) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 1004421477313478724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245805) (lf 108863999754296) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280084) (lf 963877534318641198) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311917) (lf 95663954706478) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443613413) (lf 8117396129536604045320) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 8707755018878469062716) (lf 3293443) (lf 3293443))) (node (node (lf 1400995) (lf 10939662414) (lf 1400995) (lf 1400995)) (node (lf 1908935) (lf 1004393985495842824) (lf 1908935) (lf 1908935)) (node (lf 16980484269) (lf 111060607123476) (lf 16980484269) (lf 16980484269)) (lf 3391803)))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 136352529055840) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772377291) (lf 1004396184787566604) (lf 15772377291) (lf 15772377291)) (node (lf 8255348851) (lf 8560172037099036901396) (lf 8255348851) (lf 8255348851))) (node (node (lf 15944059559941) (lf 3473791) (lf 15944059559941) (lf 15944059559941)) (node (lf 11142328850567594852390) (lf 786456) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12544308438262308438036) (lf 12819300408) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 141303956283609) (lf 8707628905994274553894) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429642899) (lf 1134996726765027356) (lf 14429642899) (lf 14429642899)) (node (lf 11511308769138242289688) (lf 117659019165736) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 778331) (lf 1062968272133914712) (lf 778331) (lf 778331)) (node (lf 9335178535360133824700) (lf 120959433146436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117288054694580748428) (lf 917539) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516155) (lf 12885688384) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 747674506507878412) (lf 1908841) (lf 1908841)) (node (lf 3375385) (lf 8707836088069808390212) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3539287) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 11274616848) (lf 128104447402121) (lf 128104447402121)) (node (lf 1810573) (lf 860280997248581652) (lf 1810573) (lf 1810573)) (node (lf 9224480056519836713138) (lf 828753594659684388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973575) (lf 107214597963792) (lf 1140973575) (lf 1140973575)) (node (lf 11289920815357025861650) (lf 136347495694360) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1777753) (lf 14967079004) (lf 1777753) (lf 1777753)) (node (lf 8389615731) (lf 8560136018197622521894) (lf 8389615731) (lf 8389615731))) (node (node (lf 84628054252200188107194376) (lf 981877088682983464) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67623924949035) (lf 1134999473396383784) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 9002677715489687502856) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 129756868477016) (lf 2056415) (lf 2056415))) (node (node (lf 1826977) (lf 981884785264377910) (lf 1826977) (lf 1826977)) (node (lf 9445602264933595545760) (lf 138553095848026) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1117020816129425576) (lf 129751768203276) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3178789) (lf 9003002018643323879512) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 102815948431499) (lf 105559559241744) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361377491) (lf 1564708) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 14764703780) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 107214597963800) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508503) (lf 102265050841116) (lf 65424767508503) (lf 65424767508503)) (node (lf 51133398212635) (lf 972882535221231672) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 111062083518506) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 963864889196724268) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 9150548925446248644652) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 8707610875103090622472) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 9002893914660080746552) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830169) (lf 107214866874426) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 1117010363385905238) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 91269397528596) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440943))) (node (node (node (lf 2885787659) (lf 3482023) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723173) (lf 1116985074618007576) (lf 59927477723173) (lf 59927477723173)) (node (lf 7852417093) (lf 1004403883113906214) (lf 7852417093) (lf 7852417093)) (node (lf 66528440295513) (lf 1044942872669356068) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182728842672787832836) (lf 756694358065217564) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 9298140883638609985564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 1004418178912763974) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067180221) (lf 120958627840056) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186389) (lf 13087719478) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557187741) (lf 117659958689846) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892455) (lf 8560136001704948105224) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 8707836083671761879100) (lf 3178761) (lf 3178761))) (node (node (lf 88255274378863047984037892) (lf 138551552344142) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15637995657) (lf 860285394489851912) (lf 15637995657) (lf 15637995657)) (node (lf 7584211047) (lf 127553281785876) (lf 7584211047) (lf 7584211047)) (lf 3375425))))) (node (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 117660831318102) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564237449) (lf 1004411577682149384) (lf 14564237449) (lf 14564237449)) (node (lf 16040943791) (lf 7748461254658811691028) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125901) (lf 94563234840600) (lf 130303739125901) (lf 130303739125901)) (node (lf 6241853461) (lf 1099000915765919782) (lf 6241853461) (lf 6241853461)) (node (lf 66527500640313) (lf 1098993765584617508) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85771907383428) (lf 10469531676) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558553) (lf 94569274638376) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389402717) (lf 1004421477716131914) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653533) (lf 108864268189756) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88521223348365) (lf 12885450816) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557073053) (lf 105565599039546) (lf 106115557073053) (lf 106115557073053)) (node (lf 6912794663) (lf 8117513223126915891208) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 8707908141265799938108) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 85763786211344) (lf 22542605918217) (lf 22542605918217)) (node (lf 1941707) (lf 1004411577950584844) (lf 1941707) (lf 1941707)) (node (lf 8255332403) (lf 8117513229723985657876) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887652997285959254020) (lf 117660831105059) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403384971407) (lf 100062001020952) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426781003847) (lf 13154902084) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956185305) (lf 118758396592166) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 48929945346069) (lf 11274616867) (lf 48929945346069) (lf 48929945346069)) (node (lf 105565532897448) (lf 138549740404776) (lf 105565532897448) (lf 105565532897448)) (node (lf 12987084341976450695256) (lf 1099008064269221996) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1007727) (lf 120959567364166) (lf 1007727) (lf 1007727))) (node (node (lf 270359) (lf 16643981379) (lf 270359) (lf 270359)) (node (lf 1564855) (lf 786510) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 91268860657676) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375389) (lf 9003056050843736145988) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468488) (lf 11677319184) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906611341) (lf 882810540257738772) (lf 15906611341) (lf 15906611341)) (node (lf 139104933028083) (lf 1062940778772611108) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222791) (lf 13087014928) (lf 11745222791) (lf 11745222791)) (node (lf 837769598262853778) (lf 756690504540028956) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287348761) (lf 16376127604) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255135803) (lf 9002893904764476096550) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644179) (lf 1134999476013858856) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550600218) (lf 11543363628) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 882780298319003656) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 129757942218856) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 1116992774085738550) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 16912449648) (lf 581699) (lf 581699)) (node (lf 8255266891) (lf 8117450174931155845132) (lf 8255266891) (lf 8255266891)) (lf 3326245))) (node (node (node (lf 13745036271623) (lf 3260777) (lf 13745036271623) (lf 13745036271623)) (node (lf 8633859947400709554314) (lf 85767141687320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 981902380672499858) (lf 122608834625572) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 990893079265738788) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 117658683621400) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 10469769244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 1004423675799896124) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 134151828045866) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537051025421) (lf 94568939651116) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026797) (lf 102266258800686) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693605) (lf 107761266884616) (lf 7315693605) (lf 7315693605)) (node (lf 17249018049) (lf 7748515319844572790844) (lf 17249018049) (lf 17249018049))) (node (node (lf 12886220956) (lf 105564055797824) (lf 12886220956) (lf 12886220956)) (node (lf 14430036103) (lf 107764958093380) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930605) (lf 93468420816916) (lf 68727060930605) (lf 68727060930605)) (lf 3309875)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 119857706958938) (lf 127005338443943) (lf 127005338443943)) (node (lf 1908873) (lf 972882532000006152) (lf 1908873) (lf 1908873)) (node (lf 70926084186217) (lf 7231970434992514236436) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674252) (lf 11677319192) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7852499013) (lf 945860936517435434) (lf 7852499013) (lf 7852499013)) (node (lf 136905775554793) (lf 1098997064119549988) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677910023) (lf 837759151358033948) (lf 1677910023) (lf 1677910023)) (node (lf 66524279136281) (lf 774711501327269928) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 990907379560972370) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527037) (lf 127555966140476) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121506840682637) (lf 14630469667) (lf 121506840682637) (lf 121506840682637)) (node (lf 864795044787617948) (lf 12483035194) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15638257831) (lf 9003001974662858768392) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 7969903274725300846660) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 756690501989793808) (lf 57727112241161) (lf 57727112241161)) (node (lf 13624713357) (lf 1004423672578670604) (lf 13624713357) (lf 13624713357)) (node (lf 16443662547) (lf 8117540251321749930004) (lf 16443662547) (lf 16443662547))) (node (node (lf 95118293049477) (lf 107213658325008) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664260750) (lf 1135012667535654936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415255) (lf 13557555274) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302812360920) (lf 134151559610406) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 48932092846101) (lf 819747502097350696) (lf 48932092846101) (lf 48932092846101)) (node (lf 1116998273120780456) (lf 864783493874843688) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 12987084341976450662432) (lf 666607514057605128) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105595) (lf 134153975529546) (lf 2105595) (lf 2105595))) (node (node (lf 778267) (lf 16913031292) (lf 778267) (lf 778267)) (node (lf 96718788228421268288241696) (lf 119861129461846) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016103) (lf 103363488743436) (lf 16712016103) (lf 16712016103)) (node (lf 3522845) (lf 9002956974950468698186) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 4765048839) (lf 4765048839)) (node (lf 32438747504683) (lf 638992) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339913230) (lf 972882532805312532) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138555110105330) (lf 12348489764) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10035172900632860393480) (lf 94568939094040) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8929061901273685835922) (lf 9297915703657241051164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901657) (lf 990896933328093234) (lf 8120901657) (lf 8120901657)) (node (lf 16980598971) (lf 8707854085975643488294) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 11543273516) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393267) (lf 11543642156) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925315) (lf 1062924286098178056) (lf 1925315) (lf 1925315)) (node (lf 8658067577) (lf 7969840217733447778360) (lf 8658067577) (lf 8658067577))) (node (node (lf 1318945) (lf 102265520767034) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 9298122889031309770816) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 9932406804) (lf 15906726091) (lf 15906726091)) (lf 3309863))) (node (node (node (lf 9740061023700435124228) (lf 3244397) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538124898341) (lf 1134992876326060056) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241853523) (lf 122610042732580) (lf 6241853523) (lf 6241853523)) (node (lf 16712130743) (lf 972880879511109668) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 10939531288) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 8043645193033766928412) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 1004413780731969604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 107764085456946) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569877) (lf 13087653934) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860077) (lf 136351119769646) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906709733) (lf 127552476479496) (lf 15906709733) (lf 15906709733)) (node (lf 3195139) (lf 8707746011679214305340) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 117660831105102) (lf 352291) (lf 352291)) (node (lf 15637995717) (lf 860268901815189512) (lf 15637995717) (lf 15637995717)) (node (lf 15906726061) (lf 103364025614356) (lf 15906726061) (lf 15906726061)) (lf 3178809)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 1135026965952036954) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081278475) (lf 122604942032908) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657395039200723048) (lf 7748515297854340235284) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 25841409253391) (lf 639000) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308438262711205956) (lf 1098983323848310826) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 136905775456441) (lf 1099005860212703268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3691175943) (lf 981891931620196380) (lf 3691175943) (lf 3691175943)) (node (lf 66524279021593) (lf 102265856147496) (lf 66524279021593) (lf 66524279021593)) (node (lf 138553297944732) (lf 1098993770618060882) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445872513900345131196) (lf 111063828348996) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730837) (lf 1335392) (lf 121508719730837) (lf 121508719730837)) (node (lf 1135012671898615964) (lf 12885540928) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16577781927) (lf 7231790286609372577804) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 8707809066472044118084) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 85769423388688) (lf 57728185999369) (lf 57728185999369)) (node (lf 1941701) (lf 105013292859412) (lf 1941701) (lf 1941701)) (node (lf 16846315731) (lf 9003056024455457079316) (lf 16846315731) (lf 16846315731))) (node (node (lf 774704907278172292) (lf 1335312) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 32439284424723) (lf 1117010363385823256) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798002144061571222) (lf 14497079384) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302006923448) (lf 7453331373773036159014) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 84628054252200188107210772) (lf 864783498371137576) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064422427) (lf 981877084186689576) (lf 33539064422427) (lf 33539064422427)) (node (lf 942183) (lf 7748299118475156291592) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 134154512400466) (lf 2105535) (lf 2105535))) (node (node (lf 1319063) (lf 107214598160438) (lf 1319063) (lf 1319063)) (node (lf 141300197728441) (lf 14630518874) (lf 141300197728441) (lf 141300197728441)) (node (lf 136904835899561) (lf 118756651761676) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473695) (lf 8560280157574954451026) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 13355786375) (lf 13355786375)) (node (lf 102816082665643) (lf 917520) (lf 102816082665643) (lf 102816082665643)) (node (lf 7718264915) (lf 1099000914557960212) (lf 7718264915) (lf 7718264915)) (node (lf 2023543) (lf 13556596772) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971768328) (lf 548888) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 65424767508531) (lf 9297933718055750565916) (lf 65424767508531) (lf 65424767508531)) (node (lf 1794139) (lf 1004411580903374904) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 103365502009386) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 837764099630121004) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 7084387488397454164012) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 7969741112153366380552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 7748515317645549535288) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830173) (lf 102265520914490) (lf 6509830173) (lf 6509830173)) (node (lf 1459221259480481796) (lf 1135012667536048192) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250187) (lf 972858889278357524) (lf 16846250187) (lf 16846250187)) (lf 3244331))) (node (node (node (lf 11342520453) (lf 3375473) (lf 11342520453) (lf 11342520453)) (node (lf 59927477723179) (lf 963862685005709336) (lf 59927477723179) (lf 59927477723179)) (node (lf 6241804357) (lf 134155384815652) (lf 6241804357) (lf 6241804357)) (node (lf 16577781943) (lf 945863679390810148) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 136352529055768) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 85769423798300) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 1004423676336767044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 111063023042616) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280076) (lf 107214061436974) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311901) (lf 102266795671606) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676933) (lf 8560117987306438590472) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 8117513251714218213436) (lf 3318163) (lf 3318163))) (node (node (lf 1466531) (lf 13087146062) (lf 1466531) (lf 1466531)) (node (lf 1630345) (lf 860280996443275272) (lf 1630345) (lf 1630345)) (node (lf 1135037413930598572) (lf 115458653700116) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3506491)))) (node (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 138551552344160) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504331) (lf 12818939916) (lf 14698504331) (lf 14698504331)) (node (lf 7852679219) (lf 8707745989688981749780) (lf 7852679219) (lf 7852679219))) (node (node (lf 24740152582149) (lf 3506559) (lf 24740152582149) (lf 24740152582149)) (node (lf 11142328850567594852366) (lf 917528) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544308438262711091220) (lf 12348809272) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 141303956283577) (lf 101166210285606) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159239) (lf 1135014318951071772) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719529) (lf 119858042454056) (lf 106115288719529) (lf 106115288719529)) (node (lf 778327) (lf 1062972122102333528) (lf 778327) (lf 778327)) (node (lf 9445872510601273245884) (lf 127556503011396) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117414157133615939732) (lf 1335408) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516151) (lf 12885819456) (lf 516151) (lf 516151)) (node (lf 66528037642343) (lf 9395535884) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424537) (lf 9002983993249698086980) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160329) (lf 1134999473395925008) (lf 128105521160329) (lf 128105521160329)) (node (lf 1941645) (lf 12819005460) (lf 1941645) (lf 1941645)) (node (lf 2007157) (lf 846767993437601828) (lf 2007157) (lf 2007157))) (node (node (lf 3154255887) (lf 102265520603152) (lf 3154255887) (lf 3154255887)) (node (lf 102816619585683) (lf 138546787385368) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510288983) (lf 15570821224) (lf 6510288983) (lf 6510288983)) (node (lf 8389615707) (lf 8707709970787567370278) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 981891932425502760) (lf 1269787) (lf 1269787)) (node (lf 67623924949019) (lf 95669054717996) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990885) (lf 747672307484622856) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 134154915053656) (lf 2056383) (lf 2056383))) (node (node (lf 1269911) (lf 981891933365026870) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151776) (lf 917600) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925227) (lf 134149814779916) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 9003074076237361938520) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 13355901063) (lf 13355901063)) (node (lf 102816082649227) (lf 6443089936) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953375891) (lf 1826852) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 15570108452) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422773267) (lf 102265520603160) (lf 3422773267) (lf 3422773267)) (node (lf 30239992635415) (lf 105563585773596) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 1004421476508172344) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084845) (lf 118758665027626) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698373275) (lf 981879287706239020) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 981879283209945132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 93467615510536) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 7969939296925250109496) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346513) (lf 1135009371618508858) (lf 4362346513) (lf 4362346513)) (node (lf 56630687948871) (lf 1135024762163822678) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 6789149498030877360148) (lf 1941613) (lf 1941613)) (lf 3457327))) (node (node (node (lf 5033271307) (lf 3506545) (lf 5033271307) (lf 5033271307)) (node (lf 59926403915789) (lf 1134999473395925016) (lf 59926403915789) (lf 59926403915789)) (node (lf 5570600981) (lf 1004410480183771174) (lf 5570600981) (lf 5570600981)) (node (lf 66528440295481) (lf 1062957271447273508) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85771907383428) (lf 878294296783290396) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 85769423945756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 1004421477447696454) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067049149) (lf 127555697705016) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572230805) (lf 12483584058) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472891) (lf 12214599734) (lf 139101174472891) (lf 139101174472891)) (node (lf 7986815079) (lf 8707709954294892953608) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 9002983988851651575868) (lf 3211529) (lf 3211529))) (node (node (lf 10773348921001831055364) (lf 981902379597906006) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1777861) (lf 860288693024784392) (lf 1777861) (lf 1777861)) (node (lf 7584211023) (lf 129752305074196) (lf 7584211023) (lf 7584211023)) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p31539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xef21dcc3a3077113de29184f689e7148c27944f18a4613c227ac52309e943661e790d8a13b0f4c84e508383ea420a831c1e520c5402e292900aa05307dc814500f874e403a875ce63092a394a874c13721cf21343cfc8870f3d439601d810500763a0a871cfe7043e163c20847b38f6606ca870c5470c991fa644387e89bcb01640e64de19bc2379286fc10321bb07941df46b980aa1ae286dc74b0552073286cc0610b320fa286bc0c7018a008a86ac549002e0872868c51b0ec214aa7e7cdfb1e1a05ac6dc4ec182b63f3a6f1cde308e612342448e169c4b0da48684de39bc6120423e8e189bc7389424a8f9088d30f4c2344de19bc2378c24a8ec09bc3120423e8de0a1a70dcc868c5092159433e0a18174a19b12542408f94a1971d6428f90c308a620fc420889b1126212441c87cd034e12a2864c7590996142485d90c783ae21540ba87af90121eba862c175050205ca856c1e32159430e0a686c708a6138a860c6cf06b940ee81d8172a123424473b8dd308f639ea297c51b0a5d42fe26584c116692ad626784cb09822ad285ec84d110b221c44250bb8a36075c284852aa173163c2de50b780aa00ec03c50b59c423e7c23a8f98a1671cc439c871488d318ec2344ec782a202a40cd4de59bca3b2c23f8ec6a163315c68c847f19f542be7918e0108fe3cda234c0f508d142b628d87610a5640cc7f1435f874a0d7a855c05500f142a6075846aa14f003c00b8078a14b426c84f4e83802601e273cce8308ee11bc73c4e839d06120c73b50a1a14231c2851c52509a94286635846f18dd427e02a821ea13b148c2928464a137165c2c9874aa133095c1ae42bb83e20aea84bc2811b3d42561e980eb08d1424e367835ea12342446ea84771bb14246248847f1d09423e3b283bca11b0f4c234508b8b0201242d5807110d321a43c1c8470f0540160f9858f04351f6e80287daa11302fc15046238b0a188c170853904121dec42f4361874a0d82843c3a50d9e0d82842c1530341420e2ed809704d10ac61d482b0a1030e8c0f283b8a0ff157c2d5507d855a41ee30486070aad41e60f7807d04a941de1f48410a0eb40043c350739bda358c0968efaa0e341c48398b79062a2e0a839c307061e2e82838caa115220c2454a506f8e721cbc35b506d8ea21bba835c3a50c5a18c41b14ffd879217247fe8d8ea0d30e94316863106b9363e0f7808504a9204642388108f37211c3cd4d878aea1c3c3264d839b0e363c23e8d82a0cf15142a386da9fcf16647f347d78ade163c82147cd899614aa3cac7650e3504560f0875d0a3618041d080bf06662124427889b10fa1ec43ed88990f2a21ec83282a101a6035430a8617049a160c023807d004a17142ad82550fb21f5c42388830eea216c3e680050a72082408a866303661cb409f86bb06c1419630083a1017e0a7a831c38b20c31d941df43b18ea60e6c0f183750761417e30085e70c2941763aa83aea0b7146c3ae852c90c7158c4315059a0021ef282bd0430ec61d2a82ac3cf0a4a0fa2829c6970d521d2a3f2c88b0fc9414672982271d4511b607a846c85cf0e7c173477f8efe2032817c39b205d413e01583d6a09b008c7f682c305f9412e3fe904991361f6a823c51b0a5a05cc822c84b0f53224c3d450438d961b242ab50418ba6182a10ec1f304393f9e0f98fe687830e8c3b38321078140fe1d183c0a07b15c435185bca07706b406950398d9a144c38d50378c02185a81ac51b03c640bc2969033900a21464298850a0630e2438b502f83c60eca816c03d0f92008a815c523074a1b643a550298c7603d416541a58c56155c33586508347068c0da81a4a03b14e480e85eaa04f15840ff50258b0e013c1f1502383fa01bc446c7bf0eff22343bf46b980c2104235ac6b90e621ad2810c86f0f81407e11a81fca03b21ac4458856a03707ac017827f0401406605b817b030e073280bc351039940561eb85eb101e21be441886ea027060405b5011831a02da807c67902460bf240fc81f11161ef2806c6390db20b32805c679024612da804c1d7036614ac3d8889b1091401e053881f11161e1a7ebc68f0d361d2a444c7a310a62222430c1b9036e0ac43a082fe82131b3427941038212002c08146a7811602da34ac6950d4e1d2a412c5c30bd51f2607380e503991c7e2d588610f910abe1d482ae8e3b1c74397871e8fa307dc7eb477b8ef61f4240dc84710351f4e41287d2a00b226c43b48159116207a3b6c76d1029400e40a886191162182800c88b0fa53ffe40b882090c71b9c2f547718ee2218a40bc771102d3ff620c8ffb8eee1f627fcc81f104b222c43547cb911a1f2a155c3a905551dde3bb88249fef1d5c3454ff591161f223f7c7c911161fba7f9c8830fad3fc64278fef90fa1e52090c11d0242008a7f6c11f0236008a1dfc3a3077d3fae366815509e53fa605f80d49fcf018410f4fe586fa07941df4fe387360ec232ac0e90595193e32a853f0c9d3f866d4827f1dc93f7e6cf8e6104f239227eec1f30546098a7edc27f1b7d3f6626684cb156f12fc55b4fd781d218c41654fd5836e06fc0d04fd3837207040d04fd185d60caa0fec1eb03f93f3e39b872f04ba0d827e6c7370e5e054c1af4fcb80b201740e64fc9807a041a713c4710906389a7e3c28104ee36a27e2c27704fa39227e1c1e3075d) (ReplayFast.packedGroup 6 0x2e828bdd11706ca0e1c1be8b511726179c3608507221d45e629790e70275443e3ae910f21d945be050916ea2ef0aac158860704d1225e0eb84f90a5a213426680fb112d445e5e08a59178a2bac1b2911716a245d62848602a2e71f1c40951719fe214ba8b7c0bf049e034c832916da0921e428a4c0c3089d445e1b28aeb222e0e248a4516b8a16180a8b4c1d522cf142c88151658db213da8b1c0fb026d180e0eb80a121da44d442781ad1fde034a2f4c6c102860e74285875303ae146c424884b0fe61ea443a8347068a05d40bb86f10dde411c03e85c50c3e036c2f4886b20021f9442b825305761994301885aa2c31f9442b82bb0cca17f442d51338bfe44ca8afc0bf22bb3f8c89c80d2858b1b4c0ab82c506c5456e12b82aea2b3449c30a48978f3e04da3d9c7a90f651ebe3d78896a2af05343638346911f13e4447515580aa0872447c6c10ea614445dd814d068e1fdc3f988510ff6223c29584e308e61bba8a9d10f0a5945462c7821ca29f29645d581e1018217fc30a887f10a220b4296844d09f213f42098bbb229b055427a514b8d7e13928a4cba1228f07545e085092205451606085ff01aa08d430b51438ace09fc80d9021a04217aa89ac1d7226944f62839102a22f2f145e4875106ca2bac5e0850b03ae14b4881913d1742179c88b8b50a28306c4099513f90fe185a422c15f0f4b1b6427a472381f605d230cc1350f4a2112309c6190e46184a89ec84b109e21d443d86f10e4e185289dc75f1fc544e63cb8804a26f1d847f15135a1da41140bb51038ec2440a899c0c1089944c65e28bab21da0304884512fa24a185a896c87b0c2d44ae0a18176a2532eec36684f4a24f201c4405125a23614ba3d1c7a31009448e0a286bf2243114c271511f8bfe185a88ec52d2237214443f51198c0a0a8288bc84b10ea1ea442487f306ca0dec5c981430d820d1c0bb86f1049a02642ef828ca22b035486dd0db0c2d444e35f84e2a22314ac887c6f1221b21d4425510ba1da44267f880d4a20f08bc72f510581822eaa881cfe3214b4294402510187ae43fe40887b8a1fb044c09b50fb82aa2eea87cc779109143de0f2903ea1eb014402981cca1e71dd43dc50f18ade16f2877c1b310b9438e069861521b71e6444050cb802201e2861c56f217142d606080d4a14b214429650999ca615a473150978a1614aa844c47d1be141f66948d7104f2357a82fcdbb1e8e09e4771505d8ff22152827c0f50c760b32826c0070026041a823c6ef0ac61bc208ac3a5022940d61d490daa03300f480c5027874e4132804c51b201140561e29014a02307cc8714ffd8cba432a311c1ed0c453fa61d4907c9f8707cc85248a183ae411a44fcde321691f363ac87cc913b1d4482f489b873640d244cc51d2185224e0428ffc912309f484b488b87424222443c3a921311f5e0f987d691070e6c82e487d878a413a430c1bb10c1214e0f59026908f00e480841f983d607e21d9c39b07650a7e1d0829e84ab07bc12a425383de094a421c1df1fd114b628d852c87c70f1c1f142e9873e0ba2104c1ed0411081e0f6820685430e84150429b87420a6a20cc3c908310d0e1ce8342853b0e8414e41ff83d607fa0fdc1eb03f508060f58200857b07c415e480987363f0a1d7c39b075d0eb61cd83ac87af0f141eb43e1878e0f82272c51d09c91136290844c8f6b20243da48079012201a3fcc8090ff11fb640487ec8fc720243f147a590121e923ccc8090f3106ce42981b28f5b214c3d6482d90a620b23fdc85310851e5e42987968f47214c3d140058ff600123e3c7fb0f8d1e3e3fd878e8f0b1fec3c24775908e1dd23c6c8470f1921ee43e887a905721f441547df90fa1f7a41ac887106920ee443883a90eb224c448484191262102419c89310651fd644987f490b7226c42d477991361de241fc89b107d20de44d88369053226c41447f391361fca3f8c8750fe1208e44188228f17220c3c548579116215a3b5c88b0ed51cb644e872c90bf2284396485d913e1cb242dc8990e5914e642d853890b3216429c485790ae14e23ddc85f0a711ee642e853883671ee40d947b78f6e06ca3dac7bb03651ec63da81b28ef31ec40d940058ef200123bac77500091dce3b980048edf1dbc002476b8ed600121a4c39d06910d061ce8340868b0e741a24347873a0d1a271c51d09c512a628f84a88957147c255444f8a42113a20dc3c9083514ae28d852a8a4f146c29345298a3614a2713c48b1c4d43460f190d0a1830e9486041098a460422847c3a3211d427e0f9909ea1270e9484950a987a642a2876c1e120b540be3b0902e9b1f17246c7446d8c7611b280dc567203540360fb900ca04b0f1c8124feb8a263faa156c3a905590ace1d482b284c707d4131426783ea099a132c1f504c913be29184ee88430f44210465583ee195217dc3a705f50bfe1d382fe86030e9c180446587a611921b1c3a506c50d761d2835c86b70e941ad421f83e6087a10dc1f3043508860f9822084d307d41344fdd811e3f72163c1f7058d0b2e0fb82ca88cf0f4c233421983e6086225dc525097512e629284b8896f149425b42f9874e0be217ec3a705f93f961d28fe4859f07dc16742c983ee0b22166c1f7059909ae0fa826a87d30f3c1f4446b87a611aa259c525096512d629284b487770e8c1dd43bd8746)) (q (ReplayFast.packedGroup 6 0x1afc37851df859a403431d84f2a3bb18e4279506d8a0e41b208dc11b05f1476e226882b9056213a8ecc0e9058d475e09184b8a21b141c360906da0da443487651d58a56443437751538ea6454a8e9d0d7056147461e983d109e1473e0d880d4883f107c0ae84f4a38f471c09d51cd8f6a20ba8e5c31f207e4726398873323791ebe3d78176a38f1e7c3d846a7807a1a9a8e2c03d016d470e12c82aea3830e743f98779068a042c15a82fc90b31dc442c51bb84160ab4155874123751dde227844d0b021ddc20d51bf884a13da8dec20b056246ee0e382fea373051c1a2515b86f6456a8dbc81307ad46d612a804723671dd43ec51b18b5646be3b8880ca35b01948d5c2032353167412451a7899a4342440c3a51101469601d91a3a1ea01e28d0d10d0a55467e3cf8801076546762b886509757075c26680fb175642ea8cdc1e32205466629e854d0ca1465e41d884ca32b03ec0b951939082212a8c8c06d01a9463e7f181770f5a20128c4c0c101a545f606090e2a2b7456c12b83bf036a06e48c7516183720efa8a7c837109214ba882c143220944f63ed8614a22f053c0a88022a20b0dc48c450fb82aa06825e4cfef0f6d2f1643b86149783054c8434bbb8a5e2eae873813c9727180405f882f10521e643f1887717252e8630080bf1092213c8248fef10f62e4e832916101a521ce3c7887296a3451c8764a59849e3b5a44ec6710e95225e302844c91031b4c1af86358c6a1d2a3d2c605053d0d265e08bc5069222045a8875d112e29643d28bc920c614545d08bab085210fc44e83671726054c36784f5177643ec13e84fb1e8543ee5dd84fb1cb9227644e910497572d443ae8a59113a445c6d78bab0bfe030444890e28f4b445c2f390fb087a10a421f8f431e2213f41b78bbb172605543d250fba22e36bc6de837506de10ec5d08b93111f0794842488191022f2444b9117016a2692440c3491782296444e8881112e1b7488b80b51b5e223c5d081e521f636e421d8dbd0c9e1b9c6df434994b222745e28bc1112e445c1a48b51227a2f2483185151742453c8c88b9302a61b3c8ca919304f6398421384f522f9464e3ae9137100621ec8c9519584fe0a04728519196a21d7488b8367226e200c43d9191232718542ff8baaa32309fc728516184f218528a7d10304f6397289ec34916a22f0452c889d229e2e841ba913ca29f0d245a88bc50bce2f043ae8897222e07941df872f229d457e2d58b6f8ee21efa1a4c0991782296444e8881112e445c1a48ba1111e2f244d2c5f50525223e88b888f1fa626945c9836b22792a8640289a790a214ba4d2c1532321223e88b84f90876440c147836b04ae2e4a1a4c099178a1d7452c889d1102225c88b89a7134a079483183bf17921ccc8ad90fb172643b436088491096213c3f9883f10ea21ec44781a11fa604fc0aa82af1776093427184e5069218a403f8aa10c2a1bac30985fb0bfe17f42ae84190eef1ddc3dc4aa18bbe0a4a447c83f0fe62f24360839d04da02643ae851b02c6445c4d389a50876144421a828f1776193c126814d09c61394447834908b2115c03f8aa10dd611f47904aa18bc2178c37391611e461e1c01880a6913b07845e0488196de2f1452c80bf112e2f043ae889d17422204069918b22be1e44824906504ee2d4405a8aa0910322745d0875d0c0202645508b512326185443b88812092201c8328275226d464e1408279226e412c8324aa1913a2e843ae80bf222e464c876852f0a0e2f245509065049a17d41474aa18fc241243cb87fd01aa40bc0988aa0913b1d748318bc9113a02648c585e7016a2d4244ed063179207943ae911721f643b4427919310f622745a850fba22e13e427e90fb0341464e3008849109e412443d90650c2a09342ef828ea31702fc30090e2a30f18ac328516986ee1d547f145e986e217a2898c0bf01a52c963a082b295d7142c3a9852c912f2f0452c8aeb112e2c94550806d03a61424898515b84ae1cbc39983610382456a8a3c84f10f63fbc4249049017e180481b888b045e0352894c37722d1225e5e08a59112e2e841118b8317922f0452c81d3222e269c4d28bc5228e0dcc1b48b51172644a45b780bf022a43b40b884ff01a62eec3c8815f2092421c8b3c24d20c944a636785f504ae421c14781c1087a456c399871a9707074c1bb9166912f445c8c381b51542462c5e4876507760c0c18f8bc5170604441cf91170eba225c5d59129028a050c5dd8b93021240a48495129818217fc28d81d30f6e1de44158849089a43b420984ff2251462e8c381b9036a088c0e9850b0ea614b45e288490fe6412488b89a7134a462c8c9837906e22d445c9811523222dba8c9c50b222e3c328c8c257231f456c8c6c73b06c1462e88b843d0876462c1bc837116a22e4c1478257049a41945b7518ba22e45ac5a8828f049a41945b782571726050c8c4c6c1068d461e28d81d3222e0efc1dc872f0eca0c7c5e28bc915422e0c285839f022243b44248829175617fc0608779089a04fc0a2814308262eec5c984f720520d7a8c2c5d104c9460e3aa91819fc645fe378917b90ea1ffa882d10522b91e2605385ab0ee21e2288bcbc517821d7488b917b07162e840f1836522762014428852f099a2a828bec4fb177544968928614a2f72f245e28bc106ca29640f0917b227a) (ReplayFast.packedGroup 6 0x9cc21f8c1290a7204c3e38beb18ba037411a885297d7317401b802f17d614cc6058ca68a6731e4136929d18ba306c13985329817317401b8c79085f111421792bb0a652fae63c80dd18ba00a4602802f006e15845f592592592088c0fd87bf0ee2307c6078c0b194d2fae62e8029005e00dc600843917d530de62e802907ad303e65384451985302e2ad85ab193a1a1c1ff8cb6981316042d44bef814e21cc412423d9802012467441f98fb21e3494040dd997e31e41d383a9200a08ec97080dd18c230dc2008c63092a31b206ed2e118f20e9c1d4858f044201148028223047608f46078c0b0ada159c29981f90f8a03743c18c4717de31142029299189d14ce63c826d253a329c6618c89088a09c460f40dd98f24b841d383a9200a302c2b592470ace15b4299823d181e07ac2c782210026011411187bd0f8a337406e8c0118261dac222842d17d601fc6044cdd8f064b0260ac88d2491302e1d38c790752401411e92e1181e088c60581fe981f00cc9588bee981733749708c79074e0ea42c782210026401411e92a103921d143e2881125c62fbc60a803307ae300420284b9181e11d46058bfd8c5e423206ec0db01ba33b45fe52e398f24b8492383a70752163c1108045248a30fa923c3a70752401411d8c9c99bb4b841d38c790752401411192e3256207fc97187c5102221f41d38c790752401411d8c9d19ba4b8c9708c79074e0ea42c78221008a49146234cdda5c64b8463c83a70752163c1108045200a08ec11e863f080a491c66e52e3a5c231e41d383a9200a08f45f7849508023002923c131248d4b861d38c790752163c9658220a56f00dc0158bf0a52318bc2ab4ced874a0e9c94682cf0c62345a63ac5710e224a42636c3a7074630dc63a848b18da1a848384c8b80fa01fc64592b719d94b7e14982890ba209aa96ed27503f94b6e11b802b102620343c2877100e20c3c83f529d874a0e9c1d48265253a098a96cc78325a51ec63f487b0a5af044c90b8889911204da96ad2570fb6222a92ed25d16294b1601b92c503fd4b4e0248070a5a31a0c1a45245806604ac1189244a59f153432652cd8c5e4252965c00700260412964c23924b14b1e3878652a4b70e9c1d1925aa58b1efc3b89264a5734ae40ff52c380924b060958070a57f0e941d383a905920b1c2a3801304414af6045826a980b4a841d383a90afa1604110805518094aee39f83a50e920e9c1d4826d257615142ee82210022098a95dc3a5075209b4139826519114ae63e2881110f94ade1d283a9256b176c04b826aa56700a4429485990b216aa956c56104664ab220cc5c908314ac60148027186d269e4d387eaa55f1584956d15f10a54aae1b4919aa55322340fe52a7874e0e8c19352a58a42030c0d94817902e1dba951c62910ad4a861d383a91a431664030822099bb34846078c4f19ba31b494fc12b248d4a762a280110441484603f9211014d4a6e2b6803725294a660988070a52701fc9495297810a172420d5295a4ea0802949c7c50f1a029a948c6a1251f18bc325528d874a0e9c07a863b059d4a2e1d283a924d54a261d283a923094a1e31882c8a50b0da45ca528390e6029a940c07d014d49fe21e871aa4fb1b74329527b874e0e8c352832aa4f349d40ff527790a649d63e2927390220f5a938c1951f9149be317870d0ca549b656f8add06d62bb2935c08b04c549a62c0926780920f8a932c58120fd498e0758104a4c3101c35b525ba4b60ca292fc62f2151497692e830506162a5292eca73060e2c6292dc737074e1d141d183270d6149661d383a900aa086292bc6010c2948be264922ea4ab0e74360885aa4a71d7c8aec1df22b949468b981fca49f07d40f982aca49b118425d46358c7218d2925c6c10de1470e01190d72385492601981f8912f030c44b51db83c203048ed852ea48f00a4118856b248b01c444681fea487077409b879f109a14ba920c15f0db213ca8eac75323a944e689c83b2a47f050c91ec6c1068948ee33b8300a4731d4c27e852ca46f0e1c1df523583c24622174c66702320ba2919c325245148c615891770e663f92917c1130cba12a2916c7c70f7548ae1188e5ea4531d9c81f52279ac63bfc11a8e4ea44b2134427888510f61a343948610a05b022c0fa902ca42b0c3c90a5223861e0444910c65f05d12d866dd827f1cbd2b5e6d6827f1c9d2b4e5698b6109fe2b5a569c4fd0a162b4a88fc5a7223d487e72d8f3d04fe36da90ec2331e75486e09184baa2f307748bc4a6f89fa29ba90cc6bf22a5485e32e868aa42b044490940ef81e603bc0e652138eb207742689178a423141420d520f874a054c0e6520d82a60d82905c155083a13d2904c507099a42b2903c27118b948167288daf04e23b5a1f7c3f107de0912901c3f107de092a89bc1890f911fd612783670d8e053489b83470fea1ffa900c08b23fd46c68d883d6a3ff17441334bc1870a2f028fec1e3226d47ee28a871aa3f3054c84951f78c6219428fac1df20ca1d7c82487fd076547ce0508d9e978b216c5e24b5183a61d742848b50a3e303040e991ef95d647b67f880d2824f078428d80d50f223fbc3bc884f024e14ba8f5c039016d43e628d84c7022643e429751dda3ba056416351e98aea19328f3c0470411479615581c70601477681491dd0591478e2ec8268a3c3))) (q (q (ReplayFast.packedGroup 6 0x301c09580fd2146050c33d85ad063a01cc922875f06d2075405e8c311fc54b86298840707ae31fa82ad055008a01c2603c525180e43645fa4cd78b06160463e859d01ee316411981691832335c01b802918fe0fb42038c0699af14c40ff87c51022335c21c8c7e99af14c41eb4c7d8a4a335c86c8c7ca56708d49594c198a4a3062964c229046a2fd2963c03d020931662928c58a583022c13352bf8aea4b1a95dc6a521454ac62678a9ca03f05a421f8c20985300dc93c408d8a4602342104c1d983a49246144d0b9a16136468a4cb582e2029a658d1af20fd10be012908a82d331042178cb5084610940b44c9584fe09c464a442f885e317c21d802f198215846588cc504fe406c2e1807f203d473607480fea2bf457c0fe501f8a461f143e0878d10de029c2f58d0382c64762680c561203d33fe2b081fc98cf17441344c598b06160462c90d918cd312e0f18761076640cc8684bc997920352217c42f188130ee29285830b0230ec86c8c4a885f10bc65e8cff07fe3384680846f090a3462680cd2308f2343267fc169196b338465a4169a36e32f2066d1cd0899028e0188169019a028a675d17101a931fe29285830b0231fc86c8cea99cf33846784c8589ba136c8774c838a4a320c86c8cfe982308e485b48198a4a321c86c8d0288b314942c18581190a4364680442f8132330466e842f10320f2403f92b11a2233dc2af803108924aec2388d1b081a30441eb880b102620543e38ce70836115c22c88570ed6160495f8d0099cf15d42df8c71046a07f4136827b0bee1c3c67352bf8a4a436464283f7008e304295dc1eb18e14ac668491b788ee32a2684ccdd1969341601880a70f1e46da432d11b0c29206666e8d051a1211dc677442f99ba330421b83ff08060fac2178d051a0e11bc684442f99ba32f4217846f197110be68a8d0d181a33f42ad802500921604958842f103221941f1442f904610ba432c78110ca01c426485aa885f1e2c21752b1846a31aa950c507177910be437842ea52b03a4166442f80fe170c06f841b085e49f613f8c6a885f01fc217527785d61f4293ad0bd0d1949be0cb8102a4a3058c0815007a00e106a80ac565202949262919247812e176c210521b81d2484631882cca3b31b7428b518f802202da8c0c34b072145f62928523184d45ee1a5838e957701040824ab981d20412534ca6922f62ae42858abaa2f713fc2828abea25b18c432947a581861e92802c1d71ac3345c2964bdb8a4a148c27d8bda9a4f1d7c2ff81df1a27344c1d94d1d8eba43b468bd11b0c2d1dce3c587729a2744b44014cf3a2f61bba2d4c8130f0a16a49694ced88e233846154ce98ba217da670c5250a46334a66ec62f2139334e0758466984f0f4c23645a9901a1dc4409878510161db42c083e1009216a403785ff03b245f260ccc2721b23062379c7530de5333e36c815f06c1325e3aa86bf2301324e0f9824294df146c28386430f9a42f43454a6994d229bc5354c91a35e16a2647c687045a16aa645c04f040d31e61388d6098db1b342774c6396de07f262ac38d0525314e0aa84f687c3160402483e0989f171413c9078988f0bac10f4c458d9e1c5a621c58323cd1f2e2c085aa8edf1f2c3b74c3d85d60b2a61bc6792435304e12e815b06b508f6653823d1826307a618c7790ff9304e61f8491092a304a611c1d5231d304e6638c131975306e2b680370401304e1d283a303321c441c9423d847a328a607c70d10a715d4329423d98ba08f461180370ada4a54136826f04fa306c9448c30847b3174429823d194d3006096807090c715b401b83d6847b08f46218491087a333a1ccc5c50bd508f606e83a5074e0e8c600886308fe1254248848b047a0b4c5bb8b7917ce0d9c05a8b40847b08f42b68037073209f494a4c0b86d62d1211ec23d192e323c648857524dd0e666938ce11a263474649862f0d4a0e6429e8650980b1a9432748638ada00dc61e928b047a0e641368c530b7e14f42a682010f8221bc43185eb24fa3152600c26f187e0cd41d28b43152603ec05a8adc97ef177c1454beb8a7a4b3a5f3c3a5074e0e8c5bb8b7906d22b6a429cca70a6630fc946847f092a345c41ec3a5074e4a1a299c3a5074e47621ccc3a507524af211ec3a50752174495e40e384fe07f206ecc79257e037206fc07f09b2106a06ecc9901be10e407180dd18ba31e411182351815038e06e80e317d631742b081fd0f7a1f143e088150f1a21bc11e80e301be2fac62e80dd0ac2307c2118435195e0e6465d442f814e14144124399904a170c908423d998610dc06f40e381be0f5462e8c7901c610bc29940df90a6037c60f80e398f209b494e8c5d04e2322206fc85317d6317406e856103d631e4950839917ee019411a81fd0f7a1f143df876d0f0620443b88c3717ce33a4611823d078e16049698c8b07c601bc2d581d902261dac06580df01c61ed441e922e97ef2fac62e80dd0ac208045f58c5d01ba15843e2881107ae1efc3b88c7901ba301462e856118024964964822319a6103467986870b55214e653885317d6317406e856117ee08d49288c3697ef214c5f58c5d01ba158463c8bf703fa088c605d25917f12fde62e80dd0ac249d2429cbeb18f2329c42992590446317406e856124ed214e5f58ca718f209b494e8c5d01ba15841eb885317ee) (ReplayFast.packedGroup 6 0x409290bc2f1043d482e0159014a363078c8d84d47804e351a1a8c351012645da900c35104d1475e04582aaa3870dfc16650d1a1a240cc40451b18ec22a8440450558b0641528d3cb5322fb190c1a4516b832603fc8b4c019016d453e0468b48a24714f429d860aa21f49d4297510384160bfa880c3250c9d21f632f868c80df00ac037877f8efe21f287cd0bd0a5d42fe427861190f61842858c2a50c15427607682ca992332441eb4c0781d6301a83fc2a504c941562af91b0a04f132496b501fa49e470a5ddc1dd17753ff60ee90f89fd7154c8134c838ce2320a236c4fb08d93f6601883d694df1d3c5374fc389fa4862692c60125a9346e2af92c496c32d847a34d11898a3ff2684d2591f8530362c48c0c91d3075c474489b956a226a40cc1e110310236262808c81c700bc0714d07806607fa5edc50717b534062b2882499fb0e849524cf783be44c2676c37922d5338e0f0910299bf140c89147cd8a361f32662c2791989300e08f8c0299b700a46804c43845e310a66cc6712499335e1b8923e99ab14449054cd183aa45a2575c1d715d520263b08808999b0a1c90049df8a463faa48ecccd19a2277c1b4891c99a30dac1bb890e999b27344f683711221332e1c8839702a60d8a664c55f10f9331603e85c504a532b68bb8262990f065c0834c838aaa154c090802307ce12e2640c7c9020d31fe27d91a698fb19e48eb458b8b12162c3a54c7b8a16443a638c1e5246d29be2658a6e85cf197c1734c598702095c6674c3b8116021c1574c318a5a20ac2274c2f82aa13ca60cc1bf036e0672608c5d3084130362e5856f0aad301e288846a80b7016c0e64c0384220bfa5fac23724552fb624784951c692fa606e822717f12f7631a82cc975f076c09b4a1b83e60f3c2cc904291d313fc29548e791ce23a42ab42bb898a0aea504ca09098e286a571c4cd0a1238ba55ecadf01f62a5255bc36915cd263e1b48ae291373f6455e8fd909862f7240cc0bf23da43b2406c76111351f9e2f387510c291f9606085ff089d1f0e04582688c531ccc39d87148c371d8c35745ad83ca0ef229bc5ff1a39146623a848d0916146467d446d897e22648c98528857b075c0ba42bb8eb2485a046c75903ba453c91740038006023466e82bb057a30b468684350b3a05a423d8d1a857b0af415d808d0b3a11b407b8169086a30ba15ec46f057633742ce853718550aee21c808d80060af41e380730b3a32a42af82bb02d2310480f8ce10b5a186c6168c6f1a3e343466681eb006e18a488085bf0b860234683461b8b3a0aec6208169195233b42d6859d057631046708003057a407c654855f18f60f1c1ee8073082210a43e181eb006e0f5c4058813101a1f1c3b88c110c361f941198cdb19b2332467185c325451f960398525217e41fa30dc22303fd16b60018ca90576310463d87d105d633842d6861b08e2336a30dc00319520aec6208ce118f61f4417585ad0c361f0e2388c6a8c371a1c2af8073006e08cc8d845ad8abe31bc66f80370fc9146666e8cf08007000c1ff8ca88007000c28c861b081a16b230dc55f0b3a00ac15d81692572305a2d6c59d0a6e2fb228cc5190466000c2ce8c170a6f0aec0b44519a5763282001cd09000610fc6624003a576000a236c2bb1881000e0018ca10466317a001c2bd057611dc6208003006e31c422ac1950205000e2af83c700e6148c23685190eda115442b800307c6114c4c744558a4a148c22a8457175d146640583d688db157c2df85c3011a31a4962867b21450aee15d8cdd0f86146415e85250c3614dc678847b08ea33dc67a846d0b5914de66e80330ac21494245847f1a1a11b429b461b857633743e180330ac2186c245847f1a1a4aec66d87e5846649e230dc2bb19ba14646788475081a33d2236c6a509a90aee28c8ca90f8600cc2b0851901ee0af42928523092a122c8588c871a460f4c2368467213a334406c80130a8e186c3f282bb05a2087c11192c50cf613523f2d2730fcd1f0e28c879b8f36319424a8c768f371e6c66e8c6a8a6f336c29b8c0c8f37146423f8c648b5b16b42ad843b19f116b6601802719aa14de8518237025619ec8454519886a0ffc28c8cdd0a6e34942468d1a8a6f124c2438d228a331464243847b1a19146668884751a35116601392c2863b3374243847b07fe343215ec525195a436463d40fd88721042039c5810b060af464180fd0b02160c039849508fe0c7440c40738b02160c15e8c8300e6310467092bb0a6e11f440c431d99ba14da15ec5810b060c7440c8cdd057a14dc2388c7e863b16042c18473091a0c7429b42bd8b02160c2ce8cdd0a6e11d4237816908b2110c60c40738b02160c2ce807319060af40b48c190a3214dc237847108b2110c63f4519857a0c766708c40857b01cc2c08583190631f409787430b3a1cd435b8687157a149455b40738b061604039917d063a146429b847f18fe0fb415e45378a4a320486c8cfc8a33335c620431d8e6a1d0c2ce86b1214501ce66b8c3b00e600cc62c407380e6316215ec58119ba33f423f80fd87fe31fa039ccd71876160c2c08c7d0a6215f4292823303fe1f143c1807321b20fec5fa812b20a901ce2c1858118fa08cc29881ff0f7e1dc43e187f10f8a20443c1879b0f7a1f9466b8c3b0a6e14645f48ccb01b60af415d82d525c2)) (q (ReplayFast.packedGroup 6 0x4aba69ed0990ad615b47914d379a6e125423f8f629a6f3d742408f569a6b4f2469a8d3708fa34f29e4d3c9092a11fc6c453c99b0a12046c053c788fe3a1a9e2c2731bcd441e76f82731e793af679f84951bf135be7918f1b091a37c26aacebd1ade35546a04ebd9d7a441c71d4ebd846a089c7554e739ade08cc6a04d7da15e120424a8f189aab08d41148d509a8b39cc6be8d4504523552739cebd1ce608bc71f4ebd844e08d475e53c39cee374c2408e809abf35c46a082731abd4f066b58ea7044e396a6b0cd6b1cb608d479d4d2d8eba358263ccd2d18f2353a9dfc2a526e93b762e18edc9baf375c0958e64a04309fc81053958c764e529dec0331a694ee62b381fea53f35ac7928f3f1cb63bec6fc8049253d3b9677293b8a777397c77182731e8d3f1676c82731ca5395672a82731db53b967e28ee504de39829dcced71e2209cc72853b38eba345a73ac30f11112ab655684cf2765370e6e18ee904e239d2233c0ef08cd346e7928f3b1e36346c72d53b78ebe0eca9dacf1b24f2396a9d9c4cb15554ec66dd86831b7d4ebe3af8614a11342246fb511ba236184a9d6cefb1e761a0c79f51258eba4492571c0fb15c54eae0e89194a753078c9d3c7610a5e40cc8fe53a5a24e44ea991d0c12646424a9d1c3cf079a104282ecaeb20ba441287cc5910c150aee3ac84c521f20aea1a0c2b50681475632184cb0a0e47529d0c1f50511082602782089bcb0e3439d87330a2a3792391c50d0e45425e3a784d1212d2dd606080bf16e94e7e0db83bea73b092c1788244a737078c297531f87124c7a9ccc8750dd537962fa871a8e8f1d243a393831bca088298fc5f50f2905ce0ee852902e64c7a067c0cf0a59443e3ac865d098a443a9cbc18d03cd4e5607a846aa7270d245268315145149e62b69278a723296c1bb8a30a0631cec3999030a71f172c30552a9a55201c28d0c50b23414e3617e823906014e2e01b80331c314e2631882caa70f4de45cf53858c862bb2811c02920454e0e02e9372a70317541354bd18a062f427f5cc031fd54cf69a0933ca6ff07d4146537da0ee1644208417983ae05e29bdc56500dd4de6574836917214dce3a4873b0e8e1ccc9b9408998221122043c089010e073201fc03f016d4bce3a48747054a0a9c97950178e921d1c9b3932d202d4dde078834d058d4dd62ea8266a6e7426c1105371803204029b2c30f26c94c462ce9310a6df1334284931ea6db042c180536b828a06ca9b4c4ff028a40229b3c5d504c905ce42581ab0f5205ca9b2c74f03a2133c07d864311114d8e07d8ac2a6c343a40d590c981f643224d3c30f134d47960fa81f303ee47929afc82d10094d760f0852e8f5b151c2a6860a826f03ec0ed83770a1a220c40088050f3e1eb409b48898222197c444535b95a20da45a1535985fa0bec08f821ca647056c13349a783ba4c8c85e89a6a6af1fdc1a249a789a21d644d3533b836a0efa5b1c3f309752a3699d8a8d099a2d8a9aac73b0e6647ea9a9c1dd14dd4d462e585f6a69f07cc0fb82faa69b1754960534b87e6402a0bac1d10a562134425879f0f5204de0ba8136a6931d3c321868aa1cf142407d852921ce04d2715c123269230da70fce2b08e2387a9a4c63b06014d1e322901ca68b082c1918248a6871c5c21d8718a6830f4c1e784b2a39707dc1e9863b0aad218618f91cb041621824d3c9a7242a46b443e48d1919e23442ab496592c625942ab50e9899a077407d90e921754cfe363814d09c54c4e9898a80a67b048425c533b899e132c54553398c5e194299bc15508d54cd632186eea66703240e64a3383ae28ca998c50f09e94cbe1c28716a60b12e498284b2a65b023c133532b81f62b62994c1dd02224c7a1a1c6c1068546868d0924aa2f31d4c8bc5327968a0c5454045138a2645323b9c773014d2226444868aa64b0d2c132532389a24c863ac852ea63f43a4294531d82460c0298dc1d10e9e142c26886f3a3421bca98cc11909514c5e5f19176a62b03ec574531381f62b42988c0650489431e863852ca61f082c121530d86421ac2985c0fb15b54c2690c8c8aa60f114c25450bf83ba42fa982c11d08d54c0e0889178a60306ac45052ff837e0c0297ec11105cd44ae0eb836d22554bee27a84ef02b24232852c761214a202297cc759134f07744d352f78eba14ba97ac75d0a4d488e105832a934f488c26889a6a5e70d440e652f18f920492977c65f061e1a3285fc75d217e14ba976c30716811b7e36f885aa5d7057c0ab846aa5d3048c17f52e78e761ccc96ec3850e3549e601b92dc819f3fc40674c8b8b0e322a915d22b16b947860789278903f07541bb88828f5f05143d791e0834f0e2c568413d903e106a09cc13d034e04e20bac1ab02e905e62858aeb208a05e2972c4f70a2d4b8e1a48a29061e2922970c4d30c9d4b5e02e821ea027022480952d5a09e0c02962c05309752f562878714955b2ab42668bd4a587057c1b152b980c2087290bc6a50661475e02e921697c703148eb4ac195822efc2688a9e95832f8c2668ac0a54b197c537435183820d4415552a382be05541ca5279869a0b3293ace1d17da38da939c65f022243ba926c05500a60c0291fc75903ba1344297518f800e463a91bca8b098a2a22915c4d109922d6a5aeca8d16c6131c5ae516b807a45aa90cc7cf1036) (ReplayFast.packedGroup 6 0x510e0609252a8830cc417f44e58a5a464c27247958d9e1e52a1fc389281150f697e90f0a87714ec2a38652a237446c876541f8ece507aa1cc205017e1804445916d01a93a7e11282271ac535466a88e9ea86f0c8433786b6a86b1804a19c75d1a2e4f8aa18c75d17424f8a8b7c1d322dd354e27384649a6f34dc6a9542fa72a30da917c453245d04e609c919f83b6467a978c5b10b6e155a7afd2f1039935de2af8d769c133d647af847f1c1150b62a2853d0b7950ae2a485410b7950a62a585430b794f3e0fa93cea84f402c7f34fb398fa41dc897476f8cde0bf2103c76f040d3e763e48f978076041270fce1f1c623e7423f8fb29c3f387c24584751f2d50960ed81df145905b60b68d9302de36ba722c1ed1c89456625192688ddb1d542f386ed22b11bce3a986f296df158411a8cdb16de1f2aa11d3e320664eda63fc4fb18fe464c44c54218a022262842cfe102a642140cf803d1571210633684b29073210441c5415875218243a5415d82ba5052a0fc3210b595076316862f185d50660af916508d25062a0dc15f28331b641af54178a86155432545cf87a215d42e7541582b2008a8b3d04922cd45fe8bf83aea2cb057c8b254138a3614845d354118a1e13ba9dcc7c727711b4636886d50aad4dc600493708b9f173c2ab540f832a4712a06c0eb0045502e3b69268810340040408255028e1daa96ac51525a950263b283baa80f170c20d52db8b06011c40592db1fea479a8cbc5ff0a122caa255d2f7232e12aa852c1e3214950161d3866f0e953f2e7e58220a807416410051e386a6478a9fcd3f90559500631a82c8a7ff45f44d746338c6e18cc3a553fd8ce21d2c31b84ba9cef11e473b4e8588fa3a129fdc48f092a37629fcc0c504d14fde2c7821ea7eb18b4315874aa7e7074c1bc80a102ed4fc636783628dd71afc28086eaa7df077c1ba8fe2a233030c88c4aa18ec2078c55083b2a7db19ac33485568ddb1c9c37653eb8c02222a9f4c5ff0c2944e60ef9138a7cf077c0369139a27203523adc1130cba1d6c1d988010f3e20ec4428baf245e120434547a38f464eda9f0c5af27c14f9636686c90e72134c30d8649260a0f9482153e38eba4d729f0c5b520854f7e3b18714a7bb1d5c9ae884d109e221443d86890e52185a9edc315205d4f666538cb7090632ea9ebc6470c354f560ce809904794f4e33684b89c9b3cfc7a284831e4536ae6d58e4d046608b471d53d18b2a1d2a7ddc477091e3eea9e7c1f305654f360ef8e96964b2c9418053cb83be3f8a3edc6010c2a1f6c15053c78bee11229d9d13901a54b3e7d0847b1f293af62ba92cf0bed38de31784649adf38dc7d3496592ca3af46b753a38a9a19529bececd1e3a3d1424a8dfaa6df124478c52fd8a7615142fb4dab9dfe36ac7274c0b9686302c5a952e99e3a3ccc23f8dfaa5ab0e342fa871ca58b048c63e900b20ee4b5295cc0b5034548de3d28897105a1f82915c003198145663af9159075940162b785450b9a414c2de4b2b8eba40120b6c16d02e237ba553c311060a2a9a562cac516660dc4595521d854a42225ebc75d0ea62f5a577c50909f62bba59bcb37167a14145654ac98a122b22771cdbb04e23b8a7ecc5651fb11fd60f187f49a2313ec6884e6b8baa39aa8fcc56d279545ce18792fc9c5719e471551498c0a452283fc5d520fd038e2b380e28a271b34289512f8cf24ba283bc5992571336608e8cd899ab1b5466a4fe1870a47e2642c51d1909033629080cc9fbf4e8c83b4fc7a7464df275cc05725893aae9d992f69c9b3aac1128e5e9b87487472d4dab84523a7a5aecb5d245648da500cf011de636b47278565140245cc80d4a0187ae218c0188da091eb4eb434286871e9123be4778a0911e923be6d588ef099228026d5c4d1098a239a6d1cda31b852a267ef91271fc209c46de49659ade12242458e0092bb12fc2668a8891a3155c4688965098e25726d1cfc71c9a368c1398daa9c9b09fc7264e2d913e378c24584711c5939be7bd8eb9045239ba857ce5b1e7608a4753508980aa4f22614c56d185136766ce82751c7138de7dd847f1c6d3db67b693c71bb53db623e84951ba939b675a8e6d04523db26becd7d211242ba721ce431e1d3b367668e01091e37c2766c49309223c8a721ce5104523a82432c75d10ca4bd26accd591c8608d41138ecca23b164c10d50b18eba447430a4e699cd24eda59ac4c316693ace61b84d49cd7164c8584d5d83c644ba6a7cd5d1cd64dbc6a74d5d9d664dbc1128d5c9d6735e41138eb2a6df08c41158e46a24f3f7c1398fe09da336447a34eb196122c3c538921516213a560eb80fb26dd393613c82811c9936466b882351cc1356e6ad8ed11d2a089c6c84d5b9ab6353c1148d5c9ab708d46ad4e97a27639a689393ae8833021420c4da584f609bc6d24d89891e11dc6c44d599ab2352c1148d8c959313ec5644e45809e43ca721ce91045e390a71ece851bb212047494e0d83ea0a2a6bbc5691d2d356e723822f1d29354e7018e0d08fa381a6a8c2311aa135362b58f4a9a7f38f46a98d4d1a7e08b46a14d539aa608cc1128d5a9aa7354c6bb4e3d9c7a08dc11582311c8938f67588e3d045e39a2758c235044e3ac29e5c5650abe3a527d2c5610ace15b47d253c98b26087284ccf4b092a37fa6a9c2291aa53d8e2c18f5d8452)))) (q (q (q (ReplayFast.packedGroup 6 0x2184a4c89af131a24b41a48113099201b418b9179133505ce4c488b902e61ecc8ad88d90f4e25f42a98021059a0f3c1e98c3710c25264a5381d3131626044c6892d06921484060839d0286044c18b84c9238d23ce04c81768f4f23643d9915b117226bc4c08111073e074c0a183711316148406087790f4e1c8a476c0c1131523963a082ac8f67254445c8163003a003c05b87b291c326bc4c987510bce0de43d747b38a82153c2fb80a1134636f42f389ae82e7058c4c483c1117200740078173016e254405088e1214e1ecc478894100da34a23d9c8b902c6007400780b70f66254447090a711c202840e984f9002e1524472832128562884296884b109e1ea47f7887b225623b499d8c471aaa24b2476c1d3126a27744e8914523e523963b285530042005c00e854f0a920b2c10f933b22ee09a40dc8a890e260efa470c553004200742a7886105964cec134843b15111ece0b1801d001e02dc3b2801d0a9e0eec1bf871304d22a244a8417393121d941c483bf036e50fc181915b078222e40e984f90aa615042a78549079e0f4c4d280990a1e1ecc28d88e502e623b447988e108da1b1c3ae85ff21da0e746ad417381f613340b947b383a627cc4ec88f10a4203041ce814329761ecc8ca49a593120e244d254bb879e0f4c0888113296f270461b8a029ab7239c42484bb0cae216a472c3cf07a627444f989f111ca11b407d84cd13de4ca461b89b6915322f461b88c48bd348fc45443c1917226241e085e89443356c50e875d1441356e3ab8759143135666ad8d590dd235128e8c1e1224931b60f29228923307941c5908e8f573f4c15943c1a0c647440f285530042005c2a08549001e1eac10f83c10c9631b23d5c7ab003a48c42a0854f20c617dc2a983cd07a2194ca5b891903261122a5bc1c103ca00840078105033d52d6082937ca3a3154c2a0906303ca48cc3258021001e31b60828919879a4df23d5c0b5070e00840078105034517a64c4801d001e246404c80b722b624242f48c6d0f5647448f8918912920f341e990a711f601b46c151f18aa6150432951d18aa6005c2a085490eca17d498f943f07120efc39d871d03720ac410f83210ca14626a5b8a1e8f57245c3d54c6da9760a0c8e847ab83a61eac0bb89d923e227423d5c1d30f561ea47f7884b15d646244f945e9a2b602644cd89810bd252d427f89af18da264aa5ac1430a3621840e994b506ca52f4296885512fa262c46c80c1288d52f63a6875907760c941a454b5828644d44d145e9828609b41e194b506e22bac82e913503de17a28e8c3d107a6474427781c10e760abaa5dc3d107a6474427781b529731cbc1df54b789fe285a636c3d107a631b2a56c6c122a54f1e2ff9124923324644d14db58bd22baa48cc3cd07a224642248db50bea26ba6dacdb512114cee3b2837f2676424a6dacdb5014225426dac3cd07a636e46da84771b6124662a0854f079a0f4436e93c7079a0f4422485df296a456c3a8890903a6266c296884b10ea52b44c04917922e14142858a10922f246427e8916a96b143428389188ed71dac3be8070a967095c14754b189a652be3369340a95b0dc4925541187a20f4c3669410a9571444a5054a99172529e036892ca94b0f341e98fb0a9473edc23f8e349f633ec47cd847d1f7952860aa91d0a93f48d48b687a4a93b3f3486e549ba422413c0788108a9330c8433782fd036e0f02a4bc63708c9222632184cf111152561bb926ca50b4a149364aaf862e0c4c557549386d6475259bc00b001206140b04ac995922cdaa48c74b09da5232a47c7070df61d2aa46c63308d5419e951835520cd522e95a8448a913066c0a992dea90f075c27f90c6a2a7142c0eb9152a5234c741934095812a10821f2c3cf07ca4a44a3454858b9617343a55333810e4ccaa32d465077d520e2ba944aa90317cc2f78556a62b4c5454f547f8ec61adaa3ed31d28f703d4805547997022a7c1838b9ea8ef00640825475823a51a2a39c6b70ec6194a8fcc62f08d53e963a087330d6d39fe7d291f91cfe156c73e54718c8e19242ab546f870e4202745ce8b0d063a3aa1bc767286d51b65d98bbf098e2a7a622c7651889388671084851c3516562ca866d07d151ae0758f96a8d319b425b5467a2ca145aa2fc5d128bd51960dc82b0a8c700d41eb4461879e0f9408e84b708c2155aa30c55f0b0632422e7c62f0b9d517e6338265011e0ac2a29c14528a551760eb84ff0a594c860f0932091232244730827b1b794c7633c931c996332c466441f983f2313aa2dcf4b1b7e09e47734c8f8b06323a94cc0472531116e02483cb0eda1dac22d9268a84f509c86c529984564a6296cd2d90f89516610582b0a8af3e1424a8f6aa6d703040ea839b0a424edc693880526d6200c43d8805105a1e5c3af81df27d217fc060855b089a034c2e180a1013617ac7fc94068f6304443d89172a8ab0c1c734417782860dc40bb47af8a0a1eba8fdc765071647eaa29c1d709fe416c8c984e2a8a314f42a68652a89f02d40d04cb580fe32d2a26c2712535512e317865297cf0b4c5f3489d8a4a2272a24c635059d5036081937c8247048c33c900f0602082c19841a99fc20d7c369865281af00eca0640d181a206a406b5447873e04443da5445890e121470048338a56127c419884a98471d540a285051845) (ReplayFast.packedGroup 6 0x112c1a487cd0e9e0e7447b83cf07a6266c28d891f027622a432b865f228a12ec4b8814d0216239c0ee852b10921de44e280bf0bd122a627c89730a361d3c36088a892e7247c09d938b143a25ca463c8c71345247e36081e3292523ee22587cd069223dc47d8a0313fe28444e088a71072508248bc8510a4d112e1e783d3186e147c1a487cd0e9e1b042a9854109ca192c1ce83d10c86245c50189ff1422508422987fb1f5e3eac42e844b13e5245e1e783d3186e23ee4c683491a22264a3e6c4e5143e13944b4891f12ea0d2448b839d0a361d6447d8a1709f61f34424885b13fa17fc51248fb89ca25a4a55891e8f9b1f340ee88fa92eb0f441e986bb0d8e314c50b49698aa61504272864b079a0f4c6be8163190d1396a0884e4923725bc4be82051259230e6d28d9c89cb0d2447b83cf07a628842728a19142a344427d8a07186e27144618527109a221448d813b12f218144fb491b8cbe23dc18490d10d160d9c1b4863f12d24b5448d48c3879e0f4c6888a07186e271432f86c70a3613ec454c39d11ee216c424852689cb264c272899a914f114c98c44e5944213942f4c6c70a3a0e741a48d111152197c453885b109217a2453c5ff118513960a686c7073a0784236834911ee4f8c424883f03c2147436e84fb09ca138c22b9399114e25d432f885b0bfe27ba4bac8f727c6213c43d884903c20f0ca15885b0c2a347432d85c30b4619fc80e9423238e04ec4ba539991ee4f8c42a884903c20f3c1e993992856216c32b84bb02161ed406089b6a85717fc4db539991ee4f8c42481e10cbe216c2ff860112e604ec1849422a71717fc3028978a28b0f3c1e9865d0cbe45129bdcdc71b9211f46e65003a0061f2a9a0c3032811245e1e783d30cba245a942c37d040148b676a8e4f04e63c028e3c1e1286146561e883d30d821afc4c091651325239e2a985410a9e15241e783d30cba197c4738c3711b9464e18b8348a3133b5472782711b5944260f09108a2f31d4c9f7903326b927fe1e783d30cba197ca5b451f8a3e14744ff517786e2433a4dbc3cf07a626dc61b89ee91530f3c1e988a8922f197c48b4975879e0f4c4b88c3712e945164ff8c37137d44ae9cc884aa22b11d47c94e1788de385a883ce4f24f23bca719c4891e3138b63af86169c3f1d9c86e4d5d80da50e247bc8f7131a12fc4cd4a1d8c0227da47bc4bd295e287447b84cb11e1287625e94af099e133450e4d5b8cde1aca4fcc9f91cb5345e8838e5a93f33b7c1388db692ef07143a549619cb60894753493186060ad410182d31262218e33782fa90231ad41a4420182a60d6a0f5c1eb0ace170c916820082e7525494240cf82e6033c408838d12a120462a985410ca626bc4cd8a0d0a0e25dca5240cf8aa600842a0800f020e033c3298a0c819f05cc0078021020e22cc03289511212033c3888a0c82e7396c1e681731ed2218c40987c7079a306c7b441739cb625840b98553004215041e6800f07a625444fc94110bea264c083938b141a387c3288567295e08044c687c508a620444318f9093f324241e883d3135e0dc4a33898082e7258472d88b300ca0f341e883d312a2242406789af06e226048b2817313f1033e1e683d1282217d44c98449013222e44cd898b1346074c27f80c10eba033a643c021001e041a63cd1470229258672d83cd07a231e44b0929b1f1d31e61e683d325363e424b0ce5b0aa600842a0800f12c214543298c47820a28324b0c3cd07a2528462384d912c202d422485f51422141c50b4c47879a27e694d8f9a92ef00840078c86928b1d9c1dd49398b0232c2464d40b101522ce1e683cf082222cc6b58e5b044608c477d83d31e620f3478d8549207a11f479f48c78bfe262a462c56d03f922ce4d183cf079a104449c85bb1442167446288c7027622cc4b98c4712ed231e1e789391e4a35ac02483cd1e3610442dd8a210b3a251446488c3118e4dec2ff81e3224925164fc8a1d0bfe3572464c3cf1e4a35ac02483cd1e3610442ce88c903be00aca1193dd062a15a43bfc77f00e123264f98d27062a23c2462c3cf12723c946b58049079a3c6c20885bb14421674300861710f222144a288c900de23142b48688928b50d44cd48c58cae19749a088c492730f3c1e684110b3a2504457894518f224e266fc7390e5e1aca63cc75d188f4f8c2ff8d168413161c1044a0d879a0f4c6f18f9f13bb38cc23f8fb493971ce438b4917939630dc50647e7873e0e844b8464d897a38b21e0c50b03ae1d4c25f8cdf232614aa0b9c9172312247a09dc989078213e445c8173027624244c589a30bfe193449689dd10fe1f9c638899b0ece34742d383488fcf268c4c585ff12a21f9c28a89ae93bb13e442890ed1335193645c89a303ca13e42a985410a9e418c91989af0c9a0d2432f89dd12a217dc2f393ff1e9527763a8898b0bfe14848ad89811336495442490ec93b30df4a4e49a5816e2a223d9c1d923211e9e3ab87a6827705cc4c4813b07811e9e06085ff0b4e445209dc13b11b11e86179821e827704ec831890889930794919413b8a821e9c45c801d0a9e0f3c1e98909135e25444c5897d186e21844c690a7125a01b409d8349283e06641be85f7134609a42f38c78827701b408980c103b2132418b813b0f423fbc06a47a79172154c01083cf07a6456c166897d186e)) (q (ReplayFast.packedGroup 6 0x4663b0839b101242948d8880509f212f4416844f089a0f7420984b909ea281450986670232321216fc33d05be0b848774923a7e20e3a48fc6570601246e3aa93ee922f279c47184c713c5237e060913890f321fc3cb88790f3e076403691410f6523063ae88c106d2244c06088e1119923063ae89cf0182238446f48ab918222fc1b488aa921f25b41b288f1121e258c1b389d6921f078c858490d86d6255a484c36511e224244ac891106da2732484c90912020da44ab490986ce0dcc48748ff92b227b41b789cc91f7256c1b389ce91ef259c4f4836713b523c60fb81f506b60d740e0873b279d23b64c289ab06d625fa473c36b2795238618893e6907320e444c48dd8bfe4eba46cc1f524091ebe0fa828b0512177c04c87ae918f02d49d048bd83b201b409948b986b606d4a5c835c819f057c06748b383ba133429748af8eaa0eb2454c35f06b6229e2ec92c0914b078c2ff8016913f2a7c2f38aa2912f1a4434e874a912b124423f8f608fcf396c23a8e588fb3160c2b082290b551e8e2b6855f1cbd1dfe6fc94451bf51bbe3a087330d5d1bae335859a8c9b378c44f864d13b9154e3aa8cf30759153e2c38e448a9324144cb84ff1321150624484731f250f4e242848308de3e621e6c5030a1a14245f0416d82da3f3a167c371174504ee0eb81d503a62972067c1f703ea1b641b140218a161bc200ec12b025e35aa00bc75f1a25003e007854f1311003e4cd88d9001e088c4d1875d059e1d9c00e88f70276033c00b898d12a2044c874890903ca0e1ca5485490779003e09d82cf002e154c0108541079a003c1e9892d020a25441928d37287e194a09cc75f02711a260ed87a3175d04ee45c854f0276268c47b899b238e25ba2a7c6890a9e23c2344c1db1346005c47b88b92846266a32dc40d0a4d152616786a5214e1522302c325287d153e00b88f71541152601083cd001e0f4c0828d348a3f0a0c8f143cf8cce229a00bc01711b105261b393a6803b52c4167401786060b3c0108017079a152400783d3003a147c0a483cf02762624110946f287e04048f8852712363782293c5bb0491052628f81490606149c4c48311059e154c01082cd125a1dbc2dd939c8a4f0b3c2a98021059a526228fc8f7003a09b420680ce89bf030467543cf860e25f200ec2cf003a429c2dd84df081a0b3c33d88f7079a0f3c68d401d86060b3c47b88b3003a16ec125401d859e134c26f8149003a153c13488f707a624d445789231276250428f813b21a631fc8bc88ff127e277c4a4451f926a0b3c2a9802121aa24941278e9912620b3476944df86060b3c00e800f04460c4418590a70276262486a8767207e06dc0f284e5016e22f4486895523e60f4674f8d508787210c8b6888a82971cec38c414989be0c1c4be88b90a4e137c18881db029223dc49689a3118e1d7c0a5887f0c2e16741e1806501aa3fbc30243c3a68a0b3a0a5c8f710a24f8c4cd41499316149c26f896f02921d844cd414987a60f448b283cf186e147c4c68113132623dc34481450292052c48483c30f4a1f84428865a87870ccc47b824d17820f0c302c84f0cb50f0e4d78605114a23dc1e18fef1336476c8bc8d8f10861f64033806b0ee91a260ed839b11ee1de4424865ba6ba266a293c8ed09be0c1c45e82cf09be0c442938303125a082c2dd82428a4f22e405f896e89bf0c0c16789890ece137c1dd44e58cde0bfa26fc3d307a245944c4830309be0b3c3b384e506f6149a325c7530a55149e48481d112a222e44d180a111c113961be85ac89bf149c4c442cf89ca242416784df1fc223dc2a980210a82003c1e783d30ca204141658eb314190b3e167898089cb0d244cd875911b2137c16788f70c9642eca08884d13aa20ec32d90e9061e48bc272465b91b20b3c088811309c9192e26f86cf07a60d244cd875911b223dc1e7864b062a4d8487483730216033c26a836509761cc432d464b89be1b3c4c4876506fe192c32dc34913361d6446c84df11ee0f3c1e990bb109a22148748bab0216019445984d50976195c345863f2685192e26f898906fe4d02293c37f28111486015877e89bf266c1e783d309be30dc44a44df859e260447b8349135e141c293884d110a21443ac86890a42137c1cf865f26920c2409d938b232a217226fc3d307a2459447b8349135e141c293884b10ea4ffc3ac89bf0d7e1bac37785df06ca137c09d837706ea24344aa80b52965137e2a985410c964ffc1a48759135e23dc2838527109621d437586bf109220a4426883510a221543448521002e0f0c2a483cf07a61f9c11089710c0a030c44b914910ba105c20a86570cba196432d89bb0976237408581dd0f6a137c0a4849709363b2c2b280351c8922562a985410c9623dc010800f09aa311a344c3490d12190c4fe4689859e0d2447b83d107a627f44e889f30e9e459428d85070a4e27c442688491096214435f883b110a20fc43a86eb0d1226dc32e8453095206ac88946898e9e23dc1cf865f0d12217430689f68f9b11f47d445e98cbe22a2293c7590a4d13961e783d313a630dc4d9444b9ed611f47bb43358e721c62167c9691212266c2f494a106921f343a786c10aa61504272864b066623dc010801d0a9e190c283891f089604ec167826b1e9a3bac19a86ef122e2252454c30f26a517a627c851111f6) (ReplayFast.packedGroup 6 0x1414507414983e6005419980cf03ee07d41ae86bb06b6054c74d8e3f17ee02de4ac892112be2404182850503aa308c2a98c97005e15aca018c4e803707dc0f981f506ba0d6c39c92fe802b027c0fb85430aa207d400a82fb135605244e180b7250a26c400d85f712a6179c1b7824f1dd1006e0fb81f5016e4a1404f82950036113205bc9ab0292005417d89c30ea222ec04f81f51216074c05b81afa7420a2c04c85df231502de4858543003615440fa800d0bee02dc4a983791b4505260d789ab133e1d4404f8601116e265c05f81e107761d9c1a488d502920cfa0d7c9ab002a027c1d08325133e18043a888b70692235405f865f03b214740a4897f0d8215240d7872d10be1f7c3f69065067645ca2a4c09f0c0202fc0ec83a1194a49ca0a4c09f074207dc0fa80cf06ba0d6c0a489908a3b22dc4d5809f0a3a24141bc8371129a25fc06793a10a92026440c89968a3b027c14a81f7003607d4942854b089b02d496f42fb83ee07cc18f82fb05f21cc40db83bc82931aec09f851d24e504561928944802b027c0fb81f3132e045400a88cb144607843ae914727c623e403684c72872282c98e89c8802b267c4cb844d002a045445b809f0c021d4c0f980bf03c2451c8768aeb247213e440480992316034c2ef87971ab221fc0a44809813e02fc30081f50522177c30a887f0f2e1ecc47588cd0c47079487d4115889a09b44cb809f03ea22b44a1894703c2180408a89330c4623f40f288091032137c858480989f213f449e8155289d188e36081f506e2142c0a18c7b226a137e2ef809905210456451809f03ee07a40fa9285022a2bac47e4015802a003403c444d932e0e8c04f85430aa207cc0fa85f71dca24844b588b112ce1d4c05f81e10c02451c8768aeb247213e4480895f03ca148c0aa88cf033e46946aa425184a2188a05cc2271ac9027e4cb844d013e02e400a800d00f220242058d6b09be396a455c22b1c81137e0f982271d4d0b862d386168233078403684de8173046405c896d06ca0b8243cc94d12fe0db4482454b929a25fc1b789aa85c307cc0fa924f05561ccc8b04119817204644b6836511e20b84468938685c325b41b288f111ed0ace0fb81f3263a15542a185510a96218c477411981720acc00a800d013e01e44b6836511e207cc0f1811905c223ec2ff924f1aaa1d042ce91e5002e0c4418288da85c325b404f811906ca23c4170887911810b861b288f1115622fc170836b119523464b6836511e221e617088ec82330d94478893306ce0dac1b48921128e0b8447e40b9823202e4159480983e63552159c4cd11c502e64cf896d116e078404f81f303ea113415988d1013210f421f842910f2202492782ab0e7602e40e080d309ea3fbc427854921d92346159844d013e234443c81f507120a22468c2b3089a22dc3ae896d03c2027c0f981f510f20a241c3937f249e0aac2ef843b084e17e439d80b9038242c430a84f510fe1e5c3d98a68919f167430b887f119e1e5c3d94879801e25b425e85550a8615440f9854b03ea0aac0e384c528520fd49e988d0898b00540f9800d00f23552159c5430aa209b44b682b30bee22dc3ae81e103e607d45448099249e0aac2fc80b921c6179c4d5444f8eba17fc86d9234856711344b6809f075207cc2a581f5089e13140f291fb0a2a0e2c15944c5889e09b400d81f5001a2692227c44d116e1d742ef843f0876113c2629175122513163ae896d071624647e981a306064f3c07b85f90c2a21e446a444f8bbe03049f4887f0f2e1ecc46a444d813e24a2159c71d12321cf439d903d056635140e091a5033d05262ce861682331d840f1809f12da07cc0fa924f05561d042fc873b017207040e391e523fa2014401879710f622dc8ae80d5013201940a489f51286270c1828118829307cc0fa86171d2e16742ef91271aaa4dfc490409f813e11340f9814923620c0c120840f192505264cf896d089a13140f183ab06ca23c445f8149089d13160f192f7109e1d744b681f528464e9c18183651212230c262490990f63fbc0f985ff216a185c03291a8813f11340f1899f0eba25b40f981f5249e0aac2fc80b9116e027c8ae91fd1d2e026440288030bbe2a243cb887b26fe256c85a93110c2d027e0fb896d249e1cec0fa81f3055607041b18365013e230e145843f2741027e11188fb013e2532227c44f1161202605a937e898b0d9447888fa813f25b404f944306ca0d9c478897e813f17fc0f1875d03e607d404f88090bca0a0413f827923fa38e440288030f2e20b443d90b50fca185c98484c5098e422a404c099075625b40fb81f303ea3a5c734890f06ca0d9c48488c304ea09ec27c88f11fa63f547258b2505a626c2226c99f0eba25b4927874123ca24944da844d11c625b4927874123ca26d4181880903ea07cc15581c7065616ec122806507ee4c0c9e98916924b22dc4cf81e111aa07d40f9896d055606e49278733207e0c0c919880903ee1cec0e083630e8247940e380b90bf21d74492824500ca0fdc25c892d067e484c08989b8925b271c5049302924b1d742ce83f509720d2419f910f137120260f987ab881a102c122433fa47e21343f488551092146c1cf865f22e6511c4bf833f10b5113e1b288c7115511360f982411926019447192150b7627aa170c1f303ea14546f280b50f55))) (q (q (ReplayFast.packedGroup 6 0x4194a4f87e1209221443cb887728ba035492b8617004a156c5f744a5932e22dc0f0899f0eba027c5d084fb0a590b9625e83dd013e18041d081f703e6349430a8bc510fe195c2528cfd02160b9418084b91371131645b899f010a19f48998997013e02fc3ae86010b0a1f8443f90650542495c30b85830b3a156c94b86e11042471c3b884c5099616aa370c3991ff24a5a33ec015013e27ec4f0838907160dfc4ad891322de273a2c2c1e1013e02fc00a879701a616144fd89e107120e2c4ad80a1122516160f080bf0f2e034c06a875d10a24f8c89987e500fe12fc05f86010b0a21dc824906505424a5c7ff90248b0b180492b8617280e3ffc9344085916e267c4cb809f0c0207842c280850a0e42c2042c0850bce177c04f850b1032026405f88ef00ca180468e859d03c21d74575914703e64dfc47d40858bce027c30080bf0eba19f43c4913f013e02fc30081e10f121f8415090650bc2178c2f3875d0a3607cc2ce8085105e1e6406a80d300ca08bc0238901048a228a042c09f017e18043c487e1054241942f085e30bce1d7428d83a103d244cc3f283c9010a013c482822f120248d440c879109fa1b8442d87770cc619841044905813e02fc28388ee92031fdc00a8365013e0e840f48025045e07e494086c10f0e217404080208f1317842f381e110a21e5c416923901aa034c012913300fe401a33ec015122627841c3895a8b0b027c4cf8601132e02fc3ae851b002a0d941d08b83279a494c8cd93a923fa09442f385e30dc220143fe880310b61e5c824887b0b0a210c83287ed004a08bc03e867d0f1123fe3d493f291fb01b469848fb848a248247cc1c303764f5247bc5710ca523d62b785f680bf257454584c316b5016e02f805a91e316d42d785568bb7057c36c924108d20d7a04bc0970bb6099a057c1e123a902a605780a9024123be0f0910a91db12cc63e8671059523ae1aa839291cf1d0439986b091c701049314209a432082246dc027180120e62c893d0879f20e41e7400f801e51c246cc00f2901234600791d281af003c06b48cf801e4bc2368c00f0da10576007815c919b003c88b48cb801e4f82463c00f27c9231600793ec9187003c60648c1801e407a45fc00f205922ee007907a9163003c7f447d7801e1f5a457c00f20ad069600781a4915b003c8214893801e3fb2090c00f0241008e00780228aaf003c2ab44c58446131243cc1c312ed0eb60eb83ac868b13341a2481f83be0eca404c75511cd1fee1ba88ae8a8312142a047ed8c0238b20b9c3ab02e51ebe11592da8aab078ca11433ba5e60cea17dc55505f51d1e01b88c48e471d849cd45538c6e354a2a8cbe918b9152e36693308a9315b46bb454383c6509228fc1df276d147633493d689bf1d845eb444d8116147a218c00f052a027c86b43fd83ae431a1d6c75323410d160e890e6867f0c0c47a433d83a21c8a19dc5d5202d0bee3398fea853317fc85f41d583a2425a0d7c5930e8d033e1e88e3b1c9e08ac6a04015819e005483181f5118606bc14c82fb03aa027c1d081f703e607d4458896712b202fc30081df0ebe44ec76b8ea1194a1ff419d833d0ef20b7c42d810b123e254a17dc1d5035e027c0fa8a5885c7412444542979b5209bc6cf41af819e005483181ae83ab07dc0fa8015218225fa0d7c1f703ea0054860897f130a027c0fa8367132e22dc4a6899f03aa078c0d74251a3fa412c15041d58eba267a067c0cf002a17d470680cf929a07dc0fa8015218221e40fa8ee5087e236200dc6010eba44f48324015802a10fc00d81f51dc9005600a88d9003500564d5801b04da00540fb81f506ea0de447f8201122100861a28251068d006e4a682970036231c17189aa8037006c14b8021192607d414593a103e60904222822305323bc47288ea11e0a0b4c60d87bd1fea08241fe8f06804326ac9d080b50eaa0c0c0fa828b0bbe0b8c48281d5103e1ebc3ff88751322033c4bf86c10042265a171c37712090a660fb8eec852f00544c2401b802a261414c801b002a0b8c4b5895711620cfc3aa81df2796329414b42e3802a4e8417180b512390b8e0f98ea11ca2390c113840f1ac90a6600d809f074207dc0f981f5128e24cc17d8755115a3a846528ed71dda02fc0ef88e705320cec40287fd0366495408582e30cae0c04497433f921a256214bc8050ffa027c1d081f703e607d47508ed71dda081414c82970676254c92a81b30cae4db217dc94706d624ca0a4d1ed0a59006e4d581f703ea0d6c0a9801b120902de01892808037027c00a81f703ea0d6c0a980b70292006c17d8205019e0ddc4ac89e50a0a0cfc14481f3075a111c75443ad866607cc0fa8e471d3a3b3c2198ec91b1e40043de844318363b1219fc01506ee25640fa8bf685f726d41bb890a829324dc1bb88fc816f005404f8149016e081419f8920829307dc0fa835b02a60d7435d801b019e26d44a989bd1216075428282fa816f07cc71f81f703ea3a6c1ad815306ba1aec0678333002a02dc0a4833f83ee07d41ad8153019e24dc49e88fd0eaa07543d742fb9846137c8c14149802a0ccc06781f703ea0d6c0a981f31d3604fc04f8149122224543aa8305075a20143fe87fb209244642808893229505260f98e3f03ea3a6c19981491d7e0bec75d843108823adc75a8d8f20b2306a17dc0cf0a16) (ReplayFast.packedGroup 6 0x4c324a1ce631e9208d46b94941854a4e0249fc66d09a61ada49ec3f7081a12e202dc05b127a04c40968dd0927b350c0978d2e80b7375c6a440038006016a33ec0030cf920e60018838912f000c44b493b8006500249bc003266524d600194849267000ca48493180065232497c003291d24b60018f5e8d2b000c34a492580065122490c0032829247e0018f9c88cf000c233491d80064ff248bc00317b9021e00180868c67000c319491580064fd2489c0031f9524460019004921f000ca02490b800632022c5c0030b1518d600186349203000c89b48bf8006483a45bc003117d03be00180ee9103000c44048af800643d2451c0032069223600190188f93000c84d47b1800634223a5c00320a51cd600188ae8a47000c7eb451980061f2226cc0030e95073600181cc863b2fd473941ff8e9e4cd20decaab097e2aa20cfc19f099a2cd20cfca77097e29ea0b4c00303e61bd438085ed2136155a001c1bd1202000c0ff840f063a343423f819f197a05a421e8c2c863b06f40ff890119ba3384691849518a107fe2068002837b000c207819f197a10f448083d5037a11c428c8cdd063901ce2668bb080072fec0018073046230a426c8029033e32f429188a319f615ac0ff87c50f1a10f421d8425184a33e4677827f121e01fc68180a689b3000c03982310e6a228c26c8c2919e91e6e350864e89b3067c65e843d00061e6c45180f7081613640b48c248f37067c65e8435000601cc1188c290e6a01cc0018cf518921ec4095888c8e6b242c001407380062fcc039890b18dd01ce03983ff0f3501ce8518c390e6a01cc66086a1080a31dc23e8c6480e72fcc001823700e616740cf8cbd01ee05a460b844318ca32c426c868318ed000e62f8bfb0052000c6508911198201cc11a88b72145244635690a2921f406c3e0886f0ace1ebc8a18c8d0b86492467748b78cf64aba001c003197114963df87711811000e5fd8ca1000614941a44743828a521a292c525156916f629f85bc8e6b31ac6708c388007000c3518401037b14640de8cfb18ae11c46708d18837b1464244847319ce3122001c67b0e6a1d0c66086af00e6000c66e81bd121a31ac23a88b6921b00a4957488d998248ac44692b2921704c42928909953a241625f8a989203228c65448fb84fe49e2446c88d11f51cf62ba873c91f700a4023822700e123b600c8268916f067c65e8cdd02d231ac95d8c1718de110c2388c649147067c21a8cbc90db1ae410f44c5898a142c27e8ae48f5f09cc1cc44a38946409239ec5d10e1e0a142fb41c596962d3427e8b52837b080c964822f17e5067e0de8401037a067c237847b02d20ffc21c8c2c837b46dc0cfc1bd19ba067c0e28cf10922040c62644d9998248ac3d78cc8838b06f466e81c5080210e418ec1691855071618e81bd8e6a1cf427c81c5037a1c520e2c19f0a460f340e284fb0a022c0a0e2c523079a2bf42838afa837b13640de8ce1038a124c62041c598ae12440e244d988f211dc0e2c43719f506f668c848f086e33c20cfc523033e141c417419f89f207140de84d9033a02640cf886d11462f0c1c58b9c914729541b28ba728862efa436c52309f6294c27d8523174a13e40e281bd09b2067404c819f06ca030443684fb033e148c5de838b173521c62dd864e90db1d848ae482180663d723d8c6a1214513660cf81930f6213644388bdb097e102c65c47b189f21ec226ccce1033e064c07b88210a4621b44388169185611e461a870f09b22eda438cce1033e064c41084f910e211bc23c840b185a348c3878d1f04fe4282438cce1033e064c4108c2b081634342428d190e1e49f468a486d90e22f0a417c501176d2086410819f105e0e345a6482f905e14044108bc2905f21b4410c19f0a46141c27d8bbd071a2d2a0cfc821033e141c27d85231779067e410819f105e21c6280886c833f208427c81bd038a067c67081a1016a33944368429087e342c3748b6504fa31aa436c523176d20be292852317be114c5f0482189f206f40e281a10e7a1cd421f871a89b313644109249192a31cc13c8c5a9043342c13f882089b330cc60b8c2b04e6136460e482198d2136463547b1837a07140ce8c2101ee05a23ccc11324851e262628bc28f0f11ac31786c90e31199e33393188f0717b42f888c48dc30024865467d8072468a2c2c5850996133453e458594f6133c59d44e3a0ee31f226ec4cf099a2f6226dc8ed023a12d2262cae70a0a2eda252c0a123dd116e3668bd4882f1e1c94044158cda1aca172d31d06550b7e7178e271c3509460f080d283d31d7430b4085802a0d9404f83a1133e18044cb851b0eba021445b80bf03c20b940f493cd24a647f412888050ffa200c3cb904910f6210c83287ed004a011c2e282790ab6160c11785eb10d621c443690011fea1e0c3c68771189e310c03892810b56050c16f87b085cb078405f875d0a361804417882917261f8c3cc887720ca0a8406a80d324ae185c02380250b8a156c11785eb10d621c48008ff50f061e346278c4300e24a040a1944683d3267c04288b70cfa265c0f0809f0eba146c30091330fca131425281e92162449426d84dd05c907a604f8585082a105c1e480bf03d213ec87688ef103214dc42480250092156c2c0883f0bd6407443586c30102116c2714585882e078405f875d0c02)) (q (ReplayFast.packedGroup 6 0x1eba468d24f11a1231e46588c6916302144584225844a327231cc6391845258e3ab8a20818b03144b149518eca254263fc07700ea1f26042802287cb080c3e4420787ca4f4a0f6c1ed040d2226187888898f71d5c91241a982a606a263bc60128a91bb61ba86ec810307bc040475b870a4212260c4c10eb531ce3ab911e98df464c59141f984f207e2635c679258924462e5891098d337b477984951e0531966e78de704e2364a584cb091621060e0c781830cf93186807821723952ad655a8f0a98bf03240e64c5b9ca63c8413f8db098af373c6ff827f1b25314e72d929b1e35275e62989d71c41314e7cd8f9f09263862628cc511c0611d47ab49619e36396c4b0927898a311c42458e06989b2e74624ca9d06222c8252cc2fd269e224a17cca5903e60be2623c28d06960a4a620cb9d153a0c1c5bf4c3d81e20732112c0dd044a317255bcb2123622c6243ccb9d156e2e3a1aac35510f130e619283928eab2e7454e8bc3171e076c1b58754826f2cf453d8b2f026e2b2a3aac75522fd0b3e1678b86986730cc6bd4c35824212da562c173158930ce7c08e7116de3dca616c753225614b2615c66d28fd309e9938348984b3d6493c8e648ceb19d426c4c0d96a630345a243ad86e20eb21e8c3d11c9d02e672880b91d41285e4628a170dea1362611c34f059130864ac821c983b373c1148ddc98372d341a4914f150125864b08efa942305545084205840a2d02541c311060a2a0a5abc37116ad305e48a919c86270c4c1a44c0d86ee2b425ffc73b0e3525360e8894c9423070c43c81531421248e491839697e303745ff822b044a2fc25ffc0dd17fe089c6304b0989a22c3a538cb0b14e20c1c5844c09846208946ab4c01a48211a45094bfb8406086c3e4c0dd0f9107ae1e481ea89c7138c98e42c185820c9a5fbc0150342068c01d88cc97eb2b7c1ba8aec97e70db456f4bef86ce0dcc56e4be9874e224c01181cd01e20c025f0cd751eca08d47334bdf8ea64442596cfc316592f762848507159d2f6e18e922697b30d2418b83131529118e231810897af36fc5e9ce6304e23b9a5e6c3a503992f168288d66977b36c472982711db12e9600a800f0e2d2bf627d8afc972714ec8704b5b8bb209922a7c3c70a9d2cee6c582311d192cde7788e4f04fa3c0259acb3d27522cca592cc1f198609fc62e4ad79f8a3c8255acf3d04fa396a410c58310410a5e7288c291e0909be644826f18b909d6902829704f609d47244a7d84da4a2453e4aa99de236b413d8e4e912322447288daf04fe3c42092c66d024929f66449207183d29de76c8db104f23c822afc55f0ab63c82537c5671a99296633b82fc908f00e48658846941f024c9004847908e283a512c67706011186641846119b1288e36b86d311e11a363ab868c94431d643a78be493c74cac547436386c61b4c4f14a1f8e821ccc3594a1da8f6403a50cc6290e69285e46286ae89d70d542758b36942b24d42fb4a098bb22822509c6d92585284649a86da941f00e4809867c941b1d9c49f4a0b8be217b433b49c980222722504c35304c9281e0508ae8928f1d9c4a34a0580320322501c9590431244e3e4891293bb1bfc4ee49ffa5f611924fec67709b127ee1d482ad055e01644f949f7811647aa4fac763121d27ce3e4821e89b740a426d49f180921604879489d892212547494675913a19d42ab49ef953a0c3c5bf49ed949a28a41838a4893d7153413441bd837a13342618bcc815f0784057872514dd27a61a9839093cf13ec2838bd293cb003c47349e38dae155a4f0d083089126f64de8d3b025e362a077c0ef2119277638584d893b706440f349d7891612342438fa28cef19dc339855682bb057427a49d58ec60a5404f86931242003a2ebc5d709b1274e349869f09b126de2f889b693a3517c15649cf8ba2155a4e6d1af24c9272600c8124936f0a5404f83a90ba20a944df4901920206240be89b6938f024c63349c58dfa1c2426c49c18d321aac26c4685938227147c486851ef5271634186871efd270e7138f790922384222cc4591ea527067aa8f510d023d3a454c08b1152098a3d0c5970f4126fe4da85f6937b04c40958e3088b311647c349bb8ec61c5a4d7c7390e5e1ac22d4c02b0abe33242c085a919621d5c4d749b9847642e2446c08b238a022c446818700ba22da4dbc125039926d6462873493671d94a3249b1922a155a4d7c55f192126ae37091fe934b03a401149a38af2512a4cfca2901f628c24cdc8ad0e29264e7318fdb1e9526460ae84f2931b1b44277498b9caa3ca24c4ce5d1dc209cc7a149858ad6341a4c0cad71e0125f61368a8912fa420a4bfc121096904f62e1813c92fb490492346358c6a0b2a4bcc5d7084125de36884f492eb1b340b04973a09e2114613497182b6008a0abc157004525be33d917d0996141c7de496d86ce4ea24b5c323237525a691f903327b5259e0d5834492c7097c0ad918d055d257e15181cc92bb0d2c82741ff8a1a07fa4adc2371271256602e8059039918ee07a863b1879116670a8d7f1eea11643c2881312b23e0c4ad84351edd256e6648d7e92b335fc22c8785102633247b783ff090e3df222cc23708b1255e029805111192556366850f0e3512e625c93d3230d254e25b811d02092546367837f0e31253626791629293024c0e649478cde) (q (ReplayFast.packedGroup 6 0x12447794b61866217de00083a7007202143708c8300f2211c8f5889300a243740f29063117e1cc4926904f059a3ae42a6853f113613542fb8ab518a52d560768c3c954f226c68b4aa59b5616144b04a718e8a1cdc35b4a018cde1aba4edc7450e6e1ac24e6cb171aea2c824d5c3171a4526362ba89350dea17da4beca551452131c528495f842e1baa410c56122bd20461468d3b052500063708000867f0cfc40847e78a3204123d8cb1915422c8239ec4cd260517366f884771bed14ee78d8df909223ce2273cb4515020c445834165908a413a052d3890c6203c40768bcd059101162d38c7b247d00068728001081e02940b2804519064e2429d840d0ece19ec201840f1906341c5b08b5519d6394c6f88821090e11d47518f1d1e321ec431784e708d514ee032832d0c9e1d9499d943f281240fc37c81b90f6232b46d58a891d6105a658e84c714e50596052840300020fdc2068c83084e10ec02281690ece059427585df0a760efc0d1816d039e2b845738a6515d217fc03991248a7715d495f873d0e1e18bc2fb826d0fcd13ae9e98841037e18bc631948282d30cb46f04165874617342e5945113a6375a052c00107ee1034201840f286e31f4052889b1a0d029620683f718fa000420794370806320c02284270876193c3b2870f077e06d42a5878711363832022c40d08062592000d0e502d200041fb840d0806103c02286b5014a28046838aa5127e21043b1862f0ca614ec84f8d58814b31f4052826d190e324c683819f0466339c72940a598fa02940b28a711b862c1a0b2cc5b154e487a052cefb1302017a025ca8906962242022c16900020c9c20683f718fa0e9c201840f1906341c0228425014a09b414689650d3e067c0259247080635342768c84814b259402f8bfd12f901162078403081a0fdc0b48001064e341c3378c7d19061124052826d051a0a4c4b28c91249a01e40cf804b13b60112052cb5500bd013643a86ec809733ac64a40458d3e0e9c1788d4d1ba213ac4af400187ee1034201840f00ca0cc45ec8c9f19363bcc6d68ef51e0234347ec803100020114025804d102601e43c7803b1bda260405380a503a605945e44169a1ca05a46f2867b07ee1034201840f197226344d586b5033e24fc4208763290526ae2078403081a0fdc6f2867b02d232e44c6832718fa067a4c6cf3b1e363c943d189cd07ad05a66f2840d081e05a48378fa5044a36ac02a8d430ec635440428403081a0fdc213843b081e37940b48fa50d6a36ac85b906f044a01546a18763135609b4398857518fa36a4a418853042e26343188c8705fa324c60c823319ea396a4d5c5751a3505a6872840d1bca10ec201840f02d242bc64a89ab0bea380ca418e26942f17e473449ab864e10341fb8c7d074e380c34f8d150aea103420780850bee1c3c50b805f135609d20b4c403081a0c9c1d38de5087601540b4826d0be617d49be869f0ca6520c3168c8d0fcd38367988f1b08ee3ce20b4c327074e10342078e030aea1a7c68a85f70a3a05a2701c43b08064df26f2c43b081a100c1988bd91dfa3bec2418ef29bc71d8c3584de18c9e375e38794089943464c5404beda4ea2fb46504dd1a2aa14ec2a383e50dee194a6d4d25922aa151c0b488529b4b003c28b4da3891637b22ebc6530f5a24522e9c5d30bad36761c386229b1740f43b286f50b1535fe22f946885870b0c1804d7b92f230444874cb9997200d40188d929aef1a7c48a4d75964e0eb45614c638a9611aa3ecc7d90ac2318a6accdab24b9355e49091d711452f665ec8a731632354e18a83489aa3427c193854710a61ad26a6c055243a350a6a2c6f91a15350e48789f29a77095c1c94a178a3a22ec50b4d3786f20dcc5d14d258ece31c2039c4c300e5311e62382cc917b1e7c45e4d138bb217544e94c91988e48423f3c7e719224a6c6898df09a470c345484d1f833e4ed268dd4510bed346693c8f1a9a2b0e9c337893497db49d45f684911f811c663b1871893fb0e9c4fe4a7194e231f402f4d1388ea3c62646c7a1243a1362541c25b191929c65418a70994b00dc6524d0d9e0236b477d8ef31dfe3bd4018856507ae1604405876d07c6128444d4b5598b62a9e2458c56954b06f40cf8aa706220c1425f8aa495072a0c5aa830b1509342e39c872f0d5d34267898def092a3c12683d21f18a52d865b08c928b7b151c2de4d0388ee3ed267ec43b26f933ee6ee8ea308fe3a9267cce531cb211fc6e74cf5833e06f41888a691e8208cc72e4cef9c9a33bc78d848f1e7133ce4eb929b27f633c644e8dda942f1d8c50b4cef8912121478e47e78fce373a675d29b19cf122c6e74ce5a88a1dfc2468f449043160c1148821255e00bc6c94ce194fa271413a4cdd8a7e17da64acc951e3d0cfe19f93ad1dfe1a047814cc19cc63b9c6df944d1e4532f645d82b0997336c40168df0995336ec72f827b1e1d32960188d9e99433e9c2498fa0992f394494d8f04992b3a8c1148e5299273c7c94d8e5e992327e46294c8d842e155a643cef32536393a642ce2725d2121c6f84c8380163a0a640ce5b1b6e09ec7854c7798fa017c8578b0698472b445a983711685255e0db819a911b4a74446490d8022255a0b4c5f102d1222611a890c8f33131c3cc474f8e9e22225f7c1db18ed13060ed84c094432fbc9ad47af8ace) (ReplayFast.packedGroup 6 0x1b048ea43798d0a50f47be41d58bce07743ac850b03aa0de498d8bdf109e1a0c3938610889f3bec1e8c04d0b090af62c18cb080b7403c50e82cd23863112026c04d160e0f4415e906f1f4a01345908b231df614ac5398a711f4a1ad43b38915089e2c9c48c8ac302062b8c07d805b0e22303c708827d1379113e2f3844f06ca0de412f8ac2889f077431f85070de50ec66248b2e857b01342ce85b50b5e0ec41e88cb7089e2c844948a731646077415e868f0ff61cd42fc8eaa8ff716742da82bd0d361a3c5918cb7164e28543fd42bd99be287c15e852ba4ba2c644fa8b2706ea4ea215eccdf16461d7453981dd12521d9c35988c50ffe246456185ed27be1c5c27c836506fe14ac58b884b02861ea407d82bc8fff2c8c5398b270bce0a6614c8b1a8ff7179c79e444f9df60f460268b21099a29ca1d8cb07009b013418ec31d1df50c161d88a95060a2a421d8c31106162de218ecd6b0462396a159ca8100da290202bcc09115501365ed804d0566015c4d18a80856716bc026831d00af015c5f8804d0565015e02b8767009a1acc336805e80af015c02684e70b5e0c761e8805e80af01345f8805705671fec02f405785662fc42da85af0cde287c39a804d00be3ecc897900f20163184827939504c2333c66a8396809b013418e8057009a16743ff88a5153a2a7c1d88919089e29921d8c04d00ae0e8c3b385b50b5e0ec434787ff114a2a7450a889f1a9e2f3448248a5861613345bf47ff8762015c1d187fb12120ec402b83a30ff601ca3f5c5b516c11bb64ac91508763015c3b3804d19be287c359890f0cda24241858b7f098e2df202bc04d063a01345f8805707622a7454a830515221fec48243b186220c2c5ce8b79098e1fec5cc40578b3a013466f8a1f00ae2a7454f8a95060a2a444fa8aa315fa0ec202bc311099a2e72026c04d0ece1bb454e8a9f00ae246453284bf153224fc2ce844fa32e2a5a02bc6ed153e2a740268767089e2fc455187ff1f4a41bca1b8d3f127e350c4be8a9104062a64009805900ba078467682e917fa29943f5825f00ae30bc428923915351ffe376804d089e2fc42da889f0ece1a3c50a8f008ddb13340268767089e2fc4376891915ce040c03980fb00b624fc3fd8d330b5e2f341138dde8ddb2efc3b38bc30bce1bb449f80728ddb1d9c5f885b50d1e28546bc806d14a90136376844f0c7e235454f8a95009a2a8c3b184bf153224fc2ce88a5152d0136817804d0ffd235626686ec87a32f341e847fb8b6a0acc8978fb3201e28748058c612422181c51185228ddb113c5f88a9d173a23545e187fb0ffe21d43768bbe91ab265c3b1864700e624fc463852311e2172c2ea922c8ddb18fc3768bc2889f1ad42ce85b517921d9c359866d28da2fa454e88d5118a30f448c8a65145202842278a96987b2a8c44f8a2919da446c53284fd19aa2a6a5f4c76717d12f265e487630d6619b4484876317d31acc336807297931ad42ce8be9153a2a7c54a8bc915452fa635a859d1ac601b452a8a57149a22945274bcd9fce4b5c9e94bc9a05e2bf6401887b15f92d8634d868f0e6a245447b44b5a0163f9c25984b50b2e4b5a57ec5e70c252a963009124937f328458348ab915635224d1c30b168125ce5aa82cc84bf1d9c2d6415786ba0d7c12f815692c30f342838afc92bf2e3c1b58bc282e319bc0b842df9c4e0b7c2438e1685bf389c88a82de82e322ec0b849578a9a3372370d09125363dac707847b1ecd19a67b693c28323134c63e418f89a64f4a0c2c56f0b5e26fa0b8c95f0e6905be0b88dc702de365a0b8c17102d6386a0c1c7010dea27f203cc1bf12ad015e0c8818503990006207800080a719bc5f440518d6a19b4420947f13450006206818f000200e403c818300a21d9c638904d0806000401c8079031e060c02b8aa500a64f4c641866917fa09b46498cf919f608a40cf8d188cd3000401c807900a2060c3b3805700a64f4c64186af0cd2423432640518806060c02880010072063c552807900ae014c9e9826d1b562f22028c18f000200e403c80b5209a0004214843f087a063c05a840303062a940f38001007201e402b805327a6014464186e1013208f40e683270cde0c044b9896105160d5c90881611a1613ba4b0c34d23c214741c948bf831a06040e64847892239720c7c183108e10340c748478dc200048f583a30ece079442383be831f000401c807900ae060c02993d3154a22fc9cb818f1b5610e421f819f156a25820c7c32700021b848f588bf031e060c01c9397030e01e4552805700a64f4c3378301087210fc214897318ee2ad40cf8e27192922fe000803900f2014455280570306014c9e986e123d622fc6568b6114e2211c6d58439087e3b945e4c19f12c12d86000803900f2014c02886e123d622fc1938001007201e40288aa50dc232b40c1805300ae320c04283a70cde0c0442382cd2422151c2a6853f0dde26fc7728c76954b000401c90aa8307100c0c149ab869226ac1a48b15061e29ca0c1c001007201e45b08183065a2f241368055081a2a925e4c3a30dc20004423908123d52d865ec8183065a3bcc000803900f201546d58c291c9d2436a1784d48bef0b343d689168307060c000803900f2015c136840d18fa226c629418396c200041d380390dc201e48f585f7121a060c5ec8ded1dfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3484179896514f6002467592de9a07398c94d8f2280b710fc02d4cfb9bba05ac6d34cf9952a1e645cc4c9f85e60caa02dcc9f00b61a945224ce9a5364fea4bbd09519a6151c4bb4c9f99fa327c144805b020606240be8009048a080c06e895919d2317c064832b09a62402674c26d0512016c081819702fa084421385f3048a088c042820b041e0cac4bb83f30cf6134c6698ce78a8230245388b6f24f23c5264fc28900b6040c0c4817d0012065c25e85df0662496c19386ab0d32327c62f8cd59aaa2bf262fc95905e2317a64fc26d04220c9c04283030f6235546ab82170e7623643198541181208d45384af3a36214242838af296070c8c17248e58c6e2c0a172c2e509a90af67878d651e0a0af475042c586620b0e10582448423326c650415b8876068a063c8e50585016e2fa828902b60844063805b12ca50ec34992bf0d3e18b464f82450646083635c822080b7031c02185f50512056c10882c50aea50eca41869300b60914106843b1fbe3064a34405b864e0b0c805805a858b1bbc15781c1037210ec0ce40c78bea0a240ad8211070209b406382c4993f0c9c1d38a7a858b0b14122832319a90b161938c6b193e355468f40c78512056c2fa8211010a17cc2f782c5055a0aac3778609038e031c1038fde858b17d4042828902b6084493781890be617bc462817d04da0b14a4192bf0d3e18b46ab822306c74ed46508483069b11bc78c42c5851249bc67742118c9e259419882450656082c108939d074e06240be800918bd056e2fa808506c617cc2f788c50512040c0218393069a4afc83582c502b6008c67386b90489339e19386b919d10d3614485f50726040c67c834d19cd33e614483931426145ca06436386c625c6122833086c70a2408180430bea021419885f307260cac7e88211042623641b182c512e133d6911824499d71b4c46c4ce9837e0d341804ce78726259483592be99bf10ec6774cdd8bea10ec3278cee99ab34842084ca19cba49e478e4c9fa0ee104264dce5d1e8208d46b64c958012041444980e906010b0e45882ab038e0b0c2184a7b992a1042167c173059e49b253cc60110b913f653f8a7909fa29ea641cc8309b1325649a90f909b1324e0f093c682971ccc0a543358e620cd2648ce791d1132360ec8d5c945b28b425b4905899a2412004c00928ed320e1f2860a98f71a047b14be58b1643c2594cbe516512fbe5ce8b7f16d62a745f78bbe98ef224c1804c638d9a525a61ec5490ad615847d34a71987a29c46314c618c6642522a0cfbb18c10f4e1e9854098c739dc7404c619f2a11e47d34c3d9d263a1473d4c0f9f823e8423e8fb68897112c7c24c099b12360423c8d84944f403461743d387a630242478a2698130f4c6818f9e97d313ec9504be597ca120c2428f7097cb3dfc2478f6897bf0cbc59cd00b11352cbe5498aa306d62a524afc95f17390d76667939506b915067d885411f4611c47dc4b299ef23e142448f6a8c6f18dc28485070bea2bb231bcae70a1a17d45e1435d86ba0d6c31b92ea9607515c70946138b4e184a55fc5a7206d298e0ee93c68d132ca453d8b39165e04443444755897a005418186ab138218cc3688aa113ce360c54a806d149904e625e80150606270435d86d1173a04e4417875482732afc5f28a6300da04e257dc15509e11406581850115f52f262d38c7a96fb42a461b4b3b9d1e49e47cf4afd96462c8451e8b13153318048e84a71891e11dc7434a458bea193a521cbc315ce0dc45c74a2d8e721d043a28674944f11e47c84a1f9072155a3a7c1d90e9d28765748bc706e22e42267c4cf160d25d610d83e50d9e080c06e821b0432280c1f28011002625d24dec231046e3a421b4cb1715860da458c49a393462c624b6cb1912da2c824d1d3a91641265e6b790cd1c5211f470e49258bb20d64476892489ef1b4427b497d832e42ca4a4c01118cd12960f084a491f73c047798e4f11f636b2494c8ad0e2d24662848c4a91d3023c4a448d5801645a2455c0e9122d229600980c916a922262c18888913f1be444b45bd8b7a2c1a3ffc37524111fee5878aa11615025e04b84488de737fc6f382791b251a169c88a4c8c9b290c5508a448b7b16f4593461186922e7418a8a9c8b7b0dd458c45b596164ea4587457383a628b2295c1e103ae289a27fc863060902ce0598042860b0c1492e41618692132c958412f8026058200ed073025e00721f3c3e51841018e1f38062889f113c69544cf86262d12227cdc1046a368200ecefb003a37e21ecd3c7158d0586008816112b104be098812f1a610f462f68556877b23c41bcc5d50bb2148a0eac1911799016e35c8fde80af01b40ec87a6809b013402b89bf1df601345468057809a07541bc83bd17b626ac5ec8349153e1d5c54e85bd07a2015c85c856f0ae215cc59d889f0eca246402d845b14ca2a6c0eb84ff028a23a442587a9218a03dc232864c87a326ac44d83f518f90ef677d804d06f22a74265834886f3075402691931df6013414cc4cf0691075602683d1089e2c840ea8bd905320d94a04429997b224645908349158629cc08190c901f6050c708837f162d07565398b2317b22c9c327834903aa2b0c0f285e706f20d941b783bd162e1cbc90682991f7e50f46748e8b07b230a47cf429986921a0c14c437983ba0d241bc837d162e) (ReplayFast.packedGroup 6 0x2bfe00089c3146516e65ec85b920e12bf677e8f03091e3bca57cc1e114992b160008bda94672f642c287b093872f6c85c80ce92ef078451945b992ee46ec98791c90e721d042e885b913f9263e2028407049525fe6048d8292ef46ec105825904820bfc03b889292a72da418a8a8e923b2b7c18a8a64921b2e7c18a8a9e91c31034205824a917b1d7c1d988e1100206c445e48f98646091415293728eff33943bf8f3f09263ce2369cec1004519c65c5898f17310f3e5c38b9b16f20f3c5cc463d9e6637ec2408f44850b0a147a0459999a605544bb45879ae635b423c8d688abb10dc02745498a0e20ca251c67112a50a166b68e5d16de3c9a0f6c0eb12fd016e06e8cab094632ca027c05b081e013a0e4cc3d0a923a042ae8e7c809f016c00085f5039244040274107881a337a027c1c9020e013c2fa87ad10a5072621d805b081a33ba06cc2392111013e2f9810700b6021445d82950bf22b142fa826d0bbe0c0c00082230472166415580d908760724317864f0d4a10fc213804f28da24340de404f992249e47c88f8b1b8a3b0c7c783cb0b0e013c017807f03d907260e4805b020e103437741c980b6000411c85f3158a041c04288bb0b32016c000822304da103448e410780b6103402d8001158a041c1428a450d261a7c02d843b010a17d411c83250b36236431789150376072c1d281c9194e23e436982cf13850ab621d826d19e50a1667e8107958a016c042826d0002088c11c81070dd62364142869f139a2452142c05b010a2b140008239020e1bac46c85f30bde2314685803b1f2e498c074863c820f2bf402d800104720a14156803b010a2be41d183b5070e041a57ec05b087610fc0008075010a016c57c810303ca2fda57cc05b000208e401d85ef0be60cac33b8c94869f0bbc1a784d895eb0e941634af3859e325a155c07718fe0964155447388e638ca562c3f700b51b4e1c983a50da52ab648f819a8b3301dc2cc8cd904b231fa475cac1121a2ab245cc12f04391b4e0e688eb09b1163645c83610da60b2a113ce631d5e089c6b944c5898a296a02dc05b08161632535c1b709751636535858c940b040c4b2458d80b6281486190f10b1a09b41968c7d1136242a502c05b08162812541c4d51c560caa53dca2306bd29ae02d8a358d46337a502c05b0b7633724e6cca712e349e462e491d91364ed2486c5431cd1242e9e093b491cb4fec6ed463794522924518936514b505be1bd83650bbe239202dc05b02de0e1c31b48e595862c8459394ad162d1d362c2874c916329ac51a8aff00ae2bd2432c1e115f24f1c582416f887e05ba393c72721611f2e5e392a5170105be02d816f0ece31c431bc637087609b4108474d95fa456c4e6416f82de1d3421d92b90bea0c0c3e54165986e059448647cb8c9e177c1a489630f4605b45328ae715d222cc2688bc88f471e8c590474f95b6299497c8ae682df1d3421d85f5257205ba2ccc8b119b20aaa0b7c6370692193c111826d11ca16640b742ab88620aaa3a6c05b0e9a1d9c638810282d305a457e474d8e9a10ec2fa826d0c9e0d243e5874f16411f2e3d1874f8e9e08423d1cb270c86141c7a2474d80b60c9418f843b0bea0c0c07b826d020631c4311874d0f4612f41088be90e932a743a4811116fd1e8e0b08c528e9f340c24786aa82df05bc9c28fa28e930d243a487a316fe2a743a78bc28f4707849218aa3254a2a423a4c34914b6292451485e914a91a2e3ac868a820f41344858a05020d18ce7928f3b16de35aa2ccd27919d233c215ecd651e1e3a8411782bc85bf3c6479184791e3907ee974847b26dd04e616f92e91e6211dc78d4137805600d4697405b80b609b409c813703f61ccc3a4873b0e8229ec26986a50cf6174487c8427087639ac3d692fb042235542328ce688c32a844328b3083f70cc409c805b1cd6091209bc42700b604e41528d55048a182412b873b0bea0a140fa826d060610ec46c84610cf6166425e83f30d4a134c09b92b9229a334c0fd45999aaa1bbc317836288c304e402d82a512e10a1e12283231a4104e621384610272166402d8287050a09b42ef843b042218cc3558ca50f460f5c409878f0eab329464b929b1cae32d46cf46ab9ca63c7c11a8d668c6712f457e41398876016c12b84610bea0a1c142826d027235541588fd3158a325a09cc59907e610ec2f9805b08c217d414285df0c66095c1d481f506620c9c352821715064df407b86a50eaa04e2319c3a903ea09b419883270cf61a943558633150504de562813715e630ca3dfcb23163228f48fa8b128b3309b42308599082241dc6aa85f50876337c3b4d48306c5166602d8257075211842fa8287050a16646aa82b1038206e421d81a1158a2ca43278d7710a5166602d841108c207d42cc843b11b2509c3178cee88c3016c12285f50bbe0c0c23084bd0f7e1da435284d3064610ec9be8bef01ee137c5508cf88ed30fcc0fa87690406037419584d505e2084c48e88d88f7f11841f9805b048a080c06e822303ea09b4107820b08762364195867b0d4a1aac319c63303f729c461e81fb25361efc3b88f150f963c7a230c05b048a1744143828503ea104435c859919d60c8c69082590be610ec1f488d9118a118402181031faa081c6774ceb80b609142088599040603742fa8287050a07d43b4864f2446)) (q (ReplayFast.packedGroup 6 0x84e54c8afc841b0e1c081420783aa10dc52282ac83ab081c0b7c5f502de103c0ea808502de084c2d788d907ea1004106826d044218bc4208d1e844305bc21d8401041a33ba0eac22102de084c2d7843b07ea1004106855d019e0c740ea80ad0aba0894042816f0b5e236410683650bbe33bc3168523037a51b42fc85431d2d0886042816f0ade084c2f788c508760fd4200820d0aba02b413683870ece48a435981b7290612e468f8103190a0c72109c16f080208342b7855d2186270c136858512150836205816f80020834056816f071a0e1c2ae8bdb06ca09b42ef8437084e10ec1108769015a0e341c383650bbe12f4a418a3d15f6084a110c9af0d6a453425e8a3d04272adc1d881e1166a4ea4596420d815a05bc1c3820c82df17d413680ad0aba10dc213843b02de0e4c4228bdb15920842106c55d0be62bfa0b7c55d015a2f6c0b740ad8bea02b20adc00f118a24820abc3e5044102b621b815b041a16ec2ae8945010a02b41d482230dc209b4580824b048601d403b88d90c5e18b4318815704260a24152889708760d8a109c447016a040c1678688815b02b40ad855d0dc2021410685bb0496090c03b82590426236400482fa84b316ec1258075048650ec110420d8c9e1b82056c43702b61574370857504da51443278853287625142dd863104b2092c1218077041a0be417d81b7015a304c5828af284b3056c103c55d11c1056e21b86e110a61efc318943b0c9e520c00083a90aba15d4136808502b6040c05a828904b2081c431821520160a945b08fde840f193c0818853128a50eca419451000215d4042830508c2001c10f80cf184a067c103843b1fa9118600084a3020a004c10f80cf033e309212cc64f10a618c431689450752177c44b86a10bf20a94431843b08c1056e21f80010dc202cc429862d0f7e18c4443855d0c9e2514a2880850aea0694144825914b20c140ad82cf1de11efe2ae86e10002193c429943b128a18c4339821b060a033c7788af70f7e09348344b018b66083c1214a6d9e0a37bc2488f0c93cf090c2078240823305b408c46eb87ee08e437549bd95f22e72319c6331cb525fe5c9928f09ed247648e83488f471e8c1a4447d9e6611f47a246e194da157437047cd905e1f32370c5f50dc225fc35a840112c925fe3a686e18dc21ad421d840119dd1b8608186e1000210ec33d826d07e6102c4d78427229a20bc14246e191c22b522a0c97f05be32c42a0416982d22c82119c9bd1b1a08cc6a5468984da1b82230c305097a03dc08190e5283a34fc3448aa113ce118257bcb17164e0dac58c46d3857e1b4a56ac5bb0d6920be5f4882f17851f36538897f181e2dbc7c687cd1f5913060428cbc88c70c54260415982b2118a559c37f18892ac608e8d7e94fb29f45924a058baa2fba4d2c1f71349273e0fa89ce80431c9401049618eba31e2103c4d3040d223e3b18ba48a8315047a0450192c2140227ec43f086e13f2311c46507a513f60228a0514da28e400080451562079486e90630e6650f4208843b1fa6188c4478275055e41dc108890b1aaa2c2427e4ab180020cc40264a6d886e011451c80010be6013c4e1826d0b0a4ed2447c88f0342054463348eb96ca2d7c2828ad489bb2b0447585ff09ba2acc2658ab094cf2a346124a39887e10dc022822302c222c251bc00918cd22c664093b490cb4ca45e545998b3214fc84a43d982c2309208cc11907b11e1e7f38d5482331e1c458852b0eb214bc08c8a6d278e299a08cc759062e2f2451b811915ed0f6656583d915991e1e580886514711d3621d844e87f70fec3a68787195130260a5935097ef366c6e684811b912fb615889d10382424a129c07d250241d41294787846a34a413d8d648e9b0fec6148f0504f636c21fdce531cc6123c72e43f987f60fe2022c43f0876011431bc103089f0ffc9be416595ce2ba45fb8ae0808b0594022832d18120e8c3a681e509aa10ec0d18fd30c46146422783f3186d113e85489570eca1e1a022c43f181250240b2874d181210ec840943d0692040c25e85df07fe10341f98427008a30cc61e8bed135618dc2d38a07089d30f65938a3d16462c846768ac298131d340b2833117b23bc41a48e4f171609ec21f8dac965329c461482de82cb30240b281028f5702845734165887e059428a833502961d347e99063069223841958b8b19c251645428fd10f5505966048103087e0592581c9d918cd0596470874d12ae302421d83f3084e3f540b2832b0c46135485484bb0e6243720b2c4bd0bbe0c7c5948275001247fc1058165160530ce26a8165201d302621b8cfc97ef14ac9e3474d886e1d320b2c16509a92a661a4939312a6243405f87570fb51d36027874d04da321a3a6c74d009e021454c8bf70b712a663a6804f097a177c5fb8a9887f30fe41254bf7a102040a54cc3490c224e4c4a98a9912191d365fb8001009e17cc2fa85df181242044e1874c9813013c5fb8bd918d12fde02788e0950b17449919184932f2a145508a8a924b249426c4669932e19a411a8d3497e7398c789827b1b7d01161a489bf15022c1c5a68045169d14ae0ee852a81e30b2c16480f1210d28865108b8717e62d125f7c2a726592e2e5408b4d12d22d12598c20b225d2ca65408b4f169a298c5a346738a8e19cc9ac495392a60d22582cec72911) (ReplayFast.packedGroup 6 0x26ca3e5cff101a11efe26c82ef12751ec601781fc8f470a8c446478f80524aa23c3c51503451da620080448eab0ffc022474d886e01123a4c9590f411c665b184d48dd7426479043d985e60f62370c5150e3905760ae80a28dbf176413346d591260caa35cc8a902a649aa1dbc3b7173916462c8884486ab1c2437e835487f72bbc1fd45918b224102049c2ed01260732344cb8b069119d657380fb153903be25680ee86b7491c1ad4655804a00b469846358ac6156c7a446238b8a3b722f9c45b12f21c522f7cb4b09f62d322f6c7330e761c5a2dccc511c1116162b3902101c515f607592708ae751cc35a454389962c3a2a0c5790d3e344c4d8451d9122271c13a44efa63a48ec1f444eba17a1a3226ec07f280d136ea17900e896b2c648568b20894710842a6929488c33d6c44a8e0a846708cc5f043578db20d5a225c6cd25f5106600a88ad0e310d5e8df92408127024c1ab89eb12e50fee5e88af087b339ac26c43d1a62e49aa0b2c16518190ede1b98ae687631ce4397898c875b2e7c4068bbe86c7490484182690daa13ba17dcad311d50aa630686de82bb150c57c40a38a86028c0ec8a5c820f07442b940a38a862be45554045810a02b402280a304720574154810705f619b41fb893d023a109c27542fb8aea3af48fb86510e1e1c0498e854d0c5e0cac9cf8a2c85531034051420d9dc6397a0decc7d09b505a6542827482bb0114051815d02d2103408383250e1e088c2ef8303010a17b421f88b1001e06f4a36820d0a86285a0b4c045014610340ae82231136041c387843f1161041e08380a282bb028c206804500ee01d411f80ad010a255c0b484270876214c685815d0c4505a60568957014610340228077087647a411183d302d2498c4eb426f84de328a0b4cc29113a29c484a88e482cb34dc5fa40a382d215d405182a905f61944317870d008a177c1818165063e137470642fb8e1a1bd43808575008a02142dd86930c8e10449ec82fa82cb0aa40b480a3087e0cac2ba86510c5e153438687010e1e177c0429063077e040c0db816d145a226c0b243558bda19d2154c0a302d21c04387857507e61a94328862b0c5e0aa454184d506560bc425d42a9877e29ac26a4169808a028c0b485bb0552104430d866d0cd60d5412242a9814605a43b18045064616ec269869908764df40818245040603741b186fd138a05f40c4891312b20aa448043638ec616ec122820301ba24d4269867b044602140a58c610be226d42be854086ab1ae41f4416999be102c05180451472091410180dd19fa0024081906302fa062419582c318bd028e056895710a602b421d8427014605a41aa8391108a33bc02280ad12ae088c269846516510d5621d8cef015a10fc213843b02d201142dd867b12ae0fcc269874d0206425457d8a7105be1f341aa848f17e505a605180ad0876109c4ab804514720cac1c88cef26fa21141f98b7d09a9028e056843b084e10fc4ab80450446177c181831f064a33f407b86550012040c5818169177a34f465283d71016204c40a878f0692058461489631cae39747248d9f1a821d2403f80a308324f1c3e54169864a0c7c1118a8d16a645f459d840b048a080c0b44355a6f609ec225431d87460caa17ccaf50c6905a61a48a81169a4be45a04045808a05a43568a3482d30004022816905f21a9428e86f50d261a7c2ba867b010a104417d80dd194e4adc65f8f6318b90bee49a8a1e85f302b44ab885302d1046628e861b0cd617c408c41d5891e11dc79b41c9949a312c52a4169808a02b42ef81c90ec60be4377861b140219ac336832710da10ec4a8800103aa27440b442f983920c0c25e840d05f210ec3d886ab1936123c4a142f9a0c610eca0641c9887633bc056843b084e10fc0228303097a103417c81c90b7a2ada0e4cc9b03920e44422882e839307243558ca507ae204c3c78c9b07f61d5217cc321097a4bf42ef82ad1aaa087c0038013296903fe0be80fe84b32d4c5a68ad1075a2d0a109d3c113f24ed2022c0450661046604283d0808b02b408c80450e1e3af2022c04519bd046605684fd042615d421f843b074601142ef8085000210441968ebd20c61bd42f68a0b0eca20e41df855723ee040c0e781b7023218bc18084b51135084e1d18d8b287907563c38410808b10fc19881d520c6011421d870f281901163b29063097a177c1df8045039e1c34081811883ab0cc421d840d081607541098258844320bc64d42138bbe02b425e83b525fa172c305873b0e661d04042832d042608846aa82ad96462c6c5908a6314e508868eb8215114605f402188cc842702b49a8857528190756056895703aa0edc11041d583aa0e8c056843b12ae4bf4206840b04b20ed46c38213065a3f944e891d705e628440e68fdd0f46326c355848f1981084e05689571b0e50320eac1d5076e09620eac0ad0746255c97e840d081612f42ef8259076a07541098cd483ab0ed405683a325fa12f42ef839503aa335212cc0ad12ae08868f480448427086c61082f31421075610d8c2105e60d52056c5f5086e02b20b7cbb5098e2f0a056c16f015a16ec027824b00ee01d4042822304da075421d842720de05744178ca0841b16ec375420788f63d5a056c64f015a081c937816f03aa15744f3820d040610dc111826d0bbe021410985b907b1))) (q (q (ReplayFast.packedGroup 6 0x29e0f2832680b7467c5d74031806219ec0538c9d074e0c72018c0a7193a00c4663805b0d460d2202dc05b187e317401980dd1ec632fa018cc5d00b630fc019803101ba06ec65f8583038632cc9468c990c3e124c65d84410886330c53e81eb085632ba0e1c05b090230fa0ddc1bb196e101401841bb80b6123461f405b80b60894663405b98ba15442198a7d0386307c01781bb197e33fc3de876d014e327401880dd04060e9c1d1857924f64ce41948cb707de016a112cc5d086629f40e181bb197e307c01780a7193a03741128c7b196d089601880dd04060e9c1d189f9065d070e06e81bb197e10cc60f867b0fb106ee2008030814f06ec0e180a7197e0c0c01887370e8a101435941c3814e32fc0dd86a1196e00c418180dd04060e9c204883d17e22fe464c813105a6149c53a41bb874e0e8c83840a7874a0e9c0dd8c99250e167418180a683770374169822d0b3a0c0c10183a704862c52053c0a7198d00c601881bb14fa037462e8229140106ee04c8a448337197c34540a793b64b42018c19b08fe329c1d281bb03860ea46518c89256a32bc0189185251609946618c1f0b7e15941408a2d05020e941d1855118ba153c2c2837716ad00c61d483a5256a32bc653826d044a10cc60f803100fe08f40b180a70f1a1f1465385510e8d08f61128433047a013c149423d9946089406e8c9d0a662f9c64c4225844a013c4de823c844b09b411289cd047908961d483a5256a32bc653823d18ba08942b6854e833725c4126847f0376070c11e826f0132066c1448a1e92e3093423f8ca70aa209bc4b84a2d8336287e56889cd943e30fa23fc9cd197e30fc65384950922331c23f8a2d18ea32ea3a3c74718b927362a8843314fa2732522c4330479172631881a881bf17246c78ffb01bd28e61ff8f3c946b2994561806d14611936326806d0ff528b6653848b196d287e0b58ca2942f06ac42587a927550a8630082a085c31d5c17048d99ac63bcc77a8eff1192332228dc12b14c9038e2b380e28397072c28d48ad83b622b2281c50311b11d263a28748916f10cc45b41dd8a0e07723cac37f0f29041e0eb810692ef078c4bb496183c2258247cc8f9049528461d38c5e82e30e9c0b8401f803e3252143c2870495283e6708a88931b005453d41838aea060a479c511016a3672325c50b15d6263482e884b0bbe09343d488f3051907760ee84cd0c9521a643488da8aef2fdc2bb8e0108f6372a2bbc47909263662282ce3d0a0a376c23d8e868a0b11e42498dd4858b0b14195422f8aee31a209ec1e122e2028a037c07b1a0900ae023802b0aca3324117858310165184037852119623fd430781d91cea310a071c07f01c604f42e1827f0a9e14142c2478f991e21a494c4525846e1a1c098908a83fb08d402480290f1e07f48118b6f0a4a07643de8757204e502a40bc6950e96013239fc049102e49a223fcc3f08fe32ca38bc1a315a115f639d8c2f182111563f392cb01910d3622a834d1e35115623b84831e61111e0ca871c8867283c9378a0f0afa065422a873f0e6e070c21984470e2d08fe11f80008e2f1c5c9724a0f8872329c22a8cc7091e32ea500d279194d154611190e50aa127e6203824489eb13d4854445588aa0e9c1d1830508aa4a9c64e4445888a011222ac439194e27e493d8cb7090611c401e845524c6343a4fcc0dd0406279a38fce5d1b7209fc7a146c5845e1c7c62142b98d8a0ae48dc43b386460c8458c8a7303b60c0c59087610766201442888b293d706f42344375854e0a321b7c36f0922122c79c436f9bf2120c6fd436786de2e8c5a9836717290dbe36e8c0b06de0dd45c3451b811e146a4ebc3db0085272e03f92828abb157414940ff81320342073c0e701fd1f6601782290fb103861a48b4d01c22d224e4c7111bc5271e4e488e893871d9c1908d5a937f19049a349bd81320a4a30cc11303a2140c46c80fb0c3126d604c824d052126ce4178f38936310ec14745258ac208d42928cda935f19bc6f1478b80fa3fcc3c5886f189e029c1b88398933725649fb498d8d820dc48a9497989b2225c8cc81a492e7491c2244963a33219440d2862f186924a600a87630b6216dc49440a381a6094405148cf8c8e233a4a8c7311395223600a888c927702b41494921973a2e1c4de8b9b08da2e622fac5f5016a3152489c6cf25b924462a2853d2332266a23ec7c308f91b2638a87b10d961b24467447d941e067216fd25f21521b2438a41d585be075423e48738486000215dc0b50575098e13482630a8a17541d487348f6326bc38a465d80fe34122a7c02f25261ec228dd1e3140a1362255c22315890aee1ff8448849f4a04439839881c32a0426881dd0eb219ec250811301c2306c15d8481248503865a7867b137e309c540830f1682218459f86010742044c32e84a109a207743ac851b247e306c2558849109e412442d8fef10f6290431286010742077492b80bf286a419406a8251054217047fe855b00fa01ac070854e8037093c00d48ed84960132475d02924824772472c71d23c64f7a46cc14522410ebe40283ae824b243c09248b186222a82456c31107652276000804c803f003400f8104858f2a2402588ed058d081659f8205160d223646589ba84ab171412a4887922223d227fc4ff17b121b69d287ec90a71ccc5ff47cd8712) (ReplayFast.packedGroup 6 0x6c19389f50d9e227c017866f0bee1f642fa8085083208945f6830102d2071c08f803d0156014a112c217088a05a2017c5f50036418c223802f0dc206240cb8629044a2a24193833113ea1d8c2bb82f113b9089600d86e1032e43942fa8a41160e0a240368a80805f1b8400d84470bea418c36e8163070a08bc1388763099e393c7818f011b5a00bc2b582251daa420c77b89cb104909c6117801b032e42cc2fa808520c61c5413884cf1196378a138c5f50036065c11787150d9a0b7c1698efc845f006c0cb90b3070a111c2fa9063151226048418bd90ec6378c35984050891006e2fa90630b9a0e1446e801b045e0bcc2468763285a0d443e18270891b0bcc28a8629045e17d446e85cd070a418c2468c19151226041a888e5003216e43b7448d8bea173446e801b045e0bcc28a87150d960e1404290630f86232c138435197b22602179c5f5003608bc2e6871300020134202937c845f006c3b4801b20c60cc43b180851196271a00dc5cd00361c2c053822e84e32f64916422f8b9a006c38488dd0e160d4200dc271003617341c285f5010a418c249851518320bcc117874120fe0bfca2087550c3508be63380110ba21bf43ec89f528be27f43d08bd9045d0bce13882f311ba264c2468c5689270bcc13888dd18ca2f5c246c5cd06ca418c246849309690bce13888dd0b9a0e142fa826f05e641fc5448bd718ca1c4c000849319350bce00d826f0dfe0bcc25546ff8b9a237413887bd0fb20d4638f89930926315a138c5cd0332029e21c937c803717341b2906300361cec0538099031a0604498826f16322c8451e91fd100a1e5c91a8b1a814f17d437f85cd0e26006c46e838520c609c4053907f17ae124c63240a791ba17341c285f520c609bc053819d02aa0d444f040a7814e0c14240cf03092637b2138cc191bf639747a28db9090209c47998ee1209e0cec83f80a709fe3bf237fc933003723742e683850bea006c4e686ff0d96276a4f0cb1916422c5c58f87f51625277639c8a0903960ac24edc8dd0b9a0e142fa906313b62a2423e80a7060a26024edc5f50b9a0e1446e89d308723b324e9c71f0f8626224e6c5f50b9a0e1446e801b138f145438a49498e6a087a00dc5df0dfa1f642cb826f13a22c8451e8b23162e006c589459797f6165c10f894913f523762e683650bea418c5a28a41169a47f4402885111ba0d245a6876109964d7246ec5f50b9a418c5a28b4d11ba1d8c2fa85cd06ca418c5a28515169a47f4402885103c61c543668b4b169e13ec82d48dd86ca47f4401887b0bbe2d3c46e8b468b9b1b8421f878683f707ec2e692e8938b01342dd88ec888f064c22349c1896207324dec32504950836106868317a64ec24d8c75d26023a524cdc4711e1126461398cda92f34d2c61b497187624d443628ebc897315e425c4959807a498a3b7c3050ede2f624a0c51f26be1f9249bc1df276511062208044926b169c17087290d190856011845f1321018e10a80629267145431449318e6a1d2a497c5e72161038e72d8f3d1b6e3ce40718f2a925b0f940ab855711761772492c241009918f631e89251bee11e470040df9bd2382c7038d9501be3812474d2b300524b622bbc8e923c5141631e89250a0a15dc6ff80e31be9249631e847b09263cda144c2891ad91f9e67a824a806300c43f3491f8062271a474c03111d1245e0188978910f00c444349158062266a1aac03106a91efe01887be812700c404943d980620f62077c03101dd24060188a188a8300c42a0434f80620d3a47bc031124922fe0188be4917300c455648af806222e2455c031123d22960188c82913f00c445548978062227a438c031182d0f9e01883e68ddb00c437647eb80621faa097c031025d20f60188b54876300c41d848398062344a40bc031117d174e01885d2830b00c40c247d9806227123dec03113b91e6e01889008e9700c44f947478062274a3a2c03113811cde0188a028e6b00c44ac40038062000a33ec0310cf91c5e01888388d8b00c444b469b806224da34ac03112691a2e01889328ce700c449845f7806224ba2ebc03112591726018869488cf00c423345b98062245a043c031010d162e01889148b0f00c42c54585806222ba291c0310e95146601887348a0300c429144d9806214621dec03109b1073601881cc86f3100c1ff804c8507092c43882830f360132141c439050614041de864f0d420de408188f70c5e18c433983050b710de60188571050614041de864f06f24af42e488f68a03251432743bd816a095c045864f00621a6c35083bd122a18bc3188941020613fc2dc43bd806207d41de43cd879a14020bbc50b03ae2bac8228176812f49ac04b41598032466432881590841158601885f7003222922a8cdcf1be637f469881bb03f914ce3e189e08983487c38f848718ad03c607890c088ff4fe4260445580764732221c03108a910ce018881687df0e041d4c25705150e9e2dd893e874b0c7ca1f43a380160afc52c432f8062175a18ec89102da1c5a169cb4d0a1213ec56889df16950a2627c8d730b0e124c2478d3111c6359a137c22300023552132cd550446439460e8dfc847b00c42b7869b0d1e16c449a800f142908a6551837714c908960178567049d07ae1d08a7883cb10f44d841c38b061b120ddc5670ac23d1a06ec0bf04a1)) (q (ReplayFast.packedGroup 6 0x21c55340978a2a214c0c980530bea10e42dd840b151a14ea029c0530e661d042fa801b20c6092c0b49261014e025a0b4c16900a617d411190630302309c883418182d2029e0538053049600e412187330e82418c7358bc1245a3b94838818d261e02ac2b08a5882d3014c3a0812591c251fa053c0530bea1cec399801b010a418c36e81630486092c1f2851525ce41fc54480971cfe029c61386470c9222ec8208448814f2a247798f011daa36b4652824e812f1ccc3a0857924c20fc42039339184e3bec2598b5c80a7145497380530bea025c544908320fe11242018244812f006c28a85f5012e014c3a08223010a418c092801902d2029c1f5842307fe4cf4071c05f01c505a600c8741010a0fdc201840d267a05a2092c01b0a2a17d404b92e700a61d04111808520c604149088c19024a029c1fb938d06561a949e9816980be4ed2092c01b0bea0fac21183ff0972144c71b811980be031e1698f38814f1ccc39d824507ca1d0422485d3001e1f9c82040978a2a214c029873b0e661d0400d808520c6002c03b824507ca275c55d817d031211242e9800f01220caa043c7330e82072c83f8cac80a714542fa873b0e82006c042906310a64b9c0c9818d00a6181c23e89d506561f9c105803917c6031c63b8579209e07ea029c853031a0604043824500a606ba043c7ad10a606340c0819300361d0483180390b0a1a6c0e3808706561a94214840307ee144c982846703f5021e0428323014d014e122939d010e2842017c50110e1006e96a8515003500765e0800923fd006e04b802f00a6418c08c8125003605a421685132406263c19f8ad508124a7c00e8a8d152a2a4c54e8a8f0fea2a6a0b4c09726f9046604b8053005e006c042871d216604641c281690332413c80782fd01c2226c60c926b1a2e263c9be4199812e18f20b4c097005e418c042801b023241c42408efc824b2f041c28ccd0345025e8318125010a006c017811900a6111c38e838502a2088c47d90b30c52025c5078c2682a31004201824a8297269452c4125805e006c21b88e119dd014e017801b00a6047e10589e680a700bc00d89e7005e014c00d811f0b76239a08fc053054a1454314802f20c6058c8388f031daa10dc21f8ef31b5a15a403e91891a09014e2fa80530a2a00bc00d91bd041642cc19a838513a104663b186c880a71454017801b0232014c3b185bb0f61014e08c805320c641c408f81930a2a42cc01785f500360494111898111c2299a092c98f2406238c4c084b301c1047e8319071023200bc00d8223023e263c0b08efa823f3c047818ded1de6158ca3188130f8e2614727411980a600bc831811920e202142f8835509aa226c77d411980a61f64042878280a700bc28a801b0e3a0cd427e85bb1bc500be092874d023e0e141c6811900a600bc00d90630a2a18a40a5814f8372488c158414b844606740e08155029e05441578269210615342358504824b047c0299063071a1d341c281190d122a24092851507fe025a092c0530e9a04640b0921e823f04640178786823310e4017811903324df208cc4450dc1029e05586d480a7014c3aa80a70232014a053c5bb0035014e00d808500a616dc2d886970a2a2402029c9330dc2047c2fa80530d3200bc3a286cd0f7a049415781c10372029c0ce41258ec6239400c86730c79047e49981250bea006c3b1811f00a61d145ad86cb0d9a1a6433d8407050e1b843de814b08722a242f7414b93a60a12092c02f0a2a4df208fc6cf265d014e30d8515216500be00d80850e9a014c08f8125005e186a092c11f0e9a1b840be8189070a145496a8053088e006c831832b024a11248418a890296024401d8239003d052e195823b18a62d741fa81bd263902460488735048904963a690630656047c96a844711c6402c44d921f01c1047e831811f0656049447184d507da30da092c74d0a2a418c08f832b0dc205f40c4838500a6111c0428449024a001c008873524c631dc4ef84a2824b1d343708515088e10342249063023e0cac0be81890036102c048c7e7273a073404880c8823f1d3428a844707fe11243b180090be5014e4be8950805f24a42db85b10d2e065c480401b805e006c0228437005d006e00d85f520c6139c83185f50036000402684bd168a2a845a6401b805e17d400d906300a6047c0928385032606240be87090dfa1f6444f814b0002073402684af02d2319ca2f82f7123d05a68c482af07ce13fa0a5c125070a047c00d802f0e12227c0c980530bea418c0e3808f0ede4622047c08f18cd049608f8053005e17d400d814b024a10fc0e3906304ea3f4c55485d1011e4cb43838c6705463f8407482f909ca2f620a5c17b02a61472092c01b024a00f40c38030824b17d4029801b0002013408f802f20c62aa409281b703160cd41828bd909ca378c3eb89f4824b068426c81cd0df61c1c2fb84af2596049426a411f823e00bc3a080530bea006c8318385032600040268a3723122f642058de280a7006c83180530e821ccc39d814b070a06240cb817d02d2071c11281c70e820c9c18080e9209e2aec0ea422591460f9a0b4c01b031200bc26c8abb0089052e029811f8a2a052a029d06306621d8c00d832713ea1b3c44f802f0cde1f642fa8053036e061c180827502d2085c4db4053805e17c483183310ec6) (ReplayFast.packedGroup 6 0x25cc146408981ea413c4f5859108d5018e00c808880871c3c14480630192006c081840d0085037e21080de80c7032414486310e221124164853d00c60b2c47580190841018e164857101920a243888449097a1c141b2815907060dfc031834f010e0bd420682471a7e012c2da40638e220a2406484490592056415f834b0036473431891e10df207dc206912308620b4c084841f18020854256806282b31c443828631059a526c0ac42c98c62194406487110036134c8e6846903f503261ff87050c62032416486f90af20b94487865085cb100431880c9059215e4382801b03ee22ec2b08651286e079a064c34b0af21be40fb80c9010e069421185dc819318c4172801300320dfc2bc801b03ee22ec06481e710790b961c1834b06660a2400d86dd15122aec9898dff1b26373c6f385c520f21f4c3d742df8b764672144c43900360a241c188d50e2210a47e4884505a74e540fd42a986460902144c4390e22413c90d81fa842f49e47304159803210846bd853d02b1060e17a824282b712f459c4157829a1b1c131413d9fe24f8a08cc0bf027901ce001859480a701cc484402f852a027c45d401ba0c6021400d85f5005e00740008053009a0c9c19886930d461d8c324864702ae04640ad83bd0a321b2c13a818318d6085c23f4275809a0c0c6b08ab50ff5060e0cf805f04de3b94448821724d50466831802f0bea0004029804d066200743b1811882b7055c00e935482af00bc83185f50002014c026833100361a8c00e80850c8e19243498327070a021c45d936718d60004074819f00be09bc544907701f903a602683031ac2345c3fd4053a0c617d4017801d097a006c90b805306ca0e14205800117b602141f983ff0b6a03a433d86490c8e225c45d936715ae357c9dd8939131503a6000921717b628ca029d063003600bc90b84bd000200742fa80e917b22cdc0298d6281d300743b180e90233145448940e9805e0004831801b242e1a845ed84bd0bea2c1c4b68b16803b006c38786f50e021c3401785f5010a418c21f81a31faa03a4193833113ea34544ea800f259600749e4921b247503a600d870f0e1a10fc0d1802f000215d437a87010bea021402689170012172c07486a102b612ac8ff8275160d03a600d870f087e00bc2fa906301d22f642558aa9160d03a637a8701117d031e6e78dff04fa37ba029c64d132d00be144801b00a61c3c3868fd301d2031c3a082af0036014c386870f0346031c831802e80ab090c125805502ad00be31587410aea1bd43808119005e19449658243121e055a08cc0850d26282c19540c78036014c387870d1faa060c2fa81190c5e191c54680c709aa12ec1fc83ed008904662fa801b00a61bd438083bd0d2a1c3c38681a301d22f0490d8fd5030615d404290630aae230c2c98243048a48ec19586a528d651a408c40e98036014c387870d1faa068c2ba808501d1060e00d80530aea1c3c38680850512068c7ea827501d3174415486310fa203a44e781830cee2aec2c9804505fd0aa602985d10bea3f840048268851310fc02941eba82607aa138d4130551098ea0990ee845f504ca234225a82649520d9d413238106bea0987b6833b504c0d94199a8261de20c6d4130f690606a09872c829f504c42f4125a8262172058d41310b5021e38286f90779014e02980870bea418c3444053810e17d400d906300a602c41818a41168a2d345408b4f099a1552058c0850d96233c39c812480a71d8c00d808700a6088c2fa87470d8a02c404bc1512769021e04b851500a617d400d814f010e00640c0808b2106068c28987050df247e42c5818d0d8a13020c6c6510af207ea0c0c0ab1511021e0a780970a2a014c00d808520c606045448ee50e0a1be401783bd010e06340d285790c922b5c0cc922d06561efc11c867905ca2a9a0ccd0710cf213541b7418d885217720c0c14f012e145402985f50036021483182692106151429e854d0d96466441c85130a321d8c362890f0cda11940c08ded1dfa11ec77c418182d23cc46fc847b1e7105a64828c40829f145402985f50036418c7f08bc1070a244c3ad804b01161d8c8cc8267029e47248388b36812f145402985f50036418c004809702d206048cc818d04d2099c0a7875a831b2a240c98ee4830317d400d80850ec6192434987471226098c37c8ee482d3025c2fa801b00a6418c0b48689047208ec042867b0c921d1c35288c71436017c3194169812e002496585f500361454029808520c605a4122807701ae31fc55c80e503021924349851907ee166a0c0c08523322a3419582e5144a15e470641698a2a014c00d808520c615c42d987eb0ca247dc8cc8871065618ac3828a25003e00f47ea4097812e4b2c2fa851502d222447728187116e1d6c7ee89e682d300242fa801b00a6418c1c287050df2064c0c483bd005e2a2404382431fba136463f40a7956a064c90f40978bea145483180970ec602c405388e3131e031a053c5f520c6025c3b180b10446029c9da40b1874e017a053c51520c617d400d80970ec6014c11188972072497c1698ca0812f088c6138a8d1df6263c8834087849609143a38c9e80a7014c2c4801b0ae21ccc3a080850a2a021c20084490ba6155c317857d001207ea043c5f500361454973885300a615c404280970b76102c05580b112c6)))) (q (q (q (ReplayFast.packedGroup 6 0x752110c593271d017637a805c843f040c55e8dec84374c4c0818dec840f193c8be8e0080a3134c0288410829b25849f1413788c22254103411b82fa06240e640ed88461042062c037026d00ce01a80331a8d027e4308b9f07362cc45d98a9f03b6044c08d8ae914ae027c5a780ed23762ea4126825701822e449bc8143018a067439083ae813f2cc4430814d10c22e7c54f866f237a0a5404f86090c0e16ec4f28bbf0ffe2f1a08dc11b04362d3a08dc0ed0235086e54f8861173e2efc3ff815980362f1a0a6c1590691046e4308b9f153e076c10585f523762f1c126825717220dac44187fd0fe60d0c15a811b05560902076ca57175203044308b9f03be46ec12b8b9116622ecc126820b043e006c5e3836b121a086c1a4814d10c613945dc904f01da1444513421f94ae2ea40608861173e077c8dd825717222cc45d9824d04162ba49bc814304372e7c1cd8a9f121a044c1a4819d10c61fdc1a04219949a2e7c5b49435173907ce59f8b4d148250d45a741c1818206620dcc293063906d60198c1500e106165ec89af060905665cf8a9f08c62eca097c0f3266d039e2c38717082103160a1819d0fee0d1a05cc56704fe153a02ec701077901668019158802703ec28489b08023004411180011aaa004c35693c10d46089c20084891789004e1118001019d00461118767002605641da81850372000407380b9018a004402c805d0e6a06d49518221110e148c60884010892205c8c740c584461d9c0c2874b27ee087ca1d8d0a81731d9c1da81b9018a07cc99d803f01721d2c9fb8d448173006c097845b0ed202e2073c223002605640c283b51fce000421a841120221a8c48a800701ce25920c2c01304461d9c0ac83b5030a06e615f801b12e90616269818502b21a943568013076a088c3b381b50e964b2c0e0822300020ffc334937d09d2119a0dac1c1037e1cec2bb82ae830b088c3b3801302b20ed400086ad0d4a250c49887350e76087c2a28547036a06141ff801b0d561b6c2478511193506d60098159076a088c3b389310db20dfc1be80010d5a20bc164415984460004026840b17b5031631c9377126100fe34980870c8e192445d4013928a088c01f826f0ece004c34980c50d2a05641d8874682b315d439d911d13aa4d42062c767077e06dc111803f04de3f9c4a280130d4a4f4c0008d610822017c21c889080272514111803f04de3f9c00983030ece43740008943018a05640c286af08221e8421a8439209a0c720c2c7450446000426983ff020650342a9866882b309bc83f86ef0bda3b9425e8b5314822d045a68a8104b21b940ac40c5844600fc13780130ece02e43aa894481731abc3778d0b0b2d00fe00989450ece0efc0dc90dd002a1ab434b86a3007e1a5413d8184807f088c000803f0b1e4fdc5e6918f112229045a68a81169201b42638d6a807f088c00080b9007e3b941e88890807f223461140138ece0efc0da80150432004c51183608027088c0008219002602e43b390dd007e10cca32821b0dae1b3c453937111ea2244062403f844608640008945002602e43518767077e06d486e873b0baa0d7c01f9375269a4dc4062827b058d0316568820519f500fe4a282190d5a1d9c1df81b7036a1cec1af902928d2088c000801327821a8c86e80c504f60b4c01f889100bd0b4e814822300024f04239822684f715bc2208c08843700043b3843328ca1b7a009c9450d2e1d9c1df81b527ee0044009858d277e23dc4c642198ece0efc0da822304de09ec10d82190a8a004400982670b1909ee111826f0ece0efc0da90dd002a000406282d3043e004c2c693bf04c2220417c85572836424c13d8c9b1b4a10d421d857a85a709bc3b3866b0b260f9481586cf0ece4374111800104f60b2628b8c9a84f7088c0008a6905f613140368d651a8209ec13e8d29087e35c215fc21b0e6e419c5fd4289892a3c7a10ac01b0c9d084e5578a7f062a2cca0fbc113260d06ae37b87030779060e2f185e110b10566036930282732b345638a2f19262b2a05bc5650f8a1f043c6886f016e14341cc41279092213c3f98fef068e06b406a40f58f964c82074c8410c5e4c1206fd36314e503261b78df1090e3c6a052c0a5243d029e01493bc814b09b405386a71a2d024e3248647117627d2044c1e10eb201b426883171d56484c5dd872b036206ac093406381260292021c631011207dc38887050e1e24448ce80c901ea010c00d80df01d20a2409c82cb11d6018a09cc159095600049879325151204e20acc2eb04de056418f800082b30e3c0258139951a4ed2074c0f501be1d0400d86310112467406480430e1e1044476813904de09140ac917b051203a45448543162105663188089233a010c07a88ed01be1d040648411027209140ac82ed23860ed4144947d11360cec1094159a50e0dfc194413985d618ec86c909d096d037e3188089233a03d402187050df2021c06f88ed05de1efc1bf832a81bf000404386310112467406f82ef0305037e387828900361154318808903ee1c44382891101ea4a1c165902911d60b1c199834b06fe006461393130656037a044c0c90e221c1437c8089121e1f4481481fa811319240fb86310e22010c064801b11760224081813881931c3c06441098ca219bc19182df0ae503d638780c907061c44a4d870f0512) (ReplayFast.packedGroup 6 0x7fa0d7c3a1035d0b6605f814f04c61f8c16c888a877f002422143b594ae281c5a7423d847a14e2087c10d021e1dd2135c57902060ad400481a904d50ece3938c2c875f2e6c99f8b868727095c4b542cf87260b3c6f743a7a02a37c21d1c675101a2af21ccc3050e824d642c982f087232a841c7c1030cea37b21c6c71b058a37ba0a9c16502a60d9a1c2cb0f0bce2cf21baca9d23622a521b7caa5278e2dca074c66d01d10d6e0208ab886af20441cb416f82de2a8a1aac5d917d620e4362828300990d463e791e6869f01f48d98cc4869b001c4d24347a26620ac8764345817e23ba1a0c89126250cae4a2840106560d04356896486831d9c86f42b385662c1a195c01512890a8656f8a65060e2b6a11fc19d0fc20a820cac0bf103e24dc0ca87fc834b0e1c12f415b8c8e00bc28c4015802a0d04351874d081615c455a89b9080208fc485401586820054351840b0ae246743279199034a18bc0ad889b065612dc0db906086831a8c1a0864e86874f146e7434188161c441a08103080203221a0c6a3042904de09b8dec867717fc19d40338066374a19dc7570c2d0cd62ad87768663288c83742a38546222a185c5ab0ee21f5217fc59d127d0bb60008d30829307840a441ed83da36d2169c5bb064a2832163cdcf046a37f2162ca210d9e0592103c6dd040d0b06876884f1fde078485a82370a6d0a2654e830b16fd03261b780c91e3908f64119406847702b4042823d086e08ec14488c3053f18bc0fd42898b7602b475e870110e108ee05685bb1d7a08e600d810283db142c1624195a09226d414f4193825203520c3c5ff0eba476a0bdcf0b13363c12090c1430d82098a072c6011d2d03868e7921281af27bc1a440ab911646d414f40a589ce147a048c2fb0fc901ce1a281b111dd0116281872503ed00f637b85168047364c6df84951b61007e7a482891bf9000e0228003003e08ec0c3817b0e6a08e40908193002a00f4055802324c601cc19594750122083c1f480fc81230a1c07e4073830e05ec00f803d24c60114001801b047608e40908195064601cc0488afb1365007e05a80ab003e05ec0c38585087204840c98015032a035c02740458006006c01e843902420654192864f0089007e0018121003e029418f8325032600540c3803d048a0efc21f873301c2039446883f503da226a072c08b032605ec45493a304cd03867728a8c814b007c0018245000616ec01e832b00e7498c0ad401f824210fc21c80a518a5000e090818702f619f400f8073087202ac0c98015007a2ae42088003065a498c449942709dd01ce00f818702f619f409080fd024205ec0c3803d00062ae4963926301ca51d41f4942700e648ec19387670d5e006ca1d401f803e0484351803d032a10e4022d26307a5007e21c8045065a00f40558193002a048419883f521ba1cc499e82c102f6061c00f80e10dda0b4c14542c184da10fc0c98ee5058250b43e1803d087e04840529263058e0bfa160c193002a05ec0c386a905da1f0c1df88f105822632090c12109aa10e409086a5032600540ca84290b320752090c03d0242061c0558442824300f455c84d3066a134c0c98015030e00f41df87310e6630ec09092630e310cd6091832a83db00640f64329870e09c217acb9f06d62e4204ac09506b5076e18881da83eb1d2417a400f83ea003a0fbc4c303ed02de13c80b68113169c04440a78eae2afa01bc037014d0c7600c83a2862f1d7c45640ef838e03ba180c0a103a640ea17fc4bd17bd0bee1e3873e849f09e4127427784ee1e2a0afc15f06ad0be6a0b897e85ef005436941db83b622f217acd5707cd0bce261861885e30c0c27f42ef83ea1502077c1b701dd0b961728e351c3a11dc71442e5a59e1244a5142c5894a2bac0d688ff10950a8e2ad81c284e302d449d42658a123a5450b8528843b18fc3a8859d04e2195c35742118722006c1c741cd9b463bea027c34d1e663ce42388f1c801b10fc93f400b8c021e443cb904910fe0a848d58616800f02b4027803d1276040c1c3803b0082001c005824b05c9002e01e80410206006c003864f1276065c1084007808200f449d8103032e0a34027817d07020e1c01d836504da001c0e685bb00160c149fb80cf220d002e136803d12760d940818387070205f40cb804f051a07342dd85af001a002c003821d11e2010401e8973283a08462058cee839b010401e801b0076002c108824b17b623ec1828973189a477c807819f0a0e2cd2027c03d1276040c0c4819702fa0e1c02080f7039a013c14682ef058a134c35682a3064e0b4c13283b2854700ec0038323048a0a8c2eb42c5807a0104027893b020600ec0cb82ef039a0e1c20582c4839b02b401e893b020606240cb817d0036001c01d804104da002c17782f12876193c34f86930d4610442248fdf05e61a2c258837503990bce1a6821085e3010467742ef851a0e04a4542ed8baa176429142eb9e02358c7798ef70b86482a172cbdb17b223ea169c2f105460732164c2b105e2073210ec28d0a9a096c623821d10c650b2163c2c7011600f48e28ab913b10b1e05a8102857f0d94a5982ce856b040c157c01b28a10aae31789fe84ff4df42a98d7c84f717a4540400f9072003a12cc6310086194a120c103003630120d7c1af0fbe0a7a11ec70d047a3af2113d37d2152)) (q (ReplayFast.packedGroup 6 0x222a084cb6b16ea2c8464687b316fe1e441909049211e222c0db820309c9041e3238649023200bc388801b0dba12f40298107099a29545738675177e2e9c5b581091642076c6468b9d16fe0caca1b410994aa0b4c0848b9d18822dfc088936a820f19243238119005e1bdc38884f90036299451488d311ae2a7c54e8a8f020e43b45a8875d174225845398a8102be181454a41198e221bdc3a381190ec60eea08cc6f70ec60ef438881650c92106c487864701e2098411c801b0dee1d8c1de866d0d8a1d1c48784f902323bec482838e8233006c0b481191bf1059637b8763077a19b400d8671121e13e443c84bf02ca143c1e7416582d60eac9d4801b02ca19c40f1816c82bf057c00d81e3075600ec3b193a906ca1c6c0b2816b0ce22b74236850f15c905b656e846d15ca00ec1b2876312a905ae1d5815f2752006c0b286710e46212441f8e2502d61aec3668503171905ae00d815f27520eac0b2867102da3894391884f1fde0d9431f803b0ec61c6c0b8816b246a2e220b8ce250a121c8c42688350936114c2878b8c82db28c47128a4a82cb057c55083032752006c0f183ab0ec619b420f83bd0bf24e1c17f8eaa82bf006c2668a6515261424955413b899a04ea0a6c37103fd0256a0d809482971d341474145807640c200ec01d07161d9481c413f807609d209ed1c7029904ee0eb826482731d341f7411b846a23a2082c01b056a193c1348ed71c3e0d9a077c20b0551032e1d082db05ba08fa056d1670f21023e09e8250810b44249f1403b815a1d342ef803b097a02144ab8437019610fc205840d07e6109c21d937d03aa089c84a80ef108a128426988d909fa23845ed8b2306920fa41068c67011e046c9b840cb8aea25c2042c139020a10ec21b80850076177c21f840b081a0fcc09f80a114c2297c2ff80cb027629741b98e96827f1d342ef8dad1b6236ec6948db3046e16a209cc10500362b9a082c10500362ba401d801b020a04e44bb84bd0bbe4f1c5704139887610dc0654105887e021401d843b086e006c25e850921a636e405080cb145603ec0818dfa810b02b452080ad010a2d32065c01b0e9a375ca064085807612f40568b4f00362b440e985df224a1cac9e3875d07e610342058437010a1d3407d850900e60404065810520123ff409488d8820b006c0568ad1027e05145ac84270a95040645081ad0291021656881d3097a2a2c9e38a86807702b421d8437010a013c67780c901d6041401d8100820b1d34026823b11d9021621d80ad086e006c4ab92fd009e33bc064812f076210cc27a4033800e0412015c6910d3a12f4081803309f2021408c802b28a250ec28b82cf0c1640aa042c0330d221a941f9840b09a612f409c8649010904e608184bd0876109428b843d02720b3c1ab9418827305740b2405d8cea4ea455e403382061a4435283ff07e6102c25e803300ba021414f8652810b191c0b88085005e166c10783050722087a02ec03302061a7435283ff081a0fcc20584bd0cf6052c0af805d02da04e40d5416d80ba102c1f9840d07fe1a9434e81030cf600cc0a584d302da1c6c63181fa82db017433d840b07e610341ff86a50d3a00cc0a5864703ce040c34884d3097a021c1c1816d0b26410422588e1115d04e632381030d221a7435284bd02721b1438d83e5208239ac12c8923089206fc8c782fd088904e637c86cd058a0e341fd93a90ce9017633d840b07e610341ff86a50d3a00cc0a581030d221c3c37a813900b9057e0af811982ba267c33a8abd13c614a43b0884f27522a8408c8fef02d6146c421415f8cf637b47118e1b1a72256c71a414b820612f4329912d04ae18bc2c582cf1bda057c1cc83cd0446388c70d8d39127238d2019c1030d3a1a941ff840d07e6102c26984bd0cf614fc2ba86490066088412b814b1bde0e5c13681e50206192425e869d0aea088412b82cf0a7a1a441e686d9114a06aa0a5c2cf06ca176c1e684651c4638d42c0814a84af267c33a8abd13c61c8c42793a915423fbc421812b045108860ae840d07e6102c26984bd0cf608840b2c675157a267c98a92f7275215544278165057e3fbc04c822902560342110c2cf04420e5c2048dee844309b412b8c01079a07967118d391c6a2dbc6ec41ab82061a941ff840d081612f40b6c63f02d900ae348801b0206192432386a50c7e0ffc206840b097a1d8c36e89c90dee10ec0d5802f03ca196c137802a83cb229473585bf087a0794772931319720e9c6ff416d848e033c015c0df1bfe37f46988df10056377209cc40d081612f438d85df044210fc12380cf02da04e2059c3db016506367d286b713f6096c20d414ba12204dc95682e4818b0e8405f818c8033001c4608019029500de2fd901c8067031401b8032842f2d3440c8b3e82b7085c7904085810a056a198c085066100fe042803e812702140494445810a24b2221c08509ed05c604281708883021451140a9810a02a2219c0850b9d10c604286d0885b02144664421810a232a20fc085118d106e04288c4883302142ab440982ca0b1438d4405843e312c1c743f980fe0fde2e1880b101e2054437841b1a02135c8ec43c5878a43fc7ec40e180da48fc4278fef01c10fc626190fc87d328ec5868c93161d0f9e310862501610f4e012878e87a30d241848b76878f1fc443341ff8d82) (ReplayFast.packedGroup 6 0x1b0411286630cca03a41b280791172238c20840e98eba1bc482385e10479039e1c0941a819b2a5458c8b9d172e29345cf875d1166212441487e507ba20fc06c8b9903b217fc5cd84fb019a16ec269866d003603a40de884117461abc228892f075e2d141c08fcc819b2c645ce8b9b09f62e5c54a8a4d173e1d74459884910521f941ee904901b22e640ec85ff0692039c28a8ba3125e17a45a28b790412033461b80a30272413c09140e7842a01341a48b9d173613ec5cb8a95099a29345cf81870826076401d85ff125e25bc15d8b4481b303645cd8a95098629345cf8b970bfe03045ce875d030e22cc209884d1092213c289883b10523fbc5d187e50f660f7c0468451094e45941128b86811b2c645cf8a4d173a2a5408981d91306261c046866709520d245bc86610b76038c1b781830431038e191820b10e603ba06cca950986128452681d9173e2e5c2ff80c11306261c26b845301b20d245ce89210eba22cc27d884d109e20ec7f786670f662de458c801b174624bc5a2838112c20e4c5b440d988a62a540468b9c81472e7c0518a4c819b2e7c526912f1662080c05140c38b4e021a051d3eb16d1024e03583e127722072043d43325ee1ca4275405d886a2592026c01b17450116006876317a9010e53b86f3092a516a01fc0fb219d00ae015800f07120e2c006803f02060ffc205937d128e10f40088023147a2c1c0508ac2807f00ac19288e0805f040c33a8ae714aa2d34050843d1b2500ae015801b001e0d942dd8223020612f433d840d07e60ffc02e8dfd1a6237cc49c8df08057006c01d800f06ca003401786cf27be00ac27c84bd096a040c206840b11ce0c0c1d1837511fa0722017c01b03ce040c26984bd001e0d94006876313460ffc205826f04fe35f49be8ecd005600bc47384e903e900be4d18921215a2edc5c78ae714aa2ec454e86c700da0bca015c4bd007600349ef87450b9213e40c28404801f003c00d800d0076134c4dd871d020610d413f400f801a00ec4dd84211a1500363b1800d001e00ec01584210e3500ae00780150d1e00ac323864900361d8c02186f9010e161c017803f008a4d645fd8239019e024a022c5bb001d00fe0078015081600aca1f85bb0099003e015800d001e0114061800f001a00ac022803b0472006c3b18325007e1c6c20f80a300a6358201fc00f064a1a4c006802b008a00ec3ca94370472006c3b1867b0df20e2401f808717f64d9c00880df1a62373c6fe8dff1bce3774014858304e62082061d06f263e23b2022c00f008a225c3528944808b1924323802f0ec61cec007800d0076214c015801b04721a94021867b137a52645ed80df05da2fec6e78dfd11123772007c03b0056003c352824b17b608e400686470c92006c3b180450e361b14021802f0127037c1cc8dec808b00ac00786a504962f6c25e801b0d9e0da44d1400f801e1be401d8239001a032421c81b8801f00ac01d800d0ec6011404980c30446092c122828706461d1c1f2938327a610e4007904115120a3407140c381260034015803b0ec61c6c02182390036030c181803b0c7e0c9c27180a3193609bc6b0907707b2121c07e8a890aa1030e0158239003630ac5ed80a3833e037c6fc4093801a00ac01d87630e361924049803f04960634476404584720034064402b881a003400d810308060322006c0450dee1c3438884f90c8e192400d800d097a102c36286a5005610341f98f0f005e040c8478def08b2073c4cf931513c619d4307905b238e451c989860501bd0036022870d0e22191c324801b014617e401780c30806103c7d2810301b237bc00680cd01be39bc2458e6c819b0c0c192899f262a278c55e875f0329003602287110036040c6f786f70e1a1d8c006834081871bdc38687110ec6030c447843501cd030e32380a30e1a1c442ea80c3019a10f40a540cd808a1c34388801b020637bc772931281873e9416f828b0099028e37b8763077a19b402287110a1e10d471b817a808b041c3238649023200bc2fc84f9003619ec0228a6514522a7c5478a9703a602fc54e875d1a3a0d1440c8b51224a30c42ad842e808b041c3238649023200bc00d804515d22b64573801b1462241c48186f70e2213e41a291c7027a28d4568815f0c0a2b7a022c1070c8e192408c802f0bf21d0427c863f01f607440518a57149e291c1d080c314aa14a43ae884d109230c441d8835107e0f7424d84510a1e294c9b48045021612ec52840a383a203ec08386470c92046401784f9019a2efc5b68529074202fc425884f0f523fbc1808b4f01e218145cf80a301aa0eb43b0816702524022078d1911645033632486470232074407d81070036040c01785f90e2213e431f867b0212088c06683250c0a37b40808ba716d62d341b680a1171e44c407887908203074407d85290eba01cc42a8101025202840b380c5167d03360e880fb09f21b74066875d165642c40398101106602849058535196103360e880fb09f22e9c5b58b75076e2e7443c83a101e21e443fe883110ee33dc06a93b7093e4ebc0b3809b1fb204a41fb80cc81e341244148837107e41943f2824d07ba333c1ae80f1176e30dc0228bb08213192432380fb005e17e438884f90c7e19ec0b28b210212076c5ce416583a203ec294875d165601cc424883300d601b48248b1320aa))) (q (q (ReplayFast.packedGroup 6 0x6c3278693000600d4018829300321a7c33d92cb002a51ac92f88e301d618bc097804b08921a2c276800906be0d8493b88f904de16f415e40098012006c1b381051b5e35947878e511e0a3c3405b8990809718bc60340418e9a090400d864f0d26000c149900b096612dc3e883eb036e012c1b3817a806306240be81970036193c0018241002a1d341818031051a2d3c108906b0ca615e4027946b24be03ac4228a13059603b493b832307ba09bc5868a3b12822c2a019c01b0c9e19eca1d8003048200543a692cd0066439401a8041032e05f40c4804f006215e407e83eb051a071414240418526017c09f40338036193c120830306461f4401981970316012c0cb84f9259a006c07b8041086a05ea025c00300620802020c95f165e137c40684cd0f322192019c01b0c9e0c8c3e892cd0e9a006434f92cb0006058c1208303009e15e4329862d0b16100c211832f052a00cc020879b054e332c311826d00a636dc6b58edf004a094a020cf0d1e1211bc785403387aa057407b863f06ca00cc4af8b2f09be13343cc854915422f3a018c01b0c9e1a7c004824d0e9a00c40cb8293020a01043e8806306b2281448740418062065c12680090e9a0a4c08280330036193c0bf82b5287600d412080152836497c1af873b0e9a39fc004829304ce00640b1804105620b244a48223012a012c6cf8e530cba395a025d2791b6202e478b40418e9a0a4c0e3946900be314a019c57906b606a2018c01b0c9e50ec019857900820bbc3298031054e1eb2019c2410036193c3a686930d3e50ec00a803328d6013a019c97302aa06849658009082225cc7ef8ab10066072c4e08362806b090400a874d04da012c54488910206006c0c480092596193c15a91e30d3e1a4c3a3826703964efc91884d91156091455d92911f8d00a61ff833e804f160c02388690b55006673080191ae2009c0008223080e0422013cf3d004e3c8400c84031ae1009e00c8d71004e11c4a358f34803300d473080651da2042451c8065006a01641258f011cc206ec0148f47004e12f43c786870a4a23b475683491e5201847f390771f4a19bc00c405982023cf401a8f4701b23d2c3408027020e39840dd80651da2238c79a80590245036608381011e7a03cc01a80651da2009c085826d01b22a22085c63f020e0c0c01a8e6103763d1c01380f703fa048a06cc0d90232091411c943b0c9e0bbc152810a82330cb441c869f020600241938fe504d10366471900b01b2067a085c8390012099a06cc35b00820b0c06c826a8097012c90d41079cc23c8401a80651da230a2080c03500ca3b447308109004e09047a5810101e622449378f4311c611e479a4101806a0194768815b0202108c79641019cc200d401380651da203cc6de81bb24a2153a079c03500ca3b4421c81091cc100d62008f2108163cf42ce83f51e52040401a8f01002a041a01ac2311cc1009e01380f31e8e00d400a86ea81e700d47908e610232364461440359bfe03cc79e8487006903ce08c8e61080235c47a380f302360fb479440f39bfe04646b8812d147100d621a8f42804f04646b88f0101e63cf4013823708163d1a013c0f31e7a37fc08c8d711e0204ac01383ff006a204c3c292d307e63ca2079c10b01e6048e1f58f2881e712f46ff81191ae23c0409580491cc2491411885310ab206ec53781b511b611d4136877d1e6a24943b6862f0b1e499c20c84a117fa38dc079841d0a96271417c41198806103479e810b9e42122c6ff410998523c8201acf211bfe00d42058f470abe0f5a080cf470202102c79e41019e420404083c4891e950406024801508163c0479e81310a4215b473040fd886213cc215844281d30054205889c81ab073406640bd817a0352073caa314b601b45934083801a020a06cc10303120efa066cef30806358a055c00d0d6902a630080bf0742078497b8085238e2a94a1a808f10922154033806b2092419444585c500fa02a4040c081011a105a054c22f0332310c08787ce811b02fc04640a3808e01c2046c143028202aa038c5c500fa0094038876b0efa1e04800885704ee0ae412a40838076003c9ef84211a8901e65ce804d809a133454a404d809a2b7c5ce850900f210d41ff8f3880f32e5c5268b9f009a2b7c5ce8509068e020c2e180791746104c2ff81d301821d74618803b1306261c04680990142112429b850f0b02156c5cd901d0d86115ca29408d972e29345cf804d15be2e74284875d01820522041c04d15be2e745268b9f172e074c9e340798dba2e5c5268b9f009a2b7c5ce8509068e104c54a8abd02060b3c103807908a245945cd851707822b8c2698b9880f3013455e8103040e01e45cc84d31bf101e65268b9f172e013456f8b9d0a12074c3ae852d109e3fbc0608a950f66213441d85ff18620f7c046404d809a29345cb8a95018201e43d98fef109e07745ce407981b22e645268a9503b22e7c5cb85ff173a1d7426688b3030e2124209904910521f941ee80cd0a262e8c283892f168a01e41a485e916f2082461b80a308ba117c62c82cd024501e658c8b9d149a2a540ec8b9f172e17fc2668187082603342898ba30a0e24bc5a2815509ae1d74459884910521f941ee884b10ea215406c8b990182260c4c385bb09a606440c781bd10822de40db81c7015208bc04180e7170e) (ReplayFast.packedGroup 6 0x14411189951332180405f884323ea1fb44458cf7004a01f42e2855b0b06011c038805303320444087835080a7222c023807d004a0202028c00316422d340288ba714aa2a7403681d9177e005c02b90b506921e4c190879f16fe04440998d250ce9014652a8bbf164201e43af8a9d00da237c5d34017802e000c5a6946f071d005e03c805f002a005c4708050802f00546b18a55153a01b459080170532238477d4017802a358c52a8a9d00da2c842dd801700f2132408140519df637b46b1812d1539005e00a8a55177e147c402882d00a22ec43af8055153a0164089805300b63bec07b838f002e0ffc02e4017953a044c52a8bbf0a3e1ff482488011076077c33d866709522dfc39480e3002e39a41518b6a80bb114422981370a222eda029c01514aa2efc28f8805105a014c028c05d00a216ec02fc059153901765df8a5507ba1f945d3404380062d32005c07900b22efc3af8a5503b201543088c4100ba3fbc401913b06ca010c0778b6b017e002a021c66f180616ec03c8a5500ee103435b80ab1786010c668891b171e2b9c5a682f71f99017652a81d9216a2e9a02cca55164231240368055802a358a027c143067901360e9812080872954404807880830e240074039820619ec103899f22fa19d40b0852b008200e49ee40418a0e45f41d940398206081c00186750a0e05848be8f3f1e8a103421a843d084a35cc7918dbf1e5e0fe46644035952603ec56e4031a6162a42017c1d9024a098c3cb81928047180405f83a101960b6200fc40d0052259200ac065081a03540668efb08e251ac77c4003807600c40178023003e00d4772826d00064b049a68354800700c400c80150bce008c01a8ee5003e00bc136804100061e8c14180cf164500c6011801f006a3b94136803113ee0abc9604031881a00d400c80150bce2ad45608035156a00c400f8ee50002022c63f8019002a179c011869328da047449e4031803e09b401a8ee513ee000400c80150bce2cdc84089e7041651e200ac023003e00d4772808b049a00bc1368015007200044fb80750062269421680030d72193c08287a3131a21ca018c035002a00041118019006209f420182968063007c21c8e53006a007c0638491087a397200ac023003e00d4772802f04da00c400a828301d100c60208023006a00bc0218003166e4204255824b042600c453f4041803e10e401a80c7003210f40268a6c8047007c01a8ee5011609b40208023281e10e40ea40238082008c6be4041803e013c21c8040809f256400f4041806a031c00c8d0904fa43aa01ac023003e10f401a804104da007c8b58019068626242488ad6808309b400f916b03f64df4226805504da007c8b5937d005e4b8201ac26d003e45ac02780238872007e020802f00b200d401180190c7e007a02cc64f1325015621482aa809f10f4064404d84fa211c729404384da22443538ee48083008c02086a5008625141b2869d21ee0034205801904da12ac026824b1646179c1c28a3f159e2f74301404d9512008c02086a50086251434e90f7001a102c136800110e60e541a5835329321b14152805480870104006802308161a941368891151226044f491810d8a010c735824280870bc41528398808300d400c8023003f102c00f4033864a0922011c03b0081007e2ef8c5b009a123c0118425003d008e2ef871e803f007c2ef844924de177c448401f809a18d42ef801f26fa35f40218023050234244ae804f092a37ac0f8861f084a37d401985c31be616041e2404f8bbe01346be804300460a04684895d12ca10349be801f0c6a37c46b38eef03e2187c06d8425004632e478b80330792170c03f89f11e2901362ef899280830104448404b80760062020d21f006a316c241848b0e3e49bc62b403587fe00d490f84350e3e121c2428c570006264a01ac26d02a20de2017c035097a00bc00d810302c200343bf4035808228a454f8035153a023c0608a96808300d4017801b020601046db843901910106017801b0c6e102c31f802b0692006c0818035005e00ec00c840d07e60ffc02580411cb9012e081804b1a6237c41638c288097267c33a931527ba023c07a8089018230a40498f148083373c2488e52806b006c0178103006a0104015877e8083006c01d802f006a040c0b0844f008100d601d800d006a0584020c099243d00d6206840b001a466400d8103005e00ec26a84a1006a12f400c801b04da0ed42f2828104f202641f983ff275201e43ca85330de629dc83e8edb20be2324a3140358f562952017c03b087a00bc3888890805f00d400d843d020610d4011802b0692010413684bd060613e401d8019003609e414083b50a1e1d5c017852b20b6434442480790fe62acc02580a11452267c0ba404b95ca455c56e4041803610f42878435006a00ac26a8349094210341f9840b11b2136c9d892e31356028412482030e9d00d600d810300b900ce1f9896480630d2400d8bc300620c0c636804c8063004400d830700622e1409883030622006c593866f097a006c2dd86b723922f1c0b78b71225e180410183c280630c44183803100362e12018c01102b2006c4d689a9164e16ec07180a916e1004600d8a5a80132c648948ac28007040c00d864f0006090400a80091a4a50dc1928011006a2c1a004c003006600d401880410e9a)) (q (ReplayFast.packedGroup 6 0xbc0eb803d0996142482d8849105221343cf81630eba021c014897b152200c40098bab21d20fc40358b7b013604340484029805e001c26581d7010e168c2cf85a70092005436e850920b6213c43d884d110a1d7400183a5124e24ac014863f1fee1ca432c8615203a01462e18187163500a61d28765000e075c017850920b6212441f803b1566116c58b8b1f1a224cfc58e845112f10056003802f03ae012401e84cb0cf61424001803b0c9e0144043859d0b4e01545c28b27063e00540148efd084a0baa02ac02f0cf6193c0b1803880a319ec327802f02c6013601c8a5a8093001c265804900f1012e0178003000e29040618b0680932464003403d800e132c0eb802f0a12416c426888502c61d7401e804900a2012c026887c8097012401e805102c6012c026c3030099012e02a802f0b46167c00381d70a12416c42688850996012c32f839f109e21ec42488290fd21d7400192a50336296c4d689a90c822eb42ff81870fca02c42e3901d0f761ee492b877b1036322c91082e9022e0f8a02ac02f009200f400384cb03ae142482d884d110a00ec1c4943f0606066c31f871d087a1572028c02f000e075c284905b109a2214265816300a1012e32f830d0095014632f82d10cf6040c4d5832d0d1a37b42d380de809b19ec0178007287e269c32780391545012e2d3868c8093001c0eb802f0a12416c42688850996012c01d80490031012e003802f0eba000c9778a808093000c4a5894f1482197c1cf80070996075c017850920b6213c7f788491052213441a875d0b3e168c30680b10b822d1c0609235216a026c021877707ce1af430e920b092d010e2e086bf0d86407201ec007099601e41848918805f000c5a78007007a01e4017838900862f1a017c03d00f2001c0018b4f007601241a4802f05162a7c126923f1092012c574946f00360c7c5e385e91701012e8248a5703c2012c5b6915b10c22e445c08ba9073a050c08881c0805f001c024834914ae00bc54f404b8f4a2ea2024c03d00f2295c0018b4f022a01045918a9f00da00046b28049017e2db48ad8d2514390126003803d00f2000c5a78041178e1d4c54f811514ae07840788fef109e22ca021c99d1342295c1bd8387172207b4574403d953e001c3b08a5703c200f41a48043176651b429788b1109a21244278855164620ec8248fef1542201c3b083ab14ae0c0ca3c809f16da210c9e5806506ca003c2dd8bc705ea295c04f8b6d017e091c101888b05361ca412681f7199e2ee2021c0070ec20eac45984cd109222c48248b2300860c0ca3c912f013e080c5b691191751010e00384cd154100f64b48006805f2c8c0f08c6f01c1002e28881550016068a00bc00d08b5002e27888e30891001e021801706062efc52a802f00f22a7462686111882002c18a83070cde047c2dd806518062dac01e83650092003c35b895f1d820c743e480070165012652a8bbf005e01e400b8303153a002c18a8307189a310408f8b6b007a1804098812b0252019430885bb04da00ac5e182470406222c024904910ee1fb2024c377017e18040ef875f0736222c3ed87dd0fc2156c37486e7106a1e5c0ce849f00de33da01ec60103be1d7c7f180e510da1ff42ad81c305c500be01e802f174d00f652a81d306522b9a017ca5501822efc2ff83ab002e0c0c01d803d171e0e74024822328de2b9ca1f81431786290c3a886c100962dfc00c85e3009a00bc54e404d8606195c0d988770c2e19fc2bf8319078e16aa025c6c102860e7402582dd05ae06749ab404b8d820e740a7804d0ff20b5466b4049971e2954060801706062c84a378ae7287e050c5e18a430d8201248c98a9c8093005c1818a55153a0a243d9866f03661e4201ec01706062efc52a915b06f62dac0288b2100920d240d28a55177e005c5b5804906920c0c02587390e5e1b3c36c833108821ac43c4803d081a08ca028c37b002e0c0c08a83bb0772035c3988ec1036e0bf4601831d069a0bdc63f80b280972dac52a8bbf002e01241a4800f0ece0cac1448947121e50eca28860a809317fc17087a710ee08ac1714017977e26544cc8a550076005c0288003169a0124192831f153a0d245bf81d90eae197c1cf811100aa2e9c2ff80c100962e3c8ad837b16d60a2c00c824d035e419491b807b0fba1f8482487df0b861fa4416887703020b9c19d84e10c4e0cd2025ca55174e03045df85ff002e01440248a9d063e2dfc088839f064a0d2432f875703b2000c0258b4c80ab2e9c00b805100922a7418f8b7f02220e7c19283490cbe2efc3ab8a5503b2000c5a685ff018201545c7804b80962b9c4798157176d015652a8049153a07640018b4d177e00ec8ad837b16d60a2c05680d280972954060801700a2012454e831f16fe04441cf8325069207640a181990f3a2532024cbbf14aa01e43af8049126e03045d34049977e014452a80790a3e2014416875f044626544cc8ba71a4e250446f91330092009403f804b00aa1dac08982fa80ab043454e404b94aa26644ca8bbf000601e40258b4d16d62e9c3af88df0a3e2014416913300fe00944a08049018202640ef839b002e067402a8ae70ee604e40a38b8e80ab000c5a6804b16d629545df80790076058c9b586dd1021012e0258a55177e01e428f880310f61ff43f99049100a1e5c0ef839b0006) (q (ReplayFast.packedGroup 6 0x139c10b834511160f4c01e400d852a001c0178003001a0d2426592f5109e21ec05380131482078400a4013805e00341a4800709964bd4427887b014e2124824800500760ca45188ac320ca093401e828b06060d941c480af15d900360028003001a29041948a30801b00bc30080070eba07848768819068a451c4248d1d21620194824859d0ab6222c101800d065200cc561400d805e1804824888b008e41942e281ef0fe6009400180090ece001c3ae8ad1129e2d4c583832503f2014c2d6822506ca0082004c00f0082069a002c02f0006001c0eb850920b6212482480090692001414a860100260064015800d0082270c520888b040a0c9400b4019800e14240048349000a004c017860103ae416c427887b109241240b1875d006200d41a2888b228e07a403282030b3a006459381151872092200cc005000e14240178035068a00240eb875d20b6451c300884f10f607a442490491116160c65892571fde037483280310692004c3b383a1109a20d4001802700320d941b88115162d009e2c18cb10ab6011c0f787f3097a1334013821d00e20f2c24e40198a120d140eb905b109e3fbc06e809d10f61d7492b8849209241942e2807d03de451c300884d106a058c00c80fb14e6045461c803c806b00c4003850903ae00bc82d884b0f52058c0218a5a8063001c284800906920014009802f0c02075c82d884f10f6212c3d4884d106a21440b1875d000600c445a8a4114b60dec08a81031452267c51e81e90c2a13346f785a50b42178437186e703d6126c4198621078a04ec9d5823712cd00c619980070a120024002802f0c02075c82d884f10f63fbc42490490eba419406e888b228e495c0f48c4f0b06156c18540198a120ff424c83cb0119004e00381d7005e416c0b1800300f2466c8948365001e1a144d689a912c205ca002c00703ae00bc284905b10aa201c0028013205e01e2009c0050026000c52080090692058c003802f0eba086c5408325175601b45834013802600140048349000e075c017850920b6213c7f788490fe61d7401d804122b600c41908325003200d426680fb17564ca40ba80e706e22dda01ac00703ae2a8c5498a2911ae234c5488a7302860dc491e910502ee00a415b809d069d00c60b180090692004c081915b0082001400381d7005e142482d884b0f5225146f68365006a192c01f401380120d2400381d7005e142482d884b0f52000c59f8a470082004c5b84005860600c400b800500710126126828a807301e40048349000e075c017850920b6215440381630072338c668822900e60c1c03280e701de2e1201cc07919a2296a002c303002e00241a4800703ae00bc284905b10961ea40b1800522b625141b2803f0072010e525899f22ed00fe5ca803f154500e601c830300120d24001800705a6241411188e1012d00e60048349060600144a2836522b6005c01c8b27000e075c017850920b6212c3d48a73009e2c5a01cc0070a1200bc1608a9700da01ca002c30300720d94001801716a6252c4a78a41000e00bc28481630eba00ec9898a8102f20ff43a184cd00e6019c035809b028200144138b470032501c0c34039801225141a4401780120d2400381d7005e142482d8849107e000c01d800f0ec600ac0068017082a00e4020837f16962d2444c8b42807300241a4800f06ca001c0eb802f0a12416c42a880723fa01e2018c0090692001c0eb802f0a12416c42a880700062cfc0188041001e01e401bc36523f900c65238003167e00241a4800703ae00bc284905b10961ea45b88b8300f2004e0098b13006201b45474031805e001c2848a4700e62a3a014c0690179004e0b1811506f6278c8bb8b668013001c0eb802f0a12416c42a8807001201e48fe8365006200a4009867b1092412401d828b049a254c8329392801300c4004802900260c0c00384cb0cf6075c017850920b621248248163287e00dc327803d00722dc201ec601068a50d48d6888a806300240148013060600f400381d7005e142482d884b10ea010c03c943f0061010e014800900260c0c08f8007099619ec01d93a91c4a0f441b283a8806f19ec017943f0c9e0132018c86122b62e140a68b768013001c0eb802f0a12416c427887b001228f46398a4e8013001c01785090062132c00480370b4619149ee40318b3e17f45954009800e075c017850920b6004c01480311256249c425887502c6000c0a68009162e0dec8ad8961162500de00381d7005e142482d8013006224ac49384cb109e21ec7f78849107e20a4001803727ba012415685eb10d61db440a8b1b03ae061c3f290b5246a137493480430a050126003802f0eba17ec0288614806f14243208683223600dc5954031800e132c33d884f10f600bc00191930b4e184c17093dd0bfa17ec32186410c8a235c469901c8053004c01e80070996075c017850920b6213c43d80031482253c4a58b4100522c1c2d3861305c24f742fe85fb0c8626fa014c223000619ec00a8861184d0056001894b129e2904003802f20b621243f9904903e62cfc10b859f0b4618048328aa5068a222c05480a2802700f400384cb03ae00bc284905b10aa201c0b18003002629045a0851f00f2012c18f821a802700f400384cb03ae00bc284905b109e21ec4268885009200540098a49074a24d451e4013800e) (ReplayFast.packedGroup 5 0x2f0006001c0058001148243b442a8807001200140528078800b000c0008009160e001c520802f000a0d240448a80800b00340048005000600045688007005e1d7412f941f15020acc181873d168100360018001000e002c0178a4121da212c43a800515a21d741b2801b06fa2d4c5a186c124961784001800100122c1c003800b005e2904876884f1fde21343cf81e1001a001454082b3099a1ecc06881270362094c01681348013000c0008a41000a2b44005802f000e00241b28ce300f20e2c264837d16a6469c8868b428013000c0068001167e00145688007001201e4264906310c20d245a9827b16810026003800b005e000c0008a4121da2154403884f1fde003459f800515a20eac671851f06064c9c1a4800f02a62a04976866f0416440c0db81c70a4e019407f88b88003002c003802f000201e40f1905b10aa201c01b82710016001c017800100f2078c82d8855100e00340028a3115b2338c28f836506060024007822905420c5c08f8ac280130c0c1a4831306122b0c08f8ada8003001c005802f000a0ca451890ed109e3fbc0f089071206000c0818a6500122b0c51a800100521ecc06882ed0176195407c877280130ca4002800d15b2456c56e800300220d240048aed0d82001c081802f14620454192836520da18fc2dd801f04950046003800506522994266800b005e28c4876884d110a003456c80891586218456d874f0bd20c3c0cd820315da18fc0a287cc8017001400384f90a0e13ec008800b0032004c576400b8022005400384fb0a0e0014017803b00f2002c5188aed15ca155436680451239002e003802f00f200ec00d8a5b105e02d49d483650016104c0c38bac8023001c283800500062b4400d8b52801b00140018007001a13e427d8011002e0064568801d1695006698f86cd00362b9200bc011000e0034283800500062bb45a9801391e620ba008c007001a141c002802f00f200440098015800e132c1a484cd097a141c27c80831545004e05f81e30c021c8c0429433154a023c42480250ab64124127906480230044518400d805e180400280070076003403c81e3101a466c69690b120b60d9442488512092004c00a8a31002e012414e40178b3a01e4101822d147a005c00c8d53145100661b28303000e01e4017875d0076003c52d836b0dc6292c0f580b50cae0a444f6825d063a31fa00bc303048d005682d88492092214442a8601216234b43ae8819068a451c832888b004a07e419b8339018a07ac01181290cfe0c6c3f78c428027001c017807903c6416c42490490c020a548588d2d0ab6203418180031482)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31539 : (runProg 6 (evenMask 217) (s31539,get4 s31539 0) p31539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h76 h82 h88 h90 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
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
  have good : Claims4 f s31539 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3616,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z889 u26 26),(R Z4678 u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5990,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u63 Z2815 63),(R (R Z7094 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3832,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1096,(R (R (R Z4938 u26 26) u76 76) u90 90),Z1096,Z1096⟩,⟨(R u42 Z2146 42),Z6272,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3085,(R Z7256 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4126,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1393,(R Z5188 u112 112),Z1393,Z1393⟩,⟨(R u42 Z2354 42),Z6588,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3214,(R (R Z7510 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z705,(R (R Z4376 u26 26) u90 90),Z705,Z705⟩,⟨Z1534,(R (R (R Z5518 u26 26) u90 90) u120 120),Z1534,Z1534⟩,⟨(R u49 Z2597 49),Z6842,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3353,Z7727,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R Z4724 u120 120),Z969,Z969⟩,⟨(R Z1923 u103 103),(R (R Z6048 u24 24) u88 88),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u49 Z2926 49),Z7136,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z261,Z3886,Z261,Z261⟩,⟨(R Z1154 u24 24),(R (R (R Z4977 u26 26) u76 76) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,(R (R Z6356 u24 24) u88 88),Z2189,Z2189⟩,⟨Z3111,(R (R Z7309 u24 24) u88 88),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z556 79),Z4190,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1427,(R (R (R Z5231 u26 26) u90 90) u112 112),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6686,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z721,(R (R (R Z4411 u26 26) u90 90) u120 120),Z721,Z721⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5540 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2654,(R Z6905 u82 82),Z2654,Z2654⟩,⟨Z3436,Z7763,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z4785 u26 26) u72 72) u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1967 102),(R (R Z6116 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u42 Z2968 42),(R Z7183 u82 82),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4006 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1274,(R (R Z5054 u76 76) u120 120),Z1274,Z1274⟩,⟨(R u42 Z2245 42),(R (R Z6392 u24 24) u88 88),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3128 63),Z7356,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4240 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1468,(R (R Z5327 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u113 Z2528 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4456 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1657 u88 88),(R (R (R Z5582 u26 26) u90 90) u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2705 49),Z6979,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3491,Z7850,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1064,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1064,Z1064⟩,⟨Z2125,(R Z6186 u82 82),Z2125,Z2125⟩,⟨(R u63 Z3030 63),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4076 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1356,(R (R (R Z5107 u26 26) u90 90) u103 103),Z1356,Z1356⟩,⟨Z2315,Z6486,Z2315,Z2315⟩,⟨Z3185,(R (R Z7407 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨Z669,Z4296,Z669,Z669⟩,⟨Z1497,Z5411,Z1497,Z1497⟩,⟨(R u49 Z2545 49),Z6791,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3274 63),Z7674,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4522 u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1788 u36 36),(R Z5865 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2755,Z7058,Z2755,Z2755⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,Z4686,Z941,Z941⟩,⟨(R u100 Z1860 100),Z5998,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2850 127),Z7113,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3863,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4946 u76 76),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u42 Z2150 42),(R (R Z6294 u24 24) u88 88),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3092,(R Z7283 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4136 u26 26) u90 90),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1401,Z5195,Z1401,Z1401⟩,⟨(R u42 Z2361 42),Z6616,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3218,(R (R Z7516 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨Z709,(R (R Z4380 u26 26) u90 90),Z709,Z709⟩,⟨Z1541,(R (R (R Z5524 u26 26) u90 90) u103 103),Z1541,Z1541⟩,⟨(R u113 Z2621 113),Z6873,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3373,Z7731,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z974,(R (R (R (R Z4737 u26 26) u72 72) u76 76) u90 90),Z974,Z974⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6072,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u49 Z2932 49),Z7160,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z281,(R (R Z3976 u72 72) u76 76),Z281,Z281⟩,⟨Z1174,(R Z5006 u76 76),Z1174,Z1174⟩,⟨Z2212,(R (R Z6364 u24 24) u88 88),Z2212,Z2212⟩,⟨Z3115,(R (R Z7316 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z573,(R (R Z4198 u26 26) u90 90),Z573,Z573⟩,⟨(R Z1442 u90 90),(R Z5243 u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2476 u40 40),(R (R Z6717 u24 24) u88 88),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3241 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4417 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R (R Z5563 u26 26) u90 90) u103 103) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2670 u36 36),(R (R Z6932 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3452,Z7783,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1021 u88 88),(R (R (R Z4813 u26 26) u72 72) u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1975 102),Z6132,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3002,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4044 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1283 u90 90),Z5068,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2252,Z6404,Z2252,Z2252⟩,⟨(R u127 Z3151 127),Z7375,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4252,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1473,(R (R Z5334 u26 26) u90 90),Z1473,Z1473⟩,⟨(R u113 Z2532 113),(R Z6759 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4466,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5586 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z7023,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3498⟩⟩,⟨⟨⟨Z147,Z3799,Z147,Z147⟩,⟨Z1074,(R Z4916 u76 76),Z1074,Z1074⟩,⟨(R Z2133 u106 106),(R Z6204 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3045 127),(R Z7235 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4100 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,(R (R (R Z5112 u26 26) u90 90) u120 120),Z1366,Z1366⟩,⟨Z2328,Z6534,Z2328,Z2328⟩,⟨Z3197,Z7442,Z3197,Z3197⟩⟩,⟨⟨Z686,(R Z4304 u120 120),Z686,Z686⟩,⟨Z1503,(R (R Z5420 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u49 Z2549 49),(R (R Z6800 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7692,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z811,(R Z4542 u120 120),Z811,Z811⟩,⟨(R Z1817 u103 103),Z5918,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2776 u38 38),Z7070,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z951,(R Z4696 u112 112),Z951,Z951⟩,⟨(R u100 Z1868 100),Z6016,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2880 u40 40),Z7123,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1127 u82 82),(R (R (R Z4966 u26 26) u76 76) u90 90),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u42 Z2154 42),Z6334,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3100,(R Z7287 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z518 15),Z4146,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1411,Z5206,Z1411,Z1411⟩,⟨(R u102 Z2383 102),Z6660,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3222,(R (R Z7520 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨Z713,(R (R Z4402 u26 26) u90 90),Z713,Z713⟩,⟨(R Z1548 u90 90),(R (R (R Z5529 u26 26) u90 90) u120 120),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2632 113),Z6881,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,Z7754,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z984,(R (R (R Z4754 u26 26) u72 72) u90 90),Z984,Z984⟩,⟨(R u102 Z1958 102),Z6094,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2947 113),Z7165,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 Z291 102),(R Z3986 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1180 u88 88),(R (R (R Z5032 u76 76) u103 103) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2230,(R (R Z6372 u24 24) u88 88),Z2230,Z2230⟩,⟨Z3119,Z7340,Z3119,Z3119⟩⟩,⟨⟨Z585,Z4204,Z585,Z585⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5265 u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2509 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R (R Z7552 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4422,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5573 u26 26) u90 90) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2682,(R (R Z6949 u24 24) u88 88),Z2682,Z2682⟩,⟨Z3460,Z7833,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1038,(R (R (R Z4820 u26 26) u72 72) u90 90),Z1038,Z1038⟩,⟨Z2083,Z6152,Z2083,Z2083⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R (R Z7204 u24 24) u82 82) u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4060 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1341,(R (R Z5074 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2261,Z6448,Z2261,Z2261⟩,⟨(R u127 Z3162 127),Z7395,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4260 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1481,(R (R Z5338 u26 26) u90 90),Z1481,Z1481⟩,⟨(R u113 Z2536 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),Z7640,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4484 u103 103),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5743 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),(R Z7041 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3506⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3816,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1082,(R Z4921 u76 76),Z1082,Z1082⟩,⟨(R u42 Z2138 42),(R Z6220 u82 82),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3056 127),(R Z7244 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4108 u76 76) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1375,(R Z5144 u112 112),Z1375,Z1375⟩,⟨Z2343,Z6548,Z2343,Z2343⟩,⟨Z3201,(R (R Z7501 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z691,Z4320,Z691,Z691⟩,⟨Z1510,(R (R Z5430 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u113 Z2569 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3320,Z7696,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4632 u103 103),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1848 100),(R Z5962 u82 82),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u102 Z2796 102),(R (R Z7085 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z964,(R (R Z4712 u112 112) u120 120),Z964,Z964⟩,⟨(R Z1894 u38 38),Z6040,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7132,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨Z1142,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1142,Z1142⟩,⟨(R u42 Z2158 42),(R (R Z6350 u24 24) u88 88),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z3107,(R (R Z7293 u24 24) u88 88),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z531 15),(R Z4176 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1416 u26 26),(R (R Z5224 u26 26) u90 90),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2401,Z6672,Z2401,Z2401⟩,⟨Z3226,(R (R Z7525 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨Z717,(R (R (R Z4407 u26 26) u90 90) u112 112),Z717,Z717⟩,⟨Z1553,(R (R Z5536 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u113 Z2636 113),Z6895,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3399,Z7758,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,(R Z4766 u72 72),Z1004,Z1004⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6104 u82 82),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2956 113),(R Z7173 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,(R (R (R Z3996 u26 26) u72 72) u90 90),Z300,Z300⟩,⟨Z1254,(R (R Z5047 u76 76) u112 112),Z1254,Z1254⟩,⟨Z2240,(R (R Z6384 u24 24) u88 88),Z2240,Z2240⟩,⟨Z3123,Z7348,Z3123,Z3123⟩⟩,⟨⟨Z589,(R Z4224 u103 103),Z589,Z589⟩,⟨Z1456,(R (R Z5307 u112 112) u120 120),Z1456,Z1456⟩,⟨(R u49 Z2524 49),Z6744,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),(R (R Z7557 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4446,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1653 u88 88),(R (R (R Z5578 u26 26) u90 90) u120 120),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u100 Z2689 100),(R (R Z6955 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3465,Z7839,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1052,(R (R (R Z4824 u26 26) u72 72) u90 90),Z1052,Z1052⟩,⟨(R u42 Z2090 42),(R Z6172 u82 82),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u63 Z3019 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z406,(R (R (R Z4068 u26 26) u76 76) u90 90),Z406,Z406⟩,⟨Z1349,(R (R Z5088 u26 26) u90 90),Z1349,Z1349⟩,⟨Z2300,Z6464,Z2300,Z2300⟩,⟨(R u127 Z3166 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4270,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,(R Z5392 u103 103),Z1491,Z1491⟩,⟨Z2541,Z6775,Z2541,Z2541⟩,⟨(R u63 Z3270 63),Z7647,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4500 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5833 u103 103) u112 112),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2744 113),(R Z7049 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3524⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3828,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1086,(R Z4932 u76 76),Z1086,Z1086⟩,⟨(R u42 Z2142 42),(R (R Z6238 u24 24) u88 88),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3063 127),(R Z7252 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4118 u76 76),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1388,(R Z5170 u103 103),Z1388,Z1388⟩,⟨Z2348,Z6564,Z2348,Z2348⟩,⟨Z3210,(R (R Z7506 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨Z697,(R Z4360 u120 120),Z697,Z697⟩,⟨Z1520,(R (R Z5510 u26 26) u90 90),Z1520,Z1520⟩,⟨(R u113 Z2575 113),Z6827,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3327,Z7723,Z3327,Z3327⟩⟩,⟨⟨(R Z885 u26 26),(R Z4644 u103 103),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u100 Z1852 100),(R (R Z5974 u24 24) u88 88),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2806,(R (R Z7090 u24 24) u88 88),Z2806,Z2806⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3617,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z917,(R Z4680 u112 112),Z917,Z917⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5992,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u63 Z2824 63),Z7108,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3854,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1110,(R Z4939 u76 76),Z1110,Z1110⟩,⟨(R u42 Z2147 42),Z6276,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3086,(R Z7278 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z4133 u26 26) u90 90),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1394,(R Z5189 u112 112),Z1394,Z1394⟩,⟨(R u42 Z2355 42),Z6600,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3215,(R (R Z7511 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨Z706,(R (R Z4377 u26 26) u90 90),Z706,Z706⟩,⟨Z1535,(R (R Z5519 u26 26) u90 90),Z1535,Z1535⟩,⟨(R u49 Z2598 49),Z6844,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,Z7728,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R Z4726 u120 120),Z970,Z970⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6062,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2927 49),Z7141,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3907,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1167,(R (R (R Z4978 u26 26) u76 76) u90 90),Z1167,Z1167⟩,⟨Z2191,(R (R Z6358 u24 24) u88 88),Z2191,Z2191⟩,⟨Z3112,(R (R Z7310 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z557 79),Z4192,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1429,(R (R (R Z5232 u26 26) u90 90) u120 120),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6688,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z722,(R (R (R Z4412 u26 26) u90 90) u120 120),Z722,Z722⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5541 u26 26) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2658,(R Z6906 u82 82),Z2658,Z2658⟩,⟨Z3437,Z7765,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3739,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4788 u72 72),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1968 102),Z6118,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u42 Z2977 42),(R Z7184 u82 82),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4020 u72 72) u103 103),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1277,(R (R Z5059 u26 26) u90 90),Z1277,Z1277⟩,⟨(R u42 Z2246 42),(R (R Z6394 u24 24) u88 88),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3136 63),Z7357,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4242 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1469,(R (R Z5328 u26 26) u90 90),Z1469,Z1469⟩,⟨(R u113 Z2529 113),(R Z6752 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),(R (R Z7562 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4458 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1659,(R (R (R Z5583 u26 26) u90 90) u112 112),Z1659,Z1659⟩,⟨(R u49 Z2706 49),Z6990,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3493⟩⟩,⟨⟨⟨Z139,Z3794,Z139,Z139⟩,⟨Z1070,(R (R Z4900 u72 72) u112 112),Z1070,Z1070⟩,⟨Z2128,(R Z6194 u82 82),Z2128,Z2128⟩,⟨(R u63 Z3031 63),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4078 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1357,(R (R Z5109 u26 26) u90 90),Z1357,Z1357⟩,⟨Z2318,Z6488,Z2318,Z2318⟩,⟨Z3186,(R (R Z7408 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨Z671,(R Z4298 u112 112),Z671,Z671⟩,⟨Z1499,(R Z5413 u112 112),Z1499,Z1499⟩,⟨(R u49 Z2546 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),Z7677,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4530,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1789 u36 36),(R (R Z5869 u112 112) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2764,Z7062,Z2764,Z2764⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,Z4690,Z948,Z948⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6006,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7114,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4948 u76 76) u112 112),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u42 Z2151 42),Z6310,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3094,(R Z7284 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,⟨Z1402,Z5197,Z1402,Z1402⟩,⟨Z2364,Z6624,Z2364,Z2364⟩,⟨Z3219,(R (R Z7517 u24 24) u88 88),Z3219,Z3219⟩⟩,⟨⟨Z710,(R (R (R Z4392 u26 26) u90 90) u103 103),Z710,Z710⟩,⟨Z1542,(R (R Z5526 u26 26) u90 90),Z1542,Z1542⟩,⟨(R u113 Z2622 113),Z6876,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,Z7736,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z978,(R (R Z4740 u72 72) u76 76),Z978,Z978⟩,⟨(R u102 Z1955 102),Z6080,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2940 113),Z7161,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z282 102),(R Z3978 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1176 u88 88),(R (R Z5008 u76 76) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2214,(R (R Z6366 u24 24) u88 88),Z2214,Z2214⟩,⟨Z3116,(R (R Z7317 u24 24) u88 88),Z3116,Z3116⟩⟩,⟨⟨Z579,(R (R Z4199 u26 26) u90 90),Z579,Z579⟩,⟨(R (R Z1443 u76 76) u90 90),Z5247,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2477,Z6719,Z2477,Z2477⟩,⟨(R u63 Z3245 63),(R (R Z7541 u24 24) u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4418 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1606,(R (R (R Z5564 u26 26) u90 90) u103 103),Z1606,Z1606⟩,⟨(R Z2671 u36 36),Z6935,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3455,Z7786,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z4814 u26 26) u72 72) u90 90),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1989,Z6136,Z1989,Z1989⟩,⟨(R Z3012 u106 106),(R Z7189 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z354,(R Z4046 u72 72),Z354,Z354⟩,⟨(R Z1285 u90 90),(R Z5069 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u42 Z2254 42),Z6416,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3152 127),Z7387,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4257 u26 26) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1478,(R (R Z5335 u26 26) u90 90),Z1478,Z1478⟩,⟨(R u113 Z2533 113),(R Z6760 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3263 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4468,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5602,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),Z7026,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3500⟩⟩,⟨⟨⟨Z152,Z3810,Z152,Z152⟩,⟨Z1075,(R (R Z4917 u76 76) u112 112),Z1075,Z1075⟩,⟨(R Z2134 u106 106),(R Z6212 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3049 127),(R Z7236 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4102 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R (R Z5113 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2331,Z6536,Z2331,Z2331⟩,⟨Z3198,Z7485,Z3198,Z3198⟩⟩,⟨⟨Z688,Z4310,Z688,Z688⟩,⟨Z1504,(R (R (R Z5427 u26 26) u90 90) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2550 49),(R (R Z6801 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3317,Z7693,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4546,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5954,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2778 u38 38),(R (R Z7082 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R Z4698 u120 120),Z952,Z952⟩,⟨Z1871,Z6022,Z1871,Z1871⟩,⟨(R (R Z2882 u24 24) u40 40),Z7124,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z4967 u26 26) u76 76) u90 90),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u42 Z2155 42),Z6342,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3101,(R Z7289 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z519 15),(R Z4158 u103 103),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1412,(R (R Z5208 u26 26) u90 90),Z1412,Z1412⟩,⟨Z2384,Z6666,Z2384,Z2384⟩,⟨Z3223,(R (R Z7521 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨Z714,(R (R Z4404 u26 26) u90 90),Z714,Z714⟩,⟨(R Z1549 u90 90),(R (R Z5530 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2633 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3394,Z7755,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R Z4757 u72 72),Z985,Z985⟩,⟨(R u102 Z1959 102),Z6096,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2952 113),Z7166,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z292 102),(R Z3992 u72 72),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1181,(R (R Z5034 u76 76) u103 103),Z1181,Z1181⟩,⟨Z2236,(R (R Z6378 u24 24) u88 88),Z2236,Z2236⟩,⟨Z3120,Z7341,Z3120,Z3120⟩⟩,⟨⟨Z586,Z4206,Z586,Z586⟩,⟨Z1447,Z5267,Z1447,Z1447⟩,⟨(R u49 Z2512 49),Z6736,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3250 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4424,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z5574 u26 26) u90 90) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u100 Z2683 100),(R (R Z6950 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3462,Z7835,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1046,(R (R (R Z4821 u26 26) u72 72) u90 90),Z1046,Z1046⟩,⟨(R u42 Z2084 42),Z6162,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R (R Z7205 u24 24) u82 82) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4065 u26 26) u76 76) u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1343,Z5083,Z1343,Z1343⟩,⟨(R u100 Z2276 100),Z6454,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3163 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4262,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1482,(R (R Z5339 u26 26) u90 90),Z1482,Z1482⟩,⟨(R u113 Z2537 113),Z6767,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),Z7641,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4492,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5746,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R Z7043 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3517⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3817,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1083,(R (R (R Z4923 u26 26) u76 76) u90 90),Z1083,Z1083⟩,⟨(R u42 Z2139 42),(R Z6228 u82 82),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3057 127),(R Z7245 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4112 u76 76) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,Z5147,Z1376,Z1376⟩,⟨Z2344,Z6550,Z2344,Z2344⟩,⟨Z3203,(R (R Z7502 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z693,(R Z4340 u103 103),Z693,Z693⟩,⟨Z1514,(R Z5456 u103 103),Z1514,Z1514⟩,⟨(R u113 Z2570 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3321,Z7701,Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4636 u103 103) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5964 u82 82),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u102 Z2798 102),(R (R Z7086 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z965,(R Z4714 u112 112),Z965,Z965⟩,⟨(R Z1896 u38 38),Z6042,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2912,Z7133,Z2912,Z2912⟩⟩,⟨⟨Z249,Z3881,Z249,Z249⟩,⟨(R Z1150 u24 24),(R (R (R Z4974 u26 26) u76 76) u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u42 Z2159 42),(R (R Z6353 u24 24) u88 88),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3108,Z7296,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z550 79),(R Z4180 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1418 u26 26),(R (R (R Z5227 u26 26) u90 90) u103 103),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6676,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3227,(R (R Z7526 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨Z718,(R (R (R Z4408 u26 26) u90 90) u112 112),Z718,Z718⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5537 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,Z6897,Z2645,Z2645⟩,⟨Z3418,Z7759,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,(R Z4768 u72 72),Z1005,Z1005⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6108,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2958 113),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3998 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1259 u26 26),(R Z5050 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2241,(R (R Z6386 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3124,Z7349,Z3124,Z3124⟩⟩,⟨⟨Z590,Z4232,Z590,Z590⟩,⟨Z1464,(R Z5308 u112 112),Z1464,Z1464⟩,⟨(R u113 Z2525 113),Z6746,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),(R (R Z7558 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4448,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1654 u88 88),(R (R Z5579 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u100 Z2693 100),(R (R Z6956 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3467,Z7841,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1053,(R (R (R Z4825 u26 26) u72 72) u90 90),Z1053,Z1053⟩,⟨Z2099,(R Z6176 u82 82),Z2099,Z2099⟩,⟨(R u63 Z3023 63),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4070 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,(R (R Z5102 u26 26) u90 90),Z1350,Z1350⟩,⟨Z2303,Z6472,Z2303,Z2303⟩,⟨Z3175,(R (R Z7402 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),(R Z4282 u103 103),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1494,(R Z5404 u112 112),Z1494,Z1494⟩,⟨(R u49 Z2542 49),Z6776,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),Z7648,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4502 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5856,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2745 113),(R Z7052 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3829,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1093,(R (R Z4933 u76 76) u112 112),Z1093,Z1093⟩,⟨(R u42 Z2143 42),(R (R Z6240 u24 24) u88 88),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3071,(R Z7253 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u42 Z472 42),(R Z4120 u76 76),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1389,(R Z5183 u112 112),Z1389,Z1389⟩,⟨(R u42 Z2349 42),Z6568,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3211,(R (R Z7507 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z702,(R (R Z4369 u26 26) u90 90),Z702,Z702⟩,⟨Z1528,(R (R (R Z5513 u26 26) u90 90) u103 103),Z1528,Z1528⟩,⟨(R Z2593 u82 82),Z6835,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3328,Z7724,Z3328,Z3328⟩⟩,⟨⟨(R Z886 u26 26),(R Z4646 u103 103),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u100 Z1853 100),(R (R Z5976 u24 24) u88 88),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z2808 63),(R (R Z7091 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R Z4682 u120 120),Z922,Z922⟩,⟨(R u100 Z1858 100),Z5994,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u63 Z2826 63),Z7110,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3860,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1111,(R Z4941 u76 76),Z1111,Z1111⟩,⟨(R u42 Z2148 42),Z6280,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3087,(R Z7279 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4134 u26 26) u90 90),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1399,(R Z5190 u120 120),Z1399,Z1399⟩,⟨Z2358,Z6608,Z2358,Z2358⟩,⟨Z3216,(R (R Z7512 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨Z707,(R (R Z4378 u26 26) u90 90),Z707,Z707⟩,⟨Z1536,(R (R Z5520 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u49 Z2609 49),Z6847,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3359,Z7729,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z972,(R Z4728 u120 120),Z972,Z972⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6064,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2929 49),Z7158,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z3918 u26 26) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1168,(R Z4985 u76 76),Z1168,Z1168⟩,⟨Z2197,(R (R Z6359 u24 24) u88 88),Z2197,Z2197⟩,⟨Z3113,(R (R Z7314 u24 24) u88 88),Z3113,Z3113⟩⟩,⟨⟨(R Z562 u76 76),Z4196,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1438,(R (R Z5233 u26 26) u90 90),Z1438,Z1438⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6700,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z7534 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z723,(R (R Z4413 u26 26) u90 90),Z723,Z723⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5561 u26 26) u90 90) u103 103),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2660,Z6917,Z2660,Z2660⟩,⟨Z3439,Z7766,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3741,Z88,Z88⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4795 u72 72) u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1969 102),Z6122,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u42 Z2979 42),(R Z7185 u82 82),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4028 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1280,Z5062,Z1280,Z1280⟩,⟨Z2248,(R (R Z6396 u24 24) u88 88),Z2248,Z2248⟩,⟨(R u63 Z3137 63),Z7360,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4244 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,(R (R Z5329 u26 26) u90 90),Z1470,Z1470⟩,⟨(R u113 Z2530 113),(R Z6753 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),(R (R Z7563 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4460 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5584 u26 26) u90 90) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),Z6996,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3795,Z141,Z141⟩,⟨Z1071,(R (R (R Z4907 u26 26) u76 76) u90 90),Z1071,Z1071⟩,⟨(R Z2130 u106 106),(R Z6196 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3036 63),(R Z7233 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4092 u76 76) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1361,(R (R Z5110 u26 26) u90 90),Z1361,Z1361⟩,⟨Z2319,Z6512,Z2319,Z2319⟩,⟨Z3188,(R (R Z7409 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨Z676,(R Z4300 u112 112),Z676,Z676⟩,⟨Z1500,(R Z5414 u112 112),Z1500,Z1500⟩,⟨(R u49 Z2547 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3294 127),Z7682,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4534,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1799 100),(R (R Z5870 u112 112) u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2766,Z7067,Z2766,Z2766⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z949,Z4692,Z949,Z949⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6008,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2860,Z7117,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4950 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u42 Z2152 42),Z6312,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3096,(R Z7285 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z513 15),Z4140,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1403,(R Z5200 u103 103),Z1403,Z1403⟩,⟨(R u42 Z2367 42),Z6656,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3220,(R (R Z7518 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨Z711,(R (R Z4400 u26 26) u90 90),Z711,Z711⟩,⟨Z1546,(R (R Z5527 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u113 Z2623 113),Z6878,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3378,Z7737,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z979,(R (R (R Z4747 u72 72) u76 76) u112 112),Z979,Z979⟩,⟨(R u102 Z1956 102),Z6084,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2943 113),Z7162,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z283 102),(R Z3982 u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1177 u88 88),(R Z5010 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2219,(R (R Z6368 u24 24) u88 88),Z2219,Z2219⟩,⟨Z3117,(R (R Z7318 u24 24) u88 88),Z3117,Z3117⟩⟩,⟨⟨Z580,(R (R Z4200 u26 26) u90 90),Z580,Z580⟩,⟨(R (R Z1444 u76 76) u90 90),Z5263,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2478 u40 40),Z6729,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3247 63),(R (R Z7544 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4419 u26 26) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1628 u24 24),(R (R (R Z5565 u26 26) u90 90) u103 103),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2673 u36 36),(R (R Z6947 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3456,Z7793,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1023,(R (R (R Z4815 u26 26) u72 72) u90 90),Z1023,Z1023⟩,⟨(R Z2001 u40 40),Z6148,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3013 u90 90),(R Z7191 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z364,(R Z4050 u76 76),Z364,Z364⟩,⟨(R Z1286 u90 90),(R Z5070 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u42 Z2255 42),Z6432,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3153 127),Z7392,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4258 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1479,(R (R (R Z5336 u26 26) u90 90) u112 112),Z1479,Z1479⟩,⟨(R u113 Z2534 113),(R Z6761 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3264,Z7629,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z757 79),Z4470,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5739 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),Z7033,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3501⟩⟩,⟨⟨⟨Z158,Z3811,Z158,Z158⟩,⟨Z1076,(R (R Z4918 u76 76) u120 120),Z1076,Z1076⟩,⟨Z2135,(R Z6214 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3050 127),(R Z7238 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4104 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R (R Z5114 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2338,Z6538,Z2338,Z2338⟩,⟨Z3199,(R (R Z7490 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z689,(R (R Z4314 u26 26) u90 90),Z689,Z689⟩,⟨Z1508,(R (R (R Z5428 u26 26) u90 90) u120 120),Z1508,Z1508⟩,⟨(R u49 Z2551 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3318,Z7694,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4550,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1846 100),Z5956,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u102 Z2787 102),(R (R Z7083 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,(R Z4700 u120 120),Z960,Z960⟩,⟨Z1885,Z6026,Z1885,Z1885⟩,⟨(R (R Z2883 u24 24) u40 40),Z7126,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1129,(R (R (R Z4968 u26 26) u76 76) u90 90),Z1129,Z1129⟩,⟨(R u42 Z2156 42),Z6344,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3105,(R Z7290 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z524 15),Z4170,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1413,(R (R Z5222 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u102 Z2394 102),Z6668,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3224,(R (R Z7522 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨Z715,(R (R (R Z4405 u26 26) u90 90) u112 112),Z715,Z715⟩,⟨(R Z1551 u90 90),(R (R Z5531 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2634 113),Z6889,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3395,Z7756,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,(R (R Z4764 u72 72) u112 112),Z986,Z986⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6100,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2953 113),Z7167,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z293 102),(R (R (R Z3993 u26 26) u72 72) u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1235,(R (R Z5043 u76 76) u112 112),Z1235,Z1235⟩,⟨Z2237,(R (R Z6380 u24 24) u88 88),Z2237,Z2237⟩,⟨Z3121,Z7343,Z3121,Z3121⟩⟩,⟨⟨Z587,Z4208,Z587,Z587⟩,⟨Z1452,(R Z5299 u112 112),Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z6738,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4426,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1644,(R (R Z5576 u26 26) u90 90),Z1644,Z1644⟩,⟨(R u100 Z2687 100),(R (R Z6953 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3463,Z7836,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1048,(R (R (R (R Z4822 u26 26) u72 72) u90 90) u112 112),Z1048,Z1048⟩,⟨(R u42 Z2086 42),Z6166,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R (R Z7206 u24 24) u82 82) u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z4066 u26 26) u76 76) u90 90),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1344,(R Z5084 u112 112),Z1344,Z1344⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6456,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3164 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4264,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1483,Z5341,Z1483,Z1483⟩,⟨(R u113 Z2538 113),Z6768,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3268 63),Z7642,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4496,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1712,(R Z5748 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2739 113),(R Z7047 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3823,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1084,(R Z4924 u76 76),Z1084,Z1084⟩,⟨(R u42 Z2140 42),(R Z6230 u82 82),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3061 127),(R Z7246 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4114 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R (R Z5168 u103 103) u112 112),Z1382,Z1382⟩,⟨Z2345,Z6552,Z2345,Z2345⟩,⟨Z3208,(R (R Z7503 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z694,Z4348,Z694,Z694⟩,⟨Z1515,(R (R Z5484 u103 103) u112 112),Z1515,Z1515⟩,⟨(R u113 Z2572 113),Z6825,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3325,Z7703,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4638 u103 103) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5968,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u102 Z2799 102),(R (R Z7087 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z966,(R Z4716 u112 112),Z966,Z966⟩,⟨(R u102 Z1905 102),Z6044,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2917 49),Z7134,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z258,Z3884,Z258,Z258⟩,⟨(R Z1151 u24 24),(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2161 42),(R (R Z6354 u24 24) u88 88),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z3109,Z7305,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z551 79),Z4186,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1420 u26 26),(R (R Z5229 u26 26) u90 90),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6682,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3228,(R (R Z7527 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨Z719,(R (R (R Z4409 u26 26) u90 90) u120 120),Z719,Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5538 u26 26) u90 90) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,(R Z6901 u82 82),Z2647,Z2647⟩,⟨Z3432,Z7761,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1006,(R (R (R Z4770 u26 26) u72 72) u90 90),Z1006,Z1006⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6110,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2961,(R Z7176 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z305 15),(R Z4000 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1260 u26 26),(R (R Z5052 u76 76) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2242,(R (R Z6388 u24 24) u88 88),Z2242,Z2242⟩,⟨(R u63 Z3125 63),Z7350,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z591,Z4234,Z591,Z591⟩,⟨Z1465,(R Z5309 u112 112),Z1465,Z1465⟩,⟨(R u113 Z2526 113),Z6747,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),(R (R Z7559 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4450,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1655,(R (R Z5580 u26 26) u90 90),Z1655,Z1655⟩,⟨(R Z2695 u120 120),(R (R Z6957 u24 24) u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3488,Z7845,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1057,(R (R Z4855 u72 72) u112 112),Z1057,Z1057⟩,⟨Z2121,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2121,Z2121⟩,⟨(R u63 Z3024 63),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4072 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1351,(R (R Z5103 u26 26) u90 90),Z1351,Z1351⟩,⟨Z2304,Z6474,Z2304,Z2304⟩,⟨Z3177,(R (R Z7403 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),Z4290,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1495,Z5406,Z1495,Z1495⟩,⟨(R u49 Z2543 49),Z6777,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),Z7651,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4504 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,(R Z5858 u112 112),Z1765,Z1765⟩,⟨Z2750,(R (R Z7054 u24 24) u88 88),Z2750,Z2750⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3830,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1094,(R Z4935 u76 76),Z1094,Z1094⟩,⟨(R u42 Z2144 42),Z6248,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3079,(R Z7254 u82 82),Z3079,Z3079⟩⟩,⟨⟨(R Z480 u26 26),Z4122,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1390,Z5186,Z1390,Z1390⟩,⟨Z2351,Z6580,Z2351,Z2351⟩,⟨Z3212,(R (R Z7508 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨Z703,(R (R Z4372 u26 26) u90 90),Z703,Z703⟩,⟨Z1529,(R (R Z5515 u26 26) u90 90),Z1529,Z1529⟩,⟨Z2594,Z6836,Z2594,Z2594⟩,⟨Z3351,Z7725,Z3351,Z3351⟩⟩,⟨⟨Z887,(R Z4648 u103 103),Z887,Z887⟩,⟨(R u100 Z1854 100),Z5978,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2811 63),(R (R Z7092 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,(R Z4684 u120 120),Z940,Z940⟩,⟨(R u100 Z1859 100),Z5996,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u127 Z2847 127),Z7112,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1112,(R (R Z4944 u76 76) u103 103),Z1112,Z1112⟩,⟨(R u42 Z2149 42),Z6292,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3091,(R Z7282 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4135 u26 26) u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1400,(R (R Z5194 u26 26) u90 90),Z1400,Z1400⟩,⟨(R u42 Z2360 42),Z6612,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3217,(R (R Z7513 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨Z708,(R (R Z4379 u26 26) u90 90),Z708,Z708⟩,⟨Z1540,(R (R Z5521 u26 26) u90 90),Z1540,Z1540⟩,⟨(R u49 Z2610 49),Z6870,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,Z7730,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R (R Z4733 u72 72) u76 76),Z973,Z973⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6068,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2930 49),Z7159,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3950,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1171,(R (R Z4987 u76 76) u112 112),Z1171,Z1171⟩,⟨Z2203,(R (R Z6362 u24 24) u88 88),Z2203,Z2203⟩,⟨Z3114,(R (R Z7315 u24 24) u88 88),Z3114,Z3114⟩⟩,⟨⟨Z569,(R (R Z4197 u26 26) u90 90),Z569,Z569⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5234 u26 26) u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2475 u40 40),Z6710,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3238 63),(R (R Z7535 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4415 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R (R Z5562 u26 26) u90 90) u103 103) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,(R (R Z6918 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3451,Z7767,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1020 u82 82),(R (R (R Z4799 u26 26) u72 72) u90 90),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u102 Z1970 102),Z6130,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2992,(R Z7186 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4036 u72 72) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),(R Z5065 u103 103),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2249,(R (R Z6398 u24 24) u88 88),Z2249,Z2249⟩,⟨(R u63 Z3140 63),Z7361,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4250,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1471,(R (R (R Z5332 u26 26) u90 90) u103 103),Z1471,Z1471⟩,⟨(R u113 Z2531 113),(R Z6754 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4462,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5585 u26 26) u90 90) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2717 49),Z6997,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3496⟩⟩,⟨⟨⟨Z146,Z3797,Z146,Z146⟩,⟨Z1072,(R (R Z4913 u76 76) u103 103),Z1072,Z1072⟩,⟨(R Z2131 u106 106),(R Z6200 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3037 63),(R Z7234 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4098 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,(R (R (R Z5111 u26 26) u90 90) u112 112),Z1364,Z1364⟩,⟨Z2327,Z6520,Z2327,Z2327⟩,⟨Z3195,(R (R Z7410 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z679,(R Z4302 u120 120),Z679,Z679⟩,⟨Z1502,(R (R Z5419 u26 26) u90 90),Z1502,Z1502⟩,⟨(R u49 Z2548 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3297 127),Z7691,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z4538 u112 112),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨(R u100 Z1800 100),Z5915,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2768,(R (R Z7068 u24 24) u88 88),Z2768,Z2768⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,(R Z4694 u112 112),Z950,Z950⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6010,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2870,Z7118,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1126 u88 88),(R (R (R Z4952 u26 26) u76 76) u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u42 Z2153 42),Z6326,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3099,(R Z7286 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z517 15),Z4142,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1404,(R Z5204 u112 112),Z1404,Z1404⟩,⟨(R u102 Z2382 102),Z6658,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3221,(R (R Z7519 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨Z712,(R (R Z4401 u26 26) u90 90),Z712,Z712⟩,⟨(R Z1547 u90 90),(R (R (R Z5528 u26 26) u90 90) u112 112),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2624 113),Z6880,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3380,Z7743,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,(R Z4751 u72 72),Z980,Z980⟩,⟨(R u102 Z1957 102),Z6088,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2946 113),Z7163,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z290,(R Z3984 u72 72),Z290,Z290⟩,⟨(R Z1179 u88 88),(R Z5011 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2225,(R (R Z6370 u24 24) u88 88),Z2225,Z2225⟩,⟨Z3118,(R (R Z7319 u24 24) u88 88),Z3118,Z3118⟩⟩,⟨⟨Z581,Z4202,Z581,Z581⟩,⟨(R Z1445 u76 76),(R Z5264 u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R Z2479 u40 40),(R Z6731 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3248 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4420 u26 26) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1629,(R (R Z5572 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u100 Z2681 100),(R (R Z6948 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3458,Z7807,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1025,(R (R (R (R Z4818 u26 26) u72 72) u90 90) u103 103),Z1025,Z1025⟩,⟨(R Z2002 u40 40),Z6150,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R (R Z7203 u24 24) u82 82) u88 88),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4058 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1287,Z5072,Z1287,Z1287⟩,⟨(R u42 Z2258 42),Z6434,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3154 127),Z7393,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4259 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1480,(R (R (R Z5337 u26 26) u90 90) u120 120),Z1480,Z1480⟩,⟨(R u113 Z2535 113),(R Z6762 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3265 63),Z7638,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z758,(R Z4482 u103 103),Z758,Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5742,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3505⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3813,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1081,(R Z4920 u76 76),Z1081,Z1081⟩,⟨(R u42 Z2137 42),(R Z6216 u82 82),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3051 127),(R Z7243 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4106 u76 76) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1371,Z5143,Z1371,Z1371⟩,⟨Z2342,Z6540,Z2342,Z2342⟩,⟨Z3200,(R (R Z7491 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z690,(R (R Z4316 u26 26) u90 90),Z690,Z690⟩,⟨Z1509,(R (R Z5429 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u113 Z2568 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3319,Z7695,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4628 u103 103),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1847 100),Z5958,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u102 Z2789 102),(R (R Z7084 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,Z4708,Z961,Z961⟩,⟨Z1886,(R Z6036 u82 82),Z1886,Z1886⟩,⟨(R (R Z2884 u24 24) u40 40),Z7131,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1141,(R (R (R (R Z4971 u26 26) u76 76) u90 90) u103 103),Z1141,Z1141⟩,⟨(R u42 Z2157 42),Z6346,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z3106,(R Z7291 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z529 15),Z4172,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1414,(R (R Z5223 u26 26) u90 90),Z1414,Z1414⟩,⟨(R (R Z2397 u106 106) u112 112),Z6670,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3225,(R (R Z7523 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨Z716,(R (R (R Z4406 u26 26) u90 90) u112 112),Z716,Z716⟩,⟨(R Z1552 u90 90),(R (R (R Z5534 u26 26) u90 90) u103 103),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2635 113),Z6891,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3397,Z7757,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z990,(R (R Z4765 u72 72) u120 120),Z990,Z990⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6102 u82 82),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2955 113),Z7171,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z3994 u26 26) u72 72) u90 90),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1247,(R Z5045 u76 76),Z1247,Z1247⟩,⟨Z2238,(R (R Z6382 u24 24) u88 88),Z2238,Z2238⟩,⟨Z3122,Z7345,Z3122,Z3122⟩⟩,⟨⟨Z588,Z4210,Z588,Z588⟩,⟨Z1455,(R Z5303 u112 112),Z1455,Z1455⟩,⟨(R u49 Z2515 49),Z6742,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4440 u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1645,(R (R (R Z5577 u26 26) u90 90) u112 112),Z1645,Z1645⟩,⟨Z2688,(R (R Z6954 u24 24) u88 88),Z2688,Z2688⟩,⟨Z3464,Z7837,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1051,(R (R (R (R Z4823 u26 26) u72 72) u90 90) u120 120),Z1051,Z1051⟩,⟨(R u42 Z2089 42),Z6168,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3018,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z4067 u26 26) u76 76) u90 90),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1345,Z5087,Z1345,Z1345⟩,⟨Z2295,Z6460,Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4266,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,Z5352,Z1490,Z1490⟩,⟨(R u113 Z2540 113),Z6774,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),Z7646,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4498 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5751 u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2743 113),(R Z7048 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3826,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1085,(R Z4931 u76 76),Z1085,Z1085⟩,⟨(R u42 Z2141 42),(R Z6232 u82 82),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3062 127),(R Z7251 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,(R Z4116 u76 76),Z459,Z459⟩,⟨Z1387,(R (R Z5169 u103 103) u120 120),Z1387,Z1387⟩,⟨Z2347,Z6556,Z2347,Z2347⟩,⟨Z3209,(R (R Z7504 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z695,(R Z4356 u112 112),Z695,Z695⟩,⟨Z1516,(R (R Z5509 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u113 Z2573 113),Z6826,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3326,Z7719,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4640 u103 103) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5970,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2801 u120 120),(R (R Z7089 u24 24) u88 88),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,(R Z4720 u112 112),Z967,Z967⟩,⟨(R u102 Z1906 102),(R (R Z6046 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2921 49),Z7135,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z259,Z3885,Z259,Z259⟩,⟨(R Z1153 u24 24),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2162 42),(R (R Z6355 u24 24) u88 88),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3110,(R (R Z7308 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z555 79),Z4188,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1425,(R (R Z5230 u26 26) u90 90),Z1425,Z1425⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6684,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3229,(R (R Z7528 u24 24) u88 88),Z3229,Z3229⟩⟩,⟨⟨Z720,(R (R (R Z4410 u26 26) u90 90) u120 120),Z720,Z720⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5539 u26 26) u90 90) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2652,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2652,Z2652⟩,⟨Z3434,Z7762,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1016,(R Z4783 u72 72),Z1016,Z1016⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z6114 u24 24) u88 88),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2965,(R Z7177 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z308 15),(R Z4002 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1273,(R (R Z5053 u76 76) u112 112),Z1273,Z1273⟩,⟨(R u42 Z2243 42),(R (R Z6390 u24 24) u88 88),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3127 63),Z7351,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z618,Z4236,Z618,Z618⟩,⟨Z1466,(R (R Z5313 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u113 Z2527 113),(R Z6748 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),(R (R Z7560 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4452,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1656 u88 88),(R (R (R (R Z5581 u26 26) u90 90) u112 112) u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2700,(R (R Z6958 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3489,Z7848,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1063,(R (R (R Z4879 u72 72) u103 103) u112 112),Z1063,Z1063⟩,⟨Z2122,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2122,Z2122⟩,⟨(R u63 Z3025 63),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4074 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1355,(R (R Z5104 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2313,Z6476,Z2313,Z2313⟩,⟨Z3182,(R (R Z7406 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z660 79),Z4294,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1496,(R Z5408 u112 112),Z1496,Z1496⟩,⟨(R u49 Z2544 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),Z7673,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4510,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1782,(R Z5859 u112 112),Z1782,Z1782⟩,⟨Z2753,Z7056,Z2753,Z2753⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3831,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1095,(R Z4936 u76 76),Z1095,Z1095⟩,⟨(R u42 Z2145 42),Z6256,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3080,(R Z7255 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4124,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1392,(R (R Z5187 u112 112) u120 120),Z1392,Z1392⟩,⟨Z2352,Z6584,Z2352,Z2352⟩,⟨Z3213,(R (R Z7509 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨Z704,(R (R Z4374 u26 26) u90 90),Z704,Z704⟩,⟨Z1530,(R (R (R Z5517 u26 26) u90 90) u112 112),Z1530,Z1530⟩,⟨(R u49 Z2596 49),Z6837,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3352,Z7726,Z3352,Z3352⟩⟩,⟨⟨(R Z888 u26 26),Z4676,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5982,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u63 Z2814 63),(R (R Z7093 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31539 ok31539)
