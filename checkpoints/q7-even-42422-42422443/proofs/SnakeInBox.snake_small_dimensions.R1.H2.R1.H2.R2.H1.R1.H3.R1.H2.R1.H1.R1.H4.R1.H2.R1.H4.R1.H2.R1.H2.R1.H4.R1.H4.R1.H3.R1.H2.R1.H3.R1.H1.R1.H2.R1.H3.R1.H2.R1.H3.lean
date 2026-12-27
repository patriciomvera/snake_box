import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s39356 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 9002749775282748817420) (lf 57349)) (node (lf 1826959) (lf 123159128334414) (lf 1044942872669454404) (lf 1826959)) (node (lf 112713432342661) (lf 1008923976355463220) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 882796792805621798) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499207) (lf 3359067) (lf 801722102901522452) (lf 110510650499207)) (node (lf 102816082649227) (lf 918820090991149084) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535388921925) (lf 9150548943038434689100) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175112397) (lf 1004410481660166204) (lf 16175112397) (lf 16175112397))) (node (node (lf 9731956877) (lf 963877533110681628) (lf 7231970443788607258660) (lf 9731956877)) (node (lf 64325524299797) (lf 136347495268392) (lf 64325524299797) (lf 64325524299797)) (node (lf 5973368853) (lf 1004413776705437704) (lf 5973368853) (lf 5973368853)) (node (lf 7986667575) (lf 1044946177043005514) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959660571) (lf 98966986260532) (lf 846770193803214890) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 98964368425004) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 1004410478975811604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 7453223270889304653832) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335435) (lf 3424567) (lf 6936777489418304241676) (lf 1335435)) (node (lf 319523) (lf 15033983100) (lf 9002983994349209714758) (lf 319523)) (node (lf 118210990497927) (lf 864793391358541882) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 1044940128051331110) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3285391) (lf 7748515297854340235284) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 6715425576528734748700) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793849485) (lf 9150666037728258162766) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943791) (lf 891820484734795844) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 13423370280) (lf 909817290051633188) (lf 12013723795)) (node (lf 12148056213) (lf 1116991671687872552) (lf 12148056213) (lf 12148056213)) (node (lf 7852302357) (lf 1004384090159480844) (lf 7852302357) (lf 7852302357)) (node (lf 13872528070710259417176) (lf 1004423677276291154) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 51131384569877) (lf 918836589504331834) (lf 8560136024794692288562) (lf 51131384569877)) (node (lf 35738221912093) (lf 15034023980) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890977949) (lf 1044940126843371540) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034801) (lf 8560090965708674318344) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 990868890010124300) (lf 10000343173)) (node (lf 125355399856260) (lf 109960826814480) (lf 9002984000946279481426) (lf 125355399856260)) (node (lf 119310502109321) (lf 9150512907644345892928) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 945849386612178986) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787531) (lf 3441021) (lf 8117540251321749930004) (lf 112709673787531)) (node (lf 16107552912) (lf 918844285615964188) (lf 16107552912) (lf 16107552912)) (node (lf 131405532684431) (lf 136354475245688) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974505) (lf 1044942878508122180) (lf 1974505) (lf 1974505))) (node (node (lf 99516339626117) (lf 105564055535660) (lf 9003056033251550101540) (lf 99516339626117)) (node (lf 12282290327) (lf 131954818023464) (lf 12282290327) (lf 12282290327)) (node (lf 9076798002144061571222) (lf 1004411577950584844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812360920) (lf 1044956066809110620) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 103914386137229) (lf 981890282822516800) (lf 8117450201319434911804) (lf 103914386137229)) (node (lf 103916332548252) (lf 136347764326444) (lf 103916332548252) (lf 103916332548252)) (node (lf 1827023) (lf 882795693293994020) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 7969885227341442498568) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 8560027921910960783380) (lf 11208302727)) (node (lf 1035927981531652258) (lf 1008918476381323280) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291179273090748661770) (lf 123159665246294) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117024664621465800) (lf 1004410480989077554) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9731956875) (lf 123158389719056) (lf 7231889378995314442276) (lf 9731956875)) (node (lf 133603213631667) (lf 1008923974744850460) (lf 133603213631667) (lf 133603213631667)) (node (lf 6107619411) (lf 1004392885984198664) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 1044943978019749958) (lf 2007157) (lf 2007157))) (node (node (lf 1237129) (lf 109962841055278) (lf 7969876236634862157862) (lf 1237129)) (node (lf 1531963) (lf 136354475212840) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570696) (lf 1098955282677751820) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 114852675792889672658288700) (lf 8559919828922833928200) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778267) (lf 15034024131) (lf 8117513251714218213436) (lf 778267)) (node (lf 1441222253865320480) (lf 9150422829054728552500) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 106994141370981130044981282) (lf 990896932388569124) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 7231790286609372577804) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155655) (lf 3457325) (lf 747674509326467084) (lf 155655)) (node (lf 4362346513) (lf 123159664943190) (lf 8560235113882099269700) (lf 4362346513)) (node (lf 8412634141899923931268) (lf 1080987067951743028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 1004411579695415334) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490069641) (lf 3490139) (lf 9002812830075578630164) (lf 13490069641)) (node (lf 1053937981793255562) (lf 85770228793372) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 42336231399437) (lf 1117015866581385292) (lf 42336231399437) (lf 42336231399437)) (node (lf 16108044492) (lf 1004413780195098684) (lf 16108044492) (lf 16108044492))) (node (node (lf 10805715085) (lf 123158389817372) (lf 7969840206738331500580) (lf 10805715085)) (node (lf 12148170917) (lf 837765192095219752) (lf 12148170917) (lf 12148170917)) (node (lf 7852417093) (lf 972882532000006152) (lf 7852417093) (lf 7852417093)) (node (lf 16712130743) (lf 1099000918181838922) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361547) (lf 878307492667850806) (lf 9002857878166480322602) (lf 10537361547)) (node (lf 35738222026805) (lf 864793387331960876) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956382669815962) (lf 909808494965243924) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 9002749773083725561864) (lf 2056415) (lf 2056415)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 7453331359479384997900) (lf 7158066364012550996100)) (node (lf 1368227) (lf 702640709660016656) (lf 7969939306820854759498) (lf 1368227)) (node (lf 8486466157489772093634) (lf 1008919578711539770) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274535) (lf 1099000915765919782) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3482023) (lf 9002893894868871446548) (lf 1155085)) (node (lf 16040452267) (lf 7527082315773431414812) (lf 16040452267) (lf 16040452267)) (node (lf 13758931085) (lf 9150566962934502342742) (lf 13758931085) (lf 13758931085)) (node (lf 8855513644349823500462) (lf 1004413780731969604) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161436819) (lf 15033983016) (lf 972867685371740196) (lf 14161436819)) (node (lf 134702859460773) (lf 123157785034792) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151126) (lf 860278797688422412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 1098993770618060882) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127663780156267462668) (lf 981886984287633466) (lf 9002902918560800620594) (lf 85837127663780156267462668)) (node (lf 68723570810925) (lf 927853678659469356) (lf 68723570810925) (lf 68723570810925)) (node (lf 1008927827197264028) (lf 1098959680724262932) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 17249018081) (lf 7453331357280361742344) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 8117540246923703418892) (lf 11074117765)) (node (lf 30239724216359) (lf 9150395787665754980368) (lf 9003002018643323879512) (lf 30239724216359)) (node (lf 972888033719779464) (lf 1008926176184057920) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282160193960349040680) (lf 1004421475568648234) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 112710479126669) (lf 3383707) (lf 9003001981259928535060) (lf 112710479126669)) (node (lf 1466419) (lf 1117002669220626460) (lf 1466419) (lf 1466419)) (node (lf 1071978770998018190) (lf 115461539487826) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 1098986069003329604) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237139) (lf 112163272884268) (lf 9002776811174164250662) (lf 1237139)) (node (lf 9076653868811560468630) (lf 963882476215304232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901719) (lf 945860934504169484) (lf 8120901719) (lf 8120901719)) (node (lf 8389615675) (lf 1099000919389798492) (lf 8389615675) (lf 8389615675))) (node (node (lf 6936696433977169445004) (lf 1080969474624847936) (lf 7969885255928744820796) (lf 6936696433977169445004)) (node (lf 516155) (lf 900818893197967406) (lf 516155) (lf 516155)) (node (lf 1013431976714764448) (lf 1004411579561197604) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211529) (lf 1044909887320621064) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3244369) (lf 7231871355800711905300) (lf 11208417415)) (node (lf 22542605918217) (lf 1008923973939544080) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509478091) (lf 1117012567778066522) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255266859) (lf 122607492530226) (lf 8255266859) (lf 8255266859))) (node (node (lf 11745222795) (lf 89620666974236) (lf 8117333094534983532580) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 95660598984744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102158438020456222074355730) (lf 1004396184519131144) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389566517) (lf 1098987173548294214) (lf 8389566517) (lf 8389566517))) (node (node (lf 1319061) (lf 123156980588590) (lf 972868784883367974) (lf 1319061)) (node (lf 103916399648939) (lf 136347764326440) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961290) (lf 1004392886789505044) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056891) (lf 6567707497755597504520) (lf 1056891) (lf 1056891))) (node (node (lf 1319063) (lf 13423370364) (lf 9002983988851651575868) (lf 1319063)) (node (lf 1581217) (lf 864790092823658548) (lf 1581217) (lf 1581217)) (node (lf 1876163) (lf 1044925280483532836) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 8117234002149041668108) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 6936741460621285212172) (lf 1204357)) (node (lf 15100813469) (lf 123159933378650) (lf 9002983993249698086980) (lf 15100813469)) (node (lf 12027736550504854511682) (lf 1116991671956865076) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908965) (lf 945860936248999974) (lf 1908965) (lf 1908965))) (node (node (lf 5033271307) (lf 3162467) (lf 846758099175309332) (lf 5033271307)) (node (lf 24741897609229) (lf 927827290380140572) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132727140365) (lf 9150548944137946316878) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 972882535489667132) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422724115) (lf 107212853706780) (lf 7453367401470543560740) (lf 3422724115)) (node (lf 103915996995733) (lf 837768490630152232) (lf 103915996995733) (lf 103915996995733)) (node (lf 7852499033) (lf 1004423672310235144) (lf 7852499033) (lf 7852499033)) (node (lf 16577781943) (lf 127556167467088) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 981884785264377910) (lf 1044928579018293290) (lf 14698111123)) (node (lf 33539064504365) (lf 102262903357484) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241869853) (lf 945837291984273428) (lf 6241869853) (lf 6241869853)) (node (lf 2023615) (lf 7969741112153366380552) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 8117414146134136815628) (lf 2483101701)) (node (lf 29140078370853) (lf 1008892088101863440) (lf 9002983996548232970314) (lf 29140078370853)) (node (lf 8486466157489704943750) (lf 123158725656640) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 1004406082405629994) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143965709) (lf 3424633) (lf 945837291111841812) (lf 42333143965709)) (node (lf 131403384971407) (lf 6863008536317934354460) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523139655) (lf 123159664623702) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657386792662138960) (lf 945863680263340100) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3557007381) (lf 10939760680) (lf 7969939285930133831716) (lf 3557007381)) (node (lf 1499191) (lf 1080969471201902632) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 765688908842614796) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249018101) (lf 990910671653404760) (lf 17249018101) (lf 17249018101))) (node (node (lf 121506572230805) (lf 102265521143866) (lf 9002983983354093436978) (lf 121506572230805)) (node (lf 95509714816837451367415836) (lf 112158508154924) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123160135041180) (lf 860280998322323492) (lf 123160135041180) (lf 123160135041180)) (node (lf 17248821441) (lf 8560136001704948105224) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 6567779561946705330196) (lf 13221798021)) (node (lf 56628540203047) (lf 1008911879311458320) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044953874296242312) (lf 963882483865796684) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789404873) (lf 1098983323848310826) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918813498284261508) (lf 89619861667856) (lf 6936723459416915230756) (lf 918813498284261508)) (node (lf 92484965266054652776169490) (lf 1008918477186629660) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62127843434513) (lf 134153237332063) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662547) (lf 122608834707526) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159251) (lf 15033983020) (lf 846767994779959334) (lf 12282159251)) (node (lf 1581239) (lf 123159127375912) (lf 1581239) (lf 1581239)) (node (lf 15101272279) (lf 972854491702034444) (lf 15101272279) (lf 15101272279)) (node (lf 16846250203) (lf 5460866824533992112136) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117414155484147122316) (lf 107215269625920) (lf 7748542341442337062972) (lf 8117414155484147122316)) (node (lf 1564859) (lf 1008926174976098350) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 105014366961700) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 8560262102494514708488) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3162451) (lf 9002758786880050085908) (lf 1122313)) (node (lf 1400875) (lf 1080987065535823888) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 15034024060) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925323) (lf 1004421476105519154) (lf 1925323) (lf 1925323))) (node (node (lf 13892968591) (lf 819744752848519196) (lf 7231925407792333471780) (lf 13892968591)) (node (lf 33538661834789) (lf 105557411594280) (lf 33538661834789) (lf 33538661834789)) (node (lf 1089990970954113218) (lf 882810539452432392) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1117027414004498612) (lf 122609103142986) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1777813) (lf 107214061666350) (lf 8560262118987189125158) (lf 1777813)) (node (lf 138001394393259) (lf 109962840096812) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139091) (lf 1004396185324437524) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 7748299118475156291592) (lf 1007735) (lf 1007735))) (node (node (lf 1269911) (lf 123158993854540) (lf 7969885260326791331908) (lf 1269911)) (node (lf 614467) (lf 1117002670831239220) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1099000915631702052) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 6936714439023520940044) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3309875) (lf 7969759128750899150860) (lf 1204359)) (node (lf 12953329809) (lf 131956429316208) (lf 9002920943954426413126) (lf 12953329809)) (node (lf 118211393167559) (lf 1008923976489680950) (lf 118211393167559) (lf 118211393167559)) (node (lf 2007269) (lf 972868785353195558) (lf 2007269) (lf 2007269))) (node (node (lf 11476770955) (lf 3178857) (lf 8560136008302017871892) (lf 11476770955)) (node (lf 1351112876580225036) (lf 1116978477548273692) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 121509793849541) (lf 981897976786665550) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194343) (lf 1044940129527726140) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 107214597963816) (lf 8117450188125295378468) (lf 10134659219)) (node (lf 134702322573461) (lf 963869282075574312) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852466197) (lf 1098953083654496264) (lf 7852466197) (lf 7852466197)) (node (lf 66528306077785) (lf 972892974609006674) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8043618171440365453450) (lf 107214598537270) (lf 846774591849726002) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 112163608428588) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241755165) (lf 1004421474092253204) (lf 6241755165) (lf 6241755165)) (node (lf 2105473) (lf 7231889363602151653384) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 8560172032700990390284) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 123154966315024) (lf 1044953867785797712) (lf 88255274414891845003001860)) (node (lf 128107668906183) (lf 918839885421969472) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 891806191083634730) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 7969939277134040809492) (lf 81000833945388945089052676)) (node (lf 16174669969) (lf 900825489059872796) (lf 16174669969) (lf 16174669969)) (node (lf 100949364644900102929432590) (lf 1117015867520909402) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194345) (lf 1004421477313478724) (lf 16175194345) (lf 16175194345))) (node (node (lf 99516339626131) (lf 98960543219756) (lf 8560262117887677497380) (lf 99516339626131)) (node (lf 11437512784544503480342) (lf 113263120072744) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 118211661586583) (lf 882810539720867852) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956185305) (lf 1098997069152944216) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88521223348365) (lf 918841539252813888) (lf 7453367414664683094076) (lf 88521223348365)) (node (lf 864795044787683484) (lf 123159932780588) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 778319) (lf 1004400584444756004) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 7748515291257270468616) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3244363) (lf 738671708118220820) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 123158725263376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829979623499) (lf 963883583377424462) (lf 58829979623499) (lf 58829979623499)) (node (lf 9150666052579048063176) (lf 846774592856358962) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1171471) (lf 109960826740752) (lf 7969741127546529169444) (lf 1171471)) (node (lf 92487031319406406267060242) (lf 8043708243428550230044) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12396716465226540220432) (lf 666607518017028104) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16846315731) (lf 972886377539240006) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429905047) (lf 819750800632234030) (lf 9002857875967457067046) (lf 14429905047)) (node (lf 16711688373) (lf 123159932780584) (lf 16711688373) (lf 16711688373)) (node (lf 136904298930377) (lf 1044940126306500620) (lf 136904298930377) (lf 136904298930377)) (node (lf 70926889558077) (lf 6936606350433440595976) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 270351) (lf 117661167542358) (lf 990895278289190972) (lf 270351)) (node (lf 1441187619047702560) (lf 9150404814656219037748) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 942183) (lf 1004418176631062564) (lf 942183) (lf 942183)) (node (lf 3375377) (lf 6124985642184786214924) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1188972292462395396) (lf 3424599) (lf 9002776801278559600660) (lf 1188972292462395396)) (node (lf 90068884532267570048622626) (lf 810733698323644444) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8634004080183119200394) (lf 9150512914241415659596) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 1098983324385181746) (lf 16846250187) (lf 16846250187))) (node (node (lf 10035172900632860393480) (lf 878307490923020316) (lf 7969795170742057713700) (lf 10035172900632860393480)) (node (lf 64324987412517) (lf 117653515894824) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929206034056095482002) (lf 891787499385962504) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136355885383860) (lf 972888576562495562) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 1777801) (lf 123157383241780) (lf 9002812842170206535722) (lf 1777801)) (node (lf 138001260109979) (lf 864790088797028396) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139035) (lf 846758100181942292) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138689183988937637950) (lf 6272631650169745866760) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237135) (lf 112163273277516) (lf 7969903274725300846660) (lf 1237135)) (node (lf 1663171) (lf 918833288352202804) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1004400584578973734) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 7748371178268217606156) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3260715) (lf 6272640659568023879692) (lf 90117)) (node (lf 8191210140627507527822) (lf 1117005968225271886) (lf 1098986069003206724) (lf 8191210140627507527822)) (node (lf 125907571875973) (lf 9150548929844295155764) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 1004410480183771174) (lf 1876069) (lf 1876069))) (node (node (lf 13490004103) (lf 3391835) (lf 7748434233061047418900) (lf 13490004103)) (node (lf 129205167055019) (lf 123155771621404) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132727140427) (lf 963882478765523020) (lf 51132727140427) (lf 51132727140427)) (node (lf 131957100675276) (lf 1004411581171810364) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 9731956873) (lf 981874339434151964) (lf 7305757420083579682852) (lf 9731956873)) (node (lf 64324987297813) (lf 8321859624) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241804357) (lf 105012487913480) (lf 6241804357) (lf 6241804357)) (node (lf 16712130803) (lf 1044946171204460618) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107144219) (lf 107214464319540) (lf 7969840210036866383914) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 837769590141796396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191345281055680184474) (lf 891794096455729172) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 738665111048454152) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597579) (lf 3506487) (lf 9002812825677532119052) (lf 1597579)) (node (lf 352291) (lf 131954482577520) (lf 9003002008747719229510) (lf 352291)) (node (lf 127007083520135) (lf 123158725607482) (lf 127007083520135) (lf 127007083520135)) (node (lf 15369543845) (lf 1044957720237375526) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624369291) (lf 3375473) (lf 7969876226739257507860) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 6862999529118679597084) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980237) (lf 1080977168588996686) (lf 13758980237) (lf 13758980237)) (node (lf 16040911055) (lf 1004411581708681284) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 117660831105064) (lf 7969903257133114802212) (lf 14161207443)) (node (lf 16443154597) (lf 98964368425000) (lf 16443154597) (lf 16443154597)) (node (lf 1761367) (lf 860277698176778252) (lf 1761367) (lf 1761367)) (node (lf 13872528070710125199448) (lf 1044950569250971730) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 51131384569869) (lf 918841538850160698) (lf 9002857882564526833714) (lf 51131384569869)) (node (lf 68723839311917) (lf 131954818023468) (lf 68723839311917) (lf 68723839311917)) (node (lf 121510733389981) (lf 1044916484390510612) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658034753) (lf 9002812823478508863496) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 1044912086343876620) (lf 11074084997)) (node (lf 1026919682161262724) (lf 927820693310373904) (lf 8560280157574954451026) (lf 1026919682161262724)) (node (lf 128106595131529) (lf 927847084676726848) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642341) (lf 1004418177033715754) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112710479093899) (lf 3506557) (lf 8560262109091584475156) (lf 112710479093899)) (node (lf 131954281660560) (lf 963880281889751068) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998051014) (lf 105015306608690) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105585) (lf 1044942872669577284) (lf 2105585) (lf 2105585))) (node (node (lf 810733704834072708) (lf 107215269134380) (lf 6936741474914936373286) (lf 810733704834072708)) (node (lf 16577388711) (lf 136352864600104) (lf 16577388711) (lf 16577388711)) (node (lf 9076798002144061472918) (lf 909804096918732812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 1044957723861254236) (lf 2056315) (lf 2056315))) (node (node (lf 121506572181645) (lf 981891934036115520) (lf 8560172059089269456956) (lf 121506572181645)) (node (lf 105565801316508) (lf 6715425586424339398702) (lf 105565801316508) (lf 105565801316508)) (node (lf 141302345474265) (lf 1004410480049553444) (lf 141302345474265) (lf 141302345474265)) (node (lf 3318163) (lf 7969903241739952013320) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 9002749779680795328532) (lf 13355786375)) (node (lf 1035923583015338118) (lf 7896134284241535614992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233316286277107722) (lf 1117010368754810966) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621449416) (lf 891817741525762098) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9731956871) (lf 1080971122617221136) (lf 765702101975515172) (lf 9731956871)) (node (lf 133603213598867) (lf 1008926173768138780) (lf 133603213598867) (lf 133603213598867)) (node (lf 7718232147) (lf 860278797419986952) (lf 7718232147) (lf 7718232147)) (node (lf 8389599349) (lf 1044943972181205062) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563860617) (lf 109964250431534) (lf 8117450189224807006246) (lf 14563860617)) (node (lf 33539064487979) (lf 15033401384) (lf 33539064487979) (lf 33539064487979)) (node (lf 1794139) (lf 1099000914021089292) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227422780) (lf 9002641686692668473352) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 516111) (lf 131954818703472) (lf 9002956967253887303740) (lf 516111)) (node (lf 1581245) (lf 837768495059386420) (lf 1581245) (lf 1581245)) (node (lf 1892581) (lf 990882084351082532) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 666609716033650700) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 7969741114352389636108) (lf 77978150488493595035746308)) (node (lf 1319069) (lf 123159665205334) (lf 9002956971651933814852) (lf 1319069)) (node (lf 1026930679425286276) (lf 1117015864970772532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564549) (lf 909832139229970470) (lf 7852564549) (lf 7852564549))) (node (node (lf 900799099506311300) (lf 3539291) (lf 7231970434992514236436) (lf 900799099506311300)) (node (lf 1053944578863022218) (lf 810733698323677212) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458688525) (lf 123158993535052) (lf 51132458688525) (lf 51132458688525)) (node (lf 15705342156) (lf 122608163618876) (lf 15705342156) (lf 15705342156))) (node (node (lf 10805715081) (lf 1080953531236483100) (lf 8117414159328276348964) (lf 10805715081)) (node (lf 12148170901) (lf 864786790262095912) (lf 12148170901) (lf 12148170901)) (node (lf 5570600981) (lf 972852292678778888) (lf 5570600981) (lf 5570600981)) (node (lf 16577880279) (lf 122609640030288) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550643867) (lf 109963377926198) (lf 9002893906963499352106) (lf 12550643867)) (node (lf 35738222026797) (lf 109963645501484) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810525) (lf 1004413777510744084) (lf 1810525) (lf 1810525)) (node (lf 2056383) (lf 6272640657369000624136) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1089541) (lf 3506491) (lf 846753701128798220) (lf 1089541)) (node (lf 1400995) (lf 900805697044971536) (lf 8117513259410799607882) (lf 1400995)) (node (lf 7896134315035445444742) (lf 8043744288718243676218) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 860285396771553322) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888523) (lf 3506545) (lf 9002902902068126203924) (lf 24740957888523)) (node (lf 11745419407) (lf 1008905283046899740) (lf 11745419407) (lf 11745419407)) (node (lf 14832738445) (lf 981902374833176662) (lf 14832738445) (lf 14832738445)) (node (lf 1974385) (lf 107764957970500) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 131954482479144) (lf 990882084149657636) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 1080966172666970152) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215052822) (lf 747674510333100044) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130793) (lf 1098993765584724050) (lf 16712130793) (lf 16712130793))) (node (node (lf 85837127663781805736230924) (lf 981891933633462330) (lf 9002920932959310135346) (lf 85837127663781805736230924)) (node (lf 68723570810909) (lf 963882476215304236) (lf 68723570810909) (lf 68723570810909)) (node (lf 123160135155868) (lf 1099000914557960212) (lf 123160135155868) (lf 123160135155868)) (node (lf 17249018049) (lf 846751502105542664) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 8560280119092047478796) (lf 13221601413)) (node (lf 25841275035655) (lf 1008906381753237520) (lf 9003056061838852423768) (lf 25841275035655)) (node (lf 1044945627757707400) (lf 1117015865776078912) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282196222757368004648) (lf 990885382885965866) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 112710479093893) (lf 3408255) (lf 9003056024455457079316) (lf 112710479093893)) (node (lf 32439284441139) (lf 109961632776220) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 118760074371160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 1099000917779185732) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237127) (lf 117660831105068) (lf 9002812839971183280166) (lf 1237127)) (node (lf 12953510069) (lf 123158993141800) (lf 12953510069) (lf 12953510069)) (node (lf 189124053770326) (lf 945832893937762316) (lf 189124053770326) (lf 189124053770326)) (node (lf 8255135803) (lf 1099005865245966440) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117288054694580748428) (lf 1080971125838446656) (lf 8117459208518689669180) (lf 8117288054694580748428)) (node (lf 516151) (lf 9150395804158429397038) (lf 516151) (lf 516151)) (node (lf 9445746397716005191840) (lf 909832139095752740) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227913) (lf 1098953083654373384) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355901063) (lf 3260753) (lf 747678907372978196) (lf 13355901063)) (node (lf 57727112241189) (lf 9150548910053085855760) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813212455051) (lf 119860190216282) (lf 113813212455051) (lf 113813212455051)) (node (lf 7181262891) (lf 945860937054306354) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 89620667007004) (lf 8560054952304818077732) (lf 13892706443)) (node (lf 8929061900174174208146) (lf 98959536521256) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 133605361377491) (lf 860285394489851912) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320629) (lf 1098987168514957382) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14563942549) (lf 123158389964846) (lf 1044926379995037734) (lf 14563942549)) (node (lf 103916399648923) (lf 810743593928343596) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961242) (lf 860278798225293332) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 6936642379230459625480) (lf 1056887) (lf 1056887))) (node (node (lf 1319055) (lf 927853686511222860) (lf 8560280145480326545468) (lf 1319055)) (node (lf 2105537) (lf 963880283500363828) (lf 2105537) (lf 2105537)) (node (lf 1876131) (lf 1044957720103157796) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 8559955859918876213260) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 7231889365801174908940) (lf 1335429)) (node (lf 1319057) (lf 123159933640794) (lf 8560280149878373056580) (lf 1319057)) (node (lf 12027664488512300269574) (lf 1008911881861595190) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443580645) (lf 945847187588923430) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033517067) (lf 3195235) (lf 7748479269057321205780) (lf 5033517067)) (node (lf 33538124898317) (lf 963856087935975452) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132458639373) (lf 963883578277150798) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 1004421476776607804) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570207763) (lf 10939105320) (lf 882795692287361060) (lf 5570207763)) (node (lf 134702859460787) (lf 864790088797028392) (lf 134702859460787) (lf 134702859460787)) (node (lf 6241853461) (lf 1044940126038065160) (lf 6241853461) (lf 6241853461)) (node (lf 16577650871) (lf 127558314950736) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627467) (lf 123157517459510) (lf 8117540263416377835562) (lf 12550627467)) (node (lf 68723570860085) (lf 109964048203820) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605901) (lf 1004418175557320724) (lf 68725718605901) (lf 68725718605901)) (node (lf 1958111) (lf 8117315064743311228936) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 8560136003903971360780) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 79167790317584) (lf 9003002010946742485066) (lf 88253503491431971867082756)) (node (lf 119310502125765) (lf 109964048695360) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 882810541734133802) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217707533) (lf 3449251) (lf 990873288056635412) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 7084387479601361141788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806795) (lf 9150666042126304673878) (lf 61028331806795) (lf 61028331806795)) (node (lf 1657395039200723024) (lf 1004418178778546244) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10182836931262867980292) (lf 95668450738220) (lf 8117513238520078680100) (lf 10182836931262867980292)) (node (lf 30239992635415) (lf 1116998268757737512) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 860285394758287372) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238745) (lf 1004423677678944344) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 103914386186381) (lf 107214866972730) (lf 9003001997752602951730) (lf 103914386186381)) (node (lf 106115557187765) (lf 123159127375916) (lf 106115557187765) (lf 106115557187765)) (node (lf 1826911) (lf 765702102982148132) (lf 1826911) (lf 1826911)) (node (lf 1157561459784024256) (lf 9002857859474782650376) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 6936714443421567451156) (lf 7231862348606289805445)) (node (lf 56628540137479) (lf 918844284810657808) (lf 56628540137479) (lf 56628540137479)) (node (lf 1663051) (lf 981896882375311436) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 1098971775352168490) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 918820095555379338) (lf 837759150552727568) (lf 7453232293481722200100) (lf 918820095555379338)) (node (lf 92487031319406406334308386) (lf 8855355975473992138780) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62127843418129) (lf 860264503768612872) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443662515) (lf 945864779774967878) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642899) (lf 10939760684) (lf 7748479278952925855782) (lf 14429642899)) (node (lf 16711688375) (lf 123159664312360) (lf 16711688375) (lf 16711688375)) (node (lf 136903762043081) (lf 1004421473555382284) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846250171) (lf 6051162634893771505672) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615890572) (lf 112163609141324) (lf 8117477222917199183932) (lf 8117414157133615890572)) (node (lf 1564855) (lf 6863008549512073887796) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 122606553006116) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 8560280116893024223240) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061023700435124228) (lf 3227987) (lf 6936741465019331723284) (lf 9740061023700435124228)) (node (lf 32438747504683) (lf 1117015862554853392) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416439435) (lf 136352864632952) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925291) (lf 990896933328093234) (lf 1925291) (lf 1925291))) (node (node (lf 7600842263877932630150) (lf 837759151358033948) (lf 7305712384087305895972) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 13422133288) (lf 33538661834773) (lf 33538661834773)) (node (lf 981902380672499858) (lf 882780300131205128) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136355885498548) (lf 945866978798223434) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 1319049) (lf 837768497676632116) (lf 9002983976757023670310) (lf 1319049)) (node (lf 138001394393243) (lf 123156979630124) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439131) (lf 860285395295158292) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007711) (lf 8117233999950018412552) (lf 1007711) (lf 1007711))) (node (node (lf 1269903) (lf 123158994116684) (lf 8117459212916736180292) (lf 1269903)) (node (lf 680003) (lf 109963243388980) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 860280998456541222) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 7231862344203410636812) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3326259) (lf 8117333081340843999244) (lf 1335431)) (node (lf 15100813457) (lf 136354475565176) (lf 7969939304621831503942) (lf 15100813457)) (node (lf 127007486189767) (lf 1008926175512969270) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876165) (lf 1004421475300212774) (lf 1876165) (lf 1876165))) (node (node (lf 13624254603) (lf 3211625) (lf 9002857866071852417044) (lf 13624254603)) (node (lf 1351112876580175884) (lf 85770228826140) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 13758980293) (lf 1080987069696573518) (lf 13758980293) (lf 13758980293)) (node (lf 16175194319) (lf 1098981670956818492) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 102265520603176) (lf 8560172045895129923620) (lf 10403094675)) (node (lf 12685058213) (lf 981883680853491752) (lf 12685058213) (lf 12685058213)) (node (lf 7852499013) (lf 1099000913752653832) (lf 7852499013) (lf 7852499013)) (node (lf 113643749955258445950943320) (lf 1004421478253002834) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1286173) (lf 864793393975787578) (lf 7748479285549995622450) (lf 1286173)) (node (lf 35738221977645) (lf 113263120072748) (lf 35738221977645) (lf 35738221977645)) (node (lf 8389369885) (lf 990896931314827284) (lf 8389369885) (lf 8389369885)) (node (lf 8658067577) (lf 8560054936911655288840) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 9002893890470824935436) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 1080943082922639376) (lf 1098997064119550032) (lf 88255274414894044026257412)) (node (lf 119310502125705) (lf 7896134310629814681664) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 1004411579963850794) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 8117513229723985657876) (lf 81000834017446539126980612)) (node (lf 16174817425) (lf 7527136358968959959068) (lf 16174817425) (lf 16174817425)) (node (lf 131405532717255) (lf 123159933059162) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974511) (lf 990899682979577924) (lf 1974511) (lf 1974511))) (node (node (lf 10537312389) (lf 100060054863916) (lf 9002983975657512042532) (lf 10537312389)) (node (lf 12282388647) (lf 117661166649384) (lf 12282388647) (lf 12282388647)) (node (lf 135804116066455) (lf 882782499154460684) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249018089) (lf 1098997064119607384) (lf 17249018089) (lf 17249018089))) (node (node (lf 121506840682645) (lf 927847087293972544) (lf 882808886426894396) (lf 121506840682645)) (node (lf 105565801365684) (lf 131956428636204) (lf 105565801365684) (lf 105565801365684)) (node (lf 1843423) (lf 860290893927120932) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 7969876220142187741192) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3260747) (lf 7748371182666264117268) (lf 4765048839)) (node (lf 100617059360903) (lf 1080973871396290576) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829174300683) (lf 981897981886939214) (lf 58829174300683) (lf 58829174300683)) (node (lf 1117024664621465828) (lf 1004406082942500914) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3154255887) (lf 109962102702096) (lf 8117315080136474017828) (lf 3154255887)) (node (lf 102816619602099) (lf 1008919576698273820) (lf 102816619602099) (lf 102816619602099)) (node (lf 1513271052884099088) (lf 1004384089891045384) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846315699) (lf 1004421477447696454) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659209) (lf 837765199141748782) (lf 7453367402570055188518) (lf 10134659209)) (node (lf 2039989) (lf 1080983764853276712) (lf 2039989) (lf 2039989)) (node (lf 15101272265) (lf 1044912086343999500) (lf 15101272265) (lf 15101272265)) (node (lf 68727329235005) (lf 7231754255613330292744) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778273) (lf 119860190535770) (lf 1044938474622943292) (lf 778273)) (node (lf 1441222253865320508) (lf 7084387492795500675124) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 843843) (lf 972882533879054372) (lf 843843) (lf 843843)) (node (lf 3457297) (lf 6272559594774731063308) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188972292932182022) (lf 3490135) (lf 6936777493816350752788) (lf 1188972292932182022)) (node (lf 90068884478223274941366282) (lf 837755296490520604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058123378647646346) (lf 927853681746493516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250155) (lf 1099000916571226162) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389081661512728588) (lf 109962102800412) (lf 8117369123332002562084) (lf 10035389081661512728588)) (node (lf 64324987412501) (lf 119852807585832) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241853523) (lf 1004411577682149384) (lf 6241853523) (lf 6241853523)) (node (lf 2023543) (lf 1004421477716131914) (lf 2023543) (lf 2023543))) (node (node (lf 972865490509791368) (lf 123158390014004) (lf 7231970447087142141994) (lf 972865490509791368)) (node (lf 138001260044443) (lf 109963242799148) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407855819) (lf 1004406080929234964) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 6567779555349635563528) (lf 2105595) (lf 2105595))) (node (node (lf 1564823) (lf 963883583041880142) (lf 8117477227315245695044) (lf 1564823)) (node (lf 1728707) (lf 8043708256622689763380) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 860290894061338662) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 7969732107153134878732) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 6936723446222775697420) (lf 155653)) (node (lf 2214830097) (lf 113262784905294) (lf 7969939303522319876164) (lf 2214830097)) (node (lf 1026932878649893058) (lf 1008926175378751540) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852597349) (lf 891817740720455718) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731907717) (lf 3440987) (lf 7969795161945964691476) (lf 9731907717)) (node (lf 837765199679471754) (lf 1080949679992406044) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388921869) (lf 1008926176989364300) (lf 44535388921869) (lf 44535388921869)) (node (lf 16108044516) (lf 909832140706365500) (lf 16108044516) (lf 16108044516))) (node (node (lf 88520417976457) (lf 981891931620196380) (lf 7453331372673524531236) (lf 88520417976457)) (node (lf 11363716799950764670996) (lf 810743593928343592) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 7852499027) (lf 945830694914506760) (lf 7852499027) (lf 7852499027)) (node (lf 16712130791) (lf 1044957722653294666) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107389979) (lf 837769597188259894) (lf 8117414162626811232298) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 109963377033260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 1004411578487455764) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 7969732104954111623176) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335443) (lf 3359035) (lf 7231970430594467725324) (lf 1335443)) (node (lf 417827) (lf 136352529088632) (lf 990902974870585418) (lf 417827)) (node (lf 127008023109831) (lf 109963646042170) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 1098983323579875366) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3408241) (lf 8117450179329202356244) (lf 13624500363)) (node (lf 11745452199) (lf 7084360458003596869660) (lf 11745452199) (lf 11745452199)) (node (lf 14832738501) (lf 1117005965608026190) (lf 14832738501) (lf 14832738501)) (node (lf 16040911023) (lf 909834889686761540) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 119857706909736) (lf 8560199067492894195748) (lf 12013756563)) (node (lf 16443154581) (lf 109963377033256) (lf 16443154581) (lf 16443154581)) (node (lf 48934106587207) (lf 738667311078342668) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 1044957723190165586) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85837127663781805736280084) (lf 927843788759089210) (lf 7748515314347014651954) (lf 85837127663781805736280084)) (node (lf 68723839311901) (lf 136352864600108) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890863261) (lf 1044957719029415956) (lf 123709890863261) (lf 123709890863261)) (node (lf 8657969217) (lf 7231970428395444469768) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 8117513225325939146764) (lf 13221568645)) (node (lf 1026919682161262724) (lf 123154966347792) (lf 9003002015344788996178) (lf 1026919682161262724)) (node (lf 128107668906121) (lf 8043744292016778559552) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 972882534281707562) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 86321394720901) (lf 3539325) (lf 9002983966861419020308) (lf 86321394720901)) (node (lf 131954281660560) (lf 123158725361692) (lf 131954281660560) (lf 131954281660560)) (node (lf 999912930287337614) (lf 105015977697340) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 1044957722250641476) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 13423108140) (lf 7969759143044550311974) (lf 1237015)) (node (lf 16577388695) (lf 13422788648) (lf 16577388695) (lf 16577388695)) (node (lf 9076798001593970114710) (lf 1004413776973873164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615723) (lf 1098999268176199772) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719730837) (lf 123158188548160) (lf 9002893916859104002108) (lf 121508719730837)) (node (lf 1564735) (lf 6862999539014284247086) (lf 1564735) (lf 1564735)) (node (lf 123709890961569) (lf 891817740586237988) (lf 123709890961569) (lf 123709890961569)) (node (lf 3350935) (lf 9002920909869565952008) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3178833) (lf 6272640663966070390804) (lf 11208351879)) (node (lf 1035927981061849222) (lf 8043708236831480463376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 117661166960726) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 1004411580500721714) (lf 1925227) (lf 1925227))) (node (node (lf 11745239183) (lf 89619862355984) (lf 7748398213060121411620) (lf 11745239183)) (node (lf 6863008549520194945170) (lf 1080987066341130268) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7718264915) (lf 1004393985495842824) (lf 7718264915) (lf 7718264915)) (node (lf 68727597867061) (lf 1044957722384859206) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1777815) (lf 918841538044854318) (lf 9002893904764476096550) (lf 1777815)) (node (lf 94905178124558541550665754) (lf 1117024657037197352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 860277698713649172) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020088513050675216444) (lf 6051198663690790535176) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 86441664369572614215221262) (lf 136352865214584) (lf 8117540273311982485564) (lf 86441664369572614215221262)) (node (lf 12953559201) (lf 900825490670485556) (lf 12953559201) (lf 12953559201)) (node (lf 1925349) (lf 1004423674189283364) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 7748299120674179547148) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1106053) (lf 3408175) (lf 8560036924712169029644) (lf 1106053)) (node (lf 10805813393) (lf 1117010368419266646) (lf 8117540277710028996676) (lf 10805813393)) (node (lf 1026932878448541828) (lf 123157382922292) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564517) (lf 1004413778718703654) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 3318163) (lf 7305757411287486660628) (lf 1138699)) (node (lf 8633913991695749628042) (lf 864776894657429532) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132727140421) (lf 8043744299713359953998) (lf 51132727140421) (lf 51132727140421)) (node (lf 16107995340) (lf 945860937725395004) (lf 16107995340) (lf 16107995340))) (node (node (lf 720655664502898824) (lf 1116999920441557020) (lf 8560136017098110894116) (lf 720655664502898824)) (node (lf 16443154611) (lf 109962840096808) (lf 16443154611) (lf 16443154611)) (node (lf 7852417045) (lf 1004421473286946824) (lf 7852417045) (lf 7852417045)) (node (lf 16577880247) (lf 122610042732624) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698127515) (lf 109964250497078) (lf 8117459198623085019178) (lf 14698127515)) (node (lf 35738222026781) (lf 918836583665713196) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241869901) (lf 122605479264276) (lf 6241869901) (lf 6241869901)) (node (lf 2023663) (lf 6936723444023752441864) (lf 2023663) (lf 2023663)))) (node (node (node (lf 872488965) (lf 3277117) (lf 7748479264659274694668) (lf 872488965)) (node (lf 1466531) (lf 7526974222785304559632) (lf 9002956974950468698186) (lf 1466531)) (node (lf 8486430125394151096454) (lf 1008923976758116410) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 1004400584847409194) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143932939) (lf 3539313) (lf 7748542319452104507412) (lf 42333143932939)) (node (lf 16040452263) (lf 9150395794262824747036) (lf 16040452263) (lf 16040452263)) (node (lf 990904631520952460) (lf 1080987070233444438) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577380161132323209296) (lf 122608700489796) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1220629) (lf 136350381572136) (lf 1044925280483409956) (lf 1220629)) (node (lf 134702322458773) (lf 109964048203816) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 1004393985764278284) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130777) (lf 1099000918718709842) (lf 16712130777) (lf 16712130777))) (node (node (lf 86322065875085) (lf 123157785894970) (lf 1098976173398556722) (lf 86322065875085)) (node (lf 68723570745373) (lf 981896874993221676) (lf 68723570745373) (lf 68723570745373)) (node (lf 1008927827197264028) (lf 860278799299035172) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 17248952545) (lf 7969840191345168711688) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 9003001976861882023948) (lf 11074183301)) (node (lf 30239321546759) (lf 900822189719633936) (lf 9003056064037875679324) (lf 30239321546759)) (node (lf 8560262138234951729288) (lf 123158188228672) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196226605860028456) (lf 1004423674591936554) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 702640716170477700) (lf 3506559) (lf 6272640672762163413028) (lf 702640716170477700)) (node (lf 32439284424723) (lf 7600977378459460927516) (lf 32439284424723) (lf 32439284424723)) (node (lf 62127843434573) (lf 120959097626716) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577896691) (lf 909835982755938374) (lf 16577896691) (lf 16577896691))) (node (node (lf 1499287) (lf 119857706909740) (lf 7231970444888118886438) (lf 1499287)) (node (lf 1499317) (lf 1080976068271767592) (lf 1499317) (lf 1499317)) (node (lf 123709622509769) (lf 1004418175020449804) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846315739) (lf 1099005860212703327) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414157133615939732) (lf 1116999922857476160) (lf 8560181066288524214332) (lf 8117414157133615939732)) (node (lf 516143) (lf 918844286823923758) (lf 516143) (lf 516143)) (node (lf 1153045214564941984) (lf 909817291058266148) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293449) (lf 8117513223126915891208) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3293521) (lf 7748380189865518874644) (lf 13356032135)) (node (lf 57727112241161) (lf 963849493416689680) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314784459) (lf 131956429357168) (lf 129207314784459) (lf 129207314784459)) (node (lf 1958123) (lf 1004418177570586674) (lf 1958123) (lf 1958123))) (node (node (lf 11745222791) (lf 783715955829489692) (lf 9002776810074652622884) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 100059182366760) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410953375891) (lf 860290892048072712) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641205941) (lf 1099000917913403462) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1220745) (lf 1116988376039227438) (lf 8117513239619590307878) (lf 1220745)) (node (lf 138001394393267) (lf 819750793317302316) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357895706) (lf 1004393986301149204) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056879) (lf 7231790284410349322248) (lf 1056879) (lf 1056879))) (node (node (lf 1564833) (lf 963882483530252364) (lf 9003002003250161090620) (lf 1564833)) (node (lf 565315) (lf 123158725558324) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1098983323445657636) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 9002677717688710758412) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3227955) (lf 765688907835981836) (lf 1597573)) (node (lf 1581217) (lf 1117012567442522202) (lf 9003002007648207601732) (lf 1581217)) (node (lf 12027736546106338197510) (lf 918844287360794678) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241477) (lf 1004418176765280294) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 3260771) (lf 7969840197942238478356) (lf 9597722763)) (node (lf 33538124849165) (lf 123155771654172) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249052440094493458444) (lf 1008926177123582030) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7449731119) (lf 990896933999181884) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422773267) (lf 4496654376) (lf 7748515306650433257508) (lf 3422773267)) (node (lf 99517816152213) (lf 109963242799144) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852466245) (lf 1044909887320743944) (lf 7852466245) (lf 7852466245)) (node (lf 9150697582724241866934) (lf 134155384815696) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111115) (lf 123158390030390) (lf 8560280135584721895466) (lf 14698111115)) (node (lf 33539064438813) (lf 123158187737132) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718605853) (lf 972882532805312532) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 9002758780282980319240) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 9002857861673805905932) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 109960826781712) (lf 990907372917112912) (lf 88255274414894044227608610)) (node (lf 128106595147973) (lf 7896125303430559924288) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 882798991828877354) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3539321) (lf 1044916484390387732) (lf 42334217805837)) (node (lf 12953444497) (lf 900822190524940316) (lf 12953444497) (lf 12953444497)) (node (lf 61028197556295) (lf 1080981566635507798) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323209296) (lf 972885284470063172) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10537312403) (lf 95662008287276) (lf 9002956954059747770404) (lf 10537312403)) (node (lf 65424633258023) (lf 105561438289960) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 860290892316508172) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114409) (lf 1044953867785855064) (lf 16712114409) (lf 16712114409))) (node (node (lf 121506572230797) (lf 109964049014848) (lf 9003056040948131495986) (lf 121506572230797)) (node (lf 106115557187741) (lf 981902372551442476) (lf 106115557187741) (lf 106115557187741)) (node (lf 778331) (lf 1004396186398179364) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 7453367386077380771848) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3162443) (lf 7231862348601457147924) (lf 1105927)) (node (lf 88859811120685952419553314) (lf 927851484065415184) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 50033081294923) (lf 123158994157644) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835899593) (lf 1099000916034355242) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918820095354028164) (lf 864780748316999696) (lf 747687703466000420) (lf 918820095354028164)) (node (lf 92487031301390908245950482) (lf 9150503880653881835548) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1513271052884099148) (lf 630578720997998600) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 16577880275) (lf 1004418178912763974) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159239) (lf 13087244332) (lf 8117414160427787976742) (lf 12282159239)) (node (lf 2039991) (lf 1080981565829988392) (lf 2039991) (lf 2039991)) (node (lf 14564384969) (lf 990868890211549196) (lf 14564384969) (lf 14564384969)) (node (lf 16846119099) (lf 6124949611188743929864) (lf 16846119099) (lf 16846119099))) (node (node (lf 270363) (lf 112163609403468) (lf 8560199080687033729084) (lf 270363)) (node (lf 1564847) (lf 7084369478396991160372) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 945860936114782244) (lf 942181) (lf 942181)) (node (lf 3293453) (lf 9003001974662858768392) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188959098322862084) (lf 3342675) (lf 765693305882492948) (lf 1188959098322862084)) (node (lf 58827026571307) (lf 123154967003152) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634058124478226456770) (lf 7896134317226884448332) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 1004423675128807474) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 878304192388087836) (lf 801730898994544676) (lf 1187857)) (node (lf 64325524299827) (lf 112155286667304) (lf 64325524299827) (lf 64325524299827)) (node (lf 1089988771729391762) (lf 1004410478170505224) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1117027414004498612) (lf 1004418179181199434) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14563942537) (lf 109963243708468) (lf 8560280133385698639910) (lf 14563942537)) (node (lf 102816351084699) (lf 819754091852234796) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139083) (lf 1004400583371014164) (lf 138003542139083) (lf 138003542139083)) (node (lf 974943) (lf 8559955857719852957704) (lf 974943) (lf 974943))) (node (node (lf 1564827) (lf 1080976071694614604) (lf 9002902928456405270596) (lf 1564827)) (node (lf 1614019) (lf 1008918478797242420) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1004396186532397094) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 7453223273088327909388) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 8560054939110678544396) (lf 1597575)) (node (lf 15101075617) (lf 136354475827320) (lf 8117513257211776352326) (lf 15101075617)) (node (lf 113812943986823) (lf 900825491073138746) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876133) (lf 990896932522786854) (lf 1876133) (lf 1876133))) (node (node (lf 11476787339) (lf 3309929) (lf 7453367392674450538516) (lf 11476787339)) (node (lf 1433647) (lf 6641611578635998052380) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1117015866715603022) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194287) (lf 1099000917242314812) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 105564055535656) (lf 9002893903664964468772) (lf 12013707411)) (node (lf 12685058197) (lf 123157382332456) (lf 12685058197) (lf 12685058197)) (node (lf 6241689621) (lf 860268902083624972) (lf 6241689621) (lf 6241689621)) (node (lf 13872528070710259515480) (lf 990907379560972370) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 33537050976269) (lf 878307492936286266) (lf 7969840214434912895026) (lf 33537050976269)) (node (lf 35738221977629) (lf 117661166649388) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718491165) (lf 990873288258060308) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067569) (lf 9002776794681489833992) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 8560199054298754662412) (lf 4630814725)) (node (lf 98967120789636) (lf 1116971880478474256) (lf 1098999263142838352) (lf 98967120789636)) (node (lf 128106595147913) (lf 8043708263219759530048) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 122606955659306) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136196747268) (lf 3391869) (lf 8560235087493820203028) (lf 81000834017453136196747268)) (node (lf 12886327440) (lf 1008911880116764700) (lf 12886327440) (lf 12886327440)) (node (lf 113813078204559) (lf 1117024664016584816) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194345) (lf 990899676537126980) (lf 16175194345) (lf 16175194345))) (node (node (lf 12147990677) (lf 102265520603180) (lf 8560280132286187012132) (lf 12147990677)) (node (lf 12282388631) (lf 119860189937704) (lf 12282388631) (lf 12282388631)) (node (lf 9076798002144061571270) (lf 1004410478438940684) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249018073) (lf 1099000919121363032) (lf 17249018073) (lf 17249018073))) (node (node (lf 103914654638221) (lf 927848738507571264) (lf 7748515319844572790844) (lf 103914654638221)) (node (lf 864795044787683484) (lf 136354475212844) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1827035) (lf 1004406082002976804) (lf 1827035) (lf 1827035)) (node (lf 3227907) (lf 8117450172732132589576) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3293515) (lf 7969732111551181389844) (lf 9597689991)) (node (lf 127005338427527) (lf 1117002668415320080) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291233317385855918146) (lf 123159128375374) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1080992019110461640) (lf 882810542271004722) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5301739535) (lf 109964250185744) (lf 9002758795676143108132) (lf 5301739535)) (node (lf 133603213615283) (lf 9150512887853136592924) (lf 133603213615283) (lf 133603213615283)) (node (lf 1513271052884082704) (lf 860277697908342792) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16309182643) (lf 990900776048754758) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237141) (lf 864786796906020910) (lf 882796791798988838) (lf 1237141)) (node (lf 2040001) (lf 1117012562409111592) (lf 2040001) (lf 2040001)) (node (lf 16711950553) (lf 1044957718492545036) (lf 16711950553) (lf 16711950553)) (node (lf 14020102025499227619420) (lf 7453115184498247565320) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 221207) (lf 119860190797914) (lf 1098981670956695612) (lf 221207)) (node (lf 11806492703664705601568) (lf 900822192135553076) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 843811) (lf 972867685841567780) (lf 843811) (lf 843811)) (node (lf 3490065) (lf 6567707499954620760076) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1188972292932182020) (lf 3277145) (lf 7231925398996240449556) (lf 1188972292932182020)) (node (lf 90068884532266470469812234) (lf 864776894657396764) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058124478159274122) (lf 8043744298613848326220) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 882810542942093372) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389081661512728584) (lf 109964250284060) (lf 8560090981101837107236) (lf 10035389081661512728584)) (node (lf 33538661720085) (lf 15032746024) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973368901) (lf 909832137216704520) (lf 5973368901) (lf 5973368901)) (node (lf 8121147479) (lf 990902975072010314) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 1116991674574110772) (lf 7305757423382114566186) (lf 1269787)) (node (lf 7010609527555859234970) (lf 123157382332460) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855771) (lf 882810540257738772) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 6936714436824497684488) (lf 2105591) (lf 2105591))) (node (node (lf 1826967) (lf 981897981551394894) (lf 8560199085085080240196) (lf 1826967)) (node (lf 1613893) (lf 1008919578308886580) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1004406082137194534) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 8117306059743079727116) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 7231871351402665394188) (lf 90119)) (node (lf 4362346525) (lf 981902379597906006) (lf 8117513256112264724548) (lf 4362346525)) (node (lf 918844288368394372) (lf 9150566944242804670516) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047258181) (lf 891803992060379174) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004101) (lf 3473755) (lf 8560090972305744085012) (lf 13490004101)) (node (lf 1053944579064422562) (lf 1116978477548240924) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132458688581) (lf 1080987069562355788) (lf 51132458688581) (lf 51132458688581)) (node (lf 131957100675276) (lf 909830485197799484) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 9731940489) (lf 123156242333724) (lf 846766895268331556) (lf 9731940489)) (node (lf 12685058227) (lf 819750793317302312) (lf 12685058227) (lf 12685058227)) (node (lf 6241804309) (lf 1004418174752014344) (lf 6241804309) (lf 6241804309)) (node (lf 16712130775) (lf 1098989367538212938) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361555) (lf 864791194952532022) (lf 8560136020396645777450) (lf 10537361555)) (node (lf 1548349) (lf 123157516566572) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 909832138022010900) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 8117306057544056471560) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597587) (lf 3391803) (lf 7305757406889440149516) (lf 1597587)) (node (lf 1351843) (lf 702640709391581200) (lf 1044946171204337738) (lf 1351843)) (node (lf 118211393151111) (lf 918836586887086138) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274567) (lf 1098969576328912934) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 8560172037099036901396) (lf 7453250302387237781643)) (node (lf 11745452175) (lf 900818891990007836) (lf 11745452175) (lf 11745452175)) (node (lf 121509793800333) (lf 1008926177660452950) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040714415) (lf 909834883244310596) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 15033720872) (lf 9002920925262728740900) (lf 14161240211)) (node (lf 103915996881045) (lf 109963645501480) (lf 103915996881045) (lf 103915996881045)) (node (lf 103366625961301253300994070) (lf 1004392886252634124) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130805) (lf 1098993765584617535) (lf 16712130805) (lf 16712130805))) (node (node (lf 85837127663781805736280076) (lf 927848738104918074) (lf 9002893911361545863218) (lf 85837127663781805736280076)) (node (lf 33538661785629) (lf 13422788652) (lf 33538661785629) (lf 33538661785629)) (node (lf 123160135155916) (lf 1098983322371915796) (lf 123160135155916) (lf 123160135155916)) (node (lf 17249018097) (lf 7305757404690416893960) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 9002956940865608237068) (lf 10000375941)) (node (lf 1368103) (lf 1008905282241593360) (lf 9003056058540317540434) (lf 1368103)) (node (lf 1044953874296258756) (lf 1008923977160769600) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282196226605860044900) (lf 972870984376451114) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 112709673787525) (lf 3359103) (lf 8560280123490093989908) (lf 112709673787525)) (node (lf 16107700368) (lf 1080973872201596956) (lf 16107700368) (lf 16107700368)) (node (lf 1071978770998050958) (lf 107764958093380) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 1098986074036666436) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838921751) (lf 13423370284) (lf 8560054953404329705510) (lf 5838921751)) (node (lf 100617327796375) (lf 927853678659469352) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 122604942393356) (lf 1777753) (lf 1777753)) (node (lf 8389615707) (lf 1098999263142862940) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730829) (lf 123158390112320) (lf 7453376421863937851452) (lf 121508719730829)) (node (lf 532543) (lf 7084360467899201519662) (lf 532543) (lf 532543)) (node (lf 1153045214564942040) (lf 891802892548751396) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178761) (lf 972852292208951304) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 6936723450620822208532) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 1008919575892967440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 123159933681754) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960491) (lf 1004413779524010034) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892722831) (lf 107212048400400) (lf 7969759141945038684196) (lf 13892722831)) (node (lf 8929061901273753084066) (lf 123155772309532) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 63228026216531) (lf 860280996443275272) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121131061) (lf 1098987168514752575) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805747849) (lf 981880387217866798) (lf 909818389563260966) (lf 10805747849)) (node (lf 94905178124558541550600218) (lf 131949717749800) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626072694859) (lf 738671709124853780) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025498824769596) (lf 6272559592575707807752) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319067) (lf 13423108220) (lf 8560262131081817030716) (lf 1319067)) (node (lf 17248559293) (lf 9150449850652492824628) (lf 17248559293) (lf 17248559293)) (node (lf 1990885) (lf 1044940127917113380) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 7969660049559096819724) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3440943) (lf 9002758782482003574796) (lf 1138821)) (node (lf 12953329821) (lf 117660831416406) (lf 8560262135479863541828) (lf 12953329821)) (node (lf 1630279) (lf 9150666023434607001652) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 105014501179430) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3514795) (lf 7453331363877431509012) (lf 2885787659)) (node (lf 33538124898341) (lf 109961632120860) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388872717) (lf 1008923978100293710) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1004418178241675324) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 89620667662364) (lf 9002857874867945439268) (lf 1204243)) (node (lf 103915996995749) (lf 1116988373152940072) (lf 103915996995749) (lf 103915996995749)) (node (lf 6241853509) (lf 990866691188293640) (lf 6241853509) (lf 6241853509)) (node (lf 16577781975) (lf 122610311200848) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 918841538581725238) (lf 990885382684540970) (lf 12550627475)) (node (lf 68723839311931) (lf 123157785034796) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369947) (lf 945860935041040404) (lf 8389369947) (lf 8389369947)) (node (lf 2023647) (lf 747672310303211528) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 7969840193544191967244) (lf 1409359877)) (node (lf 1351717) (lf 8043483056850111528976) (lf 8117540281008563880010) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1008926175781404730) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 860290894329774122) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957921293) (lf 3252619) (lf 9002920916466635718676) (lf 24740957921293)) (node (lf 16040452239) (lf 810733703155580956) (lf 16040452239) (lf 16040452239)) (node (lf 1695823) (lf 1117015867252473942) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 945863686705791044) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1946329107) (lf 136347495456808) (lf 1098968476817162276) (lf 1946329107)) (node (lf 9002857884217955877012) (lf 123158187737128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 860280996711710732) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956283609) (lf 990910678095855704) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 103914386186389) (lf 123158390063162) (lf 9002956961756329164850) (lf 103914386186389)) (node (lf 95507501207548606221221916) (lf 123158993141804) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 121510666272924) (lf 1004393987374891044) (lf 121510666272924) (lf 121510666272924)) (node (lf 17248952513) (lf 8117414143935113560072) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 6125057704176870785044) (lf 13221666949)) (node (lf 30239724199943) (lf 900825488254566416) (lf 30239724199943) (lf 30239724199943)) (node (lf 1044953874296258696) (lf 927853686846767180) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136905372803303) (lf 1044940128319766570) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7526974222789667537028) (lf 734172510832263184) (lf 6567788577942053109796) (lf 7526974222789667537028)) (node (lf 63225878470707) (lf 7896125283639350624284) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523155985) (lf 127556167467103) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846332147) (lf 1004413780866187334) (lf 16846332147) (lf 16846332147))) (node (node (lf 1761431) (lf 15033720876) (lf 7305757421183091310630) (lf 1761431)) (node (lf 16711606453) (lf 1117004865827602472) (lf 16711606453) (lf 16711606453)) (node (lf 136904298930391) (lf 972882532268441612) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846315707) (lf 1099005867393450088) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117414157133615939724) (lf 105564056027200) (lf 909830484191166524) (lf 8117414157133615939724)) (node (lf 1581247) (lf 1008923975952810030) (lf 1581247) (lf 1581247)) (node (lf 1153045214564909216) (lf 1004413778584485924) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326217) (lf 9002956938666584981512) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7305658333200028598407) (lf 3342673) (lf 7969741118750436147220) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 1008926172962832400) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410282221707) (lf 136354475868280) (lf 120410282221707) (lf 120410282221707)) (node (lf 2056427) (lf 972882534818578482) (lf 2056427) (lf 2056427))) (node (node (lf 13892706439) (lf 810737553593761820) (lf 6936777502612443775012) (lf 13892706439)) (node (lf 1482805) (lf 102258474057768) (lf 1482805) (lf 1482805)) (node (lf 133605361344659) (lf 1004406080123928584) (lf 133605361344659) (lf 133605361344659)) (node (lf 136355885498596) (lf 111063492853834) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14563844233) (lf 95668451377198) (lf 9002956955159259398182) (lf 14563844233)) (node (lf 103916399583387) (lf 837765192095219756) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 860280997248581652) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056863) (lf 666607517010395144) (lf 1056863) (lf 1056863))) (node (node (lf 1826977) (lf 981896882039767116) (lf 9003056046445689634876) (lf 1826977)) (node (lf 581699) (lf 1080973873812209716) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1098968476817285156) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 6125057699778824273932) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 7748398199865981878284) (lf 1138823)) (node (lf 1843361) (lf 119859854671962) (lf 9003056050843736145988) (lf 1843361)) (node (lf 12027736550504384708614) (lf 123158725574710) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241445) (lf 972882534013272102) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403029131) (lf 3342691) (lf 8117414150532183326740) (lf 10403029131)) (node (lf 1351112876580225060) (lf 1080949679992438812) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 12249052438445024641036) (lf 9150566958536455831630) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194347) (lf 1004423675799896124) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570453523) (lf 95668450738216) (lf 7969876235535350530084) (lf 5570453523)) (node (lf 134702322573477) (lf 927840484519739432) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973254165) (lf 1044957718224109576) (lf 5973254165) (lf 5973254165)) (node (lf 2039929) (lf 972892981051457618) (lf 2039929) (lf 2039929))) (node (node (lf 14698373275) (lf 100066497888310) (lf 7231970451485188653106) (lf 14698373275)) (node (lf 68723570860077) (lf 105561438289964) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389369933) (lf 972858889748545556) (lf 8389369933) (lf 8389369933)) (node (lf 9445859000902036996286) (lf 6936741458422261956616) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 7748515293456293724172) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 918813493921382416) (lf 1098993765584617552) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 1008918479602548800) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 1004410480452206634) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 1098959680724140052) (lf 80999653353768227677749252)) (node (lf 16174817455) (lf 837755300919853084) (lf 16174817455) (lf 16174817455)) (node (lf 100949364644900102929465358) (lf 1080987070501879898) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657395039200673872) (lf 972885278027612228) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 12147925139) (lf 98966985670700) (lf 8117540260117842952228) (lf 12147925139)) (node (lf 11437512784544503578646) (lf 112163608428584) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116164807) (lf 1004406080392364044) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712114393) (lf 1044957723592818776) (lf 16712114393) (lf 16712114393))) (node (node (lf 121508719730843) (lf 109964250579008) (lf 7305793462074738245692) (lf 121508719730843)) (node (lf 103916399665309) (lf 123159664312364) (lf 103916399665309) (lf 103916399665309)) (node (lf 778327) (lf 860285396368900132) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 882780299124572168) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3195211) (lf 7305649324896429572116) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 981894679593959440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829174317131) (lf 112163608821836) (lf 58829174317131) (lf 58829174317131)) (node (lf 136905372803273) (lf 860290894866645042) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918820095555379332) (lf 878307490117713936) (lf 7748380198661611896868) (lf 918820095555379332)) (node (lf 92487031319405306755432466) (lf 7896134290838605381660) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1513254010252525584) (lf 1004379691844468744) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16577880243) (lf 972886383981690950) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 810743601377476654) (lf 8560136018197622521894) (lf 14429642887)) (node (lf 1581237) (lf 1117010363385823272) (lf 1581237) (lf 1581237)) (node (lf 16711885015) (lf 1004423672578670604) (lf 16711885015) (lf 16711885015)) (node (lf 1130536563082215610) (lf 6272523563778688778248) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 270359) (lf 113263121031246) (lf 972880879511273532) (lf 270359)) (node (lf 1581121) (lf 900819993112264756) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 945846088077295652) (lf 876647) (lf 876647)) (node (lf 3326221) (lf 9003056017858387312648) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740061023700435124228) (lf 3408215) (lf 8560054943508725055508) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 85764860084252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 1008919579919499340) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943787) (lf 1044940128856637490) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 864780749122306076) (lf 7748434241857140441124) (lf 44531361882121)) (node (lf 29140480991253) (lf 113254932512808) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089990970752647314) (lf 891817738707189768) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 134706416615604) (lf 972888583004946506) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1777825) (lf 109964250480692) (lf 9003056034351061729318) (lf 1777825)) (node (lf 138001260109995) (lf 837768490630152236) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733373595) (lf 860290892853379092) (lf 121510733373595) (lf 121510733373595)) (node (lf 909407) (lf 9002677715489687502856) (lf 909407) (lf 909407))) (node (node (lf 1826971) (lf 1117004870861127756) (lf 7748542345840383574084) (lf 1826971)) (node (lf 1630403) (lf 9150503893848021368884) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 860285396503117862) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 738667310071709708) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 9002776796880513089548) (lf 1204363)) (node (lf 303139) (lf 15033720956) (lf 9002956972751445442630) (lf 303139)) (node (lf 127008023060679) (lf 7527136375461634375738) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 1004423674323501094) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3342697) (lf 882786896194338836) (lf 13624270987)) (node (lf 25841409253391) (lf 6862972507520915324956) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738507) (lf 123159127752782) (lf 14832738507) (lf 14832738507)) (node (lf 16040943823) (lf 891820491177246788) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 13423108136) (lf 9002902910864219226148) (lf 14161191059)) (node (lf 16443220149) (lf 1080962874132037672) (lf 16443220149) (lf 16443220149)) (node (lf 7852498965) (lf 666609717040283660) (lf 7852498965) (lf 7852498965)) (node (lf 13872496543863466164312) (lf 990907373118521426) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 51129237020685) (lf 109964250529850) (lf 8117414167024857743410) (lf 51129237020685)) (node (lf 68723839311925) (lf 119860189937708) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890977997) (lf 1004423673115541524) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658067521) (lf 7231925392399170682888) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9002920912068589207564) (lf 9463472261)) (node (lf 125356406513826) (lf 810727101253910544) (lf 8117540285406610391122) (lf 125356406513826)) (node (lf 128107668906181) (lf 1008919579114192960) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 945860936517435434) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720907) (lf 3416479) (lf 9002956945263654748180) (lf 86321394720907)) (node (lf 16107700398) (lf 864776898684125212) (lf 16107700398) (lf 16107700398)) (node (lf 131405532717199) (lf 131956428734576) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248952553) (lf 1004423676336767044) (lf 17248952553) (lf 17248952553))) (node (node (lf 12147925125) (lf 102259078152236) (lf 9003001990056021557284) (lf 12147925125)) (node (lf 16577388723) (lf 15034023976) (lf 16577388723) (lf 16577388723)) (node (lf 8191327264458147414166) (lf 891789698409218060) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712016089) (lf 1044956072647655516) (lf 16712016089) (lf 16712016089))) (node (node (lf 121506840682637) (lf 963877535526600768) (lf 7969876248729490063420) (lf 121506840682637)) (node (lf 105565801365660) (lf 15033401388) (lf 105565801365660) (lf 105565801365660)) (node (lf 1827031) (lf 882810541331480612) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 9002893888271801679880) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 8117306064141126238228) (lf 10134560903)) (node (lf 819750800901554310) (lf 109960827469840) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 981902379933450326) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 882803389875388466) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5301985295) (lf 123156242235408) (lf 6936741473815424745508) (lf 5301985295)) (node (lf 102816619585683) (lf 8043744272225569259548) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728595) (lf 738665112055087112) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1004423676470984774) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14563860629) (lf 878307492130979886) (lf 7748515307749944885286) (lf 14563860629)) (node (lf 136352328237236) (lf 131956428636200) (lf 136352328237236) (lf 136352328237236)) (node (lf 16711885001) (lf 1098983321835044876) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025499227619388) (lf 8117197971152999383048) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 221199) (lf 15034024099) (lf 7969939299124273365052) (lf 221199)) (node (lf 11806492703664705601568) (lf 7527109350565335220276) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942187) (lf 1004421475165995044) (lf 942187) (lf 942187)) (node (lf 3522833) (lf 6936642381429482881036) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9731907719) (lf 3293529) (lf 7305712375291212873748) (lf 9731907719)) (node (lf 90068884532267569981440010) (lf 109961632088092) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 1008923977966075980) (lf 1679437) (lf 1679437)) (node (lf 16175161549) (lf 882808887433527356) (lf 16175161549) (lf 16175161549))) (node (node (lf 79724190736521) (lf 927831143905607708) (lf 9002812838871671652388) (lf 79724190736521)) (node (lf 64325524299813) (lf 131948911886376) (lf 64325524299813) (lf 64325524299813)) (node (lf 7852466259) (lf 909801897895477256) (lf 7852466259) (lf 7852466259)) (node (lf 8121147447) (lf 1004423676739420234) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378251) (lf 1116999922052169780) (lf 7453331375972059414570) (lf 1946378251)) (node (lf 9224227824150620029098) (lf 1116991671687872556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407790235) (lf 882786897200971796) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105583) (lf 7231862342004387381256) (lf 2105583) (lf 2105583))) (node (node (lf 1564815) (lf 123159128072270) (lf 9002920942854914785348) (lf 1564815)) (node (lf 11953940561512599404548) (lf 9150512901047276126260) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1597603) (lf 882810541465698342) (lf 1597603) (lf 1597603)) (node (lf 3162411) (lf 8560027917512914272268) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p39356 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172a935c69b24d516262de85888b0b16f42c245838b7a160a2c3c5bd0b0d497e1fc925e8b9316ec2e445c78b76171a2e6c5bb0b994e161fb9384a6c315549b053578c3a4b429a5c3fb26954cc611593308bff17fc9ab52ff8c424bfa121c22704854a7e2df929ea59708b49655393809e49da131c63d04c54e46411887b911e21ea410c8b310414e3e3aa8c06a71b156c605538b831607229c4c16d02e211428b7c3a316fd41b6836916ea70f0a9c04e8288902f186c40b538580da18f4218538381da03a40145381802a17a4120537f8be20074971537da6fa13fc28c851521414df69be850d0a12428a9bed0b90a42481227ac3fb09e941be9be91610a4241ba9bec5190a2a41a2836d37d20da14848af537d8a1a14248345361829e4d829bdc2270c6649f40068264a6f3081c1c6818103494dde2869206a6eb14842869208a6e7065407082028fd320f43f45371830a1d2c270856aa68b4d1488a90550a0e44629b7c54916a5102e022840aa6db16fc2dd8560a6d718cc32f46978d321a5c30048b1916622c29b4c6330cb54d9e1528286a633188c98c5365a1524844280920aa6c7432490a850b248913d636e84f4a6c316fc387841f0a8545be838916f0a1645929afcdab1e5a142c765535da136478c28591c489eb04a427a535ba05a3f7c2859024a6b3011c94c53578be2007413252a380964a8a1c0c3d107011036028840ca6ab047c27b5353a6924d329a8d3510a0613ec88b5351a262143c88a534f85da00a4140819307054d360308264a69716f42df84f0a69318ec31b879685ab089416a534787f6047c27a5345a68a416c281905ea68b14742859132a6870fec27a53418c3a090299fc62700b24cf6325933b80f24ce644e87cd911a1f3299bc3f7087218c42165335a3ea47fc2589202a51308a4319826090174a24405438387a20e0a999c18b039d4cc633e80a505151f463e8932aa65f181c32542778446023c13b532d8d4a1a84300532b8446023c13e45cf8f5a173a994ca53158202bc5cc47d18ffe1f42993c79d0ec14c960a78540a6470f4436786d3070949e61f8866b24f24c7a990c1e703e205ea98fc223012609f2122c2270489211644688448487188c0288242a63b188437847e1911a1f8211ec049047909160248244a637186437847e3905e1f8a98cc05104813f5610887890ef616942e64fbd9f9a3f542848fbca62f4c5c28f85071f9d4c5e7e6850d1fa94c562f685ef0ead4c4e2f285e70ead49b631e926c898f16ec07384c6a6231ec42e6530f8d260f3406d82a0a61b22f445f88a4a6171a4c35943dd8f3e0f7297fc227065a4bfa984c7ff0fd94c1e1fb85c10b7e10c297ec7b125f91cee395873b0f2d4c16159809f01e211e2981c09304f5204e45b8812a603089c19092ff809a090a97ec5bb043a173a97dc21325f3039c08652f7825213e219bc3cb066d4bd601983ff00ea4bce3e48840a5e300cc1ff52ef87ee019c078843084c708a403682ad04c54bb619d926ca5d7026c23b52e990624b9e464880aa5cb07b40ff810c81af4a2443040d381a6003c06b52e38452098a970c09b08f149b6114926ca5bf184c39a865aa5bb077c07d52db830615b296cc69304920a8a945c5c101e24a2a96bc09b08f54b563388686a5a7185c968c04904814b3e1e887530d2e1e5a966c5bd07a21d543cb52cb8dba04a417441d38d9a180438286f483a307440f381d2a593182411c52c78c56016c20b52c584260432961c07725831fbc3e4c8b90f914afe08e92bd808e07040a152bb80b201e295cc21f0fda226411c86e70c954ade1378236a56b1edc41f52b3807e041c06852b1843e0bfc147823aa55f0dbc10152ad853a03d435582c0a55706f408280cca55317ac2f2828890ab215445b883ea54f005c007808aa54b215445b87ec82cf008c007840a82b7059c0ad8202a547129c20646bf8d7e1ae43cb52a18c1a0c0c11d529f8e2605642a0529d8096102294dc617047d4a6604c80cca52f16ec2e7529187f24a4294ac1692527057410152918cfa029423c528f86360c8c84d430f86520c3c844528d87ea10fc20552858ea60dfa08dc099054a0a2208cc11b0232080a3fcd2850ff14a2e35384c6880f0fd42035263845a0c6493147fd8b82131a3e2c7c50ff921464468850a51323244515287916e2152424c3f508191ede3db8848a50b22dc44c527787ea49da3ffc8b70ffd4a0e4258856a503053c101489b8c4e105240bc4a508191eee3dd889a8f7f1efc40b484b8f76212a93fc227064208f2439c859115e21ca93ec617048149ee1fa840aa4f311843e1c7c3100949de30f840c90bb089c11e47c38f86217293ac3e3077109061138240902b22dc3fc4801902a22bc4005273844e0912938c6290c951f6e08f81428d1b22a43ed415382a6055c01446898d1a1794344415582aa0544014526f82960524014449581661252936c06d04c949ae2de8467098d078e0f181df0e920d9c3b19269904a232445d43df878e0f7a933c09d054e0a32932c30b023a0ba237cc0af01f11bce37c85e70de5498e08e86d305d149860f481f1039d497e0c4818d08f549760f581f3039d08de10f8236a4b71e0c3bd818b070149662668c5ca4af01940348202a4ab32e42a48ca6a49f012c9275253808e050a928c4fd0a1e42ea927c49d0819) (ReplayFast.packedGroup 6 0x12daa1dc70b0f2d50e622a8695096d50de3a783810daf1b5c3cb54358d2a0a82a19c20f266550c60269272a85f192ca16c7bb0fdd50ae01b80bca85306041c681a6a84f0e941ee542581b603eaa11c78d056550860c0941f8e920d9aa0ec7ad0b99506e3398286a50316fc94054198f3e4d4aa0bc8971065505610480b3280d4fee09d93faa827161c60353db831a4f6aa08c04b080d503e3fb8846a81b1d2c22a856ca8171d542c4540981b6501e1ef93c301f50b8e3a7818f05c60e12a02c1970b0d500e3b194018fd223129ffc1850e960d9a3f2c7e501f54f569ea8c0aa7fb02245f853fb826a00a29fcc45308ce229c60353f783d607e40bd53f581b2039c150869517fd4fce03092e2a5bb4b740d353f18f5a4dca9a9c3df26a620ca9f7c61b08094fae9e183dea79f162c2cf8c0703061d1c2b581a50a1a1d829ccc7ad279d075e2a381d70aa20d446018bd909c24ea4380939911094f569ea87ad27de08449f59296a7df0f0c9f6d2fd27d7156c5f853e3831a161a9ead3e327aa1ecc1f393d4a7cf18f421753e38d124f8c9f38bf0a7d3062c1dd53e78b4a08449ef53e583e604329f1d3d50f620f0a9c6d38d17e14f862b48c02a7bf156c2e445698b161684603874709c21d8c2b493dd905e230a9edc4670b0d4f6604492faa7af085c2e653d58d124e8c9e88c0aa7a7119c94541e38e921d8c0f188bb25ce0a829e8c2110b4a17329e7d37317e14f3623393cb832e1d542c346b78f1a150a358c6b70eda1ac29e4c7a507bd4f1e2d085cca78b03640728bcb0d2609cc15053c38fba20e29e0c3df0536202441b53bfa5160b029dec04324e54eee096817aa773039c93546b591421ad29dbc09b01a922b641d88aca76b1ed441f53b3843617329d8c7470ec54ebe0e385cca75b017c04553ab8c3a08fa9d4c183274f1d1c270856aa74b167c27853a387c60f0a9d0c69505454e7e319934c8fbf03f43ef86b48fcb1a343f2539d8e8e15aa356c6910d594e6e2449112a61b4c343b1539990f214a29b9c55b26e3085c94b53678192072a9b2c211252d4d4e44b8762a69f027405287fc80bf017402f8202a623184432d530b83ca2252982c0fb0d661f7e3ef88aca6071a6c26452f58c224da2978c4190a85229e3a388a6a5b7037407e52c98086217295cc00d0032050a958c8970ecd4aae116934ea543182c95c527984524d4a466c3ed25e9232e1fc930491934df49b248c78f3a4c2a37cc2050df122fe2de9372917b16d49b848b9812649e245bc22926cd22ce2dd931087bb0f1c1ee48af87da4bc2454c66b2605229e2da92da91370fbc44d488f80724a82446c60d2561222610f92c8907b00fc955430f864e0c3a08dc22b02350b4611282d08467087c11943e1878e0f82150c3cd054109e6111827884fb088c13e427f844609fa13dc22304f511961f8846488230fbc208441787de105a19cc3cb06710966110825884ab088412a42578442095a151c3cd054511861f884608473087c11c4235843e08d211dc21f04750b6611282d885af089416b42d3844a0b4a1edc3c707b50f661e383d887ff0fb41ff441387de104a20ac3ef082913a61f984e88adb16d42b644b78b7212da2b4c5b50ad120ee41e883a8fbf20f43ef41e5911e07923f3c88f0fcd217e447885e905f223c44447dd911e1f723fbc82f0fed1f5e41787d68f9f20bc3e7481b905e206a005c88d001521fe446887e90db223443647d5911a1f52450c8a9114d218e4548862902322a440848099152202240ec8b3103921e64598878912f22fc45e4883917e220a413c8bf104d201e45f880691272324449488191922202430c8c910c120964648824903f232440f487d914221f2416c8a1105921a6457886890b322bc42c47d3915e1f4a433c8b910cd1fae45b87ea8f6b22dc3da4871916e21c23bcc8cb0ef1225646687789127231c3bc45e1912a1782448c8930bc11fae44885e08f83225c2f041e58fd60792005c7c100151ef63de800a8f731ee400547b58f6a002a9cbc04f10910d961e4836486cf0f241b3456b8b6a15aa294c5b70a51149e2db85268a5716dc29544b98b7212e222fc3f108bd118e1f8846288bb0fc422e52518a2e49429c3c22b270d205e1fa881688170fd420545cf8b76173a9a6c22926994a8e1fa92a2881b0fd420653258b7e4c929aac3fb26a94bb631e92ec847b089c11e531f8cd64c7a975c3f925d54bde36e92f6a5af0fe496b529b844e4a6a970c3f925c14b1e1f792c6a53b0fd494e53958c2a4a32942c3d1250949fe026927e85670f54159423f844e08fa265c5c109950a161158284851308ac144428784560a1a927c3f9249d10261fa84088b0316f42c0440587ea101223ec3f908f911de1fc847688eb0fe423a5265845a4992262c5c10989130e2e084c289931704264434987a60d22278c3fb09e10e161e8838486ff0f441bf437d87a20df2132c22904c90986114826084cf08a4133428b84560a2a933c22b24cd0b9611682e485d308b417444f987f613e2279c3fb09e5097e114825e885f0fdc21745458b7e15122a1c5bf0a8515062df854085db08b417642e7845a0b9a175c22d05d50a36115828c88630fdc218442d87ee10b2214c3f7085110ae1fb842a88f30fe423c447b87f211ea27bc3fb09ed14f62df853c8a7f16fc29f45cb8b76)) (q (ReplayFast.packedGroup 6 0xb2c6fb947d85ce0b949cc85e70da600446b592731c4a0c0c6d6547b87a60f54a3cc06104bd51de1cf83dca8eb0f243a48892a80f0824a03547398da31742688a58a8e3503c11b46d78db61b5aa37c7490ec551b63d693b2a8d7086c2e7546983e21622a33c14f02f5519603c9463a58208e2a30c1970eaa1612a2fc0e101c600a2a2ec7a90b95516e0c481872787021403f802882ff1be49e183e0815b02b40bf81a6a8b306043a48364a8af087445954558e220d222e5c2110b95514e10d929686731c040a38338a8430eb41399420a8a31b841974bf187322fc27f3c1a103463f9a356c6450d59513e0ac8544a8971bf438e5443830e0722091c1270246080aa1bc1cf26660624145542983160edc0e4541394e6133c64e54098f3e1d1c2c99352a80b0f440c58202a807062c1c14aad85121a7c5564cbd997a29cc2688c9ca7ff1a9c07884c89823051c60853fd871609cc9ff4315862a50c29fcc36707be209c41953f581324fb245cc8b907fd4fb63398288a5bb1b4c37a4663981e065ca0283828cc319842f18662904708143ee87e725b907960a3870103ca208c19b53e1807e03329e2d3c503220b929eac05704b14f1696593c505cd4f3e33d828a97ef2fdc0d253c58db616129ccc11d05c94e3e0ac8542a71b053c2a141e384e6078a8b7c3fb07f2160a7eac18b039930463808336981f11bc0ca8586980f119c6034c0b8322080a603c77b0efe161c601c1f30ff92ffea0081a697ef1f9c4154bf183021d24a0181a697cf011c0664be1829e4bc25ecc1f30b0d22463dd8890949302ec4bfc7d7108d201600588049173192c2b4c7bb108102060e8925d039e020408641d7917215a40eb8c0b0f330844a0e41d783ae15a445c8c0b0422173460887b117b1075e60781d70f322922040c041010250fa3ccc8b9041a15a45f893df1815075e2b488b903ae4f544bf84d309a22fdc6058bf117fe08447ea85cd0b9230443cc87b10a9a2f9c601820907be20e441793db180e1d1c270858f23c215ac45e92f702fa0e045f04569a71a29249c7856922de30422b4c56918214c36073869b083213222b4cc0b271a292445c930d17ee08349c782bb17ce1e7c9cc8bff01ce1a6c3fe84530f5a15a494b855118054e665f88c0b0b42173c603854d08aa4f829c7d30d0d114e369868bf71172075c2698c0f18162fc4108855b0b9d4c3e0258816a61b22e42d28c0aa2df0aec5ecd16f17cd2f2e1e8943696ff010402f8028964310f40bd48c7a3d2425429091be917322e44638c0b04364e342e4497d808a101a463c8c712fa303a556c67d0ff925f65f893f11815231e4638bf7155a4fb45f382071822509c41988070f3e0e942c588b903ae4f542668c0b17e22ffc9a9821b0e861d243a38be1180e065c1c1827101124be4054829916fd231e55693ed17ce081c60883a52812302a45cca4927da2f9c55693d518220e9446388b917ee02c42ce80d3206122e652488c7181622e460787ad27ad22e64638aad27da2f9c103942710721f9c41781d709a22ffc45c80a90b360e9410393f9034e50a40c19413271e2f8245ccaad0b36075c2688bff08fe231c55693ed17ce081ca13883125ce20e4417879f074a4f549fc90312516474c0578bcb261e4d4c3a488b8918f302c55693ed17ce081ca138833112e20e43f3882f0f3e0e940eb93cf17ee134c9cc8c0e914b15dc101480b8956034a24ac55b25f9075e24a81d7114a0324083880b17ce2dfc9ea8c1107464c32452c80b17ce2dfc24a81d7041a4f54608879f0746302ca218c070e8e229460787ad0b9a4a5c2c593530ec60754461882f0aa215ac2708c02914b3044605880b17ce075c355944b0d11202e24a82bb03ae202c06486889017304424a81d7041a202c9fe810c9017125415d8c0f056a2f2c5bf88c7114a225c45192e70f3a0f3459081d7041a4f544bf897d01b207cc92e80e101c64f149fa880b0392162c5f0827117b20e0c1be82df0e8600a43b1804d05260a3c7fb5443831a16840e754258c4208faa02c289050a19f4a0252a990ba08fc00792a883af2ab460881d717ee304424a93d516fe02d41d6902b020e4c3634486c11f56476c590823d04de441a0ebc1d7155a4f545bf83ad2885075e556930d0b16081c6058be70b3e4bf40eb8c06a61b162c55684951816167c603874716fe0eb4a048be7056a0aec5e5930d181d5026a13879f107220cc41787e7112e4f3a986c79d261a231a7c7c20b03991256a128b7f149230449f68be704121e7c1d18f8f01525024a038bcb01ba2ffc9458c0b042212542e687ad1f93128c344449598224fb45f38a4904122dfc1d1879f1f1e02a4a0380dd17fe50245e5928b1816114c1ef883910be50942c585a5092a2fda7c7cb7f18224fb45f383a3149250949ea902b181602cca258bf69f073f247c1826b1f1d50966088b7f14922ab4057942517ce4fb69f68c0aa89b08442d2941ca89708449ea85a5039e4ccc0c68be1180e0e3c2c791d8a8930f7c0d394478fce20e2a22c6ab058950965248205284e20e43f387dd074a509407d92dd179603742ce859517fe2fdc9e98c06a887166c8ec53058d2203749825441829e1512a0fc181283d202e34992d910161acaa1fc187031200a2a0fc399283d504e0be8183282550f6368934690c3187c37a44b790c2) (q (ReplayFast.packedGroup 6 0x29626d6c3d307aa18f403682669ad70f4c1ea92889a53195c3a04ce38bda005c13348018ce24b5a295c61b10910b164008d6b1bf637fc162804f109237ec30d8dfe858b37ec6ff94ad1b5a0b1401a94ca858b11fc6fd8dff07a20f5430d84a9093634a470582c519c6199433582871be50b166948e251bf637fc30d94ad1b5a14ac17783d5079e08ec3048e210d820b14a6a92e499c738940488e0f1bf637fc3f687f5250e1f5423080bb096203dc7028ce3295310dc2054e25a95a36b4a5382911be538761ea83cf057937eea618e1d1bf612347074dfba95a36b401e860f298638744008d6b0a560bbc28d8e25065637eca5494aaa98752b46d6852b05de534ca6b8dff0c1e00f411d87f5108a0ffca6b8dff2986383c4008d6b091e12046948e0b008e070c9db54d7900253146b554c3900235aca618dff298b013c40b54c388fe534ca568dad0a560bbca5ec60f007a52ae11d8e178fea21141ff4df78c4e1042400c8011c4a14846ff861b1bed38462b792d69bef2004712851f1c3a14846ff94bd0fea530c71087cd0a32385ca568dad00724a8ca3e8d2919c609bc6fb840508663814707805901ee01da6fbc8011c4a14846ff851f094a3872400d4c5295a36b401c852b05de200470e851d0a2637fc70b861f28fa52ac3fa87e1026606847084801a98a52b46d68039100214ac17794bd0fda1fd440987e10266535c30c831f061a1cdc6fd8df7071a0b5c36286eea9b714b4a6cc063085d118e049866b08c5535ea62852b05de52b46d68039297a1fd43f081331c2e145c6ff94cf1a52067470854d58886102aa5ed4d3295a36b401c821f0a560bbc11d888f0c06183c3048e251bfe3884a5584a52979534ea568dad07a20f3ca5494a71bf637cc1488d292967071c1df54aba95a36b401c812d03f607b4a5586091c421cd4360817b087e1982a55d4ad1b5a14ac177823b2952384618f8dfa900320046fd852b1c220c7c7124e119c22387428f94aa9c2320046fd8e11295f071ca4fc3d1079e0efa708ce111bfe534c69494ad1b5a52cc71086090a560bbca5794ab007208ec3fa87cd102e0114671826f293d534e69494af295604b40f681f5079e38740e5819f151953462b785a69c2334a4a558e1108fe122470586710d1618642908e249c2352b46d694b31c421824a5794ab007214ac177823b0fea1f544008dfb294e37cc1e883cf2942066c1df4801a95e52ac09681ed03ea0f3c1c388011a5207240ce8a8c900338444008df69c233844712830d0a55533e30f92a29c230e1ca56852b295604b4370832f2982143470854b587322e22a55cd6b0a560c2c6fb831d295637eaa57c52b295237eca57831d1ad552bea568dad294e37cc1488d2907aa0f3ca5794b4a99b12a442454b5a98a52b46d68039294e37cca548dfb29663884304852b05de0f541e78ce304de08e43f68813063e0c1c7128df7296a0b5c1398b0aa99712a469454c9887e1012a63c7330da21bbaa5ac6c9296a37daa61c4a52985531608981111c2253046fb54c38a32148470b8dff087e185420254c187a20f4ca5fc1290dba0bb2a5ec4432977011420454b98c2a52de0258848a96b0f441e986c50d8e0bb40948e10a9670f541e7948d8d820afa9cac04f27292006a54948c800b000c002827d10020b5aa55d4a907a20f3ca558b88a95352b46d6828f295152361e883cf1712525ca4654b18c420902a57c1070579525e1e883d5292d52b62958323064238946b58521263237faa55c363295337cca53c3d107aa506aa52c1c10771528e36982e6a943023c05e47f18fa61fc29c8d3910671527e03e80f71c1d52760e4819d154a2a8c1c78aaea9370f441e783baa9331c640eb549781320a12a4ac61b094a1012a49c62700b2105aa48c627265d523e2969346a907187ca3ec44108152f0e020861f088249ea295cbc31bee51f42954bc3a90636b41e883d5079e14ac17b82f11ad637ec0b683b903824b9415e452b87a60f542958bc307a22f4c5ba8273283637caa46c3631be552261e883d305ce0b942f3801124e552062a3817a8b97110ca44452b8a56385c2e5816d1ad6145c28085191bfe384471294458c3e193636886f68b9714ac70b948103f607b4671817b0b96388439a8e2507aa0f3c28a85111bfe387430a804f254649ec97286570589172ea418dad00620f3ca4087170b960f54304826f11121fd43f787cd0f7601f432680f5288914aea418dad29021c5c2e5854702e21cfc0bc85571ad6388467180390c1209bc99f8b190e02051c19c93910a55522630a840aa90f1b449aa5483a902520c97f862124e6010c0fd81ed290d520e1218dff1c4a51fc2908d6aa9030f4c1e7835ea8ff0f4c1e7804d24e6185c32ac35f0f061e44a4545cba8fe520ca3e8df707a60f3c32a8dad05ee0be41788d6b1c4a37ec1af873702da338ca4083d10f060f3c1de81c50b962ca232ad47d1bee1e0c1e98791079e522471282fb1ad64c041af8655291705c43a0548983f607b41e983cf25fe1884939804306be521e39b817aa90751f46fb947f07a20f4c1e78b2706be520c0b68d6b05ee0bec6d68e25290b010c3109272a8fb0f441e9947ca907338c0fd81ed290236b4a41817b1ad61cdc17d8e24a9071e0c3c8817125fe4c0430b8740a90309bc17c8e210e6a3892a3fc3d107a6) (ReplayFast.packedGroup 6 0x145c7358db71cdd09e601e860f05de36b43f687ff04f238fc1478d649c7f35941b1931f1b0e378630c84a305a319c43454279807a183c1778dad0fda204c3ff81111bc20a3c1b182d105ae177c13c82c504920f445774de1a92e145c2858e3f1c8a36de30c86d10e6e1bba6d6c2c507aa0f3c11c826b1b5a0af2691cd231b6d375639b835e9b6f35cc2908e790a1619347354d6f8c321bda691cd231aca142c2908d6e9b630e3c5bc4d6fa92e394471f864d8c3219326b2d4971add348e17882c507a20f4c1ea8b10978b20ec45a4ab199c636dc6df8d231cee2ac46ea8d651b760bcc16283d107a60f54a4b8db116230d8c5e28b1117a537566718dbf1a4639dc55881711bb6011c27e850f1baa378408f81c3028537b61ea8bc5162309245884ab1956235941928ded0a2a3ba2558c12d065e0d6c5584e11894238427a5c2d710361f02558c6190dde1b44a814a7b9562092453d4f2997063c465b7824915dd3c061d28b909cef36fc6918f011baa39dc18e831f1aca14846f64f018a1613f46b28ee982e2376a770c32b077939de1e883cf1cee37840e383b89cef14746b280471ced3aae40982d49d3f17945eac5f50ddd2a861e883d3079e2f4c5ea838d154139de0e087da9c9f0f441e986d3062e0b9a6f3c3092911372e40a82569b8b004400f80d09ad7005c0684ce39ad6337667e8ce32982363c66e85091b4d33761e883d319b936b6162826907aa0f3c08382bf0d82344a6b5ccfd29823abc6be850d05923ba41868ec69ab30c0c7744cfd87a20f4c67e4d038bce17d43454cfd86164e62673c05700f1338e29094c107a20f4c2858f2919bb1b4c18682e69003128c4004cd380b23872162d4ef058a12a46f3465580ee4ce432442c5858a339c32a8cfd19a60b146718cdd052252b267eccdd19ce19541628ce319ee35643048e771b8933de69c82911c6519567278cdd1ab218241628dad0caa09bc11b87f50f9a21146e292bb1d3d195672786551c9e33746ac860929de11fc3fa884507fe534c162465599ba3564304822f1ad60b1432a823a99cf0b14a3d8e4f1b960b146718cdd1ab21824a77847f1b5a0ffc41f92871cee33dc67384a319fa340c049866b0962118273bc8470fee0b147278cdd1ab218241178d6b04de19544444dcb858a338c66e8d590c1208bc6b594ef08fe36b474f8e3328f633c4251865504de3a947558889012619ac2588dcb0fd9393e66e82c5007a00d40188e771c9e534a73bccd30589393e25494ee99a751ec6694e1d896210526acc2c528f635ac1628dad1dc253bc3ca81ff0f0607b46ac84a90956128c2e684cb1e023c4422584b118b935666b58d131ab238742e98e769c3b35ac6ac8f4b19ba344c018822f29de0b1470e94e51c9e19ac780849b0caa3b0411d940f1b89539667182c49e9733746b582c50522338c7274e779ad60b146d68ee100b2337411794ef08fe1744a79849b1e223c0425880912506105270ecd6b1ab233746898031045e0b141e983d51c3a08ec177865504c2537430d85ef1cee0be437b8f4a9c3b35ac1628dad1dc253bc23f87ed0fea4a1c4228dc51d82126c7888f01096202442304dc599ba00c4a77847f07fd3376162947b1c3a3714a808cdd005a348a70ed50129ca3714a7794fd095236fa6f3c2c528f64b9470e4dd18c4e19226e5d28708c13716a7f8d6b29de11fc1628dad07a20f4c1ea825f04c2015400b85ed051a54046f38dc51b6236fc2548d23011e126c6e88dcb096219ac44d9283a5061182a82c00d24f553fe6b582c529fe50bc6f354ffa9fe5406a1782c4a9ff0f5416283d304c2097c31285ef0032015430394ef08fe36b41ff88410f7620fc3db8dc5082e148ca8086ab0c8e53fc6b293432a07142c6ea550187aa0f3c15f54ff87a60f3c38b835f02e20c946ed87191bd94a36309928c9c2f385c11c54fd807a00cc66e54fb811e024471994ab1d4953e642394f78f9e01e2a17c3d307aa50bc1e983d504be53d6006824099c70f441e983d5050e338c14254f3a9e618243038dbea9e73b043078de6a9e307141df54ef858a0f4c1ea826129db178c2f6868aa9d700c495d54e98d561a22a73c5e30bde1bbaa72d47b0589538630c86ef0bea1a0aa6fc5e30bda1a1aa6bc67125c1528e3688e638c321bba675c05919d538ae39b86f299d709bca32465585de528c32a94df1c563b1a32ac2ef294633ac6db8e631bda0bec32a8d649cc70bbc715c61929ad33ae17794e119d60bc417b8e2b0c32526c73154d787a60f54a6b86f69cc735dc0b88e9109fa1bdc3688e8c9c5719546d34ceba94636b473c8e631cee38ac137947b19d538ae715803d29ca08da715c3d1079e529c715828f0776395aa72c7ef0f765244a71c7170de5538617794a30dc20be41818d730cab0f4c1e78654a9bf36fc17c8e5ca9bb0f441e983d504be006417694d78bde0982a51c3d107a60f5417382e50bde00641334ee987a20f4c76394a31cb9398e1e883d31cc6528c77454d5811e02eaa69d47b19e1532e1b18b8aa9871eec32454ada8f6339aa55c3d107aa19f4052828ca85f178c130542d80620be444448919122192a960d42d0c9135ae6b582c4a51300342044e258cd61182710c00d1091383e304942f1111382e96080789c0b4b0411b4dff8c0a1c6499f4dfb80161fd26f9cc5d099e)))) (q (q (ReplayFast.packedGroup 6 0x3c1625585a69d8b31d46ae85070a0636947628d1789524e4a63ad52d18ea3d0c68b8ec52912140c7924ee580c610dc2154d1798ea3d0c30c80a92a4e3c1410081ef0b7a170478994891e4a15942838da5009e49ec27d8f3702de10cc68b810d1dca546e07b84b114c931d62dd85bd18ea3b1425285a698eb31d4a8d8da498eb31d42dd85bd298a543c2d58f25027a35bc2f781712a4154b67a7952d1e8654bca878f25298a1424762552f9e9e54bc6d25533894a52b2a97c5bf0b7a14842868ec51e4a205c00884f2aa5b3d3ca97952caa6317bc174552f9e9e543c2828f24aa5b147c6d2552b853a03d415e55278b7e16f4a938f250b8254ac23e801f09e554aea938f250bea4d2aa90c5bf0b823cdc6af9520aa5316f42e080a50cfa11f2a93d4c70936127c76285031e85549624c847488ef005c06644758b7a170423b8475001e179442442458c420912a91c5bf0b7a5432a90c5251dc950d606f9434aa3f10eca4f551d8c364e5a6f5c49f298d31d663a8deb09563d0c2dd85bf0b7a329c2c78cb09bd737ac78985bb0b7e3574a8e8d1701ee29a2a8ecc7502f205b479b8da52a3a145c762551d9b4a12942898f429c4716ec2df8c609bd731d410085bb0b7e07bc6f5810d011231826f5c0f508fe16fc2e0810709524d5c68b8ec51bd6183c466805700b2388c9c28ee498eb08042df81ef0b825474a8f8c7518a22d24044844b1a2e04349c293571c4609a46f54c758b7e170463a8f13298e314498c8b491e0a02246f584b11a2e3b9413493851c45547e2dd85bf0b82323ca638f050b7616fc2de8455194d547678985bb0b7e29a42dd85bf0b82323c2678c7eaa3714842858f4f29123c92a8cc07501721f4c3e546b58f4a1a4410484d10d6a0f82a85c7a507b51ad635a88368b5316a46a9950b2a2f13f4a878d4caa2b047c27c551182da335aa85c5a91aa6145c69054318d561a122d4c5a924e3534c69045a98b523574a88861924e200f4a188d26a4e3542ca7f87cf113e538c9385511aa1e35342848d62aa1f16fc2de95128b5316a4019803b19ae05bc69045a98b523572a69c5210a16358c6a694898da24d2a2d4c2ef2a16534c30385bb03de07dc2de95111a4e08e43fa884507fe11fca63948902e2355c0e485a8aa17543ca88950aaa27047c279551186420c8c69085211ac5543e0bc8cd704de4eac693550d87f64bdaa69d4d32a06542e693826f02f2335aa84c1c50b55540e30e9501863608faa72c0432681534ea6994e50c0e0ffc42388410fee1eec93887172a025424177831b2a05542669086f31ac64eac6939507860608e2a81c2391a4d5406a72860707fe211c3e794fea9fb53f46a054ff8b7e17040b78cd7257601e46a0805729fb4e1469654ef8c3a50c2a72c03d0076349c69083278c3a0c9ca1854d388fe531ca4494ad1aad531e2de85c1296719c423a54ad8b7616f42d3549f80c610aa938c6070b7e1704a488d41270a49c46965489890e124c6a2544f81120b1aa24c755032e0e0a9a9c79f0e8e4d4a9f3c06d27cd15a62b48648a7cb079c9f2540f86c20a2a9eac05b04ad3da67b482f905f63d927b4cf6906063dea7a2c63108593cfe2fa828a9e3b09ac3244ee985fe0a5411d4ebb8ab2173a75ac6730d153a9633986869d2b0a949f64e8d8c921aac3434e858ce211e273bc5ed25c539ce33e847a9cd70a949714e5782ee05941014e518b4e06342d84e3f8b4e16c46f6c18d0b11375600480789b6f0be48404dad833616ba6d0c62700b21052669c62719a5366e19d82649b1f18a49ea4d7786760ba26b9c14f0a7d3596389944e9abf10a4218806308a1352601e823a9a4700d40188f5a9007045c17882d71a4608ea2eac03906c6044413e88030ffe1efc3f682d70baa08ea689c2c507a60f3c135826906be05b439a8d129a67011c0a18d1d803e03525e3c56f26a92ac61ef8bc50e3909461288ab11afa34745e34d2390261fb25e3ceb51a720f441e78d231d8e147c5e34d2387a60f3c18f8dd49a3b34e46be83d1079e144c5e3d4b31d752ac61288ab119c62f1c6918d1c9a5f0c7c3794d238a2e14846a78d5f19db0c7c7154bc787a20f3c5e38d730a3a52cc7394bc7978e348c28e851b0a06143c6d08da71b1e33b46ca4d23978e348c28585170a4252bc7a28f3f1e3a3cbc676c613298d2f1e5e38ced1a4752bc6cd4ced8a36140c2878da71b1e3654368831f0e6e4c6a5e3c2c504d6183c01e82f7022208e43fa87e1293e066c0994805840e5122167c2070f4a5122146c3d1079e09e618f83ba84a32ac467182511cfa34d46bb803d0c1e395c08882f71b5a1fb413c8ced0a2e05e47484279a92e38bc1f682c50442015c3da80931d0a19c4285851d1d1a384474a42519562338c0f681f504f234e46998d1d039200f430782f1100a08ec3f687f50fee1f84128832f0a16145c6a48db71a9d094608883ed1542348c146836304a234ba146c2c507a237b2128c2c504420f441ea83cf059e0e345e38251049e1f043da8665011a0a32691c11102652c461e883cf16ee2de41c68a8a900b0a3ca538d2e84f32ac46718279100a338c72e82f1058a0f441e983d5292e2c4471948059afa3974197811100720b1411083d107a60f54a4b8e33051e0d8c6f0893f17062dbc752824f0126201498f42799a460cbc13c8d730a16) (q (ReplayFast.packedGroup 6 0x16f4148829511121864aad94ad0b5611fc0e283ff1c620e044208673116e1eec3428dfd0d5618a478e4889852a554c63a94c51d12543c2dd85bd2ac22224a848e9c911331d44449567838a52461f1831d0785222642087bb0b7e170444482312ace524474193851bfa18a499755678e3255960b88e929113211c3fb888904de05b4677555d8b7616f4a845553a98a16ec2de927f1b860a54a848e809d131824aa943158f960b64a628c75062a3d0c74495538c0e18146e192ff1d953d0e01580372682370a744c7cb05b20c54744884724fe1f5c7a194c52a1e5572aa8c67305153d0e2dd85bd295a16ac23f819b017a02447a14e89862a5314a56847f07fe49fc6e14315862a5314a878c750b7616f430480352aa2169c2d5847f03360714744884707fe3aa47308e8101220bc405e87f129ed3a2601a86090fae1fdc05e823729ee02441358e88aaa300d463a8609298a55447659561108e1fdc11b826f02da346aaa8c03518ea182418a95512ac2211c3fb94f705de0bfc17c95531cb5554663a8609043e0c54a628ea91d66550473083f1022e1b2c17c94f70fda204c3f582d70cca19ac1b08e37116e380c1359550aac719ac3f55561aab23bd42848f08aabf18a4313954d9b5e4e146e44315aab6548ca62954d062a55766e18df10a123762aadc6d3063235baaacc48907fd553663a954d2aa209ac137955782da3392aaac6d31add5536aa6830b0f1207dc19d93990706554e0e293a2aaa316ec57e554d854a4fb400b833b04bd4a264bf83fe85b31f2c63a8d8b2a920244944954d1b02181c01b848907fe20fc3db8813250e363425884151e4a118400480551ada177c332866b1ae20a9445b825f06c20cc416c833b1ae9553e1f182c6aa9b363424284b1094a16ec2e08c76a5131f2c0fe81ef1b0a55346c08d5d0c361294944843302f54a262df85c1251210aa448c719112155363e58d8b1b0a024463a8489006e181c1ff88410f76211c3eb85c10b7e4e146b695490b7616f4aa5864b0c9216ac0cd80b91b1a134407b8c8f19b61524a8f8d98aa9709ac1368d6929ca336aa96c0af1765546e18f86f68f971f2ca968d9f1b1636aca8d851b1b0155262df85c10c52189c6b693851b09546e6d58c752a36551e2888d98aa37551c6c98565015208040f785bd1b1a546caa58d851aba336c0869548aa9716f42e084b118b5546e6c680a9040207bc2de85c1086611046c28cdb021a546aaa3c3f501220fc42df85bd25ee35d49a584f3044a17bc2f3810f003251f49838cdb1b0a363401684b100b21ee44258da0aa5b1f2ca9681712a1e551c27d85111e59551eaa38f3caa9303dc52b55478a0a3c6aaa2c5bf0b8218a43138e0d270a3b3aa8fc5bf0b82547aaa1c60704de192aaa0c5bf0b8218a43138e03270a3a8aa9fd50f1d6554f62df85c11c364e1476d444d82da1132a9dc5bf0b8238a49c28eecaa2b16fc2de9514aa5b1f2ca9655379a22357476f552d9e92543c790952d2a3a142475f552d9e92543c7908eff015208040f7952d1d7e013c30d927b1e1e13fc799947d08660434a9b552d81520ff425643158c3a0c525d6c5bf0b8218a43138a2f9c3e4e1476f47cb815231d451787cb2a5a54ec75f84ad09125224790953d0b7e16f45d684e1175554f697f8de50522393430c8eb4aa7754b40489489091654e4a9d8607006e140c1ff88470fae1864a9e80bd25fe37641488eb51c8554f62dd85bd0b223212a9dc48b291216ec2de8eb30aca3212a9cc0a9095954d63398684aa5b522477a8eff2a4f140c75447cba91216ec2df85c12a5a54d43e58f331e423c3ca938d5d1dbe14942588c8eaa4f3c3c05482010b7616fc0f785bd021a344407b953914dd1f2e9c9847f291231d4a9d8f0b012202a410085bf03de1704a9e84b11daa4e146ae8e15021a341c02b826d005a03dc03b95270f9616443e980b8aa7b16ec2de85c1192a163c64f553b8b7616f42e0856509f63c34a9e80f72a763432a9ecf0d015208042dd81ef0b7a1704a93810d2a77357476d84b1192954d677a8efb09f63bfaa96c0a9291208040f79483021a54d477a8ef11a0254b407b85bb0b7e54e62708a68aa6b02a410081ef2906043430f804f24f610cca4495351e423c3ca9bcd1114ca3b7aa9ac0a9040207bca41810d0c3e013c93d8433291216ec2e0952d0aca3c2c6838ed501ee54be2588a66aa5b5484054820103de520c08685bb0b7a54b40578a6eaa5b02a40f785bb03ee16f4a9681cf15c554b630f804f24f60cac2af86f2aa4f16ec2de8a6e945f5224054820103de07dc2de8d9f1b16072c6c985652a4e54b428184fb1b023664a418cdb1b1a043407b8a2eaa5b362c6cf94891b26159405480af2912364c10085bb03de16f428184fb1b023664537861f28fa0432a93c5652a4316ec2de8bb8a9ef182401a823aa99b188419492729e9f1b4c08e831905d53d0e97f8dce9d133a241788e0d1cce0cec9314d498c1e3522273c4e70fd5299607b84b114c93cde191823e9e4b016c31584149e0b012c30d94cc94cb16fc2de85c114c613845324ee58bca0a2a762c063260d3696a7b87c09abb16fc2e08ee498eb31d46ae8ec51e4a543ca448da51e9e3c4c28f8f429d8b31d46ae85bb0b7a3b147828f429d8b3b142828f4e9d8b31d46ae8f131d8a3d0a789c5bb0b7a) (ReplayFast.packedGroup 6 0x9560b6952318ea16fc2de864b113220546c583311b1e09545808b5716ba24bc6748d0704ea139a6c5c30b023a1e240fb9399257a0e0a696c6091a5a354c66b826b0e32362a7a7cdfd1c363d2e17f949884b335b42268f4305b231d46938df11e3a096433993f5053a046c6d78f1d0c0a05c40b68ddf19c21c6413680570c961fe412b4f1d8b7e1704aaf42598b7a20046e78db50cd6088c30295231bb21b1c1f9830b023a1f043e292bd061604743c481f707064e641758331067617bc6d78f4b04b209b478e4f4b80aa016c9838dc8889b35b47a182d92a1e11346ec8d271a2e3c4c6e185031bc92fee04c8288978719cc08d444d9ada113458b8d171e263afca878f2102e213f47994b179ada0b647a58d56889b11346b682d90b7a2f0ca888801162e2feca934b178b7a20042c58c750c12543c7598b17007a0ffc41f881518ea3a34a87878903ee3a3c1788e6d1e9e498c1c18331067619cc04c8e15051218a4135829d04a93a360e094909b1700c402b933c97f715945e18bfb0a06362a5fdc44d0b7616f4633855f05de1bca5e1cd6d2a1e186416c8c75009e4e4c24d8d171a8e49ec6a28d4d2a862f0c2198cd71a8200c402c84b104de226ca7f85a98f9e214a226cd6d2a1e186416c8c75089a16a47468f4b1a7a35346ab804f2726126c6a3927b1a8a15945fd84b12a963502746c7172a1e16f44008d171e263aa47598ebf0aca2fec2de88011d52550430485bf0b823ab42588ea3270a380c135864b113e1fdc11c803119ea547c6c5c4fb1d712fee2dd85bd0b8232522d4c44d0e2e35b416c8c750b7a0ff42d4880117f609ac7898e8d1b16543c2dd85bd1c2a3834192856518093a366c58e1e97f700f430482390fea1fbc42287bb07fe192c23f9545295a121c5d6444d98ea18246b6950f05b216f4746844d007a16a411c88010fea21141ff847f295a2c5c28184579dfe1204787444d88ae3a346b6950f0c320b6463a844d17f6013ca628d171aae49ec6a6954b8866550e27d8d5297f71824701816d19ea00c45f5c05728c911366b6950f0b7e2fec7518eb3064a05c475c8525089a2faa5fdcd6d064a2fea58bcf21090e3bd222bc5c10b7e4e147468c750c1235b4a87861905b216f41928bfb2a22200458b83ed007a08e43f687f5108a0ffc23f94ad0dea1b1422b84870a063bd222bc609043e2eb477f84570fd52c5e2de8801064a3aa42e085bf270a3a8c75684b1162d54462d48d3c97f735b416c85bd0b82543ca6293930936345c6a68d571a8e35146a0856509622fea746cd6d05b231d4135826f2a22555c68b8d8b864a17042df93850b762fb40b884469adb3d0c16c8c750b7e17046908d690c1255a47828d81007a55c442387f71d1a362c11c826b04de35b466d938500c200fc083808b265f05e42234e8d98ea55247a18d6905b2348430495691e0a360401e957110821eec6c685bb0b7e170438b86472a86192c3558cdb04d6041c6b694730e6e4e142234d8b9e0a36046c584ab1b3e55cc36885031b25362e3048f051b0200f4ab888410f76211c3fb883f250e18642de88011b1655242df85c12ad6177c3628e8d1ae2024c6c6848108c212c46c293851ada552c99782392aeb1c5cab9c2ef263555c62de88011b160ffc2438f131b3d116630d956c88af16f42e0845908ae2feaab5c5bd1002362c1f88609043e552441f88410fd61eec3358e8d1ae155a66d582d91a4231d47a18d691b1a55a47828d809d1b1824aa486732ae23a32ab4d5690b7a20046c583f10c12087caa4803d09020ffc41f88470fd61fdc332866b1ae20264145957104720be417f956b1ae955c6135811b1ad955be2de85c1013611f2ab6c04b24f555ae1b48d7aaad316fc2de86c70d92364ca868d74a9ef10cc93d4f4b8b52531469e4f4385b249fc9ab8d20864f045c3658f4a85b316f42e082d92a5238c4a638671093611f400794f71e860c9c9a08db4864f0c9c2de85c10ce211f400793411e390c9ea63849b08fe37ac0548c75040207bc0fb8071021a55a43eb88470f96370c75f8ead064e03dc74081cf0526068c51455698b7a1704338847d011a531c23f8deb2ad203dc6e98f0f064e3a2c05ec293034602f2ab4d4c70b7a1704338847d011a11fca6a80b90526066c93f95691b7953de9a08d689c7b188c9804e31806a31d430482d92a5216f42e094c70ce211fc24d847d011a53dc14882951ae238dc71e83ff108e1f5c718819b017203dc0b68ce89c6354a471895698b7a1704338847d003e003c18e8142a9ef0b64a63847f006a31d430494f7108e0ffcab454f78b7a0b642e0867108fa0234a63847f1bd600d463a87d70fee02f4a7b8e8903360bbc9d1956b02da34440d18ceeaad7367c0d18d7aaad316f416c85c10ce211f404694c7093637ac01a8c751b023afcab487d50fea3a240b68cf4aad311fc01a80bd0336068ca488e80aac30a5417f94f6aaa712c4792550992fe02f295bc62900ae09b412b4e898c124ada444c609046d1f2e30383fe862b04f42d542d985b21f2ca628315111200d47a14889a4fe16ec2de95092aa622246e784890122543c6ec8c751b7a0a4c6da8e890a1237c2744c6732a1e37641f694c51d121e240fb955b1b720e041128117116e0ffc6d7883f0f6a015c78ec16d19c12226aa98c75298a3a243c485bb03ee))) (q (ReplayFast.packedGroup 6 0x3b7a5d6c5bf0b7a5224279934b2a76004400c85ef0a3e14849838edf102e3a8a293d3910a4d177619d835e89c7138c09685d583de07f4a4044e39b1e17742718e83063e177467284e58bde178c37b44e39b1e33942f184e304aa13946778dc889cb33942f786410c123692271cd8f0bba33942f685e30bb619049688dc90c1255bc76783f1043e38242df85bd089a046c01c82fd1c760a3c3358093047617543f68bad0fd6548c49784e309ca2ed26d2ce311b4a36ba6fac5e30bda1a126d7c2fd00720a540ce823b0fc31fd43f081329b4b16fc2de810f022613e44974d8f8c82363c6b685c10b7e4e146ae8e032a3e145ca9e4d8f8bba1904096844c99f707045f345ddaa76177428c81792a7933be021824099cb33bc6728bac844b204c11287eb05ae1994a074cef9d8a38249a693f30bba33bc6e48d412a760bec67d4d418646521267dc179069a0d54a9e948503ae1c64a9d4cef8bba182417b8cef053a382403082a51c7633ec12a8d2d807e041c0454cfb807233ea677c5dd00720bdc304829d1c1233bc12a82a51c7633ee148808f04761fb43ff881304f6177c6d24cef8c8205e4a9e84470a3254eca6785131dbd17763208cee8bb7190431286290c4e177412c8ec50bb633ba672cec51a81176e31486270bba09642ed82ef0c4a382467d8f1d277a52142f3953b05f633945d64cfb85ee34b45d645dd8bba151c03881fd03de4eec6c74ce59c120cec6fa45dd8c4e18a4320953d1b16189c31485dd2a76176c177862506060bec78e8bad19ca003442e4ce5a60e366c7044bad8b7e170467245dd8c4e18a4a9e81712a921774aa094890a1624ba2eec6411b1618946ff85db05de189c3148bad2a761cdc30f86f50da6399417982f70bb92eb62ed862706020c0c2eecdfd1e39176e31386290c822eb4a9e817904b2362c31386290bb654ec3128bad2a7a33ecaa08dff1c1217442ec85bf0b7a00bc2ee8f1d19ae1fb44098da50a1a24bc6d784f29c1b090c2df85bd09e60064705c34d04c937fe2df85c1086610a26fece830636090a2eeccfb0bb937e6191824299af09bc11c45db8c4e33ecaa08629175a54f439b936d08663b44a418259291224bc2ed8cd704de3c7267dc6270c52363c290850b19f654ea6fac2e91b5f00641324da586620cec732811105a9363e3138629175a54f43208d8b82e235b26a0ce091a5b01846cd4cfba91224ba677c16d1ad92eb6313862919de54eca448bad125e13f4aa04cef8c4e18a432084ff0a3233bc4974bad8c4e18a43209489125e140427d82d9175a533c12a4cefaa1e35b2672ce65270a37e266bc4330c52189c12c802f0ba2141c2ed8bad1e3a533c11c8d410fea03dc3e6807c925f16fc2e08e15270a3b523e0c6410899177698c95408bb7189ca448ed50a16141caa08bad064f014440b42598b7e170467d938519c900162de88011ada011c0028235089a1e242df81f70b8254ec12c867301320a2c1c081c101aa12ac2548327270a387c28d8e02864f046c704425998ea54ec6b68f430bb631d47a1953b04b218146b687810f1e36bc7068e091bf237d410f83f1260e1b2417c866b0bde1f04a8a87f71c2a139c1938ce506c6547c6fe87412a7a0c74a4c45db8c0a16fc2e093851b923b3c7328e3b043e0fc4364866b0f821fdc273816d19f5139e137942c84b318142df85c109ce4e140308dc91d9e399471d8cfb043e0fc4364866b04de0962273c6051b5e38347048df91bea087c1f880630d9219ac13a8ce504b31f043fb942c800b08d42268d6d1e860b6463a85bd0c4a17742ed86290c4e3c74a9d8255100255140028e091bf24c1c02a801700c609d46728031285a1fb43fa87cd00ee03d412c8df501261ed408b950f1c290966023878903ee19cc145929903820e02002cc750b7e17049c28bc30c4e399417c85bd100255142ec85d70f1207dc1c28e3b012609647418363051e09f400287ff0fda223212cc31d038249d212ac5bf0b8253f211ac2d918ea16fc2e082550c52189ca7e8c7504aa18a422686272a76189412c8d6d0616047427392bd0c120c2c3c481f707064e6419d8e091bea37f4983828f05fe0154031827519ca08d40188e0a89cf31d431486272a7618943048673125e0264704828b260e0da402a80631bfa09d467282ff0062519212acc7504b235b422682d904aa358c2738e2904d616f44008f092a463cb41f98609043e05b468d803100ae01e43e3881504ae363c14e833124ca4fd436295631ca9139e2de88011e12548c79683f318ea182410f8247067624bca9d92651caa17bc362866b269a1fac68d87c704de53aa12ac2591ada11343c0878f04aa0cec93285ef269a522c6b6833b06164e642e085bf270a04743c481f709ce0e0c95e8d6d05b231d466b8d4104de00c40b88cee89cf35b4185833b273217042df938505b231d41b4892f1a8205c4273826f006233be6ff8d52925f0cec93285f50235095612c8d6d0616113416c8c750f021e3c0b8816d0e8234b413a82550ce64fd404c829d05160da47a784e70062015c03c8257112320543e344e79a1a3d2c677427584d609bc67242558b7a20040b88c750c12087ca9182551c2a38346fa8e1b07e61b1c335889084ab16f4400816d02e231d4304821f2a46095438c8e491df63c6c68683f10cd61b1c01880571b49) (q (ReplayFast.packedGroup 6 0x36dc897905905f643d22d4c059292616a403b41ab835655e23b8c75f0ee21c72accc0630989565e17d830321f9214642893d48f9307c41a447b98f921ee2acac5870b0206449a15275a10e418282bd27520ad518e0ab826680e7518c039533980b24ce46e855938b2e1d9a13fc7ff04fd564620c86a8ab1f049410152b1a56220caac6c197031e13daac5c0311d1201649615589807a08e26e5cdcb0fd951c601e9470a7ab18ac9ea489191224adaac3c12309ed51c6a3894588fe300d4a6a87f1046d56160c18bff27613da639f8660835708bc7b48f7705ee3e8a0d4c1a903aa06aaac1c06904c9447e2538406a0af447c82b82fb21e555ae04b956aab03065c1c2557f80da4b8aabed2f300f955a60349568aaf7015caa047f98c524adc3fc8648aaf33da47c443c1832e06341e0453580d614d421755778f8e01daab9d0a7218e432a23bc00d08ed55c682782fb219d55ae0d980cc90a31fec42892c6aad30d04132556382f205842a1555f812e06cc06a555786de0a2aaa6c11d05d1552e0e380d2a6734ce403b5549803e0332aa2c12309f1550e18581c8aa8300ccaa04f45887a018c7a2554180ee4bcc4574b9183160e025c4c4a125c10e265c4839f07122e425c4cb8907262e5aa9dc09901a134ce0e18d32aa4f1ba43738bc0aa2b08340e45505841a16aaa7fc06308592cd62b483fe94fb2cd41d68a7ca9fb2c0c53b83a515e151ee00b82889173061c09548038c0e22e2365c6cb100505fe104817e83cb16dc0f24527828e149a05ec08f0179198e3aa8662a75f08449d75279a8f649e2465c3d511953cde0928f3699af182466b54eb820e4f82a42c6190d09344e1928d12a873037ca1c540d830a50329d4c59127514b661e692d8a8b3183ca424f4f86423d3a744c0311d11348e01e8d22a84f0e64a2c53c784224f1a9edc207284d22ce2d193da8433086445948a9844622a2447c21f111d538e021927ca93304b47a1548b81ce4c0aa42c03d07fd5206a40948513620e344875485871e0e9447954819336273c1cc88f6a8ff08b41159465877650b61e1818b0709503e30388aea77b012c24e93b6a72715bc23d53918232050a040c20d010111ae23580eb09894e3e389938e8c5f18b431787969cd718cc735529d8c2a4a7219bc6ff066d4db62d087988b0b06342c2534b8422172299ec1f103d2072a984c5a309ed4c1e0338202a10b4c1c84282f120b94c1e17e82f321f14bfe10680e30405431e28d8521218d4bde31482569b6f36dc17b8303235936de6db90b6a4eb49d417c82f7215549d683f83032351421e93a91b50606421a93ac2f905ee432a7a7d2ff28fd3d2e9a4925704c93cde0fb81f51e3b1b5c1754ed18b82039c1014ecf8b6e32ba741c69f0c01301e2cf8467180e17340f381eb0b0e1e1c3fe44b981ba134434884b89cab1b4c3774e4981320a2a45fc213117e4f0c605c5bd181538ee10680c925f1380e28085190a2e380c765440d8c46103271bc6c905a938c618182fb1b71386e9758efa9c1b0ffc457803d19c1382618682e89c07522475947c1864e1f026fec619263636be2fa868499d733ac6dc82fd1cb533ae17b82f31b792eb615282848f7f1aacaa745e18b7e16f49a584f30bce004493d445b843e223c98488a8864f00141938bad08b652243df82ef1b5e3acc2f08cea9b5f522428b850b1c563c6a675c0390c1233d413794e3267d1efe22d8bad0072182419380050f7e36bc6758cf49b5f522401c86090a1633ac68347bf88b652243df85170a1605e478d47bf88b652241938eb30bc314040bc8eb888b72eb401c8609043e0c9c00283ef0bb616fc2de85c11b5e380c76583030a1a3acc1fd92f709e64d2c730810f003e00642f786c50bea11f4754845b19ea4d3419892e305aa1efc2f082a50cd638da6d7cbad00721824193812d0b7e16f4290851d26be3d2471483fb25ee13cc9a58e7b021e00642f786c505ee36bc16a833104c9116e304821f07de016466b87ed0f6e1ed43f5845b1b4136be40c884507fe33be23f94ac975b0c9c5d68cef1b5e370c6fcc5211be136be09685bf0b7a37e4290935f1b5e38a26fcc5bf0b7a380c7598daf89e64d2c00880190bde179c705927299df2eb4a4484171bb12eb6193850b0a1a370c76584178c423cda193c61b064e51f4022881719dd0c9e00283272a66105a497c011102d105e6d784170a0e37646838f0b04de00c402c80790f8e1edc6d084b11dea11d624d8474882f176c2dd85bd1bca3c846888f0f0c1209bc02c892f0f8e1f3c3db889f1b42105c32484e1099a2eb46424daf87ea16fc2de85c125ee5224279934b003e17d423e8df90a3e37c468d8e7b1e123c54304826f00620bdc2588daf047137e66f28f491a223c3c77f8e7504de12c4a168daf9b42369642887f499df33bca448d8f1e9214647994d8f8a3e144c79e4cef99de144c2838f1a99df3c842808f32864f37e41934bb5839216aa497cd11005e4aea193cbb519de14341938f21125e387a677c051102e3d225dac51f0a0e38a44978f2c975b08040f78d111e423c1424d8d571dfe3c3c532c10d14c924be9a585ef1c19138e0fe81ef02f509562df85c12a990016271864105b2001412a44e38b7e1704271953d175a24bc286850b0a0e54ec5da93851c0610cc30f8ce5aa0a10aa5dacea32a66) (ReplayFast.packedGroup 6 0x59d62c784e124891f8601c87e104714fae10493eb01f12f5630c8bd50d0959ce2fb85e90d0959c636884f0acaf595c90b55cd8be65732b37d47716f62e4c1cf8ba6a8ef51dc5f283a317e551de1cd83a918652cee58a8b3b168628d4a3b8b2cacdb513406485a52cd7515c1634db196ee36c45c053f980c6022a9e4c205075a02bcac2480d809e101a150c66f0d0907661c582730f4a1a4c40682a103b2077c9fc480d901a4b9c413883106ce07549e456698f8231d2b33c2170aba59963d49296887b18c421e865cacc718442f6866f0e76196ab30c21f04d2015c6fdcdfb0465597e6388c31074a2b12b13d26f117d4c76109813d28b6072218bc3172639335e0188cd6ab8f1ea4ae34b918e9e2e42abfc63d2afd4edeb138c6e8d731a9c34d82be8c5b1ae43165239807e128625093b6a2d309acb2b5129a25245a41359238acbb0584101565b91924df428b84fd217d407e8869017a0660a448c35013808a205a7fcc61b08153f4e80990171fa60a4c7fc85092001405e14a828f202e142480f56598522460270bc60f007a385a870c50d206d3fd67fb84811fe943367f782932199404e80990e0acaf491c28590caa0270a3c14a9012acab1424290965504d642f2834d06904d64dd490b5635acaa58d483156558a12148482d5653a29a440413591c2a0d34154834826b214d444e889915d04d64802b28d0071fe609ac81c5163a2c644641359212ac9f0a4422d51758136128c06a50db84364be27c3cf8721b609bc13491748c6f18dc13048ad915a58528b9d06f22e55936304805900e5583e7e88f9104d63e12456c8ad2c1d592e072810cac932cb457983a114fd591e5978207150538960498e24a30714042899244a1db146428884ff2175438687082931fe5400e14a828f2005439681791090522460a7abc28f1ead3f4e87690e10a1243927c9c51b0a063f3a7c3cf931f0e09ac7e9500d9ffe09a48065643ac863d4cb22c2931ef1590e7aa82911f153d567aa826b1ec144f67ff826d1fdd436e89e826d21b5417e899905f0a1a44fab18d06d04d258c2892c60b2281434e892826d21a5590602b906cac7f0cec197563d8c6e4b8ab1dc607119958e61358e0ea5ef09ac97b45398a721622b1bd6371eda3dc42848f76ac6f58dc290850b1f9d58de7df850d1f7158d62859134ac4b09a4b124d1d802234727c5cf9b04d63e2a7c6d6351f623df41358f8cac6b58d4886826d21a158d6134826f22ad58ce42a8460ac6341b4136914126ea4182b17d11520aa143488e562d864a05ea5e2c645178918b6316962b8c221972b14c26f00e5589e2a48c60a88351042b0561f871a587a92cd25918a93e0e86a8f82ab570c740bd516b982a56ac5e65147a28e09b413790cca28f43ac1349146a1ab45ac136826f21a945ae896826922d5589602b8072ac031824039c03100e555f645780332af91b7636e9600ac4700c403e5621ac422ae45c9839518395886b1083a1071a2e2ab10ca8f07162ad2b0fc18110092f163d18bc507c1587609184f2ab0f004c01080d4a4b3496463647938f2a1e4cac3561ba176142485256198962275ab0bc6090fe158563d283e0ac27183ca38561189c248fab07c7a50d5d58363d286af115a4f223f8c2910fe1582e0f481f90219576eaed848d090646e2aedd1d3090247029eec3f707ea11222c9c59327b950063a4818128021d8aae5c551252d4ac61cf92b12b95564631a959086cb07c40fc80a724dd0cde19b81dd06c94f763cf838f281a4f74a3752b18b3a4ac25e2cbc50e3d507eaed941eac1316849f15607859630b264dc4cf193551de372879b041251dcb02cbc52895580e17e90b697c315545f05601825213da702ce0500f1550e0c595430701563e3ca87930242563aaffc7a307bd57f68d682f1225d57ee883919905f24772afcc635086157de07384c4abeb038c03755f380d25792af8c635085157963ca87870f261dfcaf244798cea11e298ec6d32639575e04b809504054abe3ca87932bae56a495755ef80ce10b2af6c677051157ae22584510aaa10c2ab1d4ff2ac557a60508202abcf15549c655e5a692099aaf1c1ad01a957862fe84f6abbf003400b80d4abbb164c9d855dba4d251baaecc3fb28c2285aaebc677050d1f163e292b6ab3b02d4ace4b91876e0b745c855d59abe111aae9c4a9089557462ae946a928b251c4a28600ab9f18b432e55cd803610b2ae5c207073a0f7a36fc4eb0dbd0f7610383a507ba2f14adc54758f361b8ca3a46a98bde17d435455c98b7250343a595bcab8b07a42a042e18f0e1e3417095c5069156962cd95a4ab8f1564a2955c583e20e12ae1c66d0d0951d6a3a87490732570645d8760ab7f16dc9d487472b7b220c3bc4bf7a84e0e640c08bf6ab7719b434352c380624b0c7444e838d463a0aadcc79b0dc61c72adbc01500460352adac5a5276556ce1fd83f70a7925464a789510c0156c6180913a8e470b2436f471f8e461dac38f55af831a072aad6c0f3040556ae124906cab53027414455a7a6861622639cc730dce2fcaad2c761280350040d255a38dd2075a3b8c6e50ee156861d28a94ab271e6c3719592ab3f0da4143559d874e1e6c372859d035250043b3559b81622a3aacbc01f003203caabcc54d0b9d49d60ac8348828f051c2945087a10e49d4acb91409b6f))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c66385eb0bd216d42db84e9021e044c27f8d7f1d6e011c0e18029019e052c0b58ed08ba3018473544118822394c6d485d11d92123c24684811ac23d1c78386711c22142c79545d1882211fc7298da90ba21854a5c8d6109223a6c7a38f2b2992140479d45d18ba2186c208847f080917462e88d191e9a104423f8e531b524aec79585011e7610ccb648eeb10a6186c02c87cf109210340258def1ac209bc07b96baa577186c208847f1d3652dc6b04e9b882211fc24284911e0e3d1c3389393001e2122713c671272521ae022852a909f014493e46bf812a026c3fe441188223b242dc85b50d7e34644278f4d10d621943db928719a23bac7828d611c4e126c8ba8f069c4f2d24206826f1bdd2d262dc85b7166e2d1c20c8b4890d71afc68c84111d9216e426b80f72d95213e2088ec90c2a394c6d486bf1a3200bc2dc886b10a6213c42687cf10fa21a4b4284d509ae1aac07b866126d2358421a8e2725a23bac6f78269257521ae35f8d1908223b242dc85b72d82104476486150b7216dc74d86ab09aa21ac43e968526d6197c7138631258e3baab42c5b70e2e1cfc2a58f3a9d375a1432e86311dd537de21b968099a316e42db8df68d7f104476485d1808a394c6d4968108823cec28988171e8d10467298da90822145c79d44118d7e394c6d4803b0b7216dc668945907fe37bc2e886071e9a10e42228eeb1a324d5c2088d61109a03dc43484d699a31afc2dc85b7107e211c42087b70fee219c26a84d719a23d3421c84452d85334635585b90b6e33446f78e9b1a3210ecb684e9b81ea394c6d48e9b19ad334630e94e51a3203dc9688d608d7f334479d86bf2d7e18447a656bf8b72394c6d4803b19a23cec35f860307fe210443384d701ea1354355861d1bde5afc70b8e9b85fa553c74d56bf84de05e468c4cd19ca6145c6d446bf9ca636a435f851d1e8d1afe7298da90a163cac2dc86bf107e2104943886709aa1aac66856858b7216dc20886250cb9334666885b50b6616dcb428c5318aa31442b885c30a5e56ec3cb56858b7216d424f84ab1e0e35848bac09108bd1afe7298da90a163cac01d8cd10b7216d42db83ff0ba617443038f4d0d7e127c2558f071ac2117442b884b10ce104426b8eeb01ee18c429694d91a311afe2da85b30b6e314c62a8c510ae2170c2a7852f0d7e5a12729ce531d9245d4b5f8f072d9a21942dc84d72da63d347298ec90b963c1468c80f71ac15b0621a96c0ada7394c76491752d7e3c1cb6688650b7216d42db861b1e0a358426b809101ee117c68c88572952212cb68cdf71dd55b3e25480d2ad9b16e42da928708be0244b65cf051ac15b262db844108663464a498eeaad8f1eb42e356c58e0e4c92b61cd192d833bac02c8412ad7f394c7649337809e186c24d8848a2eb11fc729951d1d91394e2dc85b72d8637bc307816d1a32394c775805908261edc41f96c5115d394eb618def02da3464b5f8e272afe16e42da82a51ca65b14a2c96c7107e211c4208f3b250e1fdc433933709ae3d3407a80f704de3a246b096c1051e011c0038e9b08be07048ba8f06ad8b1204b628f06ad8f5b0c6f7816d1a325afc713806d07ee08a42dc85b528b220fc420928710ce135c07b8d61008e5b1c014808d0136117c78356c7823e13f47955337ad8637bc0b68d192d7e389cabf806d08724cdc94596c510861aac7b456c5891e12346b08f47008e5b12421c5b910855b0eb6194e51a315b0e02685b92d864d5c6b0848f09ae219c420940f24fa3d32b62c1c309415b0e07b93571ac15afe02b82692d7e03d407b8d612d835b0c23f848d2d82034ab61c60f006653e6a7c83fead83070c7a356bf8c1e09a402b96252a820bbc23f848f091a35846998f46ad7b15cc27b84f30e164e32b5dc02d00ed126621a84992bed01ee2ab807aa69f1a6c9a793eca4af13445fe4df39be63152384c3d30e121e5a739c0a51ce5194e03696ba8b93085c2e4464f8ca6193c3004267a4ae099a82ad05506060be483e559b8166566ab5dc63d08595ae63878542a79f0dc49e75055a0aa0bec87856b78dae0b9a428c52510a131cead18c72a9931294a644983ab4628943738982ab471b8cad156b58db21b543cb56b38e161e5c36c8544a22b141488a56b18a365abe28491329087516442184d4a4d30c6c94d4367a4d20d9a26ec4dd108721a442156ad8d9e1b343cb56ab863e5aa639a86f2ac0b08243d1960507c15a9e10283ad015e069ab52c7470b1e1d72b51c2092d430e8c1ef569f870204ac3aa874f09e14e8606f93a0ad3b1c143818600ad3719cc72446b38d22134435947df841203743d2869109a21f7ab4cc35b0cc15a5e20c92f12d2b07e426456938c821cec34788acad23538c086407d804211ea03dc7070a85000603e800100f509161948244ad1f0edca01568d8096185493d568b8ce211f2b44c4292be25a1e31c8796ad0b18bc32c55b58dce56d2b41d32103955a0630d927a8c47188c93d567f8a06146c923567b827604d41ea9383040606249fd566dacae4dd4ab955b583ae1ba45b44219acda1694a2682110b760864b3d80e52b6a0434b39877f0b9205bc0b181cb280a0624a2d95512cfb08a4159567b8b4a515ca2682c6a847508c1a44b3b96762d12b3bc067085508662d2944d2cee086415f567984120f7ab3bd44d0581) (ReplayFast.packedGroup 6 0x152a209c045086e4fe20a5c5b50b461694633409b8822104c667853508fe179c308861d1d86370404d8d3b090a3a9c0a58e7f2ac21fb43db8cd1178e3a8475b8d331d6214346bf8db30c3a37043088ec31cfe55843fa886d0b721716a7484da82971844761861d1b82026c69d84851d4e11fc2f385e50b721a24355814b171202cc14884db1c6a219499880a525220dbc9c98b491d61052e35584851d4e16e42da87ed0fea1edc4368cd109b62f1c75080f701663adc679843b2b362e849b68b9e813718746e086111d8611fc2dc809b1cfe071caa5868901ea1aac26d886f0fee041c15d8cf307860bbc66b409b8c3a370423f82ff029633cc08385b90b6a034c95981c3011a026c04c8d7f1d4e38d401c866b111a4a94232414b8c3a37043088ec30bca180c2dc85b504de335c3f687ef250e21c43dd814b1d4e171426986490bae18a42328e010126046c71a45c58c223b0c30e8dc119ae1fb4943826f0bca180c2dc85b52c4a01cc7008007023634642324535999e104c20887bf1cfe14d45d58d3a8a6b1efc73f861d1b8218447618cc70bce178c2dc85b50b6655843f687f50f6e4a1c4368cd11b52135c7508ea701ee127c5e38cf31d6e10ec6278c5518a614d425e85c511492eae30e8dc10c223b0c2f2860309562ea414786891c6a1aac04c93f502364acc14e8e0119e609ac3fc4ba98b7216dc5d58b99175e35845d447bf8c3a37042dc85b70f7e381c69d84ab2a962eac5cc8ba9261a1a22703c5b917121fb43fa928710da13543558da90d12127c7534b89911e381a5a4c6c7198e16d42d985b70f6e21c466884e91d4213fc286810f022e12f475b8d7f1cbe071418882e90b6205342e282028f7f18746e086111d8616e43df8ea7093e1a2435584d510ca1edc4388cd11d42052c69d82911c6a029474a8e0104d62d220a5c49f0bca026c4008e1102962e223dfc5e50b7216d43df8da908ba117c69d866b011a12ac71a82892a960ae434447bf8b72215c43384d709aa03d43df4e07aace35fa0a5ceb10aee052a5e3c51909fe35fc5e38eb0999f104c66786111d85333e2098ebd0822180c667847f0922120c69d8ea70c3a026c6e08e071d6e38e47508cd110a61edc3e78899256633cc018805904de01dc2698dd09c73179c709c5050a3e3ac4a478d7e9c0f104c75e85110821333e75e8ccf0a223ada667cebd199e14147584da59b4a33426eec84b19a23a82667c5e71d7a17942dc85b50a3e35fc9aa948f1d423344426886910b2135c6678ea7279636a422f8d3b0126392471a4ccf999e128c6ee4ccf81ea333c6eecd3b1b6703dc0b78cf2999f026c02380d09087128c04d80d08827104420988430c3a333c2468de31b66145479885091e3e179ca4785211b3936ce01e8edd0c4e33443db92a104de145468781791e61333e30e85e50b7216d4743883f0f6e20549438cd1199e114c6d4845f000e02340498db31bba34fc71c828902360a7497b8e069bbb142428a85e51c8e37746a58e410512046c14e92f71c25391e6a88e470512046c14e92f71c3137762f385e50a5a13c49e5828b0a36392a6d9c5b90c3a3a1c41f87b719a214542f285b50b6e37746e396b11b6614b4145828927964a2c6464e87a8b2146c6f14ccf999e146c76e4ccf8a2a3bac7718e53199e14247434ccf89be180c28a861d0bce16e4667852d115e211c42087f710ce135c07a8f07094637149a14f079a4a37a4781c30319ad3bae30185150b7200dc28483ff1082219c26b80f71ca6333c7434ee38a363bf2743c51b1e3d394e28d8f30999f14b42f385e326860064217843b0a36343a421c4130822179c3018843199e123c01b85150a120ffc41f87b7250e33446d4861d1bae371c6e68ddd1a6715bc29684f0999f104428484110826210c66785e70bca180c2dc85b50c3a375c7088dcd090214546ee8d331b8e33446f7c84d0f6e216441f845f00060ffa699d48f0a42359a667c61d1a49210e2098411199e210c240847f0a1217943448d331ca6034c0e185211bdd394e28485e70bca352c6a193930ade007c27b4d338d5614242f385b901ea136c432886f0f6e1fdc66885150a4237a469981c71ca60bbc15d83c29ca7179466b8e53020e33fa729ce1124723412699c5090bca34cc66b8e531c22041c6824d3385de0bfc6998d789ca703d46a18e87020e0bfc67f826f19ae1fd43e696229087180c01e83ff108620fc3558815250e394c3444ec98a9a4bf2729c5e50b7216d4255849f1a86117c003808d012634c414482a5053a4bdc6954ccf8c0600f428485e7091e0ffc421883f0d561edc9438cd11b52394c7798ecd0a423624a478cce9d3733fc729c49f0d1136a62dc85b522e9104e20884130c2236a26f7cd891c2236426f4cd4b1a3e34fca478d509b5334546d4851b1e8136a630185091e46179c6ad93550a42368a6adc5b90b6a15bc7818481115e20fc420928710ce117c26a80910d56356c25586888827104c2084d61883215342234ccf8a2a146c7988f19178e3be2209c5091ac218446d49459107e1edc2dc85b70a42368c667805500c6104c7714ccf8a123c8c08f8041199e516441f92870bd617a42dc85b50b6600a4046845f1e06028c04f815a9ac312346b04da98c2218746f44d61891e12042f286111ab63d047818e111e4534663358e348297)) (q (ReplayFast.packedGroup 6 0x1b8c65546658b6a16dc653855918bd18beb338ca88b8b32bc3718cb08b5332442a5c6e3192514d621984391d86142479144e794da1b8c53544db98d61b8c63444d7893e117a26ac62f0c01117e338809b0d15117664b86e319310236152957e8007136c00184ab011a139c22f8ebd09463a9c23f84110b7216d426a86650bea11747098ddd10ad135604684db09ce000c22f84ab08fe128c753809b0b7216a471a8bc70a96215a22fc4a3095611fc20886050a3614842848efd1b3a3c7c22f8cd11dba523c2f785f510e216a46878e4b115e21545e3445f8b7216d46f7400389ce023426d847f082218142dc85b509ae14d426a87bf19a221343db8859107e0ffc001803708be350a26ac4110c0a11fc28485210a8e16e420785c50d561354433884107fe22bc01b887e8b8b1044302847f0a12148404d85c5175236bc6f445c58822026c2e286848a6b34ec7538da910ae219c29a817919e51efe69f8ba91d99135e273808d09b6135c208454b90ce1efa26bc47f093e152c75e85051d62147c6bf811f1a7616e42db8db309ae21943db8cd11d4214b4a4784f30bde119c4388a63191e086c08680670861152e302851b0a4235546ce803707fe2104433816f18f5139e04684db0822212c273849f0f89139e23f86050b6e139c38c85151a763a9c6d4854b10b5212e25587c58f8a14542888ebc8f8b394c75b47bfa8621352273ceb71aa22ea477c408d89b611fc04d84e70952129424d808d1aa23be46d488571096219c29a8d0b29521efa046c09b0822023443287b7250e214c6d48d550a3e1f12429d47d0b6e3bf467f851f29263624766804f29ed023604d947d082231ec28f808d10ae212c3e2853519b2013c93d843319a233e23e2d47d0b6e335468f9493009e53dc69f408da8fa16e42da8c511a86335468f845f178e013c0468d3124f610cc69f8cd127da3a54429829d0f8a34aa63dcd550a6a343a628c5351b5233fa29ac5b90a6916a62dc85b50b6e39245fd93cb2516323462d854d1929139e26d847f0952129424d809b082216e42888d551dfa36a442b884b10ce334426b8edd01ee52a468744db8822139c26d85a91e0a54746a885191a3d30d63d485c68b53139c2d4809b10df011442445a989ce547432084e709b616a4628809b082221249f7886f090a003c61a80f718f63a1477c85191b1131ee05485b7083231ec63ed3d914d131ee86d85b714da16dc371966714d530d6685851919b121be20887730b6a076c2db886f18fe31f497e8c53186a16845678c83074a5062437c5b9083231dc63d86e318f21ea44374c539b3a14647984c51882221b6288851f1b2d21a633886008b53136c320809b089e101226dc09b0822212420693ef1e0a5474a3e802b086621a42d4850d0a3e136a434cd1f19aa34fc6928da51e05136e9f7843301362124007947d2a3a3c1420684110b72136c4368cdf1b8e03dc66884d710d22132436c40d2a3a026ca3e884900564fbc21985a9082216e41818c5319a2314478180f70fea21b426b4c538b72214c42687f710d2216466b84d51b52333c68745a98b6e33646b38d8304de03dc2d444db98a6331c2428cd110a621343fb886909b636746c88e271b11136e2dc8f03111e343c66a80b3090a136c667c6ab1d35331e6928dd71bc612147138dcc98a73b7469f8ed3090a389c7664c51880a10cc67c453581ee135a273c53509cd2ea601b8da910aa0ffa29ac411013614d4247848d09022ea41688efd18a21a2a2e2c5150a4214242e24c518bea142477985150a423be46c481c3268e15442d84ba985a2350a5c4c6bb0f2d21fe6a58de91a7e33542f78d5110e310eca6d45c58bea19c47798ecd1df2523c6c445358822145404d85b90b6a1a2c34486650bea19c435584d510ca1edc9438cd108ba14847668ef91b121424a478ef289cf139c2e28d3b013621fc432928710e236a429a487f81362ea407b8cf329ca370443f92a517112ea62dc84db09ae1aac24286870ce23a9a5c4c09b1d6a38d45e3853490ff026c208887f05223ad471a487faac239fc3208ba91712124475e45c5813621fc2e2868a978f16e42da80930cd611922e2c5b90b6a199433786710ce63a9c71a809308ca215c425886719a23a842e28bc71d4d30a62dc85b50b6e329c20c8c94978f16e434486ab09aa136c24180f51d7a552c73f9403178e10645d98c9f072e30a25e3c5b7185a2edc1cb8cb090ff026c20885b90b6a16dc34586650cde19c43398ea71c6a024c232885710ce21fc10896090d1255e475d8cab17571b8c654487f8b72171606980f50b89139e273887f26ae34ea43fc09b10fe21c462a487f8b7216d4345866f0cda19c47538485189e314c2639609265121c6242853585a23a9a273ccc70822026c2d98dc1175633cc29a8e8919ae139c17782ff0606397c73f8d7f045a04744388d3b052238d475283690d761b0c78e4871808e0704aaf95b7252a517c06945359b8209bc01884110c0a16dc3f687f50fde1edc3e687bb19a23a8429a8eb710e23ac42968c5127ce380431480570c92134c03b48718fea1f343f688710b6a16dc3638dd509d114d63fa887f0a6a10425d5c41102f23adc28c816d1afd026e30d809a969307141888142914b219c42b487d8f4e21be38387408f7f334476c454b90fa152a29ac7190b6e) (q (ReplayFast.packedGroup 6 0x55c04d85b90b6e04fc0a5877f0f521eb46488cb3180e3204269846914d5052e21d937101d504fe07581570876026c20885b90b6e052c371813f252e07ac64984990ff904fe20886e3029603ac0ab843b013616e42db87ad1926301c641813f098e1266436885288d34b54263414b8e2e03ac0ab843b082216dc3bf85c728a6167c2d4854b0d3604fe38b86e309ce134c65a40eb82ae10ec001809b082216dc0a58665093211ac42984eb07f611a420c841b1412135c07587fd0b8a10642db869b195a1e542d981db027e30041ac9693188d04fe2db813e81d716dc332814b08d2106420880eb180204fe3748cb081d713bc33280eb0b6e052c2348419141213ac1fd841d023e04fc01444ef8876052c0fc81eb08d210440018499164211aa234c4eb07f61994208843b02ae1264429928b000611ac0a5809b0b6616dc224884b098613142b9878d0f2a07ac0fc80eb25e228245e78cb11d061b8c37484ef1d9e30045bf834f16a64e7c2348c1889d7104421d81570932214c332885b082210ec0ab849910a619943e2858b10ae04b40a5809b0b6e0fdc20c841b1412135c3178ded15c232c42db8a0903b61d343fe8c2d0f1a3a0c3918bf68933052c21d8003082213ac24c844310fd13ae208809b0876055c332886d14060fd40a5800310e22eac21a84c32bee13143c684eb03f203ac07792f10cca1a6c1fa814b02ae026c2db8a091d0632b4277802909a6100463f4bab9e6a14646d1487190da0fd42db804f023e2124438884b08321074504802909ae303a438c11f009e16dc2d1814310e232c43718a6d86b63b3a531c77f098521c620c8be10f1a130a275c5b711be29a420c84eb10e11266208809b0876055c332886d0296000c2db8a6d0f8a4a8c9cb8a63175613fc79184991a092eae332814b0876000c2db8f351a16126621a849901ee1174534486d88ce2124027886d18a615bc536ca6d0a32143478c4a6d9b2e13fc6c84a639a9613fc6a84a0387ea19940a581570876026c2db85ef0be6106c35188710986132423380e718fe2124534804509a6113c3288cac90ff3cd427f8f2283230644014485390a6145428884ff1d7a15bc75848539d6e142428d8f190ade3cc2332c5b90822327c2dc86e30dd232741ad8bfc88d711ac79a414b8b7231740ab843b0006026c20887770b66076c33283fb10a613ac4ef8e8310e214dc21284d70c0211c43fe81f303fe039c2c3879714b221fc63684d318aa052c63886e318de1eac618965f2c1921fe3d38c710dc631ba438ce830986132423881f92d721802433c69b2b9d19962db8c6102ae10ec22e86650f1a1efe3c384bb28d21502332c14f0876117421283f702ae026c2a087850e1618bc3fe847113be1802317c1f3097a162222ec53f0a7a07e43c684c882af16d422e81570876104465d85b50b6e329c37196c5197111762da85b708ba18bc2db85b508ba32ac371841088bb055c21d800301361044332885508ba106421287bf0cb2219610b85ce90ab599438395c489b7511c1ef407d80fa18020abc5b50b6e215465581570b6e16d442a84db08224dcc3d48baa90ab10ec0ab84db0822199420c966708b9199610b9665252e1df43bf85432d2a117226dc15708764dc40ab84110b6a1ea426d41578b6a055c633446b8a2a3b0a0abc5b50b72325461493ff17a210ec2db8ca7271e306c04d841102ae32142358cb709a629bcafb80e709921e3433a854308f657cc007884916b2092470c85151c0111ae61485b90b6a325434d93030986027c22fc67108f5055e2da85b9192a30a49ff8bd10b6e329c9c78c1b14220fec235845f03f2054c0ab84c908025794224804116b211a6124906e88bf5ae4978878d0e16130c2348600887716e42da85b708be199421d8ca7192a4a2c42a852d098657dc34d82c090af215c75885211b21215e28488568f7f3c8c284850d0f7d215621d86650b6a117c2db8ca70b7232543a88c2918cd1d4626184c50f1a14d60fc85448877117c00184110ea2215421d853510b7130c262878703e6162221dc75108be10ec42d84c2887721540018411087210cc21d8ec31a2a182c28d8d5b1e81216e42a87510cca026c20885b710b632c4371855f1d9d216e1fd84eb0aa63a0c50d86e3143d2156332885518e1215e2868d7e90ab19942db8c6108221b8c332855718dd214e2db8c609097130c262878717b11f162c085830f0e300a3a8c5b90cca16dc6478411193e1b8c429474d832e502a332d6670ab615443a684110dc619923a6c5b718c519962db8c648b5332043718c828a9716e42db85a888bb16e42da845c89af1d343a8860089ab1a6cadd446d8d361ff222fc45f0b7216dc236866508ce1354648854b082113562db85b92cce323a236c66508ce16e442587c510aa15342a78ca508da166c56e936d0cc111b642585b90cca119c42a854f140615343e2846d09ae026c20885b3199a215c78f84d50f5a198242bc5090a1a3af49ca8d9c89ab0fe426a48558b721994233884b10a732742a98c5c89ab15ec27584d48f8b212c332846709ae000c04d84110b72214c3e285531939214e2a687c4909719942dc84670aa210443718c9e8ccb19942a885b50822212c65c86e31975212e2ab86648f8b3d0428d851f0f7f3b0c6d1804f24f519962db85b50822199465485b50b6e) (ReplayFast.packedGroup 6 0x44c088862e8c9b31d4137826b1a220c9c326466582f23cca326c16d1b3d190e36486c70c5f39d4a918f208b8f4884284921a8b8b1714844850921051716290850b235d16ce30d92d48b53372c11b458987c643ba19bc2cb0e921e6c372833711761d7a19bc81f104a0cda2b9d57f01e2194a2a5c18d042216840e645398b1e22f2208c76b0ed21384294856b04cf220c43b41db87aa1a943cb407d8c6210a2001c539000615442db85b900fa14e4001855b18b1000e29c92fd00fa000c37087730b7216d40ed876f0b6e10446468c3d18b6152c2c58c99042e5994abc8c9704ce169456c83a508d5152e2e485388823000c30c85390b124bf403e80030ee616e40ed876f0b6e152c2088c3b0ae62b5a2c4c5a1269515ce64986e10b360e94b33846b1921104600186cd0821152e29c8003042e599437745398a7216dc2dc807d191e152c2a98707000610442b9458586b6050a2b9c54b06b635bc001454b8006528c29c85b70b7201f4647855500064c943668e62832306540c845398b7201f462e453586b61bda277c14f09d3082c0bd447186321bda234c20b0395052ea968a6681372ffc3b0407d813601f4001814b0e621bba0f0c61925a9026e03e80030dc21b4c04d81e10f521ec423485470aa21dd42da81db0ede16dc6558c45195211c4558446980fa07843d887a90136000c36986e10ee616d40ed876f0b6e11a46558c45195217242c5846b08e316d42db8387074a0e3c56f925b185511ae3b094172bfd11a603e80030da21df499241e1813616d403e877d0efe000c36885b7194e078420c8c66813701f43bd877f00061b4423484670bea1b0c04d4469898618bc3fe41e18a6a13220e9c5eb0d15026e30c868280fb16dc0e9807d01364dcc63241d3813601f42db81e1278e074c9b98ac288bb230445895b883a7000c0e9871702961bbc36686d10d9e1b1472a86f305de16d42d985b708ba1e5c6648cc3022e13a443a881b05ae0e6418f8cc488bb026c0f08c0708b9078604d807d0b6a16dc0f04267a9c2000a0f0d37318bd026e0e9871700fa000c2da85b7194e026c0f08ae11cc61b3c368858483c316dc65885b30b36333423485b70b6a329c3b981e103b632b4a708cb10dc2119c9e687c5185a1b441cc86ef04ce187ca9c409b80fa16dc65885b5194e074c38b80030dc21dd43b981db0ede162c731875d0d8a1b3c36888c1117622c4412846b15c216c423f8467094a12ac2c4874d03e630b4935839917e25004a138cad0136145c285871b1de6190c5d4446b8d9e17d430c85b50b6e329c459868a84cf2ffc99341d380fa000c370877303c2076c3b785b704ce074c570846b180204c423883872b4a32c2238c2670b6e01f40e98ae108d630040988ecf000611c46bc83550b6a16dc6538c1924c639641658c2d09d7065c3aa838088e30eac658446b84ce01f453641d384ce01f42db8ecf00061b843b981db0ede32c40e98359188e11ac1efc75f118a20ec1ef41d384ce01f42db80030b6a329c7678cb1031a30040e9847102961bda238c5b70da61b3c1aa8381183230b41c982cb1cb1074e001814b0dee1b3c2db826700fa3b3c00185b30b6a329c5058a0909d6052c37b86d306aa306460088b31bda161463f8471038e074c2778cad0d365ab49669607198513be2db84d318fa3182275c64d000511ae2db8cb107462eda133d37300fa16dcb338c6281d7127c168407d8b6a01f40f581f901d6099c23592970a9a153c63444698d3611a2235c5b51972319c212c7070aa64bc2133c0eb00fa07e400185b50e2e1094633841908d6099c2a392f10d9a1bba133c5b500fa03ac2128c67083203c45e881ff03d607cc2d9855526c24e3c1338c1b1c3209245ac44e7888e21bc227446b8c3e184c2aa8446884b01f40f595ca81d701f40f595cb01d601f4212870703fe16cc0018469ad5a398a212c1ff03f216cc3cb846907ee109420c800313be186426b44698a8a15ec26140eb80fa07e43c684c10a86155c3c6807d03f213042a294a3000501f603e855508d211ac07584eb09ce1ff2275c0030d361864ae144e788ce315226ac5eb0bfa1bba263ca3909a62d7a234c47f01d6000c234847109331864345446b8aa201f2234c7fd08bb052c26a40eb80fa155403e85b501d510ee30986ee81d71544633409b8b6a16dc7538eb11a76045c27488731b5101f6001809b00fa1e3407584118da24c92075c78d2b66000c20886191d0501f604d80030b661ff426480eb084a01f2208c5b526e2284203ec3f9000610442e386190ce2127c03e4411800616d4508815787f21864434409b800616cc04d87fd09920fe42388419084a052c075860113be171c2b788551cc503aeb5686d10d9a07ec2a0409b8006186400180eb0da21e34ad9869f0d46026c300414b8c32000a075c78d0f7e117204dc69b013611fcadd409b8f0e026c0f881e9252e27c423385390989026e3c692f113a6301c4ef400381d610ec9b880eb087617242dc841101d61ea404d87ad08d210ec97e80030296310c3bb81db1159052e2dc841101d61ea404d81570f5a11a42d0843b25fa000c0a5446999461b8c650414b8eee16e40ed86e318822b741d2960c827f1dfc3be96968137104404d80030876055c09f877f01d61ea43d68c070932130c20c8425080a1964235413f81d6)))) (q (q (ReplayFast.packedGroup 6 0xaf422b8ec104da2c2c5828ae906360e2c73e4475858a07fc0f683d307aa0f3c583847184da0af47608457a5a65a42222d4e519e10cb63148648815705341e980aa846b05341e9871301571e5c1a4834d06f23cda005c00b1bca02aca728d10815711141968ebf0156002c6f282351e8600bc2388c751e1e09b496880050bca1c6cab78efe888b08d463a832d1d7e115ca0788470f9e002c6f28f43005e11c403c432d80164c646f240ab8016379498c8f0f1aae03dc0f78071040204340fb800b1bca08d4a4c81cb1e8600bc238862f18ea16fc2e08ebf07da115c303940f2a8220fc423826d0fae387c22293850896236451580ab0f6908d60058de50c2e0cb475f8235047d115e787848f08ae355a196c00b109e3792111c223011e1ed211ac00b1bca08d47a4832d2912367c2858f20822f0144311400b822e3afc782800a844b12c459c411788ea1b0423a86ab022e3444307822518ea19342ed92c11d1111d6005847508ae3c3a23ac1171a2211c43078225115e51c4423864d04d21fdc70f8d490c664b7c7a482ff1d2e553c07a88cc88af16f42e0847f09024bac77f41178c1e00f400582250b7a170408b864d046e1fd442283ff08fe4bac22b4117801616f408b88011dfd0da62688bb2822f3c3c2e08f450d4a3b7a005cd57022e344400583691d7d111605d94d501223934a948efe8017170408b8d11044a002c3268f451dbe110c23a8f0f1dfe17042588b9a87df1b04a39400b888a3afc00584751dfd002e08b8d11088a3afc6ae8edf0b7e1704005860d0c123d2463a94892906110c7878f211e6612c42928c588017355c04881171a22111475f8d5d1dbe0fbc01a8225043e08dc3fa86430c5e002c02d83270b9631d2321cd5d1dbe367c16c93952a1e110c7998f210a4a388a222c1171a22355c1b4c5bb0f1e170411a8f4929123c8428584fd05b23ccc7a284450e66510211ac5210a121b146cf41179aae045c7a486431dfe08d423a8ebe846b54a4726808f0c1a00d4112823506d21b1e52488ae8c87045c7a4860d1aae16fc2e0864304d2387c9c28edf00e2355c10085bb03de170411a8f0f021a54ba332c6c10cb9190e2388035044a08dc3fa87cd046a01da08bc11708e316fc2e0805700b228ba08bcd57022e0da477f84851e1d0da623f94c684731494a4941179aae190c77f95291c9a023c1b48ebf0c3e522479083f3047218bc08b84711b3d190e6ab822507e202441b48ebf047218bc32144719cea1b4c2384239806a089410f87bd0fa608e2321c61f00e2355c10081ef0b82367c16c804f24f610d4787810d1dbe03dc2588a4286d300d4112860f115e211c3eb8239817608d607b8f0e844b087c11282391d7e0fb401e860f06d234443638eff046a190c6ab866505b20244244862f115e4ed402a80572cd239ac70f4643846a4fd43638eff06d2344411c8ebf0c1e00f41528e1f1e1e09a402b848129f108d63638eff06d2344411c8ebf0c1e00f42df85c11c9a0a3c14880930cd63a5c6ab8f0f0902190c45784b1108e3b7c3e793851c3e08d467346c7844a54a472682911bc2355a1b4c6c71dbe3b142f683691dfe55bca948d57052239321b4c2250b821b1c76f8f452cd231d41358f0f1d8a18942f782391d7e00f424083692aea200a363c2391d7e00f411286c718ea59a402d876b1c9a0a446ab8de10e451dae11286c72cd2016c63a82391d7e00f4a9487239dfe3c3c38dc48109621f2c95a889a8d8f08e475f85bd0cca355c78788011dfe1a9624084b128b220fc3db92871e4a387c319806125c638941528e4c8ccb0a44726862b8ce61a7a11cc22529123c841f9821f1e0a355c01a82911c9a54a433994850d823bfc3558c752cd20b6404886090bb609ac324862f11321b1c3da42259e920894726828f05223a5c6ab823905de0c0c17c8d9f257e39d211cce4d0b7a200477f866b01263c3c7a485bf0b8208e470f93851dbe12c4315803f020e018404586431d7e12a43324643890258cca2c462b9e1e16f44008eff096218341178f051d7e1204b198e0c847339342de88011dfe19ac1f88f0f1e92190c306821f046a0da475f845909521994688803104721fb43f586250c5519967a487810b761e3c2e08107086e110c2208edf18ea3ccc3a084b10e32504c63c43698902385a11ac26b04d231d468886c1020e553a112cf492a523bfc11a86a5044a355c04883690a423afa1b4c673060600e431795291dfe0fc4321860d043e16fc2e0871b0fda08e43918e1f270a22dc76f83691032002c02c85190cca344238dd5291dfe0fc440987b506d222dc70f86c780b6015ca9b436986c20da416b8e74844b3d2435283030c5e54a477f83f10c86183404c86c70e3639d43b58813044a0b5c312862b06c22eb470f476b860600e430687ed04721dac391811b1c3d1dae306830300721fb411c85ed0bca1c8c70f82a527e6344428c826f1e6631d439f843f26d51c8e135826918ea172c688471baa461434790462b8b7e17042ed862b18ea3b7c21a84288d8f3afc35285211e911b16a878f208d4b3d2411a86730d4a1a7c63a46a59b3e190416c8d570132011c0e080d508fe0264aa884a906d23afc73a82f91c2e09bca758d10846b3d243c481f71d2e0a546ab80990ce60a2c1c095231e421a7c28682348d3f184436086848c5f) (q (ReplayFast.packedGroup 6 0x41ea13bc27705ee0bf48d14277a1360bc4844422185de56d20d3c1810732069a08ac5952b0903ae2f285f50ded02f6137958a816f0f3c05b8e9101d60f441dd40b7816e08cc0f681f5070e04546ca80bd047608840ce81a11a9e533c797423b839a533c0e4422181d6088455082c507aa2a741248a78844302f408a8d9505fa0bcc6ed8e4f1cdd02f608a8d951e720c0405e81151b2a0e1c07583d103da07d41e7949d1a9d045607580b7046604541218dda822b02dc11981150b1602dc119823b07a203ac1e993991cde0bc41c381ed03ea345c11081cf162108ee1e880eb07a64e6473782f1079e3ce411d8f2f0eb6094e5f18be907162e0211dc0b7298a08ca08ad4c51e5d03ae0758e6f022a0c2c6ca4115822a3cbc0758e6f2982141c78b4115822a3ce40758e6f29823c5c05b8233298a215a08ac0eb1cde02dc11983d107a61b4c49782ec81d703ac6ed80b7263208ca075c11501d63a4411082c507a20f4c1ea83631e510886147811481d70c7405b82330c3603ac1f88ef709360b42075c0bd1a9e0c6c6ed94a71c8a0a4404780b70466186c6ca811100720bbc16282212cc23424022831f1e72223c30687ed0f6a094c02d866b1dae3bdc21b849b081102f605b8f05046502de05b80eb1b2a08ec05e83290a423ce205ec2771cde03ac6ca80bd0152529c72283d103da07d41ea8e91039206741b18475153d09de11d8309016d08ee07580b707fa08ec7378e4f29824df479c423ba9363a44a538e4506c603ac6ca80bd01520f440f681f51d22072423840eb816e53bc19080b6817b02dc9ab8d4e816f0ff405b80bd01d6353c128832b10b503ae05e80eb05de526a075c0bd294e39146ed8291016e00f4307823b0fea1f540758f2f09261474a508d9503361faa075cddb294e3914148860f007a08ec3fa8845016e556430c80eb1ded02f605b8ddb19ba39bc01e860f1d2209dc05e811505e20a5411d87ed10261ffc047836304fa1b2c98f85df1e2e3bdc16b86d10ade043c27b42779bb633747378e91016e186401e860f07fa0f546a7825127ea39141b1828f0d963c5c36883250ded02f67978ddb19ba39bc17880b7007a183c3c581f5052a124c11d85030a3a1fd478b8d950faa521c05e85872956391205bcddb1e7221a44368e91016e0456a538e44816f00f440c87f50a363cbc3f9882d0faa1fb440987ff052a337473786c905f2332c16283c5011e0d8c169932b04ee4c7c16b8333066a199c334829f1dee045405b849f10aa36b2436cf3907a20f3c28d8f2f0a4253c46ca48699bb6353c4348e91295e146c797486987aa4fd47228cdd1cde00f4147888d06c61fb43ff931f1dee2154400485b87a20f3ca5248578a1a36523f5c3d1079e3b82129c81304421b2408887eb0f6a094c71b48558a12146c78b856f1e5d214e2df943a909f0d2c132481f8dae0bb240dc2ab25c514ee29d8430903318347744803854a39dc08d47d38fa6147c289913a8fa744fc28c91368f8b1e7c0c1859510091efe2a392fc8f7b37d498847778f3a51ba3bac0b505351dce130825f0bda51ea19bc393066d1dbe142809d2bd10b4e364836305a51dae2b884f08eb345ac59b47338dc62c8a391c44112f91c6e38d939b22411c6e242848f22211b1624784891ddd074e2fc81d28d4b123c01b83ff12fe02e2326d68b0959190e3218bb1071e2e32321c3a30716309a317c1272bc250fa311c22f20aa469c17b90a88b8f181c892445789fa145482344458bda179432d43b18b8e47c21d7c5f10bd2196a166c5f70bd21a0a146c22b2cf9093e94f926c849b0f543d6869d0f2d092ea1f81c8816f0ec405b83af0eb208249854233888a36fc119824d04960a34a7d8035059a35f41278ce31cb9093e16283d305ee115c1278b74859b11146df828d006a53ec126824b04660b141e883d32732397422b824f16ea0be47638d1315d9093e11082cd0596092412789391bf5115e1e983d516d60b2c5b6428d849a092c119844507a20f3c69c8ce304a2525c72e8e3306c6529473e424d888a190c22b8250849708cc2228ce31cba092c69c8251292e0934719424b85de11146df83d5079e00d4125823b291a53ca125cce31cba092c0888d7d0c46338c72e8233049b0d8c18e8e7c84971fb42228dbf006a53ec1e9824d12760f545b682c504421ed41258aec849b338c72e8233088a36fc16283d5059a0a3473e831d063e35f41288ec7007253ec44787ed049a24d41248914849b0b1411083d50f6a093c1268ae8851b18bc119c4451b7e0b1411083d107a60f54146864d1afa094401c94fb0c862dbc49f8249049e1a9417782330fda1ed408881131cba52fc75746a5888a193412886431afa36fc1e88b7705ee3562326c28d058a0f441ea8f1108af0f441e784570c8639f469c81c1063a0ee2146c44507a20f4c5c1864319c609441468e5c8c8711146df80a9294e33da146c3d307a22e0c22b8e7d063a0f4c1e88b8308ae39f42228dbf17a60be41468ec688af11146df828f0c4511169ab8de71cba3d3c6be8457063639f422281ed03ea34e40e4819d08ea18be1b18623a94e38ca23ac2c507a20f4c53d447185e60674551445787aa0f3c15e92c9047a4b92222c4451bce3972222c445058a0f440ff81ed07aa0f3c22b84711611115e23a82c503fe07b41ea83cf0596) (ReplayFast.packedGroup 6 0x69a4a5c9cb062626e4506819b0632252c1ae81a68633009c1fa801507f62a845a491bd232e422c27f8143063247124dcc9c716da26e4b3389bc96eb0fd41fc83fb245a12249054b6f87ea0fdc27e84ff0a4a47d222bc3f507f6115c81b84ff207526f60d383a5144926e60cd85fb004e00545b782ef028626e41a882e8937326e417e89bc96df0d741ab81d696db0c4c5b64b6b87ee0fec5b54b6d83362d2454f4b6ba11a14948494b49804e00541fd8b48938f066c4e58313004e00541fd8a0b138e2a7c5a4caa109fa14548cd909323c60c640a149c78bf617a42fb85f1143a0d744e381a692970e844a54aa187ea0fec280851723792a7e1fa83f707f646f429291b693bb0fdc1fd90270a4a40b24e8c089089127361fb83f907f6471c29291d09397151c40249c7874225424e1c79f07b526fe15d95ac937b0fdc1fd90f70a4a43ca4dcc3f707f6420c292907e900b0fdc1fd8d72865702bc40243138bf617a41fd89b909fa145c4de86f706560c4c84149bd9372145427e802707ea00541fd8827169246ba4dcc02707ea00541fd89b9104e2d241fa83fb234a13fc8d349b98bf617a41fa83fb0dee0cac189907d0a0246924dbc1f70f2d2676223808a92ef183cac4494783160df2437c4ab01a9218e17786f690ab0bfc17e90c48fe7132c4318b210581199632b84468bff21bc42a93dd0bd217c44bb85ff133a19944a3892122e209a43f99138928f2484137826d128e43624ced3dd124226747c88fd104d6251c7c2499d87f23f0c1fb8fc127ba17a42f8865d164258647e34977869a21524a3c5e926020c8c47c486f90aa4f741fa8fbb124217a41fa85f1128e0d3c32f920f04de21ba4a3c92107ea17fc8b0826910df4e0488b4855a7ba0fd44bb899d10aa251c88b4855a7ba26744bb85fb004e0fd41fc83fb136e448c89889b9131a0ba487c82cb133e159489b89bd221221bc013801510a926f687c82f5137a44ea4dcd3dd133a26dc4dc83fb133a44c4284899d137e24844e185e90be22b0c0d3937f06a6436432f826d2271270e4bb839f13d126fe4ce83fb226225dc88483e3034e142c182881d137e20d446e950b13c251ac4f149bf87ee0fec6b289d906aa58144f249bd8bf617a437b49b99f0a26de9ee8977128f24841188946933b17a400a92729313183c11b495f87ea0fe41fd91f90a1248a24a1c56508c523e61fa83fb26fa4844453d0c50a164902443c9991aca283a431c3f707f257da0d3c1a713a1209e2a3965a834f069c4e34779827a07220d3c1a727e226da0d3c1a711f2086416641a7910e2b0c4af83cd034e2a844e689890f36218c4e388a7133a1de44139421128526762da85b91386301c4de48a7938e229c4df88d7829e2772453caa1139a1e6c4318ac312be0f344c483fb07f226743a695bf1385221e1fc83fb0e922a7a431cac312be0fdc1fc868f0d2a130c4de41a7859a271c0d388d710c657444e64863938e0b3459089bd10c60fec1fc874d133a2b0c4af86950b7226e42ce898928e9069e1fd83f9138e0b3459089bd10c61d344ce8ac312be037c4dc859d040a02c426781a690c7270c4dc859d03362b0c4af8455114e221c4319439099e133446b89cb16a716bca364b2187ee0fe45244ac3ace60ae45614ae195c22882588c27d04ed2c2e1a1826493bb0fdc1fd85510a7d267e1fc83fb133e1d344ee4b09a27a09bc8064b07932a35945054ac395860adcb394b059eb23d5c7a94ae19212165450947e58b3624220d3c7e50162069a561cac315bf17a42fb868a93130fdc1fd86ff0dfa26246b289be95872b0c4e388d715ba27442cf89c3289a23e42c5894327921e6cb3389cc95bb513401183f5002a0fe406684ac95b316845364ad787ee0fec0a785550a7d153e383854f2b652b0e56189b7075f0fd41fb93dd0896157c1d74ac3803a005404589c70ab62a84558c3f507ee2a8e1d7844689971a9c2654aa1acce271a54fc99d0e8e1d344e144cb87ee0fe407884ca953b0fd41fd8a7ba47e4834284924894db06348b74a6b8b2e163450b4a498d36130a521d44d2ce528be105813d0399280e17f90f893e31d1c9d4879b0dc62204ae049d38db213c243ec6570aa621f2406d411101a072a4bfc19d151524fe10594049277082cad749398b362b4249ad309039524be008800f036e066248ac91505fe09da48ac91520c60bd4828491585e60c0487f48d9893e1ff21e0c3c106e64c52459cb27066e2d12456c55125f9226e1c7946e911f0214b13488d8ae21d5a23ad05508e9220e10d966490ff19b4337879690ef575cad64493abb647648dd849320551f4e3e9905c849f4a2c1274875831a1d5a439c62302524a7a438c7a926c921be88b91310a164172436c8c710da422c28a909a90db145c28c91c490d342a428890a490b719ec1c048578f760cb242ac1c5028520b631c870708612066247803707fd1fce190881906461fca40cc5150a42430a3f9d0cb0a2e492a364c6c91b891fae25194d68177024405d47b5899e30fa365c4cf16a11b2625581cc8cfb1a6cafc466981ce11b2333c14f0e0e155c2a046238e2649d223ac623223911c63a9838488131c9c377424f849e4e121e2c61726010cd613593d48667566c52043298cf215d423d42d7814a19f414442d3ad6a13da14fc361077d09f617c82ff0606))) (q (ReplayFast.packedGroup 6 0x27bc4c786ff028e0a7e46b89ec834f099c521802784ce03f418981a7071e238401386e30bf617a4377829f019e47a42ad88fc853f0a7c189c0270f624dcc47e426784ce009c48441d583aa0d9a133c31314da099a189c9f30b46099a166c8bb0eb9099e1338ad713c1099e16680fd11c2033c50587df142626540a3c14704ce14e2166c3f707f6359433288e101fa1e6c3a485fb0bd21bbc1e483f90dc6282c3ef8a130a721384417922d243e225425a8a9f14022c8450c40fd804e244407e814587ae27e207ec3f707f605146b28a0f0b6e009c48880fd11c20b341e483f9082216d450b88bd144220bc4a58a230f42132c44a8313140916d6013891115b22882208c58b14da29aa0a2c0271222288456c841113f229ac013891114422b6450b88e1079203f44cc8145140a10444fc8211059a033ca06888510f2051c50784cb144655e44f444cb87921e843484411804e24441ebc219144105162da82cd019e0fdc1fc83fb09962c844b88a23028a1e8444a887b028e1d4450743bd941e2b5c4f440fd87f20fec3a1874b1bda285a013c0fd004e28820a2c6950d2628145908a22804f238449480fd077a06040cd8361004e008c2dd85b907ae1e843d18a231586069c5908901043a167c0cc8a170e3e0f3c067801d004610440a289be8b730fe41fd87430e96285c2cf858087af23841e4892901fa0ef416683f707f20fec1eb8a0509962c84603897114461d443328a170d26248c50743d791c224a407e83bd059a06041eb8a231202167c50b85b912e22b0c15c838d11ce0cac4aa45b98b720f2434a8895105e22f438fc8d7141d0f5e07e86ab13d2156c55843bd87f20fec2c58591142e0ef451040fd8b3603f21ded16f0b02079c3bd85cc81fb17ec2f486ef0e9223843cd83990dc61d8446088b103360d841fa83fb12a24d744b283bd07ae2b0c06788f90bd20fd400a83fb02f21c7438f944b2c6e49cc9bf86ff0c8258c407e49658f360e643a486e30ec2231441d835727b6069a4a8c74911c21e6c1cc86e30ec2230c3f3819b004e0054096814326f20d5c0d349498ea22812494c9290e9217c44fc4929929224a24a5d3f113d125262cc859b13f124a647085f113f21e6c1cc86e30ec222ec462882510764f6c561896528422522491d5bd11791a4634895c89233400c866414789c2051a470c8e11439243685b8509213d2406a368adc91c359cc3d6937313c922ae1039418859b0fdc1fd86fd0599228e1da8946910f0f8c84d480587c63e323efc3f707f61bf437f8b068f7f0edc7ea46658b6e16d450345f188fe2b7a2c2c74d13650b3637f888681fb0fdc1fd89231aca2462067c547100a151c06785f1186a28842a380cf0be230d407e8027002a1f942c282cc8be3033c2a385c912a22732166c0cf07ea0fec2f840fd819e151c07e945d059a282a2f8d251214a140490342cd8a8e033ca2e8a6d059a04f42f480151426138493983551252033c00e85f107f60994332913322da05b41348fcc8ccb151c1fa83fb0a1e4d448af816d04d23ee2166c547019e517453683f507f6494450984e12142144c90340fd81fa0b342fd85e907ea0fec3778826859b033c53685fb0bd20fec09e86f50a92285451289832ce903f650589d904324fc416640cf8f7e27843df89cb019e03f42a38665143225440118015129623840668a9f078e16dc1fc83fb038e06d41aa835d132a069c38087a504120f8441a88311042224c6088743059237b41c08a130e9626ba332c54707ea0fdc33287bf1396254406747bf8f7e4fc44e58a0d019d1efeb3385471562272c067854913c91ac61d287c4819f282c06787bf034d033e505854713b2252c07e80a9004600544868a0f1202033c1d2859f0f8a281a07ed38101f90c4e34784c281fb0c4c4fb89b901fa11fc2a48a1d06aa26541fc83fb0b4e1d344d782cb06b625ea1e6c3f507ee277207ec9b913c203f44dc89f70a8e0fd41fb84470cae254207ec9b90a8e0fd41fb86b101fa111c4f043c7878e0f34561896a8d6326e450c46af8e9a26ba07ec9b90fbe25ac53189f706260b2407e83f70a8e0fd44e889e081fb2a7c320854707ea0fdc1fc88e101b62784224807101fa134450084c5098607e43c686b111461abc3ce8a208d63036c54f92e70546091c1a4899525b224a207ec58b0d6222ac3ee882f01fa075410289090b4628849d38a128fbf26e4320854709962b0c5008aa111c21f7c03893dd13c12a8607285e90be2084c08680890cb92a7e34886931402132c4b54a6393e626e62a389b913ee28362a4966713c927de2a38805139927763608446939b282c2a389b913b126f6531937293734fc41fa85f107ee599c988844692970fd41fb89d08627272c4a58313120224364ec8a0b27e216941664457a3c613f48e2431984125062189c94b0626115c2fd85e907f628844868a9f06322a8428a84fd16d6478c09e86f6921b24344a8c549143924361ae81a7074617ec2f485f70be2254222bc4570a9227a451287a926e5115e2a484572cce24342d289f688af17ec2f483f507f626e448686ef104e115c5b78b75027a568a4dcc9bd08fe0fe41fd89b90b5e0d743a681a7071e23d24dcc54710e1252e4a585491371271e1fa83f727e22a8a4dec9cd13ba122454f49b993960c4c5058a0f0336151c18c83a525fa) (q (ReplayFast.packedGroup 6 0x245c2a7d159221e09a47d9453592ae1b941ae896c834f065c0d344d58bd617f429a84d48a731a84159452986ba0d5c37944cb8006084c09d93fb28be02fc08644b583160eec0e844b38ece1da43b244798006041c98e445d8d4e11e21fdc38106fa0fe633d8bfa87ef09b413790d887eb0a9415f43d78e4a1cbc3cb43cd98e22b142ca8c6687931e343bf8740878f1c1431f43bda6fa232441388a68763011404543af86fa1d5a1b3c26d20d90ce6001874f0ea6193a189c51509fe481a166c5110a1e13ec90542a38b22166c65d4267a05647640cf909083bb081c1028a50834f08b411587550709037e3088682819f4f940e440038bd217dca188002803b09947c14015ac6258da001c01d03ba007400a82cd04ce000c1fb898d11ba522c15c89d712c6037c34a82490546203c410833913b2153c4f0401d93c600540d388e2802b03d400a81dd00060d741634015819e005400e80f5011617fc001855d13c10b36490892b03bb0774001429f8f4e34a2133c355000507762af83cc834f000c06780890abe17fa0a2c7ab0f4e0b0a013c6ff2b71008e270852903ba4e72001c0030bf617a437780cf07ea0fec0119203246e48ec28581711219008e01183d711c1008e46b80030bf617a4377802711c20fec01189e906261b8c91b4003804e051400188d70626008e2ad89c68007008c001802707f20fec16641458046000c01383f907f60b3447081450f360fdc0d385fb0bd21bbc1fd921f04ce12c479380cf2482000c01383f911ae156c4cf89d711fa276426186fd0d1e56fa0a2c3f7034e17ec2f486ef07f6487c13384b10046000c01383f9136627a43a681450b55069e47086e313d2000c47086e307f60fe401389b30e9a008c2d582670bf617a437780cf07ea0fdc0a284b10ab60ec20a2c3f707f226f450240238006069c13385fb0bd21bbc2f888e100460fd41fb83f907f60514258829f075e0d9c37185090a4227e450290bb095a57dc5f343678006069c2fd85e90dde0a7c1d783fb06ce49121d7c02707f20fec57087e50b090d9e0d3800304ce17ec2f486ef028a12c414f8027019e0fe41fd8503153a0d9c1d789a70e9a0ef21d7c3f507f64d8c0678a9d02de2c841d7436787ee0fe41fd85610ea2275a14fc5fb0bd21bbc01380cf07f6235c14f83670a062a742ad89e9133e59d44ec4367819e0fec92292410ab627a42cd88fc853f17ec2f486ef11c2033c371851b13d2156c54e414587ee0fec0a2851b0a1248720a2c3f707f60512001c29f00061e64b394145a43e140c91140038be20a7c0a2836714da099c2fd85e90dde23841fb83f907f60f1c509858f2cea491450580030ea20ef625a84e113f90d9e14f802711c21b8c1e489b2853f23841b3829f0b4a0ef41ebc6e314410ef61b3829f034e099c2fd85e90dde17c41de83d700760fec0679241033611740bc8fce88bb0fdc1fd921f00b21174255904688bb0244208c0f72a310f5e0d383f70bf617a437783fb077a487c06792410336099c2f890bf0386411c048803702de3f3c07b80592a310ef61b3829f0b4a099c2fd85e90dde23841de841109c211721dec5a507ee12c47738a13000712cc2b384e1077a000c3cd96a511761f7c449429f8bf617a437785f111c227e42d389ef0dc60f5c270829e87af17c406783fb2482170c9b989d486cf17c401383f907f60d9a0d3c5f1004e0fe41fd81a707ae0d9c1eb81a70be2238426586e313f2169451044cb87ae069c2fd85e90dde17c41fa83f707f20fec99a920b0822138426589eb0ea227b2265c5fb0bd21bbc1fa83fb2416069c1eb83f907ee4cd420884e10b4a117622e84b593f62b5c4eb445d87ee0fe41fd8751141510462f889ef0b4a284a1ebc1a704ce17ec2f486ef07ea0fdc1fc83fb14da0f5c1e49215266a482c2b287f313f90f260c58983076e28ba0d3c2670bf617a437788e107ea0fdc1fc83fb034e0f241eb84110dc62444aec8591240e47cc27084b11292283a208c3f507f648549058565120a166caec43d78bf617a4377802711c20fd44d989ab0dc6163c90a43c98bf617a4377802711c20fd41fb83f907f61d3442589b3134e1b8c99a41a78bf617a4377802711c2033c1fa83f907f6069c90592050dc626cc3a683c8834f009c1fc83fb034e0b3635785aa834f033c1fa85fb0bd21bbc1669211004e235c1eb84e1034d0f5e06783f52422156c4ec42cd804e23841fc83fb0dc626cc3a68a170b56138438f42678bf617a4377802711c20fd41fc83fb059a47dc8ff86e30a0a260c28689b304ce42743a68a1709c2283c09e88d70b550d9e2d1874d13450b362fd85e90dde0fe41b382cd07f648b428182670a1642bc0e1903f07ee486406792310be200540b7813d1f8a03dc02c88cd0c1e49cc8934367859a0fe41fd89830a12148409e90ac859b17ec2f486ef11c2033c16683670dc6146c4af8267079316ac2ad89e886cf0b342fd85e90dde009c06783f907f648b4918850304ce16ac46b855b06272764270899e859b17ec2f486ef0be2009c47083f907f61d344d988f513461b8c2cd92330b3e26ba133c3f507f20fec8fd922b0a1248ca0d3c55b133d03f622e9592804f17c447080fd0f361d241fb83fb04ce009c56c81a713de1b8c2c783131aca27b429c888105990c4e0d380fd04ce009c47080cf15b2) (ReplayFast.packedGroup 6 0xe4c2ff865f034a09dc08a818111ee23cc13987490f3e226c0ea9418830306141c985ff0cbe069413b811503b2266c1398181284220ac41488250fce204445d96a70eee23544e4828d0d4107660d281150cbe4f6c41892e71066201c412942103b2225c41c87e7059617fc32f84b30dc20e4c0d2822722161614148856b12e50b2e0c2839303a6167c4d6428d81ce49ac0e941d9830a0e4c2ff81a5022a17ac2fc9435134a0a6434281d327720a320c2c277034a197c2ff83930596045447b890311e61d1c13993fd030a07644158829104a242c4178811106215b4a1a858908a619a447f42cb872617fc32f81a504ee045416589c113521e7c139941e85970e4c2ff865f034a09dc08a874703060b2c4cd8273284220ac41488250fce20bc40888bb2d4e15b43bb88d508a6272433486a1a86a26ea165c5ff0596197a2f8c5f1120d0e4e1c9865f0f3e08b4115837d03ce0dfc3bd87430316069c2ff86a10ec6231441d89c28d431e7c2c585cd07b620cc44b89070ec617c62ca8a10872709dc1c989870be208b4115837d0316561c13b81e706fe1dec25585cd138917c62ff81a504ee045411385f904521a7c48e82490be243422ffc65f034a09dc116822b07460eb42ff894711ed197e0d28277045a08ac4e7865f07160e844d88947121d197e0d28115044e17e411589310cbe09244cb8393136209cc86f826b0d3e461a32fc9310cbe23940d282270bf208a411590d122860a4480281070d3e3e3232fc11504ee54aa2c4c79f2cf24f6c467456b845a089c0d484b3025a51420d2c69303a6162413b86a1033652044a9865f128224f44a7879f27b6081c3a4818128da20e4419858b0b3e1f9c41788970ec206944a6850d0ad51abe42c8e248d43074c13b8115053a0afc475944d129d1a4e13b8115053a0af2346c14d0691197e08a829d057d16264a9822d04560df40c588eb04ee16241d289408b1308b4115837d0316069c13b8941129a23ac2acc5950597081c9a942778bd617e41658276872708b4114822b06fe0df43c287c8860b0454114822b04e60e5c8a1427784ee0e4a146c8f3015e234a13bc115053a09dc16093f113cd09de13b8115053a0b042c48559060a244c14685f7a89a074a2acc115053a156416045898036004c2c445598bd617cc97e873f27e2197a146c2770f6217e434f81d328ae4bf4146859f0b160c1449288d111d24f2448f879b0ab224b213bc115044e0084114822b002617dc13b80cd0d1a0eb41d4891911de09241a588f08d1b09dc47583ab06ae24da13bc22d0456228c1ab82768bef08b41158913075a0e5c48d88a311d10e4e50f8393129e08b411583ad072e26b445189068727253c49388df044e00842fc80130726033448380af0d3e17c47f84393822a08b411382290456228c4d682732286437c124823113260d2c4bc4305844e08a4402427784ee24dc4b98397130109de13b8393075224f213bc953072226c203dc14f00f5045608a85f7124d04562fb811504ee1a4415b83050d2627fc4a789c504121a34113822925b61b0486a4693822a1a4415c85f711bd0c1608a8691057217dc46f81150d220adc2fb894f138a1a8408a8691057217dc357894f0042004c18280cd120e02bc372430590721f7441a88b1103a045434882290d3a08ac15b82b303d607e42fb89df0d5e271434980f70de20c140bd85470abe155450d8a090dfa56e450f4305929e089c114812d027a07044bc839b1f1a0c1432b86e714351bc634886e58d8216e2349c9c50412036407c80a90d251abe3488115045208ac15b85f70d3a0acc03886af022a08a411582b70bee27144a7869d05660364483868d0df11abe03889c50412253c06c8693015203e4346c68d106e1a8650f879f2d451a4e4e28209129e07ac0f98a1f0f3e0e8cb518833112e1a4c2c5858f24ba072c508813d034e0eea349c79f28de4d4c4d681a714211a462f585f90d090c164a7897904620c12347ca110b22241a2fbc1150bd617e40e985f70d091a0e2fe85eb2a361d02332c2092c2917fe4a089cf072e266a2fdd2fd058d17de13b85fd0bd617e411485f304560adc15c869d0f5a513415981eb0b9a167c14685f7128a236c47d89db136a279c05783ad0f8917de3d685cd003617ccabc84310d821294225428d8036004c14645b9844e08a42dacb091eaa3d4a146d373011509de07886a70519051e3808146822b074c2fd81150bee09dc2da8967034e168c1dd813d127516d64b7858f12de09dc4ae85b50b7117ee4b785f704ee23b41df81a704ee25742da89670b2a16e62fd9352822b17ec2fb82770b7204540d383be8b7303242dc45fb84ee25741038969043223b208ac96f12ce09dc4ae879f015216d408a88ed019225a4a2682c28bef08a42fc869f044e16d42dc89171f1a02244b045f1845217a4802826b206517a6114822b0522450c13591868b7309dc15e45b7acb240aa2dac93304ee25741d1896e8b134fc40454585845a089c2b3d1ed22160be48cf427784ee0d444ac45358bd617e4165c2bb0d0909de29a827712b608b4113835712ae245c16589330462162229ac27712b60d5c4ab8391126509de1ab822d0456228c47685fd0bd6255c1f1896f075614d42b386f7045a089c13b910e8acf25bc29a88ed12ae0eac2fe82270bd608a40b6835d0de2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ba42c581f703de13840e5848b0bc2147c28e85648bc335b46d585050a36364c6c0843f0bc11ba62708d8f2a8e36aa2b2c4a91d951386a87844d038204b4270884b1a9a0b642df85bb19621e2443d8f1b0e7e3302270c13d089a07042de85bb0b1e3014374950f025a13842b284fb0eb5159609681711aa6159479e487b8a9205c478d4859aa42163c2dd8bbe8f1316fc2dd8cb10a92144466087351e591d6e6a68f2d0acb1cd416c44e18b7616fc2de92550de605c479e444d889a1594270875b1d1513862dd85bf0b7a2edc2708bb88eb71594425858b03de07dc0e683a907460e5c2c787890b7607dc2de8c05189230bc1a58b9124ca0e022b2c44d0b1607bc0fb81cd2a1e3c2a226c58b03de07dc0e6950f025a073c42c8e8f089a16ec2de8bb919760ea43ad8c05064a3cb2226c48b0b7617042c78c9f18e221e477a84b11daa12a4759851b0a1e3cb4226856490b316ec2df85bd0b82216464a84e1191d21660fb858b03de073c0e6884b025a122c2dd85bd0b1e13ec282850318ce21e442c84b109523ae47658ea3089b10e422648798b821faa42cc48b09523aa2425c5bb0b7e16f465884e1197520c66ef81711ad1159677d85651e3520be083882b807e35ac045448b8b76122c2de8c850b1e322a414cc8b190a165456848279ce20bdc6ef48259e5a0c0c6ec4821904236ac6b482f91ae920867188e7b05ee37c240ec5f50bce1a1a245d4c7103a120c2438ead298e207424584831e0a351a40ec81d1d521234778481d9de212447828d449023015c02c8004901f00346b548058c0a18246f847f3880e101400685e308591f961628e9904d636ea3efc9192286401414890d08047230c41788c110f2008a3ecc6c317111f2633f868107651bb605081732cb91bae37686eb07651f16309873525b91eae0cb875528920e0416b92cb0e991dde01289128ee314d40bd47698b4606343b4464f9ade1d04327876d8c221a123b5c06b260d17ae2ca93c8896f02bca0344558bd6072a07dc71f0395037606e82090166505422a80fb0eda12dc3ec4769841a4d9a3b3c3430e291d9688782fb21dd1d8610581f103921d7605f80c50a69194eabf928b0ca51d4e2688a38893b127497085e5249d1d4624e861b05a11d2e2f986330c6201bc014423583ee08d2397c0972bc5132e09a84ca8e4b0304086402f805e01e231ac6352d0d000e001888e89af000c26b419180060642125c00304951c7e001943e8e03000cb4e46f9800659ea327c0030c9d1bc6001931c86cb000c1b246e580063a0a350c003117d020600180808d2f000c9e146938006516a341c00328bd18be00193fa8c03000c99645eb80062dfa2dcc0030d2d156600192aa82ab000c0aa4535800649ba0a9c00302a500a600180288767000c30041d5842e4f7a09fc13f26e5069e24f94b2804b1a3c29a80130d06069c08a829d004a0afa0d3c181070e0edc0d383b311d6254c4a68559128100960c0818505760efa009c18107c600940ea8012804b0454341834d0d1e075401282490d2617ac044898a804b045414e818107c60afc34181d50d1e061418f831d004a05e42dc8229045618bc1489065229214648a2462f84523f648078519201516e61138229209e437428c90d8804b17f40128227045217ac2dc82910c5e413c86e81a70a1a13dc86b469383020e1c08a8273130a265c1db81a7076623c44c88559130d1a3e08a829d03020f8c15e4683822a0a740c083e3057e0af40c283c28bd708a411582270043451c7c58f788027045414e82bd020e0afc0c28021002621bc36193b30bd518be1df81808bd706041138229077e069c2d5868f1f0d135604494ba830b13540c282bb030205841ad83bb0bee1e24081893e89ab074c0c082bb030a05840d2831f02f205b4044820d019217ac26a45f98d761b0c0ec45eb8006063400d85eb0026102c31783bc89ab17f401285eb126a102c1de41d983ea26da0d2c22d04520d7c0ec85f6830b0aec0d2820d27ca582c08692e5040206142fe85f30d76074c361944d09aa1e142fb834d027a1c540bd855513bd13560c085fd045a17e4114879706920d7c09e83b70396168c3ab4185830a06042fe80250f4e07541ad83bb0bee069c3c284f709aa0d6c0c0822d044e17ac00986830abe05c493d8975046258d423a465f8746270a189c5110625039e07388d88bff0e1c48a430585520c122fbd47f030117c601e89888a7718e429d45e98db21daa2e3c60f0b8d09362dd824c8b67126c2d945898956552a2c2c099279d15b6001829d022a4e0a2b5c79b0ee10f2e3cf92b087270edcaa143058cee4aba165c26f258507961e581e4851b09bcb2642778a32460a0ecc785069107562fc869e834b03240e941858bee253a0c0c115053a09dc15e81810b160614a368690830b0e4c0d28277022a27144d682730d22197c0c281810be2074c1c985ff034a04543cf83db10624b9c412943527722694a1088fe830b17fc0d28115044e17ac2fc822b030a09cc86f81d30d0a513434980c920221a7c2f48926830b06041c9865f030a165c4d04185872617ac2fc81d50d0906061c98185030217ac2fc868503a60756a2689ac830b17fc32f81a5022a089c2f585f9045609cc18290df230a1a140e984ab094a1aac23f901122f61a7c2f4860f230e18a42b494588303) (ReplayFast.packedGroup 6 0x1ce43c824500164c3c0fb8113040234047548dcf0c1e112463a85db102209bc66b8e1700e61fbc26994c284030914005930f089231d42ed81f704b233846e180330402120430383ff107e21043db8815250e1eec25384d10962192427d8254894f07dc6708da11c4a09546da92b704eb026414e93ec84b3176c0fb81130c12129c240803d07fe385c41f826f09f609d43db928704b212c420a8e2500aa200c67444a78c12176c0898245001616ec2e08cf507de09bc66b87ef0f76192426884d3095631da224c07d048a002c25581fc87df07dc0898cf51b862044b1442018c0e176c24081f7281e204441f95410f6e09bc27d8e1d04a907f6308873f0d821114343407d83fa01f41008eb9062b0914a99800a84033c3468681f71bbe044c1fe860f0892103ca9e82692c4a385c07b85651aa507be3f787bb1ba101f60fb8ddf1a1a0c5463a85bb0b823c341f78f0d03ee377c686831518ea01f476d8245001608040f7810d094e3ae42b284ab0b7a170497584e1189d15962de85c108fe120470d4315822616ec2e085db102209bc66b860900e61fbc07a87bb0c921aac2b241fd862a1f1468d81fd03ee338408987170e6a31d4b3486210bb6383c374803d19b61f0467a41fd83fa07bcb16878e8f8b07f40f7817b2a1e13fc68347c1848a5314005462183ee31d427d9668862b188418a878f8226075c08985bb0b7e138e2a48c00862b091400585bb0b7a0c54271465b889218c432d47818bce196a310c6210e6a1e043c4ce030f123b2c6d584fd2a1e3cb23c4ce030a2a13fca9f8d808f03091400594c509c5188638b81f7022607f43c081ef0f1e31d43a085db0f8213ec31093bb104118860188e0e894f129c94e45d5806209a45f541f79102540c9ab81f6882317042de82450016069c754809108fe10447564525a5a207de0f78245001616ec0fb85bd17690bee31884488487548c716411382260bbc9d54113848605c4089878905f61f121f9cdeb1b9d0bee089878905f6090c1818d6d104a14241f942fb8baa103c1218827022616ec3c78dab007218844128c75100a0beca20871702f21494137933e85f7044c122800b0c42090ca928f09261e358c2ea8789040207bc220852514ca0bea412c5bb0b7e1cfc21f85608c43044c413935e8bab090c4138113104a17543ad8d6d06064d7c2df85c10c41209608987890f8b37c42868d688c4337fc21985e319c917560898d8506063bb2292c1131a360c0c66d43f382263b2c1818d8085f70bec6c6424387e6090c122800b03fa07bcaae817a87e70fcc292816d1b3114961f9811302da1e2427f8daa87e70fcc08988270a02209217dc11305f50fce0898f3d0606377a17dcf150606374a089d4890f8a044c17d83f31bb2142c6e143f38c42090a17dc11304860914005955d19da0bec17781fd03de187c37b86d31b7235040bd41138226149412182450016557467682fb05de187c37b86d30baa39c2089c525114659a463a88310f8a00e410f8245001652242de85c1034e54444258cf51d663aa440883f3022602443dc80788c974bcc03c45258c32212c17d85251cc21b4c4314525848609140058ced114631d4b34826b0c12176caae948905f60bbc379861f1aba1c5c37b864b0da622647368e7110b21edc292484b8f8a090c67694891096142c78d484b87fa380c3e24831848a002c2de82430b76071c2d547c584860914005955d05f60bbc6b687c51ae9090e425883104860bbc449955519d5224e122800b1e262c5a425c8a31063090c122800b109620c46f88e9d05fa36ac4498f3d09fa5314765489382e236aa418c243106236f41818d7b2aca13fc42540798062015c13480789063090c42582ff060213fc418484b8486209c6ec8f2d05fe3a3a413c4df2912543c3c4424385f6209c12194892a4639ea121c82705de509444082ef04864d7a413c8951e860c04177882704863a02413c5bd0b7e2204413950d112a3d0c180850b1d1d209e17d8e5b060235d21e2c01f05150bee17782fb05ea0bcc17888271b5637c41e29498904f5aa4410c245001652247a18d6d05b237640b88d271bbe533c27e8dc285f70b2417781fd03de212c09682fb104233ac74e8d411c5605ea410c84b05ee04b41649503104233b4a4488270a023762310c6212a01212e164884b112635b445396ab1041229e9348d6c878b0f146f8484b9af6229c4258dbd078a3d0a453c8a31af605c474982450016543c74782d91a6e533c27e8e8091470bbcb54489ba6de2d8244ac2ef2535224e122955d0015223ea868ed49097212c74e82f11cf52216319865c91030f14a4c487b8d824c4203ec5bf0b8201f242ccd8505ee3992292c525258d212e17c82ff1cb51e262de85bf104254344128d928eb716fc2e0843900f917862df85bd1cce543477a4565a8e63c3227dc24704ea09b467044e189623bea151ce671cd212c47324245848a16ec2de82a309c2163c57344e18b7a16ec245c2a315c511362c7859115cd091627d848b0b1607dc0f784e1039611342838565291209146ec44fb8eb621642dd85bd09f6163c602823116b113ee3ad88590b7630341188b628917122c2c581f703de13840e580cb0b7e16f427d8d932ce236ac2f0954689f735b428284fb0a0636ac6cc928d1b011d6e226831f0ac91ba601c96388acb)) (q (ReplayFast.packedGroup 6 0x142c290904692231044487c123268524367f08fed0a123f92485c36f03660efa484c5210a3e4832483c5170a32144c90a49058bc210b2481c7110e1a0eca480c29d022a0f54140836f11ff14d403e48fd89ae06442c348fb851617d417648f98cf2044a47bc5f50e2923d63938731022523ce38a811291e319cc1d948ef84b24992476c36f01425542475c72d0e7a044a474c3d50a6a1d6a473c5330e29239610581c891c700dc44948bfa0663f7c45f902491c302d40598a2a91bf04e434148dda29a14248a948dba29a2366833852122b1235646a914291af16f4345428581320fec14248d5a0e6461c8bd8629117d234e04b80cc91a318ec58548cfa30212148bf4487abb6121c8dd48cd84ca1c7c0aa807c919307cc0f581cc912b232444a8ab891930e8c1d08aca918b06fc0da807c9187157c38a48c1a59a169a45fc03b112522f653e83a107462a2245dc6ab1ba1121eaed848686070c0c8ee4487a3b2121c8e748a7807e4f8429a85ba9147012c25480d0912b0eb461948938c0e2cd2447c17302c21122440c17310ff058403e45698c0e15a440c4655aad24b8c12a95de82eb015c314865482c7058c0ba807c90f340a481384b1205521de22480d090c71c7c03e48598212040403e409b83061d1c04d484b80ba56623e8c7d129a920c60f981f90255209e26b8580904b1e2c2c348218c1a00e4a8340bb806a02ea181c3032121207e18191e89027096417448118afa076223ec57f08f9201626b85869007135c039433987a20ce408947d983261f2e0c780288f8b028c23d47c18546577a0a8c15102551ee6977957e8f2f1a0c086478f841a05ec3b081c72c151e261e9814d00f91dbea16837e8ed7512436e47659f6603dc8ee475b8426039403e473b96221d9482947358ada0aca384c2a505ad01a6034806500f91be62668bb28ddb0b64374c1ad00f91b5e24389428d9b1b3436b90bf0a36428236bc5030a0a42a2366d61b219118d6050807c8c57083c0c583b50391188630882a08c2718646b780eb0d9a1b3c2ed8684800b00143b545e1800a18d22efc0050dd9115600284548bb700143ec43d7800a0f5a2e0c0052d6d16fe00288768b7b001443f42d3800a0b4a2ddc005127d15960028e568a4b00143b744fb800a207a0edc00503b502ae00280aa89c30014b0e44db800a5aca253c0051e39118600286f888930014aeb4411800a5ad21f9c0052d590fc6002968887df00149d64327800a598a18ac0050e110b66002939082b700140ad42d5800a3d2a151c00525fd096600286d684ab0014a024123800a048a122c0051795017e002805e848700149a44203800a49e20fbc0050e75069e00292ce825f00149494119800a0462089c0050f2d01f6002820280eb081c1c684db26f101ce00296b52a89010e9458aac801700143b5842c800b010c00240078bae1182002c00700e60014a728d68800f001400382d900ea095424780370226183c00583ff108e1fdc6a482910c5635c2005c2450016543c03a860f04aa001c2478037022609641ff88470fee352414a955d1d2613f47474007800a01d4039807d1a42545c003404382da01ca003c16f1aa5001612183ef048a002c0028deb03ed00161f7812f000a01d403980431e5a548c73d8007107e5164a718df0800f044412a83ef0b8201cc0028f451dda12c408987b710264a1caa980071c520a8c16a404387de04bc2e08073000a3d1412a94891daa12c4021883f0f6e4a1c00381a7062a39b2003c5df0bb2001a021c0050c2652241f7812f00ea04b403994591bb2010ca668524862b04442e08073000a3d1476a825502261edc409955305aa3854151c331273d04be12a8075090204bc0fbc3f329123bd20d3d2870f6e170403980051e8a0954122800b0b7e16f4164950d1daa069c2f082a32aa607dc2e88e14854709542df85bd0bc2389415184b1111d001e23080070829090e285807483ef090c7214005848a002c6f5807303ee539418a825500ea00ec63a80050f9620fc3db83fd00e60fc4aa98dc92a3e380c6ef431598ea0c54135832683ef31d418a81f71b9e09ac1f8c32718e9001603a8c75062a09541fe80730b76170423f848f090204bc6a283f1000a103c083932f1be50fc6039826b29ca0fc21f9c245001616f42e081a71e110fc612a8075090209141f9800a862b0fbc18a807503ee37c4a44850b1bb10fbe2908074862b0914005811300ea25dc3fa88450c1e095440c8f1329a509660b7807284ab095403981791e19095603a83fd0f1213f4a448f0a8403504c644412f848a37ac005407d848a3c4c0054075862a01cc03a816d1b0101d618a80751c063ae203ac17900e707dc0398075062a370a03ac1f700e601f40b882591ad101ce03e8113048a002c12a807500e604bc63a826f19de385a097c1710c1e1d6c09780590402087e07b848f119904be6c285210a163bb4a448ed480e701cc03e807502e249c203ac07d00ea362c41281711b0101d6039807d04aa0c5469e85c10b7a091400581a71d5202441f88031043e52b475680f707de31d43ad8ea300b2104403a812f0f710fbe30483ee84ab095418a8cf484ab095403e817119b50956290850b1a365224683407380fa01cc12a42598a163764a448df884ab0914005930f1d5a05c4100cd8d0a163c2ca4485211e29) (q (ReplayFast.packedGroup 6 0xc463c787850426043407180e10d864be49f2960b25ca1aec340867f001626441d984d7123a136c32683bf09965134188478f8cfe1b0c35d868113224b9408982b904260434ad480e327ca214c4b284cb289a2504188c5610f1d04ce15d80b702660c440a683d329da084c15c8575127e25ea188c133029a0f4c10982b90bb625a41a6833f28c904ce68194ed03a6084c05b86c102662744188878b1306186c22589a12bd619a4400857f0eaa3b443ae83be86231b0405b81d329da340c09989d104260c444fc89e11da2522c20c87150bf10c4605481f5294e0c44782825093c33c1436189e093a3084c35d92e5021a4be436180e32bd6186c4a689830aaa23ca0d2c213022627e438a853302f504ce4fb94ed13a21e143bd87870f16260c2c282b90c3209840d281b30265069608081d304262164940875d13f60694a3649fb816e1b0422c810104262cfc74689a500e600524e8c9f71a0653b410980b70d8227ec47681b30bf2577c38a88d113a127ee4fb8459015227ec4fed4a7062209424fdc9f71a0653b442c89f9829e1c542ed49f79a0653b40e98213016e1aecb0582b90d8609844b493ef13ee1e14337888d077e27e49668b52911b084c08680e327ca582c265894100a60d7c18386832852223409549f9816e1b041df92cd0b5a273a4fbd2e502261c54109810d27ca582c1af8965063a13bc029852f12d61a0a4f9c34d078527be5848f5c93db463c148912a93d727ac5a58599150527ae5978b6116522a0c3d1961e93c3112c109894b1343003405c80049297112c2f095ea8fc7252c1df4575a5c6003405c8068850f4d3c9f68017086108ce1f986ee834b0efc96685ae82670dcc1df40b9aabe4f9205bc2bb0216040c04280b7029a1e244d6834d034902de044899101120214b4082870576022405c813307a20efca268561016d04ce15d8085135a043e081810b10fd02e614382bb010a26b423f807f0206041c08582b90d8203d40a7928112d20f44a4d94f304660efc177819b027a03ec128849f006e2784014810f07fe211c3f187d7026602e40488d86850f074c044897d010a01fc083810b0d861aec15d82870ce253b434585e71342536438a948b29664b341df83bb027a4f1c07d857502f202dc2ed49a1811225f414382bb010a26b403f8103020e042c0a7928107a2526c1df813d01f605e43c8946b29a21502362cb3713422f32143c2b900fe02240428103020e042c36186bb05760a1c1b289ad13c201f4014949b046604dc12886c502f251ac62a40b7a76e02da4f4c4db2d720eca143d4a70ce6254c08994ed0d16179c143470f8e1e18fa4f3c3b313cb1c3c48d49e38e363fd24f0c0a70e3e064c1df49df8b5619324eec3d100f9236e4eb89db04da236a4edd1c323de148484c49d79f66275c7d249d9a6323ecc7d2927f13af14847b549d5808e0b62188c1c106220f0a4e8c14f1d1a26940bd85510aaa16ac4e7cb3f139b0f347c349cb80d6053c21849c98cd210c24e3c60902e9270e9f292e5138604324e2d5a925892536b05835f042605ec4a6810c938700149c385ed0861270614480a1250126f601e89bc89bb206424784dc937f00f431489bd84d6224a4ddc609135126e644a818b131526a601889a882eb09b40ba49b78426250a4dad0d31f0126ce24284d8929b04dc027868286230c444a649b1845601fc0b0807d0a4a02843e549af84d63fc24d6c07f0d2626ae3ec83be843f0164303821e935309bc99c4163851202840b148a58c1e09a4abd44d9896213644528e248027004c49349a7818e030429a49a38cd6268a4d2c3c3077e0c1c4af49a3812612c494195529343092460a49918026247a4c7c98f13222acc1cb8abe933f016402b914e933719ec08949998612188a4cbc429085625b62f194f482b30f4c0ac871300fa0dec089457d83e215142be84f6850f25b414385250bea053c38a499586f607624c9c25b005126461c583a3156d190e3218c1f072e30e24c7c3a1075a0e54610498d80de1c7a4c5c98b18660e5c60e498b87460e2c612498998620e8c638498787e60964197498587360e9c1d48abe930719bc3454981889233ea4bdc34d077525e6029856c92ef013cb4049758142555a4b2c3c312ca0efa4b9c0a105151c863d0872092e30fcc37a496f920e43224b6c36f25021c52397c0470e5d200e401811292d70c1c18e812a923b0f4408988ff834e24720fdc79103f6150a082c74f070903fe07f8105007e1a4c05f88fe92d34fb447694a701c201f24b3c7010e812596183838492c718644b0c5bd0d09254e33d895292bf1d54ac0495d8b7a1d5a4add3ed0ce656a42ef4959889203524abc3f326352556002843092a70dc4143495188224d0a4a7c17702e2072a4a6c385077d252e3b48756929300142174945803e03ca4a1c06904bd250610681ca927f1e141b683488dff1bfc1ee493d9206044a49bc55509dd24ce002842a92630f540898713122923a614e811503660314474492d8d3a0a7408a83d50f4e1c04089492b8226090c481826492530d0c08945938b26295a492c51d0d99248e366852126c5171623a93450d9a0bdc2e249218cde24763a783b290a7214c38783b29237107c31f4919809254ea48bc4ab0b610b8e17183850eaa13c248ac3d50bc24bba47bc5ed11ed1b7e26b86de9227) (ReplayFast.packedGroup 6 0x60407a872d11d60d3c2a987370b7a1a2c02a84310cd21afc40083290af627449668011008e129c2e28310802b27dc080810905724fd40c286c1089655fc2288d03034a1b0c35d801305763e344fd834526361e249c4855501561e1419f876f131e06340c384f900290d1636082b92afe06147c180131f1a040408493f51a0653b40d283d30d861aec15d8181068a176c2de868b0c32015432183490c460cbc21880470d7e0552321c10102120f4c15d818105b627e44c843459f1a340ca7683d303021e141a2833f10b20dfc397898f0c860cbc0da81571f0e1234241911122b609a47da49fb8202042415c957f29da0f4c36186bb0576060439688eb0aa616f43458055086219a435f880113a24b344fcc0c5131d27de0c286c108961144a7689898426155409948cf9f1a590c8a3829316111b1627d832e834b06949f782b929da09840d281850d82004c15d81810d8a040446789891f1a2d0c5a28b2d166e1e6c1ed8833112e564a4c4c213112a262c3ae8254919f0ae4a768261034a26223bccf8d167d1b1610982b929da09840d281850d82004c15d92e527ca4bec086800b01c24fb474287df0d8a193c4c4835f10f21de444a48799f1a233c43c8b389313061436080130576574459f89891f19278e5a283a31659278619789b189ea0ef21ebc72707ad06960c281a525ca1b040548f05271209420d2cd0329da061436186c100260aec0c081a50c361a2c2de89b10e2a3c142aa894c9363084c383855f089e3c1409941a59a0653b410981850d861aec36080130576122c228844b27120d7c0b285550266069442c866f0d161864197887f86f20494176405580d61f04aef825500a91c6e1c1818f10260dfa11ad18520620a4488541d385de0cbc27a83111fa63e320c2c87f03a6040c083810b0d861aec15c8013057653b44aa93f3030a1e2411a81030216004c0448085020e0ae40bc89b128d64edc4d64185a9da022438d82b927e6004c15d810703a625544be80850206042c0c0817902c226c4a3586a10b5a061238dc0130576041c0e98955010a01fc081810b03021c6a0c2c1810fbe0d940c2807c90ff53b404480130302042c081807f010a0aec08381d312aa1c6c15c93f306aa25f40b089b100fa1a843ef85af03091c6e338871b10fd06560ca81930ead27461e98155005201f40928348939f46ec8dc917b136646da4d6d0e5135a40641478ffa935b0a4c14a90e689231244467902b2052120c81848cf8522233a4d0c26b202d12467f891070922442a4c8c6c3067a0cfc16d807d0b7a176c0c8875692f71864119495587a2529c4c7878f9b7634d41488e2e8e3706443e2464f8e36278c7f94493890240f20e9c1070216004c0c0807f010a05b412541859372124c36240b7865e50a417640138576004cae880b706b60f0c0c28926816f02dc00986c10d0219fc38082130f4e0ae41ad835507860eec06483d10316250c3278e3b2c161aec0e982a3123a259c31f85570abe10aa327c35b0e02084c0bc81610c9e259c4b493228f17106ca45476981924f944a046eb863a571c25284ab0bee039c22592e52c164f941df88eb05461da498a84308bef0edc2bad2cd0b55074e18f8612816f004c0e980b706b6526c1e181b30eba216226ac0a903ea1e2c4fe40b7802602dc30d84d503a6340c2dc898304264b94b05810d01c623ac2fc40b7802657441098d0329da074c3d386c101ea0ae424585f70d764b94b0593e525f604342ba89690016038c03d85f906b61cb405b83bb1182253a2fcc21302f6132ca4845f78026074c04289ad0426040c1ad8161293601f2245c08908eb157c22843d78b7a1baa10fc98307ad02de1e182ef0b621cdc4d2949109e20c4410f80b6862317e4b209636843f3e0c7c38491091a5942099d3e525ca4be44aa40b7934a16c4414892322c501560c6931280270aec099801300aa03244f94055802605340998213016e1b049f2810d05721b0c071805513e60d342fb83bb127e08a4abf84cb089612944a040558266084c05b810d01c61b0c15c93e50d76004c0a683d30d021b043c789f3289a0d3411983bb127e0db4114957f099625042528c73167e2fb411890871b6e11d40d59057043e4002009c1330d02084c05b86c101ea0c449f88013094612a406480c1018e12ac334844b08a20f0c1df926d0aaa0bbc1e893cb091625ec0f9837309c21aec36182331296015418e80150bf358dc9a296012cd9004e05b81330d820c449f8867f04264b949f2810d05721b0c07189430bf217dc44684a51282004c265488d8426043407192f92bd617bc2f9888c8bef084c08680e325f24f94972894b094a2504265813d0bed17e615c867f04260434ad480e10d864be49f2960b0d764fc434083c3077e25943c287552d1616ac25685f9086656aa2fcc63f00262472188c1330d0219fc05b83110946032406080c7095619a41df946d07a2122c4c881f306e617e40c782b90d761b0c009885300520fc4037863b04c12646064897b877e0f4442c448b802614d2188c1330cfe084c05b86c125ca4f9408682b92b52250c18884a512ee51b44a089a5139d1136226848a86231b0405b81330f1e1e1410992e527ca0ae44a1810d01c6038436192f92c161aec33f83110bde17cc31f888d08560f0c1df92cd063a19340bd85510b55)))) (q (q (ReplayFast.packedGroup 6 0x1a2c00986711332272200ad5030005004e001931929ca1b04225845126ae4b943619341001a1874a768d030d1619c42de8669105a239a001c01305761aac07a82b90d82005423f80810006128c06484ab27ea041ca3688950ef255fc00b80e7021609bc59f410ba1be441c88184d92209039e8e6918723b613648ea40179f4e3eac7d484d91f2d000e04080130576000c00b93e52c16060444a898b28ee0834a8a82550282237a00bc013057602040018181112a1bc4a3b40038102005434086c10572004c35580f50006126c252946d002e039c0b393ec81cf407c59f88cf2afe132c1378578802f005400180810d02102a001c2130572004c3608003002a005c25682d7010251b49f28b3f119e55fca4581850d0219fc0c0810d12860384481864d0bb615ec6b280e706aa5102073c9ad06aa4eda00bc0130d82000c9f2818501020054340867f08fe1b0c35d82b90576060435580f50b16127c073810b026605549f6941b2b52005c086825f04360834481857482ab0b6c80f84cb0c0e15e44d485c4826703d47c681d32b522cfc10d810c82170604abf8f8d165a2c3459c8b450f3e1a540f18b27048a1f242f087432832081c59f944d14fd000e0098185002a19fc23f86c30d820ae435580f50216040c001948b02c612b416b813327e651e4121808502a904ce16d901f0fbe18a44de8ff10266238a0b1c015093e004c36080030206042c0c2867f08fe1b0c35d82b903021aac07a816303a601849f9947904860d0414c807c82c7058c9f6941b1382028400f824502b64d0ca3588e50e9a16aa0e9c2db203e1f7c4df84ca80070ae4031810b002a004c0e9946d095a0b5c11a8041089a004c00a84ad020606140c0846f000501060c081cf03a2010438f41d38026005433f80810216040c35d80e700c60614361890529fe06040e98299810a0a620e9d281293d020600a86c10572004c15d80810952032425593f5020e51b4225957f03a622f44c78f87289211320e9c0f50026005423f8081095212ac08382b90d82112cabf81d328da040408480c70182032425186810cfe0604226832908fa240c4e885db0846135a23ec01305760ae436086bb0d8600543408081094612a406484ab020e0424080946d08f9195620f842111f9122e0c8858288fb03d423f844b2afe074c228844d0cc60ca42458165271208cc1af8c0b0d890ca60fa882483a745548e0910b114a3eba040c0150cfe1b0415c80130576060435580f503a6126c252946d01020ca4abf808908fa4fb4ad482130e49190e8858faf04de47aa23ec47d203e132c2bc89bb0b8b409c148917c8af33d6426ec2911f2d132e86f8ff1220e440c4d9910488fb263ca24844d068e11d67fe829321d10d1e14a828f20350ca600982bb002a06040e984a501022554a36849b0d0219fc36186bb0d820ae419489030bb602249f2960b08fa0d2431f891b08ea10cc46789ad06aa226a194c181094a020424d8089065222f44c78f8727961132194c49b094a0604040808927ca11f42f783290c7e1c3c3c29595042604349c38346865317bc21983290dde12461ad8d6e88fb06041d98805048a506c4c78347889a08d2194c18112ce25320e9c0150d0219fc23f86c30d761b0415c801305760604355808925ca582c225957f03a6240c1a485db04b21f24312891b08ea233c1948081117a0d1a194c0130d820ae423a88cf0302005497286bb0d8609643e493e505760ca445e95150bd2556c7e9447586ee506a194c6250e8611fc3558f8d06524c541bb834785b6407c44988e300662c1216dd02522020a448bd41d385721b04044844b2afe005434086bb00260aec07a8347095a0b5c16d85ef0c72246c23a86ef2712074c1af434785721b04044844b2afe005436186bb00260aec16d86391236108c23e8491068e22f2248c0e72afe233ca0d89c3259a086ca82447d8d861b04044844b25ca0b6c2f0874308460ae4abf801500260aec7c68329068e4fc42d54347a7ca06041a2c4cb2a290ca62c5859f0b46591c597941916c50b6e36080890896262422841558bde060416b8155032a11bc03e9315068e0df20aac15508fa01f214cc5ef032a15e4014818f262906964c28aa507462aba0c2d4a70f1d04ce3ef9653134244347f8910700ab181c26e4015802a3c1400a93ef002600540c293e50266186c15d868b00aa19cc3378383131d04ce0c0820d010253140e44055802a186c345867329da061436082b9002601544678e2125c501560d283d30d86005430d868b0b7a1c4c0098673030a4f9433894ed0d820154227813328da12445a54133a98a54542ad85b080ab084c0994015802a06940c286c10572004c15d805501524fd419482db1f1a2d145968b0d166e1e7c1ed8833100e225c14c8273164e5124aee8b3c85b726e4a3b898b05b60fea194c1010212340ca7683d30d860ae41a1956925c619542ed85bd10b221d4aef4055802a53b40d281850d820ae400982bb27ca084c3c4834d25f6038407195ef27da3a1497188cf28ee2cdc43c864e802b0ae40c286c1089655fc2288d03034a1b0c35d82bb13ee4fd40848101002a01549f88789271215541a68e51015635bc3c2833f0ede02a44f5818d030e13e42e28b1c80ab00544fb810102120ae40c286c1089655fc22894ed034a0f4c36186bb0026) (q (ReplayFast.packedGroup 6 0x38409cc139028200a2111c0bf018a06d429a8858840f1e8c3cf8bc083c7583c1fb917104d244e20e9c4ab29d9069e0fa81d9031625720aacba7074a2a3a0a8c61b09361a2a063c39f073a2a6a00bc3d3058a09245c340138026000c57980130006054457e40138d82005c0d382bb0572000c00982472afe522c0e94013818e004c7c6931903c64eaa00bc6c1002d042e3d183da81cf2ef42a48bb6802f031c0d3801305721aac0aa82072916112c98c8f8d0fca084c0b893f1002e0d3419d8f052632004c15c800327ca01a497185e30bde1bd439d8b7c802f4c643f28f8d01ea26dc12f826127ca025c00685e30bda1274424828908fe005c073826f0215081e15c8013018e0554abf84331f1a078c11e823f0bc626220f1cf8d24fe0c8c4ed89d902c609b446c41d3974a2e4c5b88b9b0f464e8497483da818f05e4044946b018d06de09184f6834f000cae881a70abe2e820d3d5d10006069c0db8657174106de00982b9000605545d041a7811257440634185831e1a5a0aac451089e4c64abf8f8c82a3156ca3541478e3e26aa060c24704c202e616282428027051c0b282bb000602e41e1835b0426004c060946d0aa2162c0a8815482cf17b42fa8715034d05565d38ba5151e2e744f88b9e82a30aec15c89691349051e001801328d62e8205cc013000602e4a268ba08173084c00982bb00060304a36946b0f5a57442a893c7275e07140db854702f2051c1af93ab05760eec001877705724fbc08680e125ca014c34182df017213c417195ed0821051e1a683b7010104ce0d98858821309541dd40c780062e82060c00300262e8205cd3e5021a014c0a8868281032e9c5c58b9f170a051c5ce404d8f4e1af439583388027022400980030eee0aec15c804d0952129420093e52c16084c086896901c61a0c2fc8555129e0f0c1df830705c625aa026c0130c361b0404482bb29da340c4c1868b1d6a19c4334821327e2547401585551e0a21249f2801112ca569c2d389408057113c4e5817a802b163c5dc401385760ae436086c30026526c1e183bb041a062c0448451089655fc002855f06be0594768893f1295004ea8186c30d761b04001877705760ae407a82ef063a0c7c0448451089655fc00a86810026107421187c9009a13543f580c909561044413946d00550136211898880270aec360845108960ae435d86c30aaa540c0018777002618e4026810902024fd426a80c90182031c4d285db077e00a429a807306e625aa026c6c1089618e43c585ef05761aec36182b92afe013433f8451060e0c74a8193e52c164b94a2a85db12a61f8c9f88565111a26942fb80e10c990136228831f063a0bbca8180f52b8e154c39686eb0ed20efc1e892cd11d6274c015c44d1f0e0c4200ac6c10112112c2289503057653b42aa8013001a01ac05c898909aa1f02009c6c108961144a8186bb00061ddc15d82b9050e10c433489890212135435f8801134a063406285351da1000e00194e526ae4f949a0800f05724fb415d861d047e013400983872a2a0202009c01300064d0400682b904be18741a6823e80271b0400194e526320054009935725ca4d0400782b927da1b0c30e804d001a1aec11386ab01ea055423f867f02ce0ecc2088133085e00aca36849f01ce005c9ad899f2c76273a099c01300064d5ca7292e52c161b0c9a0800d0d76136c97d842c8057000c30e823f064604cc01580130ac104ce0019319002a04cc9a041678006187411f83230d82539498c8015268201349ab80132c161aec109817b13b60614387852d0aa22cfc0b389d8830b000c98c9341009a1b0400a94e50c3a08fc191802b26ae582c4ed821302f64bec312815508fe004c00782b927da004400686ab01ea10ac2b0946d093e167c279801726b6059c47189ce82cf058c13691530a16419a0aac0030c3a08fc1a6802b02aa1b0c001935729ca4b9430e868b0b7a19c468194ed047e0c8c98c8015268201349f2951500260ae438a85510a5e16c4243875882ab000c9a0861d047e0c8c98c801502670134436402b826619fc23f86c10006539498c801526ae4b94361861d047e4d04026802b0d76089c35580f50646276c4b3816708220554314906c82cf1b04001861d0d86089c099867f047e0c8c4b380152682003c15c93ed29ca4d5c9f2830906fa4b9438085db08fe4c64009804d00561aec35580f50f921d5c31283c72772055429689968267000c00a861d0d1619bc360800329ca4c649a0804d26ae004c972861d047e1aec19188eb28d6236c59f41118c0a05d2009c003268201349ab94e527ca004c1c395150572003c9f682bb0c3a08fc040c98f06120df2009c003268201349ab94e5002a0ae498c86c1089655fc228800f27da187401586ab01ea004c23f80810bde18942af813311aa22fc0b391c31f6242648ab83ed00ae5aecaa087c70c16088c8f78111062e46820b3c8931f4a45340ba86050dde4712099c0032682013430e823f0d824c6400a813323864264191852123dd04ce00193412632539415c86c1089655fc00a80110c3a08fc04085ef083e0c8c4ec934304da04ca0b1cfa504da45320aac73713ae276c099826d02ea224c30291c4826723748ac408180064c64a7286c1089611449ab898880270ae4001931929ca1b04225957f0c3a08fc9a0800d29da) (ReplayFast.packedGroup 6 0x1d5436e403b807600cc7b5406f8a6a01ba4fec29329a927ee5968b43164a2d1437f8a7e93f30f444a8874c8c6b027431a49f7802255224f8c0cb018614d24f5c15f13d311245f349e392be0b5c3a6433386664ca24eec01112a12386299896e912b278c5794155912a0552199c8e1066527661e7861293af13ac2d3439d951e0e645c54311873a0c424cdd497133639224e8c09f00f9273e20f89210575270e57589c316452726208854c923b18fc48e49199232012439a46cb8d962d2a4e1c3ad14f1270699d8648937b212400882d29373104427849b7a3d246fc28491de8f6b1ed461b44e389c6075a365c6cb147126ce17585fe935f28d40578a7e935702e40a0421b8436592a4d4c12105d11d7615f897a838307040c0875c93434e1448a8538933f204403e46e5a7fe1b924ccc47f0d1126263538988932303dc51a498981e20aca4c2c2a50ee60d2c15e4773854a1dca4b7c1130bc21c524b6c2a700f91ace15e82c701ca0aca17dc2fb2621196e32d86608aeb048417644b98aea4e1206bc6b301ae12e24b4c79d0bd5257615b957e92ab10741e14953873e35ba32ec2a92bd914fe94f926d0a7a14fc31d9582857f0f3c15f46318c6219723dcc7b90ed9253e3d382c6929b0484175494b9fde067482747cb86fe0e0414087ca873b0e7461983ab15710afe1ea82bd857e0af2243c48709a92506998928a8ec3062caa8439f8bea1d821cec39f073a2b2a47cc8f9123524f61d288aa921326bc80242f7a3320bdc84848f9a0da23e4484492585fe580a181c303220d248e2698c9a8f6b1ed4528491bac6a58ba27fc4ff248e140486544ff89fe146485e4909a0d241b2483d18b23fe45944d191f4920b32fc53a84d1193d23f61b883ba91f359548b448e986e20efa473c0030d11238e7ef8485211d237e83590b504d6416246ec26b23d50afe00182be8e771cec17f88d985e2469a39dd11d05ea43c2327c51509fe46f22acc1210ab117fe2ff873a8927123c24945538aa6236432748db802e072246cd1132ca209ac24291fc91ab39cc94546b98d7257e245fd551056507a60f881e891674bbc29c4783a5164e123a0c7910f061d0220ec1bd036601f2127c24f2afd0486090841c8d9b153434c863e88df2c944598b42862f0c5c366851f08dd22365798ba50c8a2e8a408c81105b50496092812113ba0b9a43fc1d7162a19145f748258cea11ea21ec43d27fd1d66ab988250eb121e635483f28ceb19d447c46798cea19e447548759812495c523486985ea0bfc87a47e3a4021f8c9134853875a0e845f446b78d6e27a23c7c78f05ad2096ab990c70a3a49320aac15517251fe61e9893c8fcb4764820819d21651f8e24490428f9341240ce90c08f87154c804848922cd1f069a183bc81bf0c9c06f47b98bda179432e478fa7fe4a423c5d20f21861484925478194c231dc2688c86814b0604052876926611dde3c2877b0e811dd62f787808edf140c92047698bf200a20f6c1ed03910f5e39883d68ec3179c342475382ae12b2372cb5f0ea62d422d4c6e50991016e02d85a88eb715ec2b884ac8eb3485c28f92128e572b4c3228ad48e4b47a484a851f23c9118e45487c308c51bd65458b8107322dda0f4c1e9039112de1d084b681bb133c06e40238b1e008a125c181049511861058460818f261406341a78efa069a0a8c67102a11bc628c89088dd702fc47446d18006570a363c63d0f711b160c087608d7b0eb43ba42dd8e9e0b720b7c6db02dd1ab6025911e8d2f1b4c704469587aa1d6a2a6c6950f9104fe2a6813e8a771b6c43f406b80d614ea34ac0030d1d02e612380b88cd318ec089466380060af2326c0330d8d17e60c7969e8bef1e84356432b87420caa2efc1272d7917161059682864f19b4193457984da1fe22bad28b2afd154e8ae915b090a401a26cc5b90c7d135e2cb8ae6890f143c24344d589aa241c43444d5a41a484428f90a2899702742ef44878a2a25ba23ec2ff05ea43ea23cc1810c5e2392237c507124a482a235c79b08d51076092807c85bb0b741bf43f783021a0a1f6c6d307010f7e0a7938d0f2227a21c7d44703510e36842909522120bdc8ce428da3ce44247d6828d23910d163cf83de867310444134317a6c6248c9bb86cc86232a9c5f283a517e50b6e09182d28577214c08942b9818e2df2122cb81048a2de2121c3891b61031e06382428447088c5ca429984c225b412f423f8d3a18da0d3c2290f0a240c101416f86da0b9a0a0c06925c50206368832e802f06340d340138ae2169a001c0030576005c57880131606084c1c38777073e0e941c78aeb14ee2bbc09e83d103161d8414c40178006020415d801728d6156c5c9408180061ddc0098387002e51b4a3580810282156c0aa414187a60ae40a081b527c9020600b946b0ab6004c0018081047d0506109810700fe02140b7824a8103005c001801328d6156c0aa801728d615442a3855b0f5a51b41098013070e000c3bb93c708f205041e880808573084c0a68789054621640818344802f0aec00180171729090e54683ab172d005e00980030446004c00182430426004c1c380030eee0ae409e876116e62efc00b838f171e062c14cc85928510a1e1c68f00848b0e945454243977e0e7c5be423f974e0e7c5bd4223ab422efa0a0c2232c164f9408681c90546))) (q (ReplayFast.packedGroup 6 0xed4a1946778f3e5a82158c677056123c611588f0919b1a3c00189f4914f08a446646ed8d1e229a2bec7850af91656a53895a8137165404d46e7808e1bb223ac4d126090b8e09382e2867315542ad868908ea12ac25484a3057e0b041639357251608540b8817906ae0d441b48ad913ee1b9c181833913862a7c3ba8aac95b312a425581cd03e6063456bc4e1062d11d62ad868908ea186c25284330802126cae184c326820b1c0b8835703a21b9c18181a115551b9e1a38a13197a21d437383a70262426a23ac17102f20b1c1ab93ab06a20b0410a83cf0aaa1a246fa839f0f7a11d422592ef1587243c18b44758a62127c23a844b25de243c4d48abf8bfe29aa55ec5ff25960c5a26dc4db20692ade5df8bb90b2a2a520acd3870cba0564aa844dba3120a448874475a69a136a1b4d2f509b50d1e5dd8369148908d61a384750469029e0f881f9014d1f967f4904d0a1a41123b7d6451ef90eae1d583a716050e6e38f81ce85730ae43b781a487230e6c1c883a9184106860d087e489f307340c3818d09f11dbe42982b88b4b2c8c58c8b130dc65812288c11d2a9a298c17245038b4a0742189c5030ede14441894a9f953e112a05bd443016d0dde1bb811291ab23544c44ab381e20b0a557c3c5123609bcb1b4a6b923629acb1b4aada6860c5a491c5b71f062baa353c6a701e2248a2dbcaad155e16da158c2b12b51274615782c288bf1f144e8845e956305840438876868f0d1c11a4aaf852a0a3c80a4aad9fee438c1499106931b4974930898d039d1e463be8790955300dca844aa5a15e12147f6485582420b9240fc81f10aa56c482e42f585ea3e324d1c20926a51c6e81880f71f5d17568e591d3230a268c8aa433986061752194c5ef06520ce21e9c66f07a24a1438d83d3067e16f22ead1071f5647742ea915095471d9481a481fa12a207c8844aa18ffa1314351842e940b281428f850521612a7e9368f82953b01841d84719a3ae476c38c91dc81df4a2cabf80ee8a03140428c91e284cf492489b90492182464cb27922e834306841334a7d842e156c0bd4a7b940a48d428690b288b74894895918f247a116c8594a05a16e48dc283923c8c1b4304924850d247d175630685d4933f1c2c992491f804a247a46cca0506bd09265e48b1504922f5a2e3cd770bde366a298c8d90b8e4474302911a8a5f14c4297899e94e3083c0204a6f87a20b92499c5ab09591fc676889328db703dc3f842f786b6494a0d1c2e50db60e0a0d0c1a103463f8a037c06f00510bc617b82fd05e242024a2c20f0495163e53a858f14dd1e0e62a8c6d09a62962327c25b06bd115e327845685b34ae416c8945028501d63cf807489b71e0c22542c589ea295c1974247848e0b142f7946309b5299e0b8832e87af537c1eb94e0942f082c3178770940b240c34640ef898a130c077963c900b4d1ca8985ef10091e062969384899b13343c04a0383e607ac0e4409f813e3a1219ec33d067e248e1bc81d900f90bfe49182fe86030c0483042ff85fe3f5c134917692470bfc137826b1f290bd653d8a0305ea285c867826d21f90bce17990588b53060423385a9140a4c52266c92314ce133453844c7898e2d2a346c68d06bd29ee7c68a03143127be3c8854090d316c4728817111c918c643495fa8377184431841b1837606c403e45538bfe2fb20a9cf830aa6123c24089ee814f029c0a942fb85f6114253cd26d04c61fe2536d1fd090a40e2535c5d520d9143e528850f08f929465288a2094cb44048cb82f92389298e36d940286f301f41bc894c94c314b44dc48d98b8e183430492168a07140c46c4a0385e20bfc7d1826f2369140e2818a028a2309bc288476f9f7a2364137876e94af10449a3492584de3eaa189d67f12490b3616683129407445488e4925a412141490b48d9a27e5abc88c476fa49a484c28492428a233e4c7dc85051f7d0b3616685110a362492288c2cd0ede4842287ca030a1e144446c911c94a329442878511238929468f4851b237d199e333929f06bd288e3be8a2289fb091c93682c50a861df435b431394f60c4c90a84fd248928868f291ed0a2a4702414c34d14420cba2c6c8290b1a16645714a43831a160a512d3e512852876a6e8a1c94471e143c682ba94430c2c3b58316943f55fc13089430c6e18ec0f881f3102215122b3d26505d205240bd447d88fa159a50ec261128614ec05c4a1ba8924f1250ccf89228209b486e45038a36140c89a4a179f120bd47bd439997f22aa41cc8bde942b2854354c2e70d52170250ac3830e3607cc35489a890d321a4afe447d88fa44fc17891b29407285417a8a02942b46c4178913a94272b9451884d115b51e463c2878d0f220aea3e2c6710f89049609282e894234ffc9368988924b1414902476b8ed652fa040c6dd010213da181c303124a44bc1809058941f4e7c9368446837f091c16281bf036a01a42df41b9837221da2dfc1bf036a16fa27dc395075a30921e2d65726ea42f428490a686ef19ec1bb83c509f528364d7890c9417004400f8ee504811cce110873303ad244e2b682bc921b243448990e12075270602b8629138128262cd8a828047008cb524a0583e60df2111ca050445281e52280b1152928165028c4d075a2af2502c3a307422b9a49cc939191526be4d78af29403053c26d49ffa97e) (q (ReplayFast.packedGroup 6 0x10a4af885ed051620c217dc2bf12b10bce17f830114310bc616e83b285370a6c08642b98c8a31b214dc0e50579068e0d1856684cf186c752400191220002103cbaf0df22eea0edc2f121ea0bcc8834185832606120ebc3ab14ed074e966833f09d506e697782bc815702ac81941a58d3227920cac73b14c905de42981a4825714b418b41278d1e00a409580cc824729bc40940f981a6011c0dc40238046029432b82c706ba008a052c023014a03ae30c835b0dee03ac367839f125a198c1ad89d8814b008c2af874107921ddc1aa835d06b64e242288447141e05cc0b08083010e0b1c15e87a710fa0a7c07c891505661c0c41689a90ffa240405240b783b618643008157076623c4089928b0e262682011c02317aa0654011816d010e020c0b0817302f205dc9d5868f1bea1ef4344839f088e02dc3bf87870f2a19b49b881232b22106416382af05520f8c1a88559250217fc3e5871f11a6075c43a87190b6e1bd2091c795088e1a3caea84bb098201f438f819111a624ca05bc195004605e43de8447073e37d40b68087010605840b981770d1e0afc16382c107c60fac1a8926d016e00a40e983bd025214dc2768123024e16f408982a7075d074eaea87150d4e4a2c0528a10832b008c17d82c707c60ce20bbc02302b30d5c16340238d76008c15f86c312f5054e15f82ba81f3018c33e82bf057a05dc48a82b281573d64136900480471aac34780230156054c07c815902e605840418087028e0afc36186bb0d820af44ce807d0ada0aac0ca867f0d020a6c48a81d307760d7c16f88d883a7021c041899d02e61a3c0a38161057e01f415e80f11abe11fc2b682ab29ca25ac0e98589072213543c587d3137e45ca0e9c5ef0eb613c20cac159057a008c0b9868f010e03e4041814702c20afc03e82a7055603c42b6829d0d8202ac4ce93f102a6539444d94ed013e4bbc439835f12d613b42d380fb0b1a0e441334177899655420acc3e301f3008c05581530d1e0afc360844700c605cc0b08087032a008c055815301f2081c043816127e21b0422386bb0d860afc34781590cfe1a0414d89b106be240c0b988d90d8e18f440183bc82b305cc0318161057a0d7c15f868f02b20cec0bb80b70051056612585b1057e539434781d30ce6132caa881590ed1081e01180ab0d82111c03182bf02a61a3c1f48207007e05840ca420780460adc2ca83e901564bf4360844700c61aec36182bf02a603e4a72868f02c2021c1a8824b040e0a6c15c88130242096400f854d083603ca15cc5ff16fa138c4d6429b8d0219fc9b089c913dd081e2d881d325960ef20e9c5ff0b2e08d45be4195956212ac2248029019a061c0e6417790e626c20a9c6c1271103e60558023069a283ca72868f065e0d5c0418087057e1aec15e80b7005204a41de40b7803e132c39a40ab82f2008e36080b7089611442aa81650d86008c1f183c307760d7c15e85bb055624fc48a4023816e112c9c484510a8e15540bb81650d761b0c15f93ab27e2008c07c835f057a054c0ca833f04b2176c05588db06f207340e992ee832b0d7c0b2868d28aa1c34977854d056616ecb4d886882a7054c2ff80c709ea3e34110935c82a7291c15c8f8d0b4903e69f880b72756112c22893890aaa05dc0b282bf00461aec3618351056e03e40a981950b82204c0c586c90c5506569d58531157d054e20884f90ae2298207cc45108964eac07c92cb0b821eac2d5831681f317fc58e85ff1f1a2abc208895114c21d944b78d1d0bf215ec0a9839880471aec36181770a8e55fc9368343067612e415585db0bfe1594408857f155e008a05bc6c1069a0d5c17793f10d56112c228938924da15540bb82bf057a1b0c35d829d032a11fc33f86ff117e14c405b8387076e14ec15980d903e64bbc48a85ef0c4a1d5c2b185a3039602a42518a4309be081c51c87590c92227c3fb8afd165e08241ec883910661f7440380f919ae0a6a103c4510a8e112c936840f0eb2081c23183e104120f6441c88330fba201c07c826f05350f866238c4d18960f846094463949629a453a8a7307c3149c371826b1431081e5228b95040e08241f088390fba03e48a3826f08c626d229dc8ed24ce159205bc987065e02dc4b7853b095628ba45fd34126ae540c0078a03285222fa37fc54724da0bbc37f95030a6229ac3b2c41112a229844b789f70eb51bfe17786ff0a620b1453546ff853a4d049ab8309002225441b38a39155216ac37f890d2c6e0f1483684eb131e1d943028578832b53b468192ef11c225bc2b282b3032a0decaa846ff95e22bb453b8b030dfe2c02011c1d716462c6458d879b2b461bf40114a8987560ea45444adda0963d7c1378ffc86cf58dc1b383c491c319bc47085bc95b304f42d8489b82e602a41288ab083b71c440ed47e381ce233c44d433795de2c0c57683371601124e24987e2941328245b145a58b4a075a556c433098917562ea91d88cd3098431b93150cd12aa61908316953f181432445718ae225ba434c17110d207422cbcc0d0b2e2fd2536cf6b213209bc82948dda2aa2374885450da3d2477c2869094942720642478aa88927124c5364831856620c439a49f58b36284a36dd09920a641cc7b58fdf0c121b6a243c7cd1ba904ae38f812a88eb1e7423a43918a8e121a171c4f505c50e261c8838892b7) (ReplayFast.packedGroup 6 0x4fdc4a1811d04a21304228804f0286047c0c092fd2632096ca6293370916113411a425b95fa0bd45be4251ab52216c29241ab8356421c137826d2ae2286210dd46702f62fb49db8149103e1a5c1c641d98bc210ba0dbc62328aa10c20c7c15d054104769fb8567023a17d4ad481a28147028c1b581d8824329fc5648645158d00760bc801c81ab2504508404b84261a840db4049ab46549c5c0401d82e2086c00e94970202084c001804b01aa053c2aa855125023da4024835706a20f8c11e8773066d012604c822b00062cfc1fa95f511da012408dd65f1f19045e5fd82850bea049206ac21b003a026432e94970202159408d80d506a20ad412888f717f5035610d801d0132197408094970aca046c0b2804b0456151c00188ed022e0fd4afa80d50ab63da40908049809200a40c78a0a82430d34090415f9f1a2cb453f82cf168104860aa837881ab007410d80990cba012c1098101292e159408d80d511da045c1a681210006158422592d30eea10ec53341178426086c080801d01321974a4b85650236035400180f5022e156c7b4825b057a0fd40af829d0e1a243c6fe83c484b7086c080801d01321974a4b856502360d7a08bc21304360074a4b81010aca13b404c865d02360354025822b00061584225844507ea184446c40d59e0a086a025c21b003a012c2ab85510a660404a4b82132502094400180990cba096a025c21b003a026432e94970202159408d804b06a20ad41f58bfb07f20eaa025c21b003a026432e8101292e159408d81650096084c06a855b0872242c13a834d02420d340019357292e0cbc3d994e7130e1c5408b896e84eb084c080890b011a525c276835f06920af4386829d121e031c379853b13b5035610d801d0132197408094970aca046c046804b0a8e084c00180f51ed205544858001069a0af44fd8f8d009252c44cb80d500864f4c2508ad6800331cc37991ef1f66456413682750001012e219804a84b71ecc08b81d884a3026432e82b507d60fe40ec415f89da1a3208dd4970e5a1cf4475811786f6266a025c21b003a026432e9497045604049de8117009655b43fe85350bc6179430f85651c922fec08d897506f60dd43e582b511d60cbcafa835f0d1a1c4c214401d800600742ad855d0cc200742ae855b0aa2086c08085470426000c128804702be0afc17d811913aa11241b48f0524fe12ac1cf8bd50d22515c9a38029057a57d412d831313f50da61cc82e186ae0af2128c01d00060afc344821b1e0a15742a881010426000c255839f17aa2b0a00ec01d0006091e39f87bc848b10fcb4640b780061dd421d401d84364d5c10d8f05000605c400e855f048a02dc48b857e816f086c0b88165003a157c2aa82451e0a112c054825110b2040410980030a620d4415e80b71f920da205bc2bd03023c14054825108921acca1189890efe1e1c35c958f09ea1fac006886f0b02066417080b7048d14c610d8171003a157c2aa800317aa0d7c782844b24da091405482510202084c0018531122e0e7c2ac890f14d50916782844b0202084c00183e327460d3418f926d0d66245c4d2839f0f260c5a00ec21b1e0a05c4001857d048a0d6c1a68357057a284459f801d095615fe5ea8828848b15f40b880030afe0d441aa8bd5048915fe2be821b02e2040410980030afe1cdc2a9839f024915fe2be821b1e0a02a40b88251042615841af82b507d6287c19bc3370ef115f610d8f05015205c4128816510b2000c1f193a3063e245c1cf83bf2b1a0c5a2b8c22900da00a22b1cbbf0b362a5229dc0f50a7515661a88abc848f13d418b40c1aafe18dc06082470af90de67c689fa848b0d7c5f685ff06760de4122454580061ef430887290e7225821b5c57f08f50d961ae888c8543014c1b2421b8426000c0b88165057e0a8453e85510aba3da4086829b04360d5c1a883eb0de60dacad482b10bda17d433d88f286d7084c14d83e304360d4408680e304be0d5c53e836b00061a249d5854504260a6ca2b94950a62000c07a847f0b3e127c1cf8c7309e2241c47c957d2c6d1516181892283270a7408a81928543084c150835705350f161e2853bac6e0d9c000906c82430284090837511f50a8600184fb06ba37f415084fb07c60ad41a882bf02ca084c29d85450a4914ee15084fb07d60f8c15a835d06a20afc0b8821300064f9497c89430a8a1aa49d5853a8a8b1eac2d542a189f60d7437984fb056a0d4415f8213144a13ec15a82130542043407093ec85434eac27d83eb07c60ad41ae8351057e05c41098003021a4be407082a10a7717fc3de853a8543286c50a82a10d12186c4ef453b963a233c5be45278b6e06841818a8a89f7084c14d44f9855a24a2276c0a106ea3cfc4a644df8f221512260c87910c1118e7c18b3e8833476c492910685e32cfc92c8f8282ef4a1417840c7818e05da19bc37917d909fe19b8aea848b19843bc4093812619ac13f401da9be577c92c801c82ef05dc122439d873a13ec565839715690e761ce8ba685732cfc15c8c6e87c32a244e143afa3d63ebc13691548327064c1af43ab8bea25ba00dc01b085d0e669f382b3131257c21b5d3e525ca1fc20c9c3b906de063c0c9836b1326508a1bccac5074e2e8219cc3e305790b9e2dd82e7039a07d40c3894d069a0bb2173c30703661e24173430180da))))) (q (q (q (ReplayFast.packedGroup 6 0x84e09a88b883db07d40f6420dac6e246c134906c80331a3c00880191b8a03ea0eece4912ea072a0e7c181131907061478af2836f4f3c1588112835f0fa403e419f86a2085409240b7935a02da0c9c1cb063a073a03fc1f3031601fa0c8c33d024902de0e880b702990616273840482bf0004163414d829a2a3c54d8a97152a29dc9b98a95000228a43d487b115322a34371864504121ad45e28a910a9204fc549414d952a4fc4547413786a20af2099cb5f0f422d82097d3ed119d04ae193876c823b00dc944942a82371e7c3b14115898613240fc845e821f00d411b410d80623812080c22b0a6a03fe14582890ada16ea072c2a5130a4aa2012d3ab06b60092039c367167d009693f93ab26ae4d04007955101ca19cc15b9387054a03fc361861d26325394191830907aa000c01186c10d3a13ac0c080250202079c1bd929705761fe42a3807302070d9c4fd410187aa159443240ff83d216ea012c0e5056e4c64001802304e20092079c155151e2e9c4558b92804b08bc0aa8ba1052e00940ee8ac481cb4eac071c00102b1038600880190115017602e80f2819f14b438740c994aa29345278a5f0b26294a062c34304c10306582876f052a137205fc14700f902de05b8fe70f9102de84a902f033e4792044c855024a062c3a781170705020610680ce804b202441b83d9186100765028a7a803752d45cb4001857e006c0408001003a084c0019699011202dc0b6813503824af43738181004902de044801d010202fc06282130182060407f877081131514000401b8112007404080bf018a084c05b80c10302006c3b880250dd1030600e810f010102de00e80810002084c00182450abe15540b881650eea040448788c5016e0c5a040c00100061ee400e80892c164f94151801d01124f94109810d01c2046a025c1af025d009600e80e101c618bc9fb401b803a057436240018002084c00e81610112040c03e891f0d25000600e8001069a04f4012821300060d5c27d80c5019202fca0880c10036059402581810202216415e85bb118a061c0c6871f24da23541ad80e50d2e0c8c04083010aa20bc2072c12b062e154427940c180020d5c00e813d09f6009406480c50006012c0c086c502022164462871f2bea0fd41eb9411027a4d5c414404b80020d5c00e810f09f500060608025003a084c000813b026a057407292f92b9a1e5a000c0c1004a0074109804b018a02fc00d8e2b022a06041098025003a012c06280c1017e006c0b2810110b216ec4628187031a1c7c000855706ba0d5427982bd10aa03541804001803a031405f81870ae2060438f8101047a084c00d80c92822000c07a811d056a04ac2a8966f00020e62095c12b0ac1047615e94570ac2109c17841158426009400e804b018a030405f81330035030600e811d017e032406280c1026a070439792bd02e20a8c0c08a16818304547158165004a047400e8213047a04dc060855d06aa04042dd88550aa5030609b8181003a04740b28025018a040442c88c5030e1c7cafa814306a20ad4a2b83eb018215820a1c64f057904de00e811d02670594099411d803a084c08680e127ca038c08dc25108f1006e3b894670be6006a06fc2bd06a20982042c8cf167d009600e8213010a157c08a813d027604d406f801d0abe045409a813b2b8e084c3cb8025124d045600e821302f61b14b05810f8dd60ce206fc1c101c9021600e8213010a04f40b8815d027604d422780df01cb1b9c95e83f681bf007410992f9021a4f943cb80e101c611e4114822d07c606dc1af4085803a012c06488e680970074109810d04a2280a00ec2bf003a043c025401d810a084c02580e5021a007408c804702ba0bdc224874b10f50076001804b010a084c00e829d022a0394086817b134e037a087c00301121ee2042c04b00060af41ae87bc80ff25cc159404b8006043c1ad8bd5003a046c03f8085011205b40878161023a1a5414e8115069a061406a80e50322012cb4083bc809705840448213009613842f786d52ac50476170810f8236043c08e801d01ca058434a829d022a06141aa835d0772084c42a8883259205b404480030aa61cc43938962823b046c0b0810f0d2a0a7408a8185010a03949648089003a0ad40c996210de605840b680890426000c436840b0bce012c4a6850d0bfe21fc27f410f821e0d7415e410f82364b240b68089010a0074109810f03e60af419c891f06a24bf40c2885517425a0437985ff10da2a9c1ca8bdc821f043c08dc21302860d5c14d8f0504360604109814306ae0a6c054834d06b60bbc08e801d000605340ae927f008e0c9409b830b08922564341807d02fa046ca2985c90b3e05543bd858b0332057c1fa837e8237007407a8b3f023649b40aa828d14a24edc2ef853e829b007410d81810426050c1ab829b000605340bd421b8426050c1ab829b003a000c18e817b057a0a7408a814d934e1a220a1d3a3023a0074109825b047a05341a8835d25fa050c10d414d84b6084c0a1825b047a4e8c0c0811d003a084c001817b029a269c1af8883167e055415e8f8d08320fd4508925884b74e8c08e801d04260a6c086835125fa0ad407193f704be49fc19b425187c60a6a0a1c10113a9047600e84511e0a0074228821300060a6c97c810d2c164f941ab835106ba0ad41f183eb01c6) (q (ReplayFast.packedGroup 6 0x4942d387550e9a278c239845d11d504960008073037e4ffc0a2805d0aba027c10580730b4e00042af855700261d340c583d1038e0d5409241c784b212fc2b2412587a201742ae809f041601cc0df85a70eaa00042af855700261d343c7968f024a12fc3968112837f027c02e855d0b4e01cc2ab818b04160f442af89490d461d54475409f8002082c2af855d0aae0174039801303160f440e587bf039a0064a3083b5013e06fc4a483552a6106fe00085570abe06fc33c92d6837f203c55084c31492274204fd461037e071c739809e838f5194238878725ae130a0dfc3d129da2522009c18b07a213d4009801909e64d0c3aa895f27c617bc4a4878e802713d41e880130b4e15bc1c2928b013e252400285ed2b522a8204fc4c305621312039c05d0aae15742af820b000201cc27a81bf013e275a0dfc4f50316072c00c880f09e610ac3aa895f0f1e4f8a04fc073013e07e42ab84f500ba15740c583d10416004c1c2830511d5027e2ab805d07a2082c681890e80e7062c1e8856500ba157c0c5820b00e6203439b831680e701742ae85a7013e1d3202ec05d03160f442b2405d800201cc02e80f106ba0b0a039c05d06ba03c4331405d82e2062c105805d039a0ed4039873f0f4e155c2af80010d1e1cb415e80ed0d3a0aac2158681123901ce000820b02e2062c02e81cd076a0b1a02ec00100ba0ed4163855702e2168c02e81c7037e01cc000868f0cfe1a0438083b503f20f442ed836d02f254041098979057906fe2af949480e7274c27884f305c617d42f382f7125a54d202ec05d0556082c0b8818b0392032c02e856d03f2155c2fc84f50abe1ab42ae855f02f201ca02ec20b02e2062c0e480c30abe1ab40fc85570aba00040df83fb00ba13d4039c73f0e6e01ca17bc4f105c617d4ad442f18c361142167c94b21a1064612c8190857700d414894d48547174c3e842a184ca17bc2ba429b8c2e2212062c7850efa02e406242978efa0cfc091421f8932340c3368e630c32087a146c1f901f221dc01f93f6850b203c2df80d285032774424427b944614f2138c865276d094600f800f05021cd20cac2c705824bf4372415b869a4d3202dc05b058101e630480710672136c55190352a6a58940f7861b0329016e33989c48073034487f8039229646b40ad91b50c12016c7d1803100ae01e481180f703de0b2c0ba91a705221aac8bc810d8c3654d203cc0d121fe056c8da8039229609ac314805b1f46015c000860900f204343e387cf102a227c95b8649053a1aac9fa82c322f20f8c14791a283df123c07b88a482d701846964039807246d40adce79017f1b04095409382d60a1201cc05b1f4600e4152917905560a7406890ff1cf202fc811815b051e468c1f18245236607bc8d4863d2ad210741e189a5077e0bbc400836119ae46ac04987ec83df46b406890ff1f4609bc320840f27fe1fac8d5848309622ce4ae98b4682b7034487f805b1f4607bc0ad91a883df034487f805b1f4609bc01c82a522f20a7474487ed0ffe22a48d58af3017e408c31e95691cf21d4440084a3234e008c57a91ad10b212342bb91b2817f034487f805b1f4609bc3048039054a45e414e82510522043c3f687f50fde1ffc3ea87bb04f6175c32486ab017d06b6304826f03de3a220adc609026f09bc02c810c80730af401c8fa3017b0d44a3c403984e246d406890ff2afe46a401c8e89017a1fbc07a813680730af401c902301a243fc73c82950522056c8d1917906de0dc41f283e7135504de3dd8136817f034487f80350d1211fc05f94d482b7034487f8291283645e209bc271236a034487f826f0c1255fc8d488bb058100e619c8271236a03440ad90890bfe06b40cd80391f4604dca3c403981a243fc01c860904de335c3f084870fe906b619c80d102b617fc0008271236a43fc73c80d308fe06b47d18cd70fea2114a07828c835b000444793e082b7000419c91a304e246d473c8047035a234c5f380d326b2025423f9179052e056c7d1429781a243fc147826f2c260a36b6791a6835b0a3402382291cf2082c0d6806900520574224428d800204d44fb4285800227aa13ac001058109c6319826110f6096e1a982bc84a3024404782512355022e000808a84a31c248bc42458b1212ac47340d1a7560c6c8d1935720460344149934122f208f6007802481a34eac18d91a3064242249ab9023033a016c0688081029903469ab902301a24c640118a4081a3016c7d180bf81ee46b2012c02527d9016ea7280bf0002016c0b681792362034411e83e3058e21945d0423da04642248d1832f0bfe067454581d10a2e469c252897c81a34a9c87f8e79007e1164068823d234e11fc2ff94bc817f43fc0b6908902f246c40b9816100b602fc81184590a2e469a05fce79052a0a448d19179017e0ce202dc0010046011473c816102e6016c254887680b705cc0b6808302c2539487f8001004610dc8d48443236a01143478e792046091415e805b052a0a448d19179017f23b44b6405b857a0a74a7290ff211200e430486271cf2094405f914b04d6016a05fc2bd055602fa128d0232112468c19785ff049625fa122d023211243fc1ab83e3234617fc4a2819d052a2a2a11ec03f2ad64a9c41e83ee83b30aec0ec4237904a007c169422d89861ff4115c43708664fda10dd3550a81) (ReplayFast.packedGroup 6 0x1b0486580771eee1aac02b90b701ee26ec855863d021101de03b80632156071c1124077837e01dc85581f7044901de0df8003037a01dc1d890a880ef1aaca72906300ee432c4df821320e106f612181bd2151090e23f897c837b000c1fe8225215606f47f6803f27f10896a729063215200f403b90cb0c12000c355862704863744449889f0fee22240df847f146a08940598fec84871aac03b90cb29ca418c8548627081e1824135907100c22344121945910821eec3238717037e05e40b090c50a8609c2121d4e520c601dc865826b20e2018485481bf011600fc7f681bd891e42da0d6c25100061aac0698225035a552c86481bd1eee090c34e826f0d86173485b86cb091a1afc45190a8835b3ddc1529079045e426c14781cd219609bc0d690ab24da58fc575833b0bfd090e0018dc50d3a090c129891920c5094e1218003044a3ddc02b82518d82432a121c003044a3ddc152907926ae418c121909b051e2bd413781cd2195090e9ab906305560a9400182251eee034c6d3954b037a107436086c32196173485b826f0d960d045084225837e20aa0e6cda7017d010e000868929ca418c0e68fed008642bc24f82c728ae221c14a8ba0839b5394831847f28b220fc94387b7007e128c85781cd27f242aa087c63d021d084e036863d29ca06fc0459063007e3fb4087d0b70213043c08490ca83ef0114045410f9b4e1b0431092f504c607da084c21300da043c137881b04ca3ddc0ad833b068206fc5bd8b1107c605cc08489f284270a440469078821f182408787f50faa211440c90a90176126c11240bb815242bc5528213017603dc7bb42258c3608a44c186710b661b0c53c404388a6084c83884531fda53948318077219609ac0df8af3052241e433993870086022c031884b044a42aa021d4e520c63fb403b90cb04d606fc579829120f2114c23f800d001e011402190a9167226fc25886ab1bea10b48554213a15e06fca72906300c203bc0458653001e00fc8558e951fda12c483c82911735073625895531c4a41c483c92a71d29071e7fc81bf838e42a485b843708820004a72906300ee432c6d381cd032a0b1c13583e9037e41c20e6c213056e221c0e680bd20e107360e6889f0fee22643db81c7215210dc85590b700ee432ca7290630c1209acaa98f25215e12bc16b849d20f23fb4147810e8427073444c8815038e42a421b90ab29ca418c03b90cb057a0a74109833520e1084e0b081730106071c85482bd0882431402280010d1e53948318da711a20aac152829f0425073603b90cb038e42a421b8441218a42dc02280010d1e53948318da7039a09ac838806111a205cc0b081bf053e02f415e82ab054a084e03e90790e3e234c7f68291048506fe16082c7037e4ffc109424380c2110421b88d1271a4fc407340bd856e02f2109d2fd06ae21d20e6c0772196071c85484372156539483190b7088200043048dd10d5606520e3c00107fa008a0dfc2ef05820b1c15582ad07c60fac0c88b1080ef01dca71906280f34d5c7f6407780ee000430886c1087a0b0203bc5cb2152183c01e90b71e8a42ac03b90af090212c41ff883f0f6e4a1caa98e2520e2174483c40778ce21a7a02bd071216e015c0df90a91e0a06fc854860900623fb455280f702ea1aac2d94057806242dc838826d0c5218241178057038e3fb407b81752c2e0b2c03b86ab20f20a543e386732136205412b829d2b3e01e20e3d071216e06fc78290a8837f00c4136860900ae53e402b826d0c5206e412b829d03de3fb4304848d21924fd4122907921360a3c2f882cb0fde134c42b41b980ae09bc30480310ff620543e68845113201dc45784d3065906de30894df0cb106ae0f9925f1541044607b8110828b1c2c36f412783e607ac0e54007a50e1edc02c84b1000e1052092d3e7131259dc1cc41058d0213642a640a59e0a008a04fc36316ed027616382bd0d3a0aca00ac015177d01ce72489730391017e1c4825304860e5c1d18bda809b004c000868f009a027a009c013031604940b085bb014a017c3bb838507020a9c19c405f814a01cc09281610b76062c1e887270e62017c472809d020a124204ec09d036d017e1ad8125014a0004105807302c216ec0c583d100be00fc04a83ef024e511401140a58002004c1ae868f014a17d42f386d312ce1e9c0af40a5802605141b681250002082c039835506b60ba4070801106ba05842dd83d106720abca2788f5053e1c142a680a5102e00620a4cbaf148a133c5d94145802604940b085bb06ba05143bb9403054e0af20a2c20b00e6062c092800100260d541ad82e901c20d74965866702c216ec11d84e50372111a092c14506b604920a2c35d00020b1c00983c90eee06fc0a2807309d205241ae835b04160d540c583d10f4e048c16a838503560af4141892d10e20bc45f641bf86b64eaa0a2c01300e64fdc1ae835b04160f4400081bf079205144a78190828b004c0df877706aa062c1c28773028906fe009807306b613a40a284e52ad1051604f87a706b60d74009807309d2052427793f707a2082c000868f057a1a74159825112a214d42e782bd05061e9c347812512ce0ef42018b3e824b0f44309409f86ba057a039c13502760d740ae89130b7501760c5851106f9004e0b8805d0aae15742af83d1041600040398013013e))) (q (ReplayFast.packedGroup 6 0x1b0c079410386ae0272079c357013a234410988da819f37d434282c1058e213c29c4081a6ae0154038831b0642020202ad319056200040ac831b01ca01549ab93190c3a01441848323044e000c0bb833305964094290903480ab089c19083230636187498c80e30cfe000c01180e500aa0b741ce86c10d860afc35d8411019e03cc9a0800d00a2000c0118547069a084c0b140f392ce09ec07940cf81c6015498c831b01ca0b740018023073a17bc9a08011001e003430e830906460c84217842d028a066443682e1057e03c42b2405581c6000c98c8023019e4c649ab80e30006040c02a854d00460c6c0728309028218f44c483570cc505062a682270c3a16e4001807114921324128849f08ce07ac0ff941d0bb60f3431d8141075e28e2081c0e30cfe1a7a02ac0e30cfe1a7c98c80e30006008c02a80cf86ae055202ad31906360c8c190886d00aa0c2498c9341001a038c0018023020610ac311854d044e18742dc805106360c8c1908547019e058e038835706b6276c4fd816304da142c8a9410380aa038c2a682270c3a16e498c934100220c6c1918321020a1c4400180230a9a0f1c38780f30a8e01c49a18357020503ce13888c680ab4c64071800300464d5c18d942f2682003446885db048e05543a1801100a20c8c190805501e5091e1a582b7053103ce001802300e2091c55183170006008c2c5835701e60a9c057852120490a9e55c83191595091e5158a5f062e162c49e8357149d015627b875b0bb501461ad934100a20ac418d935729ca0c8402a808100aa066c190831b048e53949ab934100a203941918009054e3dac7ba8f511eda3dbc7b3860505b50a9e02a819b06420c6c123935726820144072832300120b541538feb214e42d483b860b05b7123c047829302390a9e190831b048e4d5c9a0805101ca0c2402a819b05aa251c16d82a7210241d414994ca85b73f747ed836317160d5c4c542a786420c6c123935726820144072830900aa066c16a8947132203dc1368a5d1482293432282930716296c15382b7149d0b567ef907321164264848808f0c0e03dc352405586420c6c12394e526ae4d04028800106ae0152088cfdf21324244088906680ab0b1c35581551ed63f7c8459099212203dc02a4177a9da05da165c3572c410a6e4719090848f091c14d94e50c2e4c64360865a85371b0430b831b06b20d3c98c80e505364dec01186d10d650a6e360862d05361aca123c6c1048d0ac60008022855f03dc84842a78642419415e834b05310a8e330835925350a5e1498f9a842717bc705400780b2001a103c207000605220fac1f504250a2615f86e6850733f44774093857e024a0cfc357033d098e21987f281f30afc07c41458bfa051212bc78d052d0196032881a834b19440d242538ce64e1a128c5e30b51090e1e889ce847b19b41e94229845213f2112c61f12e1084e0f3881083f707ec35b41fd83020e6a0fbc2bf13d1073615f8980828b17bc0a241c7800228ca0e0c635051106fe0c0820b073506f602787da835f11bc58a41ad840a11d43ce8af3167217ac59f8c071679050638d91d8826f1f9409b80090a0e411a09bc5050a3e3f92087c5051ee1042682f810920c6141c89a41098a0a147c82d40e5847a4d0206fc689056e0394a7680de81cb03941f18c5525fa00040bc8b3703fa2e640848ac1066602ac1d68c56821303941f18c5525fa05e459b86bb03fa0f3c10f821d0f5e4f1c9f7817114060b6c1b340e598aa4bf40008179166e1aec0fe83cf28ae087c15b821d0f5e11640698dc5038606d49e394ed05a605041b340bb9ffe43ac149901e8123082c07d4079857e4e1c1528e950ee60af40508341035d01de4f6904080b731bc3d18c3080af1eb446b4043919212ac501403184ee1832012c03f020e210a004c03100f200c402190cb275649f400794e51eee42dc07b800900b642a4019926906124a3c012803920f20d8c047829305461932021c03129ca3ddc85b80f70012016c85480330c3a503c42387d727564d04a80928f001e00944fe9078801300c430e805b2152002423f84890d0e19c4857403180b642a400490b7006206fc0214031a0c63ddc0e690cb0062015c1378fed178641e4000800900b60b1c01181c1110d016e0e6805b038e3dda02dc00900b616cc857405ba1964c64831805b1d121fd43ea80571e0a3fb422980bb216d016e865931920c6015c7828fed00e200241489079054a016a003c091005a03dc00395768063182402b8009021e42ac09b8291052a41e444383f4801301dc7bb800300121b0486590b704de09b4831907126ae4eac98c80e51fda4a3c011907901ee0a4c52040098d82432c03b8f7700123fb4355935720c600c402b8609178641e408481ad0c92227c3fb8e8919ae0a3c84d81bd1e0a112a0dec2ef0d82432c03b8f7726ae418c02b8da70c7a01b4abf926d10360adc1a08954835b1b0486580771eee4d5c83180570006189c855957f035a12a40114109a6ae418c85b845915e642a4147909b048a43242468893166e189c25186532155002608490630d82432c35590b7001241c43148569263242a2004c0771eee42dc07b86c12196042483180030d5603944c88a3326324eac83c90a908960bbc1498607103215a4247954124da426c41f85d900120cc4755830e8213) (q (ReplayFast.packedGroup 6 0x515c0008ab300f90c060b882f6836f1b040db42c38ada0b0a17dc20b000213a404180870532025a0dac03f036a06e217bc00110ca17ea178c00508550b8e0bc92fc80630b8c01890ed0011043e98b8009021e3dca171c0310c1a002428290b885c328b456684d115a50afe15f888085430afc1504057857e015a16fc2bf111d0a0615f8280850b0afc14242dd857e18d2146c2bf0519076615f81d8843f0afc10f4237857e08da16dc2bf1379045615f811483230afc0c84089857e0222025c2bf00950b6615f84f885af0afc42a42d5857e117a169c2bf06ed0b2e15f8668858b0afc29742bb857e295a157c2bf058906c615f81b0854f0afc16c42a5857e2802151c2bf13710a6e15f88c485330afc43b4225857e089214bc2bf12a10a4e15f841c850f0afc33a4233857e08ca13ec2bf130d09ee15f894884ef0afc4ab4273857e23aa135c2bf128501a615f806884d30afc46b4267857e229a12dc2bf0c25002e15f800a800b0afc0024259857e1782128c2bf0995092e15f8454848f0afc2ed423b857e1702117c2bf0b79089e15f82d284230afc2b2420f857e14920ffc2bf09c107be15f844883db0afc20841e1857e0fca0e0c2bf07e106e615f83ee832b0afc9404175857e096208cc2bf0231044e15f811280fb0afc03e414b857e2442095c7ad0b3e4f5a08ec2bf1255018e0318d2c804b14740124111809a0eea00dc98f029a0a1c00d41078f0a23fa07ad259000637ca06fd0011ec609a480740a9857e082c43140a1808a37da009c2df00260d7a04cc71f0475025e105824a811f0afc095405180a20cba01dd3ff0579009628d8008800f025c01d847f000e3dac4be908b011e00940e0408f807611fc0038f6b12fa023c8454097800e3dac1588045007611fc295408f9fbe123c848403b811e0ac404c80071ed6023c00080970076110421b84a52122425c0e881952d8e282204cc0071ed6023c000809700763f7ca729053017e426413590670562066422084a50936423484885c903a2423c07784b102962b6a047c0071ed65394829803b1fbe00d405f90990c120264135906700c2022c0078011008a3a54845907307fe0a440478847023a52f43eb82ef0576171c07a820504fa02841b282c681430afc03088d10bb602f45d38743068a2e4a04cc001012e00ec7ef89af0a062cfa04bc0071ed6025c43582b0812f001c7b5803b1fbe539482980bf21322cdc06f8b9904d60af41489067054a41ca01dc0071ed6424401d84ab00ab0afc02a403b800e3dac012908f020e00fc05f909929ca414c304803b0952422c01e83ff107e4a1c04b809920e6389425893f9211902660038f6b020e5a6c04c82530dd9025e01d84a9056100ee0038f6b020e4acc06980971f1d001e0038fdf1e0a001c7ef935720a6424484580bf213200ec83381b9256e0a749fa907300e229b415881ed15e61204139908f164e5124400403b80e202fc0038fdf26ae29b484c908b0c0e0ac40508b370076128caa0865300b24232050d09108fe12342409097211e19c424c8e11001214248494007800e0504829400783c202fc84c826f045e02a40389091000e05d436d40078142002405f81e1005a02a4003847f0536099c16b86ab054a0442003c0a10012424407b80bf2132078430d826f03de423c003908d2a6a02fc01680a90d56023408841ef8002126c51b40a1a12203dc05f909903c2186c1378609045e00b4054807103de1b6c050908d2672001c35585b3211d07be054817582a20a6a050c0bf2132028483381750d5654d2050c67303023a5431e88b701420ecc49083ec83c302fc84c826f0c1208bc05480712116424407b81ef091e550483386db00b20234846403ba0a600ec0f6906680773dac01d82af1fbd00ee7b5905328b2211c3fb8cd704de190407a88410f7620fc943860f00760ff45e1907303fe224c6e88625211a01b40f084ab0946425c84786d71c4a424c257878108a210b20f0c2bf178641cc17780d31b8a083c2578e25211e19c440081e10976512436184a7093217fa107c06d085a24dc9c241ffa0e603d435581e1211e3894268909083c30bbc42184a31002004440e81e1289226ca0f6cf6b0c96503a05fc2bf017d07068478481212106660008437004505de15f81c082c7167c0ea4145950a02bc57f414180a24eaa090c25b04bd040e2b78e7281e749b415e809d142257ba072c20f039100c601882770a3e141c92040d189aa1bc41c8851d2491033e39285190a2647b202ac88f2565014602a805106360c24191935729ca039498c80010046051407980cf0d82040c0908141052605344a38293011e2e2c1b180d11f423e7c3028a1282433e642908f9c819f0c8c18d805100aa039498c94e5028a0c8430e9357268200340008023058e0a8c1ac8103019e053409082971ec1033e50180ce828b0c8c18d805100aa4d5ca729319020606740a0cf5b0a423d8a081cfb30a423e92079cfb70a423f2a040c17902e64a5a02ac0550c3a0c6c190808101e64d5c50180e5268200340a0821103921a243458d030f5a19b400b88d102050506190831b0c3a0154079935726820b4400680e503da280c040931900461a24345846d0cde37cc2ed86c111a2027406f84930f8609b459f40f3a6ae0c8418d8055010218740729341001a082c02180cf0d76) (ReplayFast.packedGroup 6 0x4fc226823511ba2bf209fc1f30936129434083290b0e04fc3c2822b020906f615181ed13cd06b6011816f894a075209fc8050b0503ae43384c2815709ac0c682ca80b31554461403799a612c4357884c805f0f0c199815501a640bc8198037005d00f62ce838f27b500de038833301a60f0c0aa92c9006e2bcc5968a35168a2cdc53f879f27d61674075403792122a740b690250a2e001a017c0d3078605541999033205e1aac7ac8059006e409c01e86270666034c1e18155165a2d1459b8b1514fe00bc54f83ca80b30f0c0aa82bd053a034c1998f59206602ac8028b2d168a2cdc58a8a7f0af218141e540378786055419980d325da408401b803d84de3fc493f8417000e146481a4037866605545798b2d146a2d1459b8b1514fe1e7c10483cb05f24f02017c059113222743db87cd0472524c8168523005e001ca1e81bd206a14548124033806e00cc01e8f52827318f4036826680f72b4409c807b159e05bc2a4816f0e2e2a043958ad300f62b3c37e8721116a20ec0d68abb027e2b420d6c665035901ee03d8ac0836f15ec11b407b95a23b2403d41ad800228b20b7cad52cce2b4209fc7b126e62b0203dcabb027e2b540b7807a827f04fc55d416fa7e22b4209fcad10aa221940b7813f158105be0008a2d15a6199441b88a1159a0b842fb8a8080f72b4c0a78001145a01ec207816f159a1094560416f8f4a035a09cd3f1158104865a08b45146a29fc4d781ac820f000c34783bb020e5192088d3d70ac104069c3825481f3057423040d184160b74080406980d20992012c39109aa034401290c081e731c452c8ac518622e843cf84b701d7077c195409398e2166c562405f82ba05a4144404d81d63c1436087a700061a3c9ab804d095619fc34080230e02259c123805f0126153449086d92d360d740018179013a07aca0e80f88127017c001868f009a19fc34087010d761e9c360802312ce128c31f835d057a4a2c049847701bb155c21540938c7e17bc00b820b0aae0bc202fc0030d761e9c360804d0cfe1a3c340870101ba017c1a983e9056e098413581210bde005c23b405f8006008c33f868f0f4e1a044b381790e02091c2559357057a0aac049854d124255a436c80f3022211dc02f4111a89a03e61898b3e81e70a4c1df4093857a0aac001868f0cfe1a0438082470f4e259c011935704ba017c1ad83c10421017e02f855d02e2154a02fc68f00a2024c0618138809b53b4001880f009a0484155802301a603749ab82652ad20d3c07c829b052617fc3cc8bec809b1b0402a80030046371406e86bb036e01341ac834f057a53b402f8051008e54ec39a405f8006034c9ab82450b0a1e64079816e809b1b040db80550006034c35d835d057a04444c180231b8a034c026969b00be011c39a405fa6ae017c9898f8d0a962cfa0dbc6c100aa000c011880f01a64d5c35d824704e61c143838871085e0d740b7c2bd27fe37cc23140dd800605bc6e2880f0d761e9c0ba93570d82008c02a81b70b8e048c175831506a60db40e982bd11aa59bc06e41b78d761e9c0018175069e0bb41ac830b060e008ca768d9b036e1c1c39689e0836f0af416992cd1312037444a86dd041903767c68b39146a2bcc59e8b3701ba2cb20b7c35b00061aec3d3816f13ee0d54091416f80061a3c33f86810e02091c3d386bb02ea12ac00b8355050605bc7c741b3832217fa0d5c21528cd045600385010a19033e067800680cf10bc25e819480334fbc00c80870a5500669f780570b4e006421f8615272e171200cd3ef00ae169c206820b0002186c75a951d02a2340ca7688490032072c0e885c509ee00340f9818b0abe2ab41f18e63003a0eec0848137040e0d34148826500421b2a02bc05704321a2202bd36d0f32015c17b85510aba086410586bb1a0653b408a81b30bca019c15b81b70eae06ac12341b786020bdc10c80010c560594142406784324db435d82f70aa21eb4151821f0aba156c0db93ef0602070403381c1057a06cc30e860326da0bdc2a887ad0d760a8c10c94ed1a06157438a824d002e4c4c10882bd0432340c17b821f0aba156c9f7825301da07241db835e83930c0417b855b0432082c00081c9128e34b46e282e905de29aa0e0c2f70aa21eb435d821929da340c2ae820b2ad2019403e8767002d06ce17b85510f5a0864a768d030002157413488f10e2a06cc0f98351068602720d9c21929da340c17b855d0aa21eb435d82690e2a0c04105878900ca06cc9b682a3043e156c0db93ef00cd06ce10c8d0305ee15742a894ed0f5a09a40d5c3510e29019e2a3800102f20d341b38b3a80af0bdc2ad85510432082c0d9827b0bc618e402b82f70ab60864105855100ce170c2d093e70356235413a41b380ce168410c820b03e20b5410582f70ab6019c2e185510b4208640d581f308da1a220d5c2f1085207040c5931480cf0bdc2ad85510432082c0338263101a101c20281f30312063400685e508f62a82033c30105ee15442ae820b00ce07440e5893b03e607fc697831680cf0bdc10585cd0efe1544180855d043206ac0028067031a07fc0d987fd24be3a7c18b41b385ee06ac0338551041600140d981650b9a1df4a2b855b27ce0c042ae84290bde539c17380510d1906ae17b855b0aa20864215842f0bda06ac17b855b0aa210ac0b2820b0f32)))) (q (q (ReplayFast.packedGroup 6 0x3fa0acc161031d01ce0ee8072829307ac146413f8a8e09c2082c2c502950376339823c819f4a9c070803f27c206e43b08734815f2f5473187ad0d760782056c0dd078d01ee1cf86891bea1d4a022c6f304261bba01cc0392732002201ecb4316022d8401e87b1008a2c3c15b8b65056a28f45b480ad169e4f44543945712d201ea056c03d008a2c3c15b8998808b01145b092ad27e22d9203dc59f16b900f60af8b61007a2a1c5b4944d169e2ccc0018a3d04122c041d1940926da2d7201ecb0116662da40018a3d007a01ec5a7403d841219dc4198897100e20e442f87e7015e1ac41d0803d0b3a1af4a0c84b3104602b44108745099e1fb4290928708ca125a03dcb61289a2a1c0018a3d00f604ac4328b5d16d215440c18b572752222c3f496a7160101ee2c88b6102562d72022c0011479004e01186890d86186c03d80132afe49b44c182d880274fbc03d810505ee1a2400184132632004c02286bb0d82186c0a88eb52a3a04fc05280ce827f08b40a440cf919e08b4365407b8d121b0430d81850d121b0c30d8849001a01ec053c8d104d101ee34493ef27e2054430d8045109200440078f050e464c64009868900061aac46686c30d761b04524816f02923e34467812f0ce6029caa882b70f2227e43da83a1003201ea009c0450d12000c9f7861b070e260c16882470df6004c0678547020a29241f193f104021ed43d183db106a22c40d9871c819f4fbc00986890d5623340c080030c36260c12386c30d761b0406780a10309033e19c83e31306113c12c80cf06be1c34481893111e214e2067ceb5063a0f8c09f40138d12186c4c182470e061c1438380cf0d12186c4c182470e061c1447886c107c6056408c83bb00260f0a0c0c61b1306091c424800d11a101560d081d10b6e0532022d3190d124fbc36186c10c361a2c68194ed045e011439180551f060d0c02c4055a7e22d2a022c2f716964fbc34486c30c361a2c117866f02a21aec36080450d12000c36093190d86186c345822f00aa0604337951d1d6a054400e81bf27c601ec0d081c187c626920dfc6c30c361aec16d4055901e01544688f8283031a24361861b0d1608bc681840882d3074429340458c36212402282f7089e38fc29b828082b3095c08c413fa7ee0272094d4c5002900ce2cc84d6805b00cc6918f7f005a3fca063c0c70786025a090c1790c360d6c2e588490006186c34787a70cfe047e12d896681ff1a7434d959681c7032c02940bba03e02ec14782952039033e1ad834d0e29026619d811e812f3c1404c835d1ff2057c041804502da025c1ae835b06aa110400080cf11a24d34272829e819f186c00d884881333fe404180ff019e3fe4022818102da05cc02892770132038c09094e702b5048600083570035038e07180ce81ff033c1a68ff908820114185830d010603fc08a411f810605cc12f82ab057e03e415040ff83021dac09482510051033e379816d1ff2110480980ce81f3020c04387d8809f08bc9c382dd2aa20aa44ca807c809700540258977027a0d5c192831d02e2172404981551441012e025804f002a524436186bb02e225dc0ef8a51059a59bc1ce811f044e0adc1a887aa809705a409d813501f20f8c489804a81f305c402786c1002a25dc0ef86c30d764eac07c835d2cde294207cc1710b9203e41a882830a1e2fb207cc0010d1e05b415e966f167e03e40a18f8c809f05c42e4816902da000400a927f073e254c02780ff28e60b1c1a892650c622fb207fc2751bea58ac34485c900024a2c9ff93d309460b1c1a880d524da4ccc4e68120809f05a4000949107c604ec09a82c30095005600a80bf009d029e36186bb0d823a5448e828a809f05b40b8844e802b000401181c90382013c30d81510d1e10cc0ef80150caa108420f80ff10fa1c1ca9a839f014e086a07fc2f701fe1b0c09f40ff8046077c17b8e3d009e186c34780ff0bea19fc117871324ca0564339866f023206fc226823508fa2df208cc3e328c903fe34283b30d7607b44cf40158002008c0e4804f03a619fc00a808d270e05740b481d505ba046415b80ff0035077e192825a83ab05740b48176802b074c35d80010046072436182bb0cfe10cc17b84350332070471e804f0c36054400a86bb004610cc0278151049e0af400d81350e69005615d868f056e25741f183e9002a106c21181fd06ae0a9a00ac3b3104e07844b387e303c626b400a8afb2c222be20e9c001004610cc30d81512a6a0e7c6fa8685268e093c45982c083930004a8e8022838300040524037a21a437c8819105006e3df20dec0b1016605320d9c6e3191506b61728a6305d1069617781b282df1b2c52484c6827f0fac3d9410588664fba00dc02302de1aec361868f00461b0434084010482041425296cf0cfe1aac331829d003606f40d2813f274652441df8307063e20c4129836f042200c20d2c0c7034a3e1c45e94fc834b05b4220835b046600c209fc8dd035a45548f080a10882472c42891e480371b0434080230802090424d84a52d9e19fc355868f27960ca41df801b076606b40d2813f04a25542082c49b094a19fc340844d14124f2c1df801b0d861aec7c6832901420ecc082870f0f0a56520d6d1d9221645548f590311f5e1c6c01ac035138d04fe00d86c30d821aec0119319094a5b3c347809d035a) (q (ReplayFast.packedGroup 6 0x25ac1b683ba805b082c0ca802d05e100be0f9818900fe194c09c815101c500b6236807d093e128c99e400b80060af436186bb0416340ca76802d139610a4005816f0a66005a016c20b251619c492f800500cd008e22c84a5096a072a00cc5b52c9200b47ac8ff120664094802860f1381001e02594c50b1605c443286c100420574096800324fe001c1a6832506160c7456c85ab0cfe1a04275962100ea3e3411f82290d860abc09e4007a4fe05c443286c10042000c188800707861de2003c04b02e2219436080010042000c017847f093e001a008c7a7023d001e329802107860c4493f8b3f083201e402e803680070d441ab82b70006008400386c1000605b40b8804710ca0d443d786bb0506008410a800102ba07dc1ab801110ba002415b83e306ba006402580230cfe07540424023866616b42da87ab035d00665bd82f515e5001e95c825e800714a40188019042a0f8c1ab87af06a2004442e8009000e2dec2ff80032716053415b8a1d004605e4360803f15f900c60118165001205e400c800706ae00441f1835106ba08545f687af10ba17fc001938b056e287436080dd02ee233c049803100bd008e00380091742006400383570022217400483e30f5e085435d802327ee00d60d28bec804700241f1835706a20d7400080bd01c200d200cc00706ae004442e8009056e0f8c1a882150002008c02480d302920062024c023000e0d5c008885d00120f8c1a88215000201240c789f711a64a640d185528093000434789f1018605bc0da88a30049008e00383570022002415b83e306a20854000816503de0a640668043000207bc066885d003302242a940078022000402b8007019a234c04a821125f9001e17180230d820d5c008885d00120adc1f187af06a20d7410a800710ca22b4a2b8165102e006458a88cf155e09842f480b8800f1b0410a82b70f5e21742ff8a1d000e04bc00f86bb0245001e00380570002289c03882211545001e1d38131000d008e02b83570022217400482b707c61ebc1a88215029a008c5bd85ff0592000c50e87ab0d8200fc0e38aed013e2bec102818303ca2be42a881aa807f3e342da82f305fe0674167826d1ec9008e3d780808023002415b83e30f5e0d5c1a8835d001a004412f802302da00fc0bc803526e22e82023c35d06ae011a01ac2b70f5e00d4023c7af0d7609da01ad4e50d76165409187df0bfe0922011c14100460adc1a8800d04be003c00483e3006a05c415b86c127da21940428ba0806b008c008800907c61ebc1ab835106ba085402980350d76048c11285fe806b0adc3d78053001a097c00786c1292a07442e68b1d025e158c7c3402386a2004400483e30f5e0d5c9ab8047004606ac2a886bb024614a42a940318de616ac2ff87ab0005008e00487af06ba0004011805701a64bf425581108047011c9ab82b706a2003412f801100120f8c1ab835d042a15849db932127ee045c0d1838d162a1b040f140098002029401881c900120ac200cc20f02ce05da004c03107c60024072818d003100263608031081a008c9f882b707c60d5c1a8835d0d5602c4006800f04be4fb42d88033046a0022018c02327e20adc1f187af06ae0d441ae82150d56000423f82b1275602940a881290d7619fc360825b094a00d49fb9467029600c201ac1d100020594219817702d200d450e826b018a17fc07f8aab026e043c06880f7046a28fa01ac1d1001204d44678070801305343798049001200d40ce80df00e1008e1f180010d1e05b40b08083010e05e401180a900860bea011c179010e05840b694e527e20adc1f187af06ae0d74000868f031e02c4158861b012e19fc01181990b2a07ec05b80e709c60e9c1d48ae6816314ac158409b837603aa038c9c307c2075a001c003047500f601e8a8500ae2d7a01ecb5f16ce01c45aa80b1007a1bf42a4809b07ba2cc2058d66716bd01c65af9667007a01c40008a3b040a2d7c04d8b3116ce166c37180db16b60e949ed88390fce06a40588b4102c62d32038c001147608145af809b16622d9c2cd86e301b62d6c1d2879f0aa2085c0a7812d02f601c423587491656065c0ca80d902fe2bfa06dc3a50e8e11aa04dc0db01360e9c1ab8b1e8137599c01e819b000228ec0a280db043a08145b3879b0b361b8c04d8b5b06ae2c7c3798131001256745a6859f02ba47b40e6904c80eb2d145938a7f00ea2cb2001c2e500060b5a0c7c2df27c105be01084e8827b115c4db413b852e00c209acf8d1412175206dcbbb00022e8c24a82c681a3166c6064033806624e2055c39f274a1a2204fc0db056e2ba202fc733163a00248f682fd227d017659f8bed04622e8201ad035154645647d9910f006a47ba01cc1f300020b1c04e86c30d76234410980168047205c0114021807200840e2804a8073057409a813b0ce60342010c1b100be0d7409e835100ba0fac09a81ad02da53bc096820b04b602fc024827f007205bc15b80ab05ea153c04f802082df057409a813b031e09d202fc05f0002008ca62804a80bf04f4a778057041606c40b6835100be09d4360816f03e609ac04281c3009505be0ae816e80bf0d7409e94ef026a04ec02b82b70ada198402f82b9017506c60ae813502760af40c7c56d02df06c402540798ce601e20a4c0010291028e14380a281ff07cc0fa40038006) (ReplayFast.packedGroup 6 0x260c945811300d605ba00fc011000200540098027004a0ac430d931901a60b440c0928b040e1b2c2da80b5016628c200cd28b040e1b2c7c685b5090a0a544da4015804a1b0c013869d003200441589319000211fc24d84a9094a005400f81d1003601e4018863d0866093c0f6854c806300c42b18a09089a02ec06093cb04de263c01b4031846a2bf41118642803f009400882b1094a005424d84a90d86009c34e86ab0032000498c801f00360efc1e1807927960c7c226803109720a8c020803a806319fc158869d0c36000434787910486579a00fc0110562129400a8027126e000400882b10c36006401280270d86126c25484a50cfe005401a869d0062113c25c807f039607ac15993cf11fa007c18f813a8063004415880010c36006401280270d86126c25484a50cfe005401a8043127600040088019004a0eec18f82b1094a005425486c3004e1a7415180310075010e1b98468806300441588433004a129400a84a9004e1aac00c800126320eec18f810f026e03dc2c78041006228e201ac69d0d564c64347892d0ff2054c9f1823306be0a8c003820b072610cc039803b008200d42c740418212043c09b829101ee46544dd918c8077291401ac10f01ee04da013c011004e404c15840278022066400c808302da021c0b98179004a0004158861b0d1e139c052812101f6031c00d804501320aac0288147057d00960af801980020044158931907c60adc2d9928b099a0d1c25484a5003208d400a890503a227d200cc2b1056e0432008c035004e127c24d8019000a012c0bc801106b61b0c35d875d0049004601d80010d1e00d400c8681000a05e433f8041000600441af4041803200140bc8035004e127c025849b069a0d543798024807f092c9f48040804f0064002801900062e846188c710746000400c86c3000630c45d0803518e2197c4198897057a05840bc86bb0d0219fc3478027008600fc09f81fb0142018c256403f800605b40b9803e80871a3c2c5811b0e86054c496813e804f000400c86c3000630c45d0803518e2197c41988970f3e038435d86810cfe1a3c013858b02364ec4a37874318ce308c0a989f8804f0064001816d02e600d40138c6f007f01341ad84ad0046031a013c019000630c45d08c710cbe20cc44b8835116215ac5f6834d004e305a014c2bf005100660009473277e000400c8034807700d400086110d8251cc04d80198936006201ac0010f061b0c000878301ea4fbc68194ed006a1a6c347803b007e19c40ab8003000a0af40b688cb004a040c1de403f800600b201dc0010f0605e400240358d3603bc03284c900da49b49f3957f11a20b6405181b7042214fa018c0791f0d00660a082b10d1e2cfca398ba105820b1c94580f127fe4f4c1f483e3093e19c425181bb073e01ec0188019079a08d40468f86806305b41ab819f0aa500664ad943701aa02ec1a982b88017156c17b400780421712002c005000e002c0188019264100ce55b845a80331aec36181f303ce0504001801906b61cdc1e180348033000c0008c31174205f402d8a5901260cac562400b8282001400380030d5600043d693d72cce4dc44059495057a1aec36080af001600a410885af04a60aac0e083330031002e3d6937127ae5254000880b042e07cc082803300020554005833326b500ce3d693d7292a0efc0cb85af00172abc00540318052000400280d30d82050459f85b1066600cc56e402f837a28c405a8a0680531b040a08005000e000c000802902aa00bc15e80310422094c1558f8d186207041e68c6714b2268c638403180021b0436186810cfe1a3c018835b023d00e604980f28063001c35d86c30d8200a40178003000a1a0433f814100021a3c01c815300624edc0f14039800e4fdc001800502aa05040008039013a23a47c640398e86000c02d86bb0d8600140aa800700f200e40e083cd186231bc0858833112e1d8c638403982aa050401c82770bba154a01cc05b0e860d346188c6f021620cc44b80390dc201444ff811480731d7c638403180f21aec36182bd0d0219fc0a0811d017224b44b2814304fa1532017c1410f5a4f5c25293710aa204acb3386bb015e0a8c557402da5160af2014c0050006002e0008a7f165a2d144d786b1167a04ac59f40058d82000c1058057000a002c01494ed005a050415e846305561e24034402d807603d2014c0010016015c0c687c5031607cc001846d18aa2e840648c31131631c4104940918cd002e002814100ae001c00180010d1e002c0f993210312061c0c5802901c61c7c037802d07762fb40178737028500be2ff86c30d7605d46bb402d8002082c0f981f10d0219fc02b868f069a0d6c11f856109be1b0c0824029831619fc4b980030416008c01c800d2d01002e0008003000e082c0a0868f057a1b0c35d800b032a01f410889f103d24cf40a584a5093e038c0ac890104f20ef2005c6bb0d86000c15e86810282082c003825300860aac00585ef02ea07b4418810701c6032c25281928017001400182bd0556002c00393f701da4ffc36086bb00ae1534056856080171b0435d86c30d0219fc000868f0f220a9436640058282082c003800300021a3c005867f0d020af436186bb005e00140ec802d03f24fdc1298573008603a4092852d0052038c06584a50326008a014c0291062))) (q (ReplayFast.packedGroup 5 0x464482182a9019d003e0008003058e0d5c4a9400d801a000c344400d801a003c0048003028202fc7c180010562100421984a509520b1c1f483e3039e2a0c0b881a0801f001c006c0bf001205042314007817e00241589319094a12a400380a11f06000c01e840f0b66000400482c125160b1c1f184a926320d74099810d0b6e071c06b8af6800f000400182b100120b1c1f19319017e1a3c227808302da29c40d0814d0b6e19cc12893872aa203e415f4003801a0ac430d80090d861aec0078013095212940948003041624dc00381270296157c119801c80070024001800d002600541588129094a126c25482bd053a0504000801b27460efc03c831f279600cc2268076802b0ac409484a50952050400081d10342006c0a680790b6d004e00786bb001a0ac430d86c3002600540108937002e09a4140878502a238fa00bc0211e0a074200ac013001a0004004814101a60ac430d81291d6a16dc0a685b10341004e00680010026003c00482b10c36000c05f82d1005a00540698eb5134a00bc2d6858d20810056158861b1306091c10580210562186c4c18d0329da3ad40158059067e0d3408c400f801a0ac430d86c3017e05e40cc818502da020c04386bb00060af4158861b00021a3c25484a50122006c06382ab01320d6c15f8233028e0142006c6c300121aec00686810cfe00140b9816102da0004070817900061a3c01c8017002a008c00740178f220f7c4f7806303da005c49a400f80020034001800900721a0433f800502f2050405f868f002a006408f800e8033000cb3782bd000a05cc0b0816d0002038495381790d1e05ac03082ab011600fc01485bb04b621b42d1892e802b00040068003001200e435d82bd0d0219fc0028179028202fc1ad800f02b6069c15585ef002e00a2007c13f00310036002816d02f2050405f800912fa00341a686c3001e1e141018014803344a459f4015967e44a4889851711bd003e3618003057a0d34000800512fa05cc0b0816d01c205e4117804f1422340ca76868b2ac618643e0400d80060024002882f02e605840b6800101c24a9c006878504ae00240a080010072003c008c1db17d9003e08c83bb0ce60402006c6bb0d8600140b9816d00061a3c681803911b6005c1dd88c10495002605f800100220034160800905790036000801500220ac400f843327fe1b2c10380271e0a151c00980250d861a7430d9319001a0e1c4c18181022609cc2da86fb040202cc07e8a74801b0044158801f08664ffc00a861b1092003c742800d004e00047828013004a1b0c98c80a70031007e00a8025004e0044227801f0d861a74158861b05a2) (q (ReplayFast.packedGroup 3 0x14344808f00ae05040038001094a12ac16392fd115a05e40b880ab0011002e00180052cce2f52002c003000e1eb4040800480132abc50640078016000e000800900060504003800d05620b1c1f180790d1204a425284a900a90036003800300020b0415682ab058e0f8c1f483eb00f20504004800d001e16dc1ae83571bfa2dec0c88630801f001c001800105820aac255880b29be55a414d400d800e000c00082c1055a0aac16383e307d20fac0a0800906ae012c0c88010800f000c0068179001e001c344400f80060004006800f05820b1c1f183e9028202fc004835706ba05b45d0830310fe44b48ed828f052a) (ReplayFast.packedGroup 0 0x500060004b35800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39356 : (runProg 6 (evenMask 217) (s39356,get4 s39356 0) p39356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h42 h48 h76 h84 h86 h88 h92 h104 h106 h118 h126
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39356 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,Z6916,(R u1 Z3 1)⟩,⟨(R u79 Z755 79),(R Z4636 u48 48),(R Z7751 u104 104),(R u79 Z755 79)⟩,⟨Z1751,(R Z5573 u48 48),Z1751,Z1751⟩,⟨(R u113 Z2540 113),Z6255,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z174,Z3733,(R Z7100 u104 104),Z174⟩,⟨Z1063,(R Z5064 u84 84),Z1063,Z1063⟩,⟨Z1925,Z5805,Z1925,Z1925⟩,⟨(R u118 Z2791 118),Z6496,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R u88 Z382 88),Z4168,Z7238,(R u88 Z382 88)⟩,⟨Z1307,(R (R Z5206 u84 84) u86 86),Z1307,Z1307⟩,⟨(R u42 Z2140 42),Z6000,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u63 Z3037 63),Z6618,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4418 u126 126),(R Z7437 u104 104),(R u15 Z621 15)⟩,⟨Z1496,(R (R Z5339 u86 86) u126 126),Z1496,Z1496⟩,⟨Z2342,Z6132,Z2342,Z2342⟩,⟨(R u127 Z3251 127),Z6756,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z6960,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4720 u48 48) u126 126),Z7790,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1800,(R Z5662 u126 126),Z1800,Z1800⟩,⟨(R u113 Z2576 113),Z6282,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,Z7131,(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),Z5102,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1959,Z5835,Z1959,Z1959⟩,⟨(R u127 Z2847 127),Z6535,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4216 u36 36) u84 84),(R Z7265 u104 104),(R u65 Z446 65)⟩,⟨(R u92 Z1328 92),(R Z5233 u84 84),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u42 Z2156 42),Z6032,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3096 u28 28),Z6660,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z690,Z4478,Z7585,Z690⟩,⟨Z1514,(R (R (R Z5378 u36 36) u48 48) u86 86),Z1514,Z1514⟩,⟨Z2378,Z6158,Z2378,Z2378⟩,⟨(R u63 Z3269 63),Z6815,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R Z7018 u104 104),(R u65 Z63 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4789 u36 36) u86 86),Z7836,(R (R Z913 u84 84) u86 86)⟩,⟨Z1859,Z5730,Z1859,Z1859⟩,⟨Z2647,Z6327,Z2647,Z2647⟩⟩,⟨⟨Z277,Z3876,Z7163,Z277⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5148 u36 36),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2022,(R (R Z5871 u48 48) u126 126),Z2022,Z2022⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6558,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨Z502,(R Z4270 u86 86),Z7291,Z502⟩,⟨(R u92 Z1375 92),(R (R Z5274 u36 36) u84 84),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2238,Z6068,Z2238,Z2238⟩,⟨Z3118,Z6691,Z3118,Z3118⟩⟩,⟨⟨Z714,Z4534,Z7693,Z714⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R Z5417 u86 86) u126 126),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6195,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,Z6851,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,Z7050,(R u65 Z117 65)⟩,⟨(R Z965 u84 84),(R Z4872 u48 48),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1894,(R (R Z5775 u36 36) u48 48),Z1894,Z1894⟩,⟨(R Z2698 u84 84),Z6412,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4036 u48 48),Z7192,(R u79 Z328 79)⟩,⟨Z1274,(R Z5179 u48 48),Z1274,Z1274⟩,⟨(R u42 Z2084 42),Z5964,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2965,Z6590,Z2965,Z2965⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4330 u36 36),Z7357,(R u92 (R u76 Z599 76) 92)⟩,⟨Z1447,(R (R Z5308 u48 48) u84 84),Z1447,Z1447⟩,⟨(R Z2289 u106 106),Z6099,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3200,Z6728,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4576 u36 36) u48 48),Z7719,(R u15 Z734 15)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5530,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2524 49),Z6218,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,Z6891,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3531,(R Z6925 u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),(R Z4678 u48 48),Z7756,(R u15 Z766 15)⟩,⟨Z1761,(R Z5581 u48 48),Z1761,Z1761⟩,⟨(R u49 Z2545 49),Z6260,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3739,Z7106,(R u76 Z185 76)⟩,⟨(R Z1072 u86 86),(R (R Z5072 u84 84) u126 126),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1931,(R Z5812 u48 48),Z1931,Z1931⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6504,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4176 u48 48),Z7243,(R u88 Z393 88)⟩,⟨(R u92 Z1316 92),(R Z5210 u84 84),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u42 Z2144 42),Z6010,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3051 127),Z6628,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4428,Z7443,(R u79 Z646 79)⟩,⟨Z1501,(R Z5352 u86 86),Z1501,Z1501⟩,⟨Z2347,Z6139,Z2347,Z2347⟩,⟨(R u127 Z3255 127),Z6763,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,Z6984,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4752 u86 86),Z7803,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1812,(R Z5683 u48 48),Z1812,Z1812⟩,⟨(R u49 Z2598 49),Z6292,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z247,Z3830,Z7136,Z247⟩,⟨(R u88 Z1159 88),Z5106,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u118 Z1969 118),Z5855,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2855,Z6540,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4240 u48 48) u84 84),(R Z7273 u104 104),(R u65 Z452 65)⟩,⟨Z1332,(R (R Z5254 u48 48) u84 84),Z1332,Z1332⟩,⟨Z2212,Z6038,Z2212,Z2212⟩,⟨Z3105,Z6670,Z3105,Z3105⟩⟩,⟨⟨Z696,Z4494,Z7604,Z696⟩,⟨Z1518,(R Z5382 u86 86),Z1518,Z1518⟩,⟨(R Z2396 u106 106),Z6167,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3296 127),Z6831,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,Z7027,(R u65 Z67 65)⟩,⟨Z922,Z4824,Z7845,Z922⟩,⟨(R Z1866 u104 104),(R Z5743 u48 48),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2670 u36 36),Z6332,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z288,Z3881,Z7169,Z288⟩,⟨Z1235,(R Z5155 u36 36),Z1235,Z1235⟩,⟨(R Z2028 u104 104),Z5931,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),Z6567,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4280 u86 86),Z7306,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1393,(R Z5279 u84 84),Z1393,Z1393⟩,⟨(R u42 Z2245 42),Z6078,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3128 63),Z6700,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z718,Z4542,Z7700,Z718⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5421 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2502 u104 104),Z6200,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3352,(R Z6866 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3691,Z7058,(R u65 Z128 65)⟩,⟨Z973,(R Z4890 u48 48),Z973,Z973⟩,⟨Z1900,(R Z5781 u36 36),Z1900,Z1900⟩,⟨(R u49 Z2718 49),(R Z6424 u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4122 u84 84),Z7198,(R u79 Z340 79)⟩,⟨Z1285,(R (R Z5193 u84 84) u86 86),Z1285,Z1285⟩,⟨Z2109,Z5972,Z2109,Z2109⟩,⟨(R u42 Z2984 42),Z6598,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R Z4354 u48 48),(R Z7378 u104 104),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1478,(R (R Z5312 u84 84) u126 126),Z1478,Z1478⟩,⟨Z2316,Z6104,Z2316,Z2316⟩,⟨(R u63 Z3232 63),Z6735,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4588 u36 36) u126 126),Z7726,(R u79 Z743 79)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R Z5541 u126 126),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u113 Z2528 113),Z6223,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,Z6897,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,Z6935,(R u65 Z21 65)⟩,⟨(R u79 Z788 79),(R Z4694 u48 48),Z7762,(R u79 Z788 79)⟩,⟨(R Z1786 u36 36),(R Z5586 u126 126),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6270,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u1 Z201 1),Z3765,(R Z7121 u104 104),(R u1 Z201 1)⟩,⟨Z1082,(R Z5080 u86 86),Z1082,Z1082⟩,⟨Z1939,Z5826,Z1939,Z1939⟩,⟨(R u63 Z2814 63),Z6514,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4188 u126 126),Z7249,(R u1 Z414 1)⟩,⟨Z1320,(R Z5223 u84 84),Z1320,Z1320⟩,⟨(R u42 Z2148 42),Z6016,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u127 Z3062 127),(R Z6642 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4450,(R Z7471 u104 104),(R u79 Z657 79)⟩,⟨Z1505,(R (R Z5362 u86 86) u126 126),Z1505,Z1505⟩,⟨(R u42 Z2355 42),Z6147,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3259 127),Z6774,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,Z6988,(R u1 Z38 1)⟩,⟨Z875,(R Z4764 u48 48),Z7811,Z875⟩,⟨Z1817,(R (R Z5713 u36 36) u48 48),Z1817,Z1817⟩,⟨(R u113 Z2623 113),Z6308,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z262,Z3860,(R Z7152 u104 104),Z262⟩,⟨Z1171,Z5115,Z1171,Z1171⟩,⟨Z1978,(R (R Z5859 u48 48) u126 126),Z1978,Z1978⟩,⟨(R (R Z2882 u24 24) u54 54),Z6547,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4250 u84 84) u126 126),Z7278,(R u42 Z478 42)⟩,⟨Z1341,(R Z5265 u84 84),Z1341,Z1341⟩,⟨Z2219,Z6043,Z2219,Z2219⟩,⟨(R u92 Z3110 92),Z6675,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z704,(R Z4510 u126 126),Z7626,Z704⟩,⟨Z1525,(R (R Z5389 u86 86) u126 126),Z1525,Z1525⟩,⟨(R (R Z2400 u106 106) u126 126),Z6174,(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨(R u127 Z3300 127),Z6836,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,Z7040,(R u65 Z71 65)⟩,⟨Z935,(R Z4855 u48 48),Z935,Z935⟩,⟨(R Z1870 u104 104),(R Z5755 u36 36),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2679,Z6346,Z2679,Z2679⟩⟩,⟨⟨(R Z296 u86 86),(R Z3982 u84 84),Z7177,(R Z296 u86 86)⟩,⟨Z1256,(R Z5161 u48 48),Z1256,Z1256⟩,⟨Z2040,Z5951,Z2040,Z2040⟩,⟨(R u113 Z2946 113),(R Z6576 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4300 u48 48) u86 86),(R Z7346 u104 104),(R u79 Z550 79)⟩,⟨(R u92 (R u76 Z1426 76) 92),(R (R Z5288 u48 48) u84 84),(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨(R u76 Z2275 76),Z6083,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3164 127),Z6713,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z722,(R Z4552 u126 126),Z7706,Z722⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5499 u48 48),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),(R Z6206 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3372,Z6875,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3697,Z7067,Z141⟩,⟨Z1023,(R Z4898 u48 48),Z1023,Z1023⟩,⟨Z1911,(R (R (R Z5785 u36 36) u48 48) u126 126),Z1911,Z1911⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6432,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u79 Z346 79),Z4138,Z7217,(R u79 Z346 79)⟩,⟨Z1293,(R (R Z5197 u84 84) u86 86),Z1293,Z1293⟩,⟨(R Z2130 u106 106),Z5990,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3013 u126 126),(R Z6604 u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z4368 u126 126),Z7389,(R u92 (R u76 Z607 76) 92)⟩,⟨Z1482,(R (R Z5317 u36 36) u86 86),Z1482,Z1482⟩,⟨Z2327,Z6112,Z2327,Z2327⟩,⟨(R u63 Z3237 63),Z6742,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4606 u48 48),Z7736,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5549 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z6232,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3491,Z6906,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3560,Z6941,(R u65 Z25 65)⟩,⟨(R u79 Z792 79),(R Z4712 u48 48),Z7775,(R u79 Z792 79)⟩,⟨Z1796,(R Z5639 u48 48),Z1796,Z1796⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6275,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3793,Z7125,(R u65 Z226 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5086 u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1955,(R Z5831 u126 126),Z1955,Z1955⟩,⟨(R u127 Z2837 127),Z6522,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4204 u84 84),Z7253,(R u65 Z434 65)⟩,⟨Z1324,(R Z5229 u84 84),Z1324,Z1324⟩,⟨(R u42 Z2152 42),Z6027,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3085,Z6655,Z3085,Z3085⟩⟩,⟨⟨Z669,(R Z4468 u126 126),(R Z7581 u104 104),Z669⟩,⟨Z1510,(R (R Z5373 u36 36) u86 86),Z1510,Z1510⟩,⟨(R u42 Z2366 42),Z6152,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3264,Z6783,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,Z6998,(R u1 Z43 1)⟩,⟨Z888,(R (R Z4780 u48 48) u84 84),(R Z7824 u104 104),Z888⟩,⟨Z1852,(R Z5724 u126 126),Z1852,Z1852⟩,⟨(R u113 Z2634 113),Z6315,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z269,Z3868,Z7158,Z269⟩,⟨(R u88 Z1218 88),(R Z5138 u36 36),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2002,(R Z5864 u48 48),Z2002,Z2002⟩,⟨(R u118 Z2886 118),Z6552,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z491,(R Z4259 u86 86),Z7284,Z491⟩,⟨(R Z1366 u28 28),(R (R Z5269 u36 36) u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2230,Z6062,Z2230,Z2230⟩,⟨Z3114,Z6686,Z3114,Z3114⟩⟩,⟨⟨Z708,Z4520,Z7689,Z708⟩,⟨(R Z1547 u86 86),(R (R Z5408 u48 48) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6184,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3319,Z6842,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,(R Z7046 u104 104),(R u1 Z92 1)⟩,⟨Z941,(R (R Z4864 u36 36) u48 48),Z941,Z941⟩,⟨Z1879,(R Z5762 u36 36),Z1879,Z1879⟩,⟨Z2694,Z6407,Z2694,Z2694⟩⟩,⟨⟨Z300,(R Z4009 u36 36),Z7183,Z300⟩,⟨Z1261,Z5167,Z1261,Z1261⟩,⟨(R Z2053 u36 36),Z5959,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u113 Z2955 113),Z6583,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4318,Z7352,(R u79 Z557 79)⟩,⟨(R u92 Z1433 92),(R (R Z5303 u48 48) u84 84),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z2285,Z6090,Z2285,Z2285⟩,⟨Z3190,Z6720,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z728 15),(R Z4568 u36 36),(R Z7714 u104 104),(R u15 Z728 15)⟩,⟨(R (R Z1627 u24 24) u28 28),Z5519,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2515 49),Z6212,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3392,Z6885,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3719,Z7081,(R (R Z165 u12 12) u36 36)⟩,⟨Z1045,(R Z5059 u84 84),Z1045,Z1045⟩,⟨Z1920,Z5794,Z1920,Z1920⟩,⟨(R u113 Z2743 113),Z6446,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4148,Z7222,(R Z374 u24 24)⟩,⟨Z1297,(R (R Z5202 u84 84) u86 86),Z1297,Z1297⟩,⟨Z2135,Z5995,Z2135,Z2135⟩,⟨(R (R Z3017 u106 106) u126 126),Z6611,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z4406 u48 48),Z7422,(R u92 (R u76 Z611 76) 92)⟩,⟨Z1492,(R Z5329 u86 86),Z1492,Z1492⟩,⟨Z2331,Z6127,Z2331,Z2331⟩,⟨(R u63 Z3247 63),Z6749,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4620 u126 126),Z7743,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5558 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),Z6244,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,Z6911,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,Z6917,(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z4642,(R Z7753 u104 104),(R u79 Z757 79)⟩,⟨Z1754,Z5575,Z1754,Z1754⟩,⟨Z2541,Z6256,Z2541,Z2541⟩⟩,⟨⟨(R u76 Z176 76),Z3735,Z7101,(R u76 Z176 76)⟩,⟨Z1064,(R (R Z5069 u48 48) u84 84),Z1064,Z1064⟩,⟨Z1926,(R Z5806 u126 126),Z1926,Z1926⟩,⟨(R (R u118 Z2800 118) u126 126),Z6500,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨(R u88 Z385 88),Z4170,Z7239,(R u88 Z385 88)⟩,⟨Z1308,(R (R (R Z5207 u84 84) u86 86) u126 126),Z1308,Z1308⟩,⟨(R u42 Z2141 42),(R Z6002 u104 104),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3045 127),Z6619,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4420 u126 126),Z7439,(R u15 Z622 15)⟩,⟨Z1497,(R Z5340 u86 86),Z1497,Z1497⟩,⟨Z2343,Z6135,Z2343,Z2343⟩,⟨(R u127 Z3252 127),(R Z6757 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,Z6970,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4728 u126 126),Z7793,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1801,(R (R Z5668 u36 36) u48 48),Z1801,Z1801⟩,⟨(R u113 Z2577 113),Z6284,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3826,Z7132,(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),Z5103,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u118 Z1960 118),(R Z5836 u126 126),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u127 Z2849 127),Z6536,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4232 u84 84),Z7267,(R u65 Z447 65)⟩,⟨(R u92 Z1329 92),(R (R Z5234 u84 84) u126 126),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2189,Z6034,Z2189,Z2189⟩,⟨(R Z3097 u28 28),Z6663,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z691,Z4480,Z7587,Z691⟩,⟨Z1515,(R (R Z5379 u36 36) u86 86),Z1515,Z1515⟩,⟨Z2383,Z6159,Z2383,Z2383⟩,⟨(R u63 Z3271 63),Z6817,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z7019 u104 104),(R u65 Z64 65)⟩,⟨(R Z914 u84 84),(R Z4791 u86 86),Z7837,(R Z914 u84 84)⟩,⟨Z1860,(R Z5731 u126 126),Z1860,Z1860⟩,⟨Z2658,Z6328,Z2658,Z2658⟩⟩,⟨⟨Z282,Z3878,Z7164,Z282⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5151 u36 36),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2024 u104 104),Z5903,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6559,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4272 u86 86),Z7296,(R Z510 u106 106)⟩,⟨(R u92 Z1376 92),(R (R Z5275 u36 36) u84 84),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2240,Z6071,Z2240,Z2240⟩,⟨Z3124,Z6692,Z3124,Z3124⟩⟩,⟨⟨Z715,Z4536,Z7694,Z715⟩,⟨(R (R Z1552 u86 86) u126 126),Z5418,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨Z2492,Z6196,Z2492,Z2492⟩,⟨Z3326,Z6858,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,Z7052,(R u65 Z118 65)⟩,⟨(R Z966 u84 84),Z4877,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1896,(R Z5777 u36 36),Z1896,Z1896⟩,⟨(R Z2699 u84 84),Z6414,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u79 Z331 79),Z4040,(R Z7195 u104 104),(R u79 Z331 79)⟩,⟨Z1280,(R Z5183 u48 48),Z1280,Z1280⟩,⟨(R u42 Z2086 42),Z5966,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u42 Z2977 42),Z6591,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4332 u36 36),Z7358,(R u76 Z600 76)⟩,⟨Z1452,(R (R (R Z5309 u48 48) u84 84) u126 126),Z1452,Z1452⟩,⟨Z2295,Z6100,Z2295,Z2295⟩,⟨(R Z3201 u54 54),Z6730,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4580 u36 36),Z7722,(R u15 Z738 15)⟩,⟨(R u92 (R u88 Z1643 88) 92),(R Z5531 u126 126),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u113 Z2525 113),Z6219,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,(R Z6894 u104 104),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,Z6927,(R u1 Z18 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4680 u48 48),Z7758,(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1762 u106 106),(R Z5582 u48 48),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2549 49),Z6262,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3741,Z7118,(R Z190 u84 84)⟩,⟨(R Z1074 u86 86),(R Z5074 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1933,(R (R Z5813 u48 48) u126 126),Z1933,Z1933⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),(R Z6508 u104 104),(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u88 Z396 88),Z4178,Z7244,(R u88 Z396 88)⟩,⟨(R u92 Z1317 92),(R Z5211 u84 84),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u42 Z2145 42),Z6011,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3056 127),(R Z6632 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4430 u36 36),Z7452,(R u79 Z647 79)⟩,⟨Z1502,(R (R Z5353 u36 36) u86 86),Z1502,Z1502⟩,⟨Z2348,Z6140,Z2348,Z2348⟩,⟨(R u127 Z3256 127),Z6764,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R Z6985 u104 104),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4758 u36 36),Z7804,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1813,Z5693,Z1813,Z1813⟩,⟨(R u49 Z2610 49),Z6298,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z255,Z3831,Z7144,Z255⟩,⟨(R u88 Z1161 88),(R Z5111 u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u118 Z1970 118),(R Z5856 u126 126),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2859,(R Z6542 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z455,(R Z4244 u84 84),(R Z7274 u104 104),Z455⟩,⟨Z1333,(R Z5255 u84 84),Z1333,Z1333⟩,⟨Z2214,Z6039,Z2214,Z2214⟩,⟨(R u92 Z3106 92),Z6671,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z697,Z4496,Z7611,Z697⟩,⟨Z1519,(R Z5384 u86 86),Z1519,Z1519⟩,⟨(R (R Z2397 u106 106) u126 126),Z6168,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u127 Z3297 127),(R Z6832 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,Z7031,(R u65 Z68 65)⟩,⟨Z923,(R Z4834 u48 48),Z7847,Z923⟩,⟨(R Z1867 u104 104),(R Z5748 u48 48),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2671 u36 36),Z6335,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z291,Z3882,Z7171,Z291⟩,⟨Z1236,(R (R Z5156 u36 36) u126 126),Z1236,Z1236⟩,⟨Z2029,Z5935,Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z6568,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4292 u86 86),Z7331,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u92 Z1421 92),(R (R Z5281 u48 48) u84 84),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z6079,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3140 63),Z6706,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z719,Z4544,Z7701,Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5429,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2503,Z6202,Z2503,Z2503⟩,⟨Z3353,(R Z6868 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3692,(R Z7061 u104 104),(R u65 Z129 65)⟩,⟨Z974,Z4892,Z974,Z974⟩,⟨Z1901,(R (R Z5782 u36 36) u126 126),Z1901,Z1901⟩,⟨(R u49 Z2719 49),Z6426,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4126 u86 86),Z7199,(R u79 Z341 79)⟩,⟨Z1286,(R (R Z5194 u84 84) u86 86),Z1286,Z1286⟩,⟨Z2121,Z5978,Z2121,Z2121⟩,⟨Z2995,Z6599,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z604 76),(R Z4356 u48 48),(R Z7380 u104 104),(R u76 Z604 76)⟩,⟨Z1479,(R Z5313 u86 86),Z1479,Z1479⟩,⟨Z2318,Z6106,Z2318,Z2318⟩,⟨(R u63 Z3233 63),Z6737,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4592,Z7727,(R u79 Z744 79)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R Z5545 u36 36),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u113 Z2529 113),Z6224,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3465,Z6898,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,Z6936,(R u65 Z22 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4696 u48 48),Z7763,(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1787 u36 36),(R Z5604 u48 48),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2569 113),Z6271,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3767,Z7122,(R u1 Z213 1)⟩,⟨Z1084,(R Z5082 u86 86),Z1084,Z1084⟩,⟨Z1942,(R Z5827 u126 126),Z1942,Z1942⟩,⟨(R u63 Z2815 63),Z6516,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4190 u84 84) u86 86),(R Z7250 u104 104),(R u1 Z415 1)⟩,⟨Z1321,(R Z5224 u84 84),Z1321,Z1321⟩,⟨(R u42 Z2149 42),Z6018,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3063 127),(R Z6644 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4454 u48 48),Z7479,(R u79 Z658 79)⟩,⟨Z1507,(R (R Z5363 u36 36) u86 86),Z1507,Z1507⟩,⟨Z2356,Z6148,Z2356,Z2356⟩,⟨(R u127 Z3260 127),Z6775,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z6989,(R u1 Z39 1)⟩,⟨Z885,(R (R Z4768 u84 84) u86 86),Z7814,Z885⟩,⟨Z1846,(R (R Z5716 u36 36) u126 126),Z1846,Z1846⟩,⟨(R u113 Z2624 113),Z6310,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z263,Z3861,(R Z7154 u104 104),Z263⟩,⟨Z1181,Z5127,Z1181,Z1181⟩,⟨Z1980,Z5860,Z1980,Z1980⟩,⟨(R (R Z2883 u24 24) u54 54),Z6548,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4254 u86 86),Z7279,(R Z480 u12 12)⟩,⟨Z1355,(R Z5266 u84 84),Z1355,Z1355⟩,⟨Z2223,Z6050,Z2223,Z2223⟩,⟨Z3111,Z6676,Z3111,Z3111⟩⟩,⟨⟨Z705,(R Z4512 u126 126),Z7629,Z705⟩,⟨Z1527,(R (R Z5393 u48 48) u86 86),Z1527,Z1527⟩,⟨Z2401,Z6175,Z2401,Z2401⟩,⟨(R Z3316 u126 126),Z6838,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨Z87,Z3651,Z7042,Z87⟩,⟨Z937,(R Z4859 u36 36),Z937,Z937⟩,⟨Z1871,(R Z5756 u36 36),Z1871,Z1871⟩,⟨Z2684,Z6347,Z2684,Z2684⟩⟩,⟨⟨(R Z297 u86 86),Z4002,Z7180,(R Z297 u86 86)⟩,⟨Z1257,Z5162,Z1257,Z1257⟩,⟨Z2046,Z5954,Z2046,Z2046⟩,⟨(R u113 Z2947 113),Z6579,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4310 u86 86) u126 126),Z7347,(R u79 Z551 79)⟩,⟨(R u92 Z1427 92),(R (R Z5299 u48 48) u84 84),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2276,Z6084,Z2276,Z2276⟩,⟨(R u127 Z3165 127),Z6714,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z723,(R Z4554 u36 36),Z7708,Z723⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5509,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2510 49),(R Z6208 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,Z6878,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3701,Z7071,(R Z162 u12 12)⟩,⟨Z1025,(R Z4899 u48 48),Z1025,Z1025⟩,⟨Z1912,(R (R Z5788 u36 36) u126 126),Z1912,Z1912⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6434,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z349,Z4142,Z7218,Z349⟩,⟨Z1294,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1294,Z1294⟩,⟨(R Z2131 u106 106),Z5991,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3014 u106 106) u126 126),Z6607,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4374,Z7391,(R u92 (R u76 Z608 76) 92)⟩,⟨Z1483,(R (R Z5323 u48 48) u86 86),Z1483,Z1483⟩,⟨Z2328,Z6118,Z2328,Z2328⟩,⟨(R u63 Z3239 63),Z6744,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4608 u48 48),Z7737,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5550 u36 36) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),Z6234,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3493,Z6907,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3561,Z6942,(R u65 Z26 65)⟩,⟨(R u79 Z793 79),(R Z4714 u48 48),Z7782,(R u79 Z793 79)⟩,⟨Z1797,(R Z5643 u48 48),Z1797,Z1797⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6276,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u65 Z227 65),Z3794,Z7127,(R u65 Z227 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5087 u86 86) u126 126),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u118 Z1956 118),(R Z5832 u48 48),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u127 Z2840 127),Z6531,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4206 u84 84),Z7254,(R u65 Z437 65)⟩,⟨(R u92 Z1325 92),(R Z5230 u84 84),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u42 Z2153 42),Z6028,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3092,Z6656,Z3092,Z3092⟩⟩,⟨⟨Z671,Z4470,Z7582,Z671⟩,⟨Z1511,(R (R Z5374 u36 36) u86 86),Z1511,Z1511⟩,⟨(R u42 Z2367 42),Z6154,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3265 63),Z6790,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z7000,(R u1 Z44 1)⟩,⟨Z889,(R Z4781 u84 84),(R Z7826 u104 104),Z889⟩,⟨Z1853,Z5726,Z1853,Z1853⟩,⟨(R u113 Z2635 113),Z6316,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z270,Z3873,Z7159,Z270⟩,⟨(R u88 Z1228 88),Z5139,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2015,(R (R Z5865 u48 48) u126 126),Z2015,Z2015⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6554,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4263 u86 86),Z7286,(R u76 Z496 76)⟩,⟨(R u92 Z1369 92),(R (R Z5271 u36 36) u84 84),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2235,Z6063,Z2235,Z2235⟩,⟨(R u92 Z3115 92),Z6687,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z710,Z4522,(R Z7690 u104 104),Z710⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z5412 u48 48) u86 86),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6190,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3320,Z6843,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,Z7047,(R u1 Z104 1)⟩,⟨Z960,(R Z4865 u36 36),Z960,Z960⟩,⟨Z1887,(R Z5763 u36 36),Z1887,Z1887⟩,⟨(R Z2695 u84 84),Z6408,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4010 u36 36),Z7184,(R u15 Z308 15)⟩,⟨Z1262,(R Z5168 u48 48),Z1262,Z1262⟩,⟨(R (R Z2055 u36 36) u48 48),Z5960,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u113 Z2956 113),Z6584,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z593 76),Z4322,Z7354,(R u76 Z593 76)⟩,⟨(R u92 (R u76 Z1436 76) 92),(R Z5304 u84 84),(R u92 (R u76 Z1436 76) 92),(R u92 (R u76 Z1436 76) 92)⟩,⟨(R u76 Z2286 76),Z6091,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3196,Z6721,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z730 15),(R Z4570 u36 36),(R Z7715 u104 104),(R u15 Z730 15)⟩,⟨(R (R Z1628 u24 24) u28 28),Z5521,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2516 49),Z6214,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3395,Z6886,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3722,Z7096,(R (R Z166 u12 12) u36 36)⟩,⟨Z1046,(R Z5061 u84 84),Z1046,Z1046⟩,⟨Z1922,(R Z5795 u126 126),Z1922,Z1922⟩,⟨(R u113 Z2744 113),Z6448,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4150 u36 36),Z7223,(R Z377 u24 24)⟩,⟨Z1298,(R (R Z5203 u84 84) u86 86),Z1298,Z1298⟩,⟨(R u42 Z2137 42),Z5996,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3018,Z6612,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z613 76),(R Z4408 u48 48),Z7434,(R u76 Z613 76)⟩,⟨Z1493,(R (R Z5330 u36 36) u86 86),Z1493,Z1493⟩,⟨Z2338,Z6128,Z2338,Z2338⟩,⟨(R u127 Z3248 127),Z6751,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4628,Z7744,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5561,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6250,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3505,Z6912,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,Z6921,(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R Z4648 u126 126),Z7754,(R u15 Z760 15)⟩,⟨(R Z1759 u106 106),(R Z5577 u48 48),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2543 49),Z6258,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3737,Z7102,(R u76 Z178 76)⟩,⟨(R Z1070 u86 86),(R Z5070 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1928,(R Z5807 u48 48),Z1928,Z1928⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6502,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨Z390,Z4172,Z7240,Z390⟩,⟨(R Z1314 u28 28),(R Z5208 u84 84),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R u42 Z2142 42),Z6007,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3049 127),Z6620,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4422,Z7440,(R u15 Z634 15)⟩,⟨Z1499,(R (R Z5342 u36 36) u86 86),Z1499,Z1499⟩,⟨Z2344,Z6136,Z2344,Z2344⟩,⟨(R u127 Z3253 127),Z6759,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z6982,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4732 u126 126),(R Z7799 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1808,(R (R Z5671 u36 36) u126 126),Z1808,Z1808⟩,⟨Z2594,Z6290,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z239 65),Z3827,Z7133,(R u65 Z239 65)⟩,⟨(R u88 Z1156 88),Z5104,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u118 Z1967 118),(R Z5837 u126 126),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u127 Z2850 127),Z6538,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4234 u84 84),Z7269,(R u65 Z449 65)⟩,⟨(R u92 Z1330 92),(R (R Z5237 u36 36) u84 84),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2191,Z6035,Z2191,Z2191⟩,⟨Z3100,Z6664,Z3100,Z3100⟩⟩,⟨⟨Z694,Z4482,Z7591,Z694⟩,⟨Z1516,(R (R Z5380 u36 36) u86 86),Z1516,Z1516⟩,⟨Z2389,Z6160,Z2389,Z2389⟩,⟨(R u63 Z3273 63),Z6829,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,Z7023,(R u65 Z65 65)⟩,⟨(R Z915 u86 86),(R (R Z4795 u48 48) u86 86),Z7839,(R Z915 u86 86)⟩,⟨Z1864,Z5738,Z1864,Z1864⟩,⟨Z2665,Z6330,Z2665,Z2665⟩⟩,⟨⟨Z284,Z3879,Z7166,Z284⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5153 u36 36) u48 48),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2025 u104 104),Z5911,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,Z6560,Z2912,Z2912⟩⟩,⟨⟨Z512,(R (R Z4274 u36 36) u86 86),Z7302,Z512⟩,⟨(R u92 Z1377 92),(R (R (R Z5276 u36 36) u84 84) u126 126),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2241,Z6072,Z2241,Z2241⟩,⟨(R u63 Z3126 63),Z6698,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z716,(R Z4538 u48 48),Z7696,Z716⟩,⟨Z1553,Z5419,Z1553,Z1553⟩,⟨Z2493,Z6198,Z2493,Z2493⟩,⟨Z3328,Z6862,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,Z7053,(R u65 Z126 65)⟩,⟨(R Z967 u84 84),Z4878,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,(R (R Z5778 u36 36) u126 126),Z1897,Z1897⟩,⟨Z2700,Z6416,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z334 79),(R Z4046 u126 126),Z7196,(R u79 Z334 79)⟩,⟨Z1282,(R Z5187 u48 48),Z1282,Z1282⟩,⟨(R u42 Z2089 42),Z5968,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2978,Z6592,Z2978,Z2978⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4336,Z7361,(R u92 (R u76 Z601 76) 92)⟩,⟨Z1470,(R Z5310 u84 84),Z1470,Z1470⟩,⟨Z2300,Z6102,Z2300,Z2300⟩,⟨(R Z3202 u54 54),Z6731,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4584 u36 36),Z7723,(R u15 Z741 15)⟩,⟨(R u88 Z1646 88),(R Z5532 u36 36),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2526 113),Z6220,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3455,Z6895,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3538,Z6929,(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z4688,Z7759,(R u79 Z786 79)⟩,⟨(R Z1763 u106 106),(R (R Z5583 u48 48) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2550 49),Z6264,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z194,Z3756,Z7119,Z194⟩,⟨Z1075,(R Z5077 u86 86),Z1075,Z1075⟩,⟨Z1935,Z5823,Z1935,Z1935⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z6510,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z401 u104 104),Z4184,Z7245,(R Z401 u104 104)⟩,⟨(R u92 Z1318 92),(R (R Z5212 u36 36) u84 84),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R u42 Z2146 42),Z6012,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3057 127),(R Z6636 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4432 u36 36),Z7457,(R u79 Z648 79)⟩,⟨Z1503,(R Z5354 u86 86),Z1503,Z1503⟩,⟨(R u42 Z2353 42),(R Z6144 u104 104),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3257 127),Z6768,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3602,Z6986,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4759,Z7807,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1814,(R Z5694 u48 48),Z1814,Z1814⟩,⟨(R u113 Z2621 113),Z6300,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z256,Z3832,Z7146,Z256⟩,⟨(R u88 Z1162 88),Z5113,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z1972 u104 104),(R Z5857 u48 48),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2880 u54 54),(R Z6544 u104 104),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z459,(R Z4246 u84 84),(R Z7275 u104 104),Z459⟩,⟨Z1334,(R (R Z5258 u36 36) u84 84),Z1334,Z1334⟩,⟨Z2217,Z6040,Z2217,Z2217⟩,⟨(R u92 Z3107 92),Z6672,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z702,(R Z4498 u48 48),(R Z7617 u104 104),Z702⟩,⟨Z1520,(R Z5385 u86 86),Z1520,Z1520⟩,⟨(R Z2398 u126 126),Z6170,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨(R u127 Z3298 127),Z6834,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,Z7033,(R u65 Z69 65)⟩,⟨Z925,(R Z4839 u36 36),Z7850,Z925⟩,⟨Z1868,(R (R Z5749 u48 48) u126 126),Z1868,Z1868⟩,⟨(R Z2673 u36 36),Z6336,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z294 u86 86),Z3885,Z7173,(R Z294 u86 86)⟩,⟨Z1247,Z5157,Z1247,Z1247⟩,⟨Z2033,Z5939,Z2033,Z2033⟩,⟨(R u113 Z2940 113),Z6571,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4294 u86 86),Z7343,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u92 (R u76 Z1423 76) 92),(R Z5282 u84 84),(R u92 (R u76 Z1423 76) 92),(R u92 (R u76 Z1423 76) 92)⟩,⟨Z2273,Z6080,Z2273,Z2273⟩,⟨(R u127 Z3162 127),Z6707,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z720,Z4548,Z7702,Z720⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5464 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2504 u104 104),Z6203,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3357,Z6870,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3694,Z7062,(R u65 Z130 65)⟩,⟨Z980,(R Z4893 u126 126),Z980,Z980⟩,⟨Z1905,(R (R Z5783 u36 36) u48 48),Z1905,Z1905⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6428,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z343 79),Z4130,Z7201,(R u79 Z343 79)⟩,⟨Z1287,(R (R Z5195 u84 84) u86 86),Z1287,Z1287⟩,⟨Z2122,Z5986,Z2122,Z2122⟩,⟨Z3006,Z6600,Z3006,Z3006⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4362,Z7384,(R u92 (R u76 Z605 76) 92)⟩,⟨Z1480,(R Z5314 u86 86),Z1480,Z1480⟩,⟨Z2319,Z6108,Z2319,Z2319⟩,⟨(R u63 Z3234 63),Z6738,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4600,Z7729,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5547 u36 36) u48 48),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),Z6230,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,Z6900,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3557,(R Z6939 u104 104),(R u65 Z23 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4704,Z7765,(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1788 u36 36),(R Z5608 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2570 113),Z6272,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3771,Z7123,(R u65 Z221 65)⟩,⟨Z1093,(R (R Z5084 u48 48) u86 86),Z1093,Z1093⟩,⟨(R Z1948 u54 54),(R Z5828 u48 48),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u63 Z2826 63),Z6518,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4191 u84 84) u86 86),Z7251,(R u1 Z423 1)⟩,⟨Z1322,(R (R Z5225 u36 36) u84 84),Z1322,Z1322⟩,⟨(R u42 Z2150 42),Z6019,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3068,(R Z6652 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z659 79),(R Z4456 u48 48),Z7483,(R u79 Z659 79)⟩,⟨Z1508,(R (R Z5369 u48 48) u86 86),Z1508,Z1508⟩,⟨Z2358,Z6150,Z2358,Z2358⟩,⟨(R u127 Z3261 127),Z6778,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z6991,(R u1 Z41 1)⟩,⟨Z886,(R (R Z4774 u36 36) u84 84),(R Z7819 u104 104),Z886⟩,⟨Z1847,Z5719,Z1847,Z1847⟩,⟨(R u113 Z2632 113),Z6311,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z267,Z3864,(R Z7155 u104 104),Z267⟩,⟨(R u88 Z1216 88),(R Z5128 u36 36),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1989,(R Z5861 u126 126),Z1989,Z1989⟩,⟨(R Z2884 u24 24),Z6550,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4255 u86 86),Z7282,(R u76 Z486 76)⟩,⟨Z1356,(R (R Z5267 u84 84) u126 126),Z1356,Z1356⟩,⟨Z2224,Z6058,Z2224,Z2224⟩,⟨(R u92 Z3112 92),Z6679,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z706,(R Z4514 u36 36),Z7631,Z706⟩,⟨Z1529,(R Z5403 u86 86),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6176,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,Z6840,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3661,Z7043,Z88⟩,⟨Z939,(R Z4860 u36 36),Z939,Z939⟩,⟨Z1873,(R (R Z5757 u36 36) u48 48),Z1873,Z1873⟩,⟨Z2687,Z6348,Z2687,Z2687⟩⟩,⟨⟨(R Z298 u86 86),Z4006,(R Z7181 u104 104),(R Z298 u86 86)⟩,⟨Z1259,Z5163,Z1259,Z1259⟩,⟨(R (R Z2051 u36 36) u48 48),Z5955,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u113 Z2952 113),Z6580,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4312 u86 86) u126 126),Z7349,(R u79 Z555 79)⟩,⟨(R u92 (R u76 Z1430 76) 92),(R Z5300 u84 84),(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨(R u76 Z2277 76),Z6087,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3166 127),Z6715,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4556 u36 36),Z7709,(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5510,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2511 49),Z6210,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3378,Z6880,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3706,(R Z7075 u104 104),(R (R Z163 u12 12) u36 36)⟩,⟨Z1027,(R (R Z4900 u48 48) u126 126),Z1027,Z1027⟩,⟨Z1918,Z5790,Z1918,Z1918⟩,⟨(R u113 Z2738 113),Z6436,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z353,Z4144,(R Z7220 u104 104),Z353⟩,⟨Z1295,(R (R Z5199 u84 84) u86 86),Z1295,Z1295⟩,⟨(R Z2133 u106 106),Z5992,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3015 u106 106),Z6608,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4382 u36 36),Z7392,(R u76 Z609 76)⟩,⟨Z1490,(R Z5327 u86 86),Z1490,Z1490⟩,⟨Z2329,Z6120,Z2329,Z2329⟩,⟨(R u63 Z3242 63),Z6745,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4610,Z7740,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5555 u48 48),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z6236,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,Z6909,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,Z6943,(R u65 Z27 65)⟩,⟨(R u79 Z794 79),(R Z4716 u48 48),Z7783,(R u79 Z794 79)⟩,⟨Z1798,(R Z5653 u36 36),Z1798,Z1798⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6278,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,Z7129,(R u65 Z232 65)⟩,⟨Z1129,Z5088,Z1129,Z1129⟩,⟨Z1957,(R Z5833 u48 48),Z1957,Z1957⟩,⟨(R u127 Z2841 127),Z6532,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4210 u84 84),Z7256,(R u65 Z440 65)⟩,⟨(R u92 Z1326 92),(R (R Z5231 u48 48) u84 84),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u42 Z2154 42),Z6030,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3094 u28 28),Z6658,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z688,Z4472,Z7583,Z688⟩,⟨Z1512,(R (R Z5376 u36 36) u86 86),Z1512,Z1512⟩,⟨Z2368,Z6155,Z2368,Z2368⟩,⟨(R u63 Z3266 63),Z6792,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,Z7013,(R u1 Z45 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4782 u84 84),(R Z7829 u104 104),(R (R Z911 u84 84) u86 86)⟩,⟨Z1854,Z5727,Z1854,Z1854⟩,⟨(R u113 Z2636 113),(R Z6324 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z272,Z3874,Z7160,Z272⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5144 u48 48),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2016,(R Z5869 u48 48),Z2016,Z2016⟩,⟨(R u88 Z2892 88),Z6555,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4266 u86 86),Z7287,(R u76 Z497 76)⟩,⟨(R u92 Z1370 92),(R (R Z5272 u36 36) u84 84),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2236,Z6064,Z2236,Z2236⟩,⟨(R u92 Z3116 92),Z6688,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z711,Z4524,Z7691,Z711⟩,⟨(R Z1549 u126 126),(R (R Z5413 u48 48) u86 86),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6192,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3321,Z6844,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,Z7048,(R u65 Z115 65)⟩,⟨Z962,(R Z4866 u36 36),Z962,Z962⟩,⟨Z1892,(R (R Z5764 u36 36) u48 48),Z1892,Z1892⟩,⟨(R Z2696 u84 84),Z6410,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4012 u36 36),Z7187,(R u15 Z309 15)⟩,⟨Z1268,Z5170,Z1268,Z1268⟩,⟨(R (R Z2056 u36 36) u48 48),Z5962,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u113 Z2958 113),Z6587,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4326,(R Z7355 u104 104),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u92 (R u76 Z1439 76) 92),(R Z5305 u84 84),(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R u76 Z2287 76),Z6092,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3198 u54 54),Z6723,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4572 u36 36),(R Z7717 u104 104),(R u15 Z731 15)⟩,⟨(R Z1629 u28 28),(R Z5522 u36 36),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2517 49),Z6215,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3397,Z6888,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3729,Z7097,(R (R Z167 u12 12) u36 36)⟩,⟨Z1048,(R Z5062 u84 84),Z1048,Z1048⟩,⟨Z1923,Z5802,Z1923,Z1923⟩,⟨(R u113 Z2745 113),Z6494,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4152 u36 36),Z7224,(R Z378 u24 24)⟩,⟨Z1305,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1305,Z1305⟩,⟨(R u42 Z2138 42),Z5998,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u63 Z3024 63),Z6615,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z618,Z4414,Z7435,Z618⟩,⟨Z1494,(R (R Z5336 u48 48) u86 86),Z1494,Z1494⟩,⟨Z2340,Z6130,Z2340,Z2340⟩,⟨(R u127 Z3249 127),Z6753,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4632,Z7745,(R u79 Z753 79)⟩,⟨Z1712,(R Z5562 u48 48),Z1712,Z1712⟩,⟨(R u113 Z2538 113),Z6252,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3506,Z6913,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,Z6922,(R u1 Z8 1)⟩,⟨(R u15 Z761 15),Z4676,Z7755,(R u15 Z761 15)⟩,⟨(R Z1760 u106 106),Z5579,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2544 49),Z6259,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3738,Z7104,(R u76 Z182 76)⟩,⟨(R Z1071 u86 86),(R Z5071 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1929,(R Z5811 u48 48),Z1929,Z1929⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6503,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4174 u48 48),(R Z7241 u104 104),(R u88 Z391 88)⟩,⟨(R u92 Z1315 92),(R Z5209 u84 84),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u42 Z2143 42),Z6008,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3050 127),Z6627,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4426,Z7441,(R u79 Z645 79)⟩,⟨Z1500,(R (R Z5348 u48 48) u86 86),Z1500,Z1500⟩,⟨Z2345,Z6138,Z2345,Z2345⟩,⟨(R u127 Z3254 127),Z6760,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z6983,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4751 u84 84),(R Z7800 u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1809,(R Z5679 u126 126),Z1809,Z1809⟩,⟨(R u49 Z2597 49),Z6291,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z244,Z3829,Z7134,Z244⟩,⟨(R u88 Z1158 88),(R Z5105 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1968,(R Z5853 u48 48),Z1968,Z1968⟩,⟨(R u127 Z2852 127),Z6539,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4238 u48 48) u84 84),Z7271,(R u65 Z450 65)⟩,⟨Z1331,(R (R Z5248 u36 36) u84 84),Z1331,Z1331⟩,⟨Z2211,Z6036,Z2211,Z2211⟩,⟨(R u92 Z3101 92),Z6669,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z695,Z4484,Z7596,Z695⟩,⟨Z1517,(R (R (R Z5381 u36 36) u86 86) u126 126),Z1517,Z1517⟩,⟨(R (R Z2395 u106 106) u126 126),Z6166,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u127 Z3295 127),Z6830,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,Z7026,(R u65 Z66 65)⟩,⟨Z917,(R Z4822 u48 48),Z7841,Z917⟩,⟨(R Z1865 u104 104),(R Z5739 u48 48),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2668 u36 36),Z6331,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z286,Z3880,Z7167,Z286⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5154 u36 36),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2027 u104 104),Z5915,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),Z6566,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4276 u36 36) u86 86),Z7304,(R u15 Z531 15)⟩,⟨Z1381,(R Z5277 u84 84),Z1381,Z1381⟩,⟨Z2242,(R Z6076 u104 104),Z2242,Z2242⟩,⟨(R u63 Z3127 63),Z6699,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z717,(R Z4540 u48 48),Z7697,Z717⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5420,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2501 u104 104),Z6199,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3351,(R Z6864 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,Z7057,(R u65 Z127 65)⟩,⟨Z969,(R Z4879 u48 48),Z969,Z969⟩,⟨Z1899,(R (R Z5779 u36 36) u48 48),Z1899,Z1899⟩,⟨(R u49 Z2713 49),Z6420,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4048 u126 126),Z7197,(R u79 Z335 79)⟩,⟨Z1283,(R (R Z5189 u48 48) u126 126),Z1283,Z1283⟩,⟨Z2095,Z5970,Z2095,Z2095⟩,⟨(R u42 Z2981 42),Z6597,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u76 Z602 76),Z4350,(R Z7370 u104 104),(R u76 Z602 76)⟩,⟨Z1471,(R (R Z5311 u84 84) u126 126),Z1471,Z1471⟩,⟨Z2312,Z6103,Z2312,Z2312⟩,⟨(R Z3203 u54 54),Z6733,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4586 u36 36) u126 126),Z7724,(R u79 Z742 79)⟩,⟨(R u88 Z1647 88),Z5540,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2527 113),Z6222,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,Z6896,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3539,Z6931,(R u65 Z20 65)⟩,⟨(R u79 Z787 79),(R Z4692 u126 126),Z7760,(R u79 Z787 79)⟩,⟨Z1765,Z5584,Z1765,Z1765⟩,⟨(R u49 Z2551 49),(R Z6266 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3763,Z7120,(R u1 Z200 1)⟩,⟨Z1081,(R (R Z5078 u36 36) u86 86),Z1081,Z1081⟩,⟨Z1937,(R Z5824 u48 48),Z1937,Z1937⟩,⟨Z2806,Z6512,Z2806,Z2806⟩⟩,⟨⟨Z406,(R Z4186 u126 126),Z7247,Z406⟩,⟨Z1319,(R Z5220 u84 84),Z1319,Z1319⟩,⟨(R u42 Z2147 42),Z6015,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3061 127),(R Z6640 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4436,(R Z7470 u104 104),(R u79 Z656 79)⟩,⟨Z1504,(R (R Z5359 u48 48) u86 86),Z1504,Z1504⟩,⟨(R u42 Z2354 42),Z6146,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3258 127),(R Z6772 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z6987,(R u1 Z37 1)⟩,⟨Z864,Z4763,Z7808,Z864⟩,⟨Z1815,(R Z5698 u48 48),Z1815,Z1815⟩,⟨(R u113 Z2622 113),Z6306,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z261,Z3854,Z7151,Z261⟩,⟨(R u88 Z1165 88),(R Z5114 u126 126),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1977,(R Z5858 u48 48),Z1977,Z1977⟩,⟨(R (R Z2881 u24 24) u54 54),Z6546,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4247 u84 84),(R Z7277 u104 104),(R u42 Z466 42)⟩,⟨Z1339,(R (R Z5264 u48 48) u84 84),Z1339,Z1339⟩,⟨Z2218,Z6042,Z2218,Z2218⟩,⟨Z3109,Z6674,Z3109,Z3109⟩⟩,⟨⟨Z703,(R Z4500 u48 48),Z7622,Z703⟩,⟨Z1521,(R (R Z5386 u48 48) u86 86),Z1521,Z1521⟩,⟨(R (R Z2399 u106 106) u126 126),Z6172,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨(R u127 Z3299 127),Z6835,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,Z7037,(R u65 Z70 65)⟩,⟨Z934,(R Z4849 u36 36),Z934,Z934⟩,⟨(R Z1869 u104 104),(R Z5753 u36 36),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2678,Z6338,Z2678,Z2678⟩⟩,⟨⟨Z295,Z3978,Z7175,Z295⟩,⟨Z1248,Z5159,Z1248,Z1248⟩,⟨Z2034,Z5943,Z2034,Z2034⟩,⟨(R u113 Z2943 113),Z6572,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4298 u48 48) u86 86),Z7344,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u92 Z1424 92),(R Z5283 u84 84),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2274,Z6082,Z2274,Z2274⟩,⟨(R u127 Z3163 127),Z6708,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z721,(R Z4550 u126 126),(R Z7705 u104 104),Z721⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5495 u48 48),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2505 u104 104),Z6204,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3359,Z6873,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,Z3696,Z7063,Z139⟩,⟨Z986,(R Z4894 u48 48),Z986,Z986⟩,⟨Z1906,(R (R Z5784 u36 36) u48 48),Z1906,Z1906⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6430,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 Z344 79),Z4134,Z7216,(R u79 Z344 79)⟩,⟨Z1288,(R (R Z5196 u84 84) u86 86),Z1288,Z1288⟩,⟨Z2128,Z5988,Z2128,Z2128⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z6602 u104 104),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4366 u126 126),Z7387,(R u76 Z606 76)⟩,⟨Z1481,(R Z5315 u86 86),Z1481,Z1481⟩,⟨Z2326,Z6110,Z2326,Z2326⟩,⟨(R u63 Z3235 63),(R Z6741 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4604,Z7731,(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5548 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z6231,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3489,Z6901,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,Z6940,(R u65 Z24 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4708 u126 126),Z7767,(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1789 u36 36),(R (R Z5613 u36 36) u48 48),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2571 113),Z6274,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3774,Z7124,(R u65 Z225 65)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5085 u86 86),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R Z1949 u54 54),Z5830,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u127 Z2834 127),Z6520,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4194 u84 84),Z7252,(R u1 Z426 1)⟩,⟨Z1323,(R Z5227 u84 84),Z1323,Z1323⟩,⟨(R u42 Z2151 42),Z6020,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3071,Z6654,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z660 79),(R Z4466 u126 126),Z7578,(R u79 Z660 79)⟩,⟨Z1509,(R (R Z5372 u86 86) u126 126),Z1509,Z1509⟩,⟨(R u42 Z2365 42),Z6151,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3263 127),Z6782,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,Z6995,(R u1 Z42 1)⟩,⟨Z887,(R Z4775 u84 84),(R Z7822 u104 104),Z887⟩,⟨Z1848,(R Z5721 u48 48),Z1848,Z1848⟩,⟨(R u113 Z2633 113),Z6312,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z268,Z3866,(R Z7157 u104 104),Z268⟩,⟨(R u88 Z1217 88),(R Z5137 u126 126),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2001,(R Z5863 u48 48),Z2001,Z2001⟩,⟨(R (R Z2885 u24 24) u54 54),Z6551,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4258 u86 86),Z7283,(R u76 Z488 76)⟩,⟨(R Z1364 u28 28),(R (R Z5268 u36 36) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2229,Z6060,Z2229,Z2229⟩,⟨(R u92 Z3113 92),Z6680,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z707,(R Z4516 u36 36),Z7688,Z707⟩,⟨Z1532,(R (R Z5404 u48 48) u86 86),Z1532,Z1532⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6182,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R Z6841 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,Z7044,(R u1 Z91 1)⟩,⟨Z940,(R Z4863 u36 36),Z940,Z940⟩,⟨Z1874,(R (R Z5760 u36 36) u126 126),Z1874,Z1874⟩,⟨Z2690,Z6406,Z2690,Z2690⟩⟩,⟨⟨(R Z299 u86 86),Z4008,Z7182,(R Z299 u86 86)⟩,⟨Z1260,Z5166,Z1260,Z1260⟩,⟨(R (R Z2052 u36 36) u48 48),Z5956,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u113 Z2953 113),Z6582,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4314,Z7350,(R u79 Z556 79)⟩,⟨(R u92 (R u76 Z1432 76) 92),(R Z5301 u84 84),(R u92 (R u76 Z1432 76) 92),(R u92 (R u76 Z1432 76) 92)⟩,⟨(R u76 Z2278 76),Z6088,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3175 u126 126),Z6716,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4560 u36 36),(R Z7713 u104 104),(R u15 Z727 15)⟩,⟨Z1606,(R Z5511 u36 36),Z1606,Z1606⟩,⟨(R u49 Z2514 49),Z6211,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3380,Z6882,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3718,Z7079,(R Z164 u36 36)⟩,⟨Z1044,(R (R Z5057 u84 84) u86 86),Z1044,Z1044⟩,⟨Z1919,(R Z5792 u48 48),Z1919,Z1919⟩,⟨(R u113 Z2739 113),Z6438,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z366,Z4146,Z7221,Z366⟩,⟨Z1296,(R (R Z5200 u84 84) u86 86),Z1296,Z1296⟩,⟨(R Z2134 u106 106),Z5994,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3016 u106 106) u126 126),Z6610,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z4384 u36 36),Z7396,(R u92 (R u76 Z610 76) 92)⟩,⟨Z1491,(R Z5328 u86 86),Z1491,Z1491⟩,⟨Z2330,Z6126,Z2330,Z2330⟩,⟨(R u63 Z3244 63),Z6747,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4616,Z7742,(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5557,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z6242,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,(R Z6910 u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,Z6945,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4718 u48 48) u126 126),Z7786,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1799,Z5654,Z1799,Z1799⟩,⟨(R u113 Z2575 113),Z6280,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R Z7130 u104 104),(R u65 Z233 65)⟩,⟨Z1141,Z5090,Z1141,Z1141⟩,⟨(R u118 Z1958 118),(R (R Z5834 u48 48) u126 126),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u127 Z2846 127),Z6534,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4214 u36 36) u84 84),Z7264,(R u65 Z441 65)⟩,⟨(R u92 Z1327 92),(R Z5232 u84 84),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨(R u42 Z2155 42),Z6031,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3095 u28 28),Z6659,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z689,(R Z4476 u36 36),Z7584,Z689⟩,⟨Z1513,(R (R Z5377 u36 36) u86 86),Z1513,Z1513⟩,⟨Z2376,Z6156,Z2376,Z2376⟩,⟨(R u63 Z3268 63),Z6808,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,Z7015,(R u65 Z62 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4785 u86 86),Z7833,(R (R Z912 u84 84) u86 86)⟩,⟨Z1858,(R Z5728 u48 48),Z1858,Z1858⟩,⟨Z2645,Z6326,Z2645,Z2645⟩⟩,⟨⟨Z275,Z3875,Z7162,Z275⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5147 u126 126),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2019,(R (R Z5870 u48 48) u126 126),Z2019,Z2019⟩,⟨(R u118 Z2896 118),Z6556,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4267 u86 86),Z7289,(R u76 Z499 76)⟩,⟨(R u92 Z1371 92),(R (R (R Z5273 u36 36) u48 48) u84 84),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2237,Z6067,Z2237,Z2237⟩,⟨(R u92 Z3117 92),Z6690,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z712,Z4532,Z7692,Z712⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R (R Z5414 u48 48) u86 86) u126 126),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6194,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,Z6847,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,Z7049,(R u65 Z116 65)⟩,⟨(R Z964 u84 84),(R (R Z4867 u36 36) u126 126),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,(R Z5774 u36 36),Z1893,Z1893⟩,⟨(R Z2697 u84 84),Z6411,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4034 u48 48),Z7191,(R u15 Z320 15)⟩,⟨Z1273,Z5178,Z1273,Z1273⟩,⟨Z2083,Z5963,Z2083,Z2083⟩,⟨Z2961,Z6588,Z2961,Z2961⟩⟩,⟨⟨(R u76 Z595 76),Z4328,Z7356,(R u76 Z595 76)⟩,⟨(R u92 (R Z1442 u84 84) 92),(R (R Z5307 u48 48) u84 84),(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩,⟨(R u76 Z2288 76),Z6098,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3199 u54 54),Z6727,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4574 u36 36) u48 48),Z7718,(R u15 Z732 15)⟩,⟨(R Z1630 u24 24),Z5523,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2518 49),Z6216,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3399,Z6890,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3730,Z7098,(R u76 Z172 76)⟩,⟨Z1049,(R (R Z5063 u36 36) u84 84),Z1049,Z1049⟩,⟨Z1924,(R Z5803 u48 48),Z1924,Z1924⟩,⟨(R u118 Z2782 118),Z6495,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z380,Z4158,Z7226,Z380⟩,⟨Z1306,(R (R Z5205 u84 84) u86 86),Z1306,Z1306⟩,⟨(R u42 Z2139 42),Z5999,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u63 Z3025 63),Z6616,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4416,Z7436,(R u15 Z620 15)⟩,⟨Z1495,(R Z5338 u86 86),Z1495,Z1495⟩,⟨Z2341,Z6131,Z2341,Z2341⟩,⟨(R u127 Z3250 127),Z6754,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4634 u48 48),Z7747,(R u79 Z754 79)⟩,⟨(R Z1735 u36 36),Z5564,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2539 113),Z6254,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3517,Z6914,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39356 ok39356)
