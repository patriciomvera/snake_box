import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s23088 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549404860480) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 882780300131205128) (lf 1368103) (lf 1368103)) (node (lf 15101272279) (lf 9127297032) (lf 15101272279) (lf 15101272279)) (lf 2105595)) (node (node (lf 9195012228) (lf 102258876825624) (lf 9195012228) (lf 9195012228)) (node (lf 2007219) (lf 1062954525352886292) (lf 2007219) (lf 2007219)) (node (lf 1990851) (lf 93463857414180) (lf 1990851) (lf 1990851)) (lf 3260709)) (node (node (lf 3422724115) (lf 13825065000) (lf 3422724115) (lf 3422724115)) (node (lf 12027664488512300269574) (lf 14966898758) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175177963) (lf 13556596796) (lf 16175177963) (lf 16175177963)) (lf 3277145)) (node (node (lf 85835946946058649289785356) (lf 15033172032) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211795902611) (lf 1004413780866187334) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007283) (lf 9003056050843736145988) (lf 2007283) (lf 2007283)) (lf 10939269144))) (node (node (node (lf 1335431) (lf 963886881576763476) (lf 1335431) (lf 1335431)) (node (lf 90068884532266470469812234) (lf 122604942032908) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53332555816989) (lf 9002893888271801679880) (lf 53332555816989) (lf 53332555816989)) (lf 8658067569)) (node (node (lf 24740957921293) (lf 85766202261532) (lf 24740957921293) (lf 24740957921293)) (node (lf 138001260044443) (lf 122609103093796) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241477) (lf 945863679390810148) (lf 15638241477) (lf 15638241477)) (lf 3162419)) (node (node (lf 10182981046451145187346) (lf 116559775957036) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 99740291233317385788735498) (lf 15570108511) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 134153572876356) (lf 7584210991) (lf 7584210991)) (lf 3490145)) (node (node (lf 270351) (lf 123159530176596) (lf 270351) (lf 270351)) (node (lf 51132995624981) (lf 111057050501194) (lf 51132995624981) (lf 51132995624981)) (lf 2023669) (lf 981874339434151964))) (node (node (node (lf 4630683653) (lf 9664004112) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964941) (lf 945832893937762316) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843423) (lf 107761535320076) (lf 1843423) (lf 1843423)) (lf 3285391)) (node (node (lf 11611119757) (lf 10469507100) (lf 11611119757) (lf 11611119757)) (node (lf 532543) (lf 1004410480183771174) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 108862791794726) (lf 15503777959) (lf 15503777959)) (lf 3195205)) (node (node (lf 14429642899) (lf 11677466670) (lf 14429642899) (lf 14429642899)) (node (lf 15839297676) (lf 122608700391484) (lf 15839297676) (lf 15839297676)) (node (lf 13577380161132323209296) (lf 15838576720) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3285391)) (node (node (lf 1237135) (lf 8855401038958056620110) (lf 1237135) (lf 1237135)) (node (lf 119311307530389) (lf 122609640112210) (lf 119311307530389) (lf 119311307530389)) (lf 16980599027) (lf 837764099630121004))) (node (node (node (lf 11208351879) (lf 9298167898639304491024) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852390) (lf 9932890132) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 876647) (lf 9932767252) (lf 876647) (lf 876647)) (lf 3375385)) (node (node (lf 44531361898509) (lf 9298113862040845713436) (lf 44531361898509) (lf 44531361898509)) (node (lf 1630403) (lf 105014769614890) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 118758665027626) (lf 15906726059) (lf 15906726059)) (lf 3490127)) (node (node (lf 6107389979) (lf 116560715481146) (lf 6107389979) (lf 6107389979)) (node (lf 62128917192783) (lf 909834883244310596) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 972875381952970802) (lf 16846332147) (lf 16846332147)) (lf 3416479)) (node (node (lf 15100813469) (lf 9298167939321234718810) (lf 15100813469) (lf 15100813469)) (node (lf 103367511432038939215151126) (lf 630578717038575624) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852675792889672658288700) (lf 138549404860470)))) (node (node (node (node (lf 548869) (lf 14362894422) (lf 548869) (lf 548869)) (node (lf 126455515504802) (lf 909832137216704520) (lf 126455515504802) (lf 126455515504802)) (node (lf 51133398278219) (lf 9127460872) (lf 51133398278219) (lf 51133398278219)) (lf 2105535)) (node (node (lf 2885787659) (lf 123151745286168) (lf 2885787659) (lf 2885787659)) (node (lf 30239992635415) (lf 122606686879780) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315726437) (lf 13153894436) (lf 7315726437) (lf 7315726437)) (lf 3424553)) (node (node (lf 10403094675) (lf 15033172008) (lf 10403094675) (lf 10403094675)) (node (lf 118211393151111) (lf 778320) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175177957) (lf 753724) (lf 16175177957) (lf 16175177957)) (lf 3490139)) (node (node (lf 85837127663780156267462668) (lf 1008922871206674496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8929206034056162730178) (lf 108858027245638) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443547861) (lf 9003074068540780544074) (lf 16443547861) (lf 16443547861)) (lf 117660831105048))) (node (node (node (lf 1335443) (lf 1135024764781297750) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 12818939916) (lf 129205167038635) (lf 129205167038635)) (node (lf 68725987057749) (lf 8560235080896750436360) (lf 68725987057749) (lf 68725987057749)) (lf 8657969217)) (node (node (lf 9887652997285959254020) (lf 1080949679992406044) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1126004372998013082) (lf 118753631862820) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892455) (lf 127550328799268) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 10537312403) (lf 131952938975276) (lf 10537312403) (lf 10537312403)) (node (lf 14698504331) (lf 15839518828) (lf 14698504331) (lf 14698504331)) (node (lf 16175194319) (lf 129755660517446) (lf 16175194319) (lf 16175194319)) (lf 3195235)) (node (node (lf 188431) (lf 123159664394326) (lf 188431) (lf 188431)) (node (lf 51133264076869) (lf 1099000918181838922) (lf 51133264076869) (lf 51133264076869)) (lf 16443580633) (lf 94568939094056))) (node (node (node (lf 13221568645) (lf 95667175669776) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723149) (lf 76972190040076) (lf 59927477723149) (lf 59927477723149)) (node (lf 1843297) (lf 9395994636) (lf 1843297) (lf 1843297)) (lf 3293449)) (node (node (lf 5301739535) (lf 113260167282716) (lf 5301739535) (lf 5301739535)) (node (lf 1564859) (lf 1004418176765280294) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040680) (lf 127554489745446) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342661)) (node (node (lf 48929945329673) (lf 123156980039726) (lf 48929945329673) (lf 48929945329673)) (node (lf 44535523106831) (lf 14965932092) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153054011731837160) (lf 129756465823826) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3506545)) (node (node (lf 8191210140627507527822) (lf 8043744303011894837332) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 134704738771141) (lf 118753631895640) (lf 134704738771141) (lf 134704738771141)) (lf 16846315739) (lf 927836092177694764))) (node (node (node (lf 13356032135) (lf 10469212184) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 1004410478975811604) (lf 131403384971431) (lf 131403384971431)) (node (lf 1892581) (lf 127553281785876) (lf 1892581) (lf 1892581)) (lf 3391773)) (node (node (lf 10035389081661512728588) (lf 9298167905236374257692) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1459221260487139394) (lf 1062972119015325738) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9224444023324234301610) (lf 93464662868010) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260753)) (node (node (lf 14698127515) (lf 9298086856935755857978) (lf 14698127515) (lf 14698127515)) (node (lf 1513271053890756686) (lf 945863680263340100) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846315731) (lf 127550328799292) (lf 16846315731) (lf 16846315731)) (lf 3506559)) (node (node (lf 319523) (lf 860264503768612872) (lf 319523) (lf 319523)) (node (lf 8191327264458147414166) (lf 7231790284410349322248) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1153060609606975724) (lf 954865386523361338)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033983072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 972852292678778888) (lf 57727112241189) (lf 57727112241189)) (node (lf 138003407855771) (lf 127552476479496) (lf 138003407855771) (lf 138003407855771)) (lf 2056383)) (node (node (lf 9597722763) (lf 14362001432) (lf 9597722763) (lf 9597722763)) (node (lf 1531963) (lf 1826852) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 14496235556) (lf 7852630117) (lf 7852630117)) (lf 3375405)) (node (node (lf 14161207443) (lf 1008922871206674472) (lf 14161207443) (lf 14161207443)) (node (lf 1035941177349128326) (lf 14966997074) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177901) (lf 108864805060676) (lf 16175177901) (lf 16175177901)) (lf 3277149)) (node (node (lf 720662262378037388) (lf 116562057658446) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8929206034056095482002) (lf 1062972120894373958) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549845) (lf 1098993765584699474) (lf 16980549845) (lf 16980549845)) (lf 774708756574732316))) (node (node (node (lf 872488965) (lf 1135030262339436640) (lf 872488965) (lf 872488965)) (node (lf 8633913990596238000266) (lf 882810539720867852) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12839492374438441861204) (lf 81373255860236) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17249050849)) (node (node (lf 10537246859) (lf 8043555121041219354652) (lf 10537246859) (lf 10537246859)) (node (lf 68723839311931) (lf 127550328922148) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040927463) (lf 129749620588580) (lf 16040927463) (lf 16040927463)) (lf 3375425)) (node (node (lf 117108525670533) (lf 8043735273822407524396) (lf 117108525670533) (lf 117108525670533)) (node (lf 13624713357) (lf 122607492366386) (lf 13624713357) (lf 13624713357)) (node (lf 16040911055) (lf 13556744266) (lf 16040911055) (lf 16040911055)) (lf 3211625)) (node (node (lf 1319063) (lf 131956025983066) (lf 1319063) (lf 1319063)) (node (lf 48933972254741) (lf 12818546768) (lf 48933972254741) (lf 48933972254741)) (lf 2105561) (lf 327715))) (node (node (node (lf 1105927) (lf 119856431841296) (lf 1105927) (lf 1105927)) (node (lf 11611226252) (lf 1062972117002059788) (lf 11611226252) (lf 11611226252)) (node (lf 106390194929471083827036192) (lf 972854491232043020) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3326221)) (node (node (lf 11745239183) (lf 123155772080156) (lf 11745239183) (lf 11745239183)) (node (lf 11806492703664705601568) (lf 1062972118746890278) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 131957033582820) (lf 7453367402570055188518) (lf 131957033582820) (lf 131957033582820)) (lf 3260743)) (node (node (lf 10330573011789929414664) (lf 14227767350) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 113813078204559) (lf 127550328922172) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663525096) (lf 129756868477016) (lf 140753663525096) (lf 140753663525096)) (lf 3277173)) (node (node (lf 6509830173) (lf 8855419056655101018196) (lf 6509830173) (lf 6509830173)) (node (lf 972894631594852500) (lf 1062972122102333528) (lf 972894631594852500) (lf 972894631594852500)) (lf 16846119099) (lf 1135001675037114412))) (node (node (node (lf 22541666164743) (lf 116553870016536) (lf 22541666164743) (lf 22541666164743)) (node (lf 1071961176664260750) (lf 122605479264276) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1876131) (lf 882786896999645204) (lf 1876131) (lf 1876131)) (lf 3408159)) (node (node (lf 88520417976457) (lf 1008900880973791272) (lf 88520417976457) (lf 88520417976457)) (node (lf 11953940565910645915652) (lf 1564732) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129722662957) (lf 11945869362) (lf 62129722662957) (lf 62129722662957)) (lf 3195219)) (node (node (lf 14698373275) (lf 8265105217603160948794) (lf 14698373275) (lf 14698373275)) (node (lf 50033618231379) (lf 107758515617860) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 7969939303522319876164) (lf 2007157) (lf 2007157)) (lf 774708755769425936)) (node (node (lf 1400995) (lf 122604673597448) (lf 1400995) (lf 1400995)) (node (lf 1777753) (lf 882780298319003656) (lf 1777753) (lf 1777753)) (lf 140754468897004) (lf 1080966176089964602)))) (node (node (node (node (lf 1335429) (lf 981897979403911246) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1062954524547579912) (lf 1400875) (lf 1400875)) (node (lf 1126021967331803290) (lf 74772965195784) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1958111)) (node (node (lf 11476787339) (lf 16912449560) (lf 11476787339) (lf 11476787339)) (node (lf 94905178124558541550665754) (lf 122608700391460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564517) (lf 16375513124) (lf 7852564517) (lf 7852564517)) (lf 3408175)) (node (node (lf 1220629) (lf 11543167020) (lf 1220629) (lf 1220629)) (node (lf 12175328519692063694914) (lf 1564764) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484269) (lf 118760409858116) (lf 16980484269) (lf 16980484269)) (lf 3375457)) (node (node (lf 86321998758028) (lf 131955220676686) (lf 86321998758028) (lf 86321998758028)) (node (lf 64327403610195) (lf 945866978798223434) (lf 64327403610195) (lf 64327403610195)) (lf 2023655) (lf 927831143905607708))) (node (node (node (lf 1409392645) (lf 6862891436130552741904) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 909832137485139980) (lf 24741897609229) (lf 24741897609229)) (node (lf 794719) (lf 91268860657676) (lf 794719) (lf 794719)) (lf 3162371)) (node (node (lf 10537279629) (lf 7600896313666168111132) (lf 10537279629) (lf 10537279629)) (node (lf 35738221912093) (lf 12819152934) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911047) (lf 765703200144965670) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 1237015) (lf 8855401020266358947884) (lf 1237015) (lf 1237015)) (node (lf 13557596300) (lf 1004418177570586674) (lf 13557596300) (lf 13557596300)) (node (lf 1974385) (lf 14093533264) (lf 1974385) (lf 1974385)) (lf 3195245)) (node (node (lf 1269911) (lf 138554572243056) (lf 1269911) (lf 1269911)) (node (lf 64327672045589) (lf 134155384815696) (lf 64327672045589) (lf 64327672045589)) (lf 8389615731) (lf 119857706909736))) (node (node (node (lf 9597689991) (lf 9298086833846011674640) (lf 9597689991) (lf 9597689991)) (node (lf 15839109260) (lf 1004393986301149204) (lf 15839109260) (lf 15839109260)) (node (lf 1153045214564909216) (lf 9932603412) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3522833)) (node (node (lf 11745222791) (lf 8265069172313467502620) (lf 11745222791) (lf 11745222791)) (node (lf 581699) (lf 14966669354) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 9002983976757023670310) (lf 7181262891) (lf 7181262891)) (lf 3244363)) (node (node (lf 1946378259) (lf 16912449590) (lf 1946378259) (lf 1946378259)) (node (lf 999912930287337614) (lf 891820491177246788) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986896947) (lf 16375513180) (lf 7986896947) (lf 7986896947)) (lf 3449251)) (node (node (lf 4362346513) (lf 8265123247394833252438) (lf 4362346513) (lf 4362346513)) (node (lf 1098997070629994644) (lf 129757338239068) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 68727329366077) (lf 10939269174))) (node (node (node (lf 9740061028098481635332) (lf 954857684640038936) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12550824083) (lf 1004421474092253204) (lf 12550824083) (lf 12550824083)) (node (lf 1892515) (lf 91264834125860) (lf 1892515) (lf 1892515)) (lf 3522847)) (node (node (lf 87970662170764) (lf 12482723880) (lf 87970662170764) (lf 87970662170764)) (node (lf 1026937276495052932) (lf 13154115652) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429734148749317144620) (lf 127555295051826) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3424599)) (node (node (lf 33537050976269) (lf 13825065024) (lf 33537050976269) (lf 33537050976269)) (node (lf 102158438002440724053245970) (lf 1062972120760156228) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1675403390463279188) (lf 972885277826285636) (lf 1675403390463279188) (lf 1675403390463279188)) (lf 927831143100301328)) (node (node (lf 10773348923201055662114) (lf 9127583752) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 53332287332377) (lf 747672310303211528) (lf 53332287332377) (lf 53332287332377)) (lf 1007711) (lf 116559171977280))))) (node (node (node (node (node (lf 90117) (lf 13825761358) (lf 90117) (lf 90117)) (node (lf 30239724216359) (lf 1004410478170505224) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101272277) (lf 107761266884616) (lf 15101272277) (lf 15101272277)) (lf 2105591)) (node (node (lf 9664798854) (lf 1135009369000722456) (lf 9664798854) (lf 9664798854)) (node (lf 16443138197) (lf 1062930883168428052) (lf 16443138197) (lf 16443138197)) (node (lf 1990819) (lf 93464662720548) (lf 1990819) (lf 1990819)) (lf 3309861)) (node (node (lf 5570207763) (lf 14227767336) (lf 5570207763) (lf 5570207763)) (node (lf 12027736546106338197510) (lf 13557555274) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980484331) (lf 655420) (lf 16980484331) (lf 16980484331)) (lf 3359067)) (node (node (lf 85837127537679366701088780) (lf 16107044928) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 133605361361107) (lf 108864469598278) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549875) (lf 9003074065242245660740) (lf 16980549875) (lf 16980549875)) (lf 1335320))) (node (node (node (lf 1597575) (lf 1080980469741125716) (lf 1597575) (lf 1597575)) (node (lf 102816082665643) (lf 1004393985764278284) (lf 102816082665643) (lf 102816082665643)) (node (lf 68725718605909) (lf 1044909887320621064) (lf 68725718605909) (lf 68725718605909)) (lf 8658067553)) (node (node (lf 9887580933094851559428) (lf 10469310492) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 855786745484361882) (lf 14965932068) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443613413) (lf 107758314094628) (lf 16443613413) (lf 16443613413)) (lf 3277107)) (node (node (lf 10182981044251920580612) (lf 117659287601196) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14698537163) (lf 15571083368) (lf 14698537163) (lf 14698537163)) (node (lf 7449731119) (lf 13288210502) (lf 7449731119) (lf 7449731119)) (lf 3514795)) (node (node (lf 778273) (lf 131955623329876) (lf 778273) (lf 778273)) (node (lf 64327135158341) (lf 122609103241290) (lf 64327135158341) (lf 64327135158341)) (lf 2023657) (lf 1008895937198424092))) (node (node (node (lf 4630814725) (lf 1008885487810969616) (lf 4630814725) (lf 4630814725)) (node (lf 33538124849165) (lf 1004418175020449804) (lf 33538124849165) (lf 33538124849165)) (node (lf 1827035) (lf 9395896332) (lf 1827035) (lf 1827035)) (lf 3293443)) (node (node (lf 6346382602072256233604) (lf 1008892084880932892) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 516155) (lf 1004411579695415334) (lf 516155) (lf 516155)) (node (lf 9076870068535266164902) (lf 11140726822) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227973)) (node (node (lf 14429642887) (lf 113261375242286) (lf 14429642887) (lf 14429642887)) (node (lf 1695823) (lf 108858027065404) (lf 1695823) (lf 1695823)) (node (lf 132507192107241) (lf 16375513168) (lf 132507192107241) (lf 132507192107241)) (lf 3375473)) (node (node (lf 1826967) (lf 9298140911126400680014) (lf 1826967) (lf 1826967)) (node (lf 134704470319301) (lf 1062964968028889170) (lf 134704470319301) (lf 134704470319301)) (lf 16980599019) (lf 94568939257900))) (node (node (node (lf 13355835527) (lf 9298239956233342550032) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 14966489108) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 942183) (lf 115458653700116) (lf 942183) (lf 942183)) (lf 3424537)) (node (node (lf 44531361882121) (lf 8265123215508996046876) (lf 44531361882121) (lf 44531361882121)) (node (lf 1663171) (lf 1004421475568648234) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 127554758180906) (lf 16040943787) (lf 16040943787)) (lf 3178833)) (node (node (lf 10537361555) (lf 123157785346106) (lf 10537361555) (lf 10537361555)) (node (lf 53331750412305) (lf 1004413780731969604) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 97862709379122) (lf 16443662547) (lf 16443662547)) (lf 3539325)) (node (node (lf 15100813457) (lf 9298240000213807661152) (lf 15100813457) (lf 15100813457)) (node (lf 103367511432038939215052822) (lf 76974940848136) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 114852675792889672121417788) (lf 102265520652346)))) (node (node (node (node (lf 90119) (lf 14631067738) (lf 90119) (lf 90119)) (node (lf 1035923583015338118) (lf 909801897895477256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 104576584825608357357961242) (lf 115457848393736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056439)) (node (node (lf 5033271307) (lf 138546787123224) (lf 5033271307) (lf 5033271307)) (node (lf 65424633258023) (lf 122606955348004) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852597349) (lf 13288128548) (lf 7852597349) (lf 7852597349)) (lf 3162411)) (node (node (lf 12013707411) (lf 16107044904) (lf 12013707411) (lf 12013707411)) (node (lf 127007486173319) (lf 1826896) (lf 127007486173319) (lf 127007486173319)) (node (lf 132507057823917) (lf 15570108476) (lf 132507057823917) (lf 132507057823917)) (lf 3539291)) (node (node (lf 85837127663781805736230924) (lf 1008923970718318656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8043744303020015894674) (lf 122608834805830) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007269) (lf 972892974407680082) (lf 2007269) (lf 2007269)) (lf 123156241842200))) (node (node (node (lf 1597587) (lf 1008926174237950042) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 9396019212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53332555767837) (lf 9002956938666584981512) (lf 53332555767837) (lf 53332555767837)) (lf 8657838145)) (node (node (lf 9887652997286160605188) (lf 1134992876326158364) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 9224227823600260169882) (lf 122610042732580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 129749620490276) (lf 7047274567) (lf 7047274567)) (lf 3440955)) (node (node (lf 117108525670547) (lf 138550008840236) (lf 117108525670547) (lf 117108525670547)) (node (lf 129207314800843) (lf 16376127604) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 134153707094086) (lf 16175194287) (lf 16175194287)) (lf 3228003)) (node (node (lf 778255) (lf 131955757547606) (lf 778255) (lf 778255)) (node (lf 64327672078421) (lf 115461539381328) (lf 64327672078421) (lf 64327672078421)) (lf 2007273) (lf 10939187240))) (node (node (node (lf 10000375941) (lf 9664200720) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 122604942491660) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53332555800657) (lf 127552744914956) (lf 53332555800657) (lf 53332555800657)) (lf 3178765)) (node (node (lf 5301985295) (lf 116558702215196) (lf 5301985295) (lf 5301985295)) (node (lf 1564847) (lf 1004421475300212774) (lf 1564847) (lf 1564847)) (node (lf 1621353597059760168) (lf 129753513033766) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3162439)) (node (node (lf 10330320810210796666888) (lf 131953073193006) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 100949364644900102929465358) (lf 122609640030268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507124990184) (lf 134154512400466) (lf 132507124990184) (lf 132507124990184)) (lf 3539313)) (node (node (lf 2214830105) (lf 8265105231896812109908) (lf 2214830105) (lf 2214830105)) (node (lf 119311307415701) (lf 122610042765400) (lf 119311307415701) (lf 119311307415701)) (lf 16846315707) (lf 981879287706239020))) (node (node (node (lf 7305658333200028598407) (lf 1008892084880637976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971407) (lf 1004411578487455764) (lf 131403384971407) (lf 131403384971407)) (node (lf 1925349) (lf 129752305074196) (lf 1925349) (lf 1925349)) (lf 3490077)) (node (node (lf 10035389081661512728584) (lf 9298239962830412316700) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1459212463387459588) (lf 1099000916034355242) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1941613) (lf 1062942977796046890) (lf 1941613) (lf 1941613)) (lf 3293521)) (node (node (lf 12550627475) (lf 8043735281518988918842) (lf 12550627475) (lf 12550627475)) (node (lf 1513262256791076880) (lf 1004418178778546244) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16846315699) (lf 1098993765584617532) (lf 16846315699) (lf 16846315699)) (lf 3539327)) (node (node (lf 352291) (lf 666607518017028104) (lf 352291) (lf 352291)) (node (lf 9076798002144061571222) (lf 7748299118475156291592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140754468946164) (lf 963872585778118714)))) (node (node (node (node (lf 1106053) (lf 16107462768) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 1004421473286946824) (lf 57727112241161) (lf 57727112241161)) (node (lf 1126021967331868874) (lf 129751499767816) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2023663)) (node (node (lf 10403029131) (lf 14630469656) (lf 10403029131) (lf 10403029131)) (node (lf 33539064487979) (lf 122607492284452) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 753700) (lf 7315693637) (lf 7315693637)) (lf 3391789)) (node (node (lf 14161240211) (lf 1135023662652096552) (lf 14161240211) (lf 14161240211)) (node (lf 1035945575395639430) (lf 14497079384) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484325) (lf 111063828348996) (lf 16980484325) (lf 16980484325)) (lf 3293533)) (node (node (lf 720662262378037388) (lf 117661569302606) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1744981) (lf 1099000917913403462) (lf 1744981) (lf 1744981)) (node (lf 7986896983) (lf 1098997064119582808) (lf 7986896983) (lf 7986896983)) (lf 89620667088924))) (node (node (node (lf 1409359877) (lf 1135039058432458864) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 891817738975625228) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12839366271999406669852) (lf 9395535884) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2105585)) (node (node (lf 86321394720901) (lf 95667980976156) (lf 86321394720901) (lf 86321394720901)) (node (lf 33539064438813) (lf 129749620613156) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577798375) (lf 134148203970596) (lf 16577798375) (lf 16577798375)) (lf 3408193)) (node (node (lf 14295474325) (lf 8265096202707324796972) (lf 14295474325) (lf 14295474325)) (node (lf 15906463885) (lf 1004411580500721714) (lf 15906463885) (lf 15906463885)) (node (lf 16040911023) (lf 127556905664586) (lf 16040911023) (lf 16040911023)) (lf 3309929)) (node (node (lf 1319055) (lf 138553095848026) (lf 1319055) (lf 1319055)) (node (lf 64327403610133) (lf 14966030416) (lf 64327403610133) (lf 64327403610133)) (lf 1908953) (lf 1335336))) (node (node (node (lf 2617319431) (lf 123154966773776) (lf 2617319431) (lf 2617319431)) (node (lf 15839109290) (lf 1099000914021089292) (lf 15839109290) (lf 15839109290)) (node (lf 140752589668568) (lf 9932406804) (lf 140752589668568) (lf 140752589668568)) (lf 3375377)) (node (node (lf 13892722831) (lf 131951865233436) (lf 13892722831) (lf 13892722831)) (node (lf 11806492703664705601568) (lf 1099000915765919782) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925227) (lf 882796791798988838) (lf 1925227) (lf 1925227)) (lf 3342663)) (node (node (lf 10330573015638421454856) (lf 14362001462) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 131405532717199) (lf 129749620613180) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 134154915053656) (lf 1990771) (lf 1990771)) (lf 3309941)) (node (node (lf 2214797329) (lf 9298140914424935563348) (lf 2214797329) (lf 2214797329)) (node (lf 1098997070630109332) (lf 1099000919121363032) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 9298289549712696230074) (lf 11678277678))) (node (node (node (lf 22541666230281) (lf 117653515862040) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176664227982) (lf 945837291984273428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1925351) (lf 945837291782946836) (lf 1925351) (lf 1925351)) (lf 3440927)) (node (node (lf 720655664502898824) (lf 11677319208) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 15369674949) (lf 778300) (lf 15369674949) (lf 15369674949)) (node (lf 68727060930605) (lf 107764085456946) (lf 68727060930605) (lf 68727060930605)) (lf 3227987)) (node (node (lf 8043618171440365453450) (lf 8265123232001670463546) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 63228026216531) (lf 122608700588100) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936101522781798484) (lf 945863680062013508) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 837759150552727568)) (node (node (lf 1466531) (lf 1004393985495842824) (lf 1466531) (lf 1466531)) (node (lf 53332287348821) (lf 74772159692808) (lf 53332287348821) (lf 53332287348821)) (lf 1056879) (lf 1135009371618508858)))) (node (node (node (node (lf 1597573) (lf 1008919577168183374) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 1062924286098661384) (lf 32438747504683) (lf 32438747504683)) (node (lf 9224371956382669815962) (lf 7748515291257270468616) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1958079)) (node (node (lf 11476885643) (lf 1135023662652096536) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550600218) (lf 108858027065380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6778560549) (lf 5369200676) (lf 6778560549) (lf 6778560549)) (lf 3440943)) (node (node (lf 15944596496389) (lf 102266124582956) (lf 15944596496389) (lf 15944596496389)) (node (lf 12175256455500754599946) (lf 778332) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9298240007368016167084) (lf 13154091076) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408225)) (node (node (lf 87971467526284) (lf 138552290541646) (lf 87971467526284) (lf 87971467526284)) (node (lf 48933972369429) (lf 1004418179181199434) (lf 48933972369429) (lf 48933972369429)) (lf 2023639) (lf 954852741669879836))) (node (node (node (lf 2483134469) (lf 85771570872336) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964965) (lf 1004413776973873164) (lf 59926403964965) (lf 59926403964965)) (node (lf 778331) (lf 93467883945996) (lf 778331) (lf 778331)) (lf 3187075)) (node (node (lf 11611021453) (lf 8264979100320919928860) (lf 11611021453) (lf 11611021453)) (node (lf 68723839311917) (lf 14966636582) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040911015) (lf 97867675353126) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 3691192343) (lf 8265123224305089069100) (lf 3691192343) (lf 3691192343)) (node (lf 129755929673868) (lf 122607492628530) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129722695761) (lf 14496235600) (lf 62129722695761) (lf 62129722695761)) (lf 3244397)) (node (node (lf 1269903) (lf 7896161339924160348238) (lf 1269903) (lf 1269903)) (node (lf 64327135043605) (lf 972892974609006674) (lf 64327135043605) (lf 64327135043605)) (lf 8389615707) (lf 123156241842216))) (node (node (node (lf 10134560903) (lf 8043735258429244735504) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 1004396185324437524) (lf 1433647) (lf 1433647)) (node (lf 843877) (lf 107762072190996) (lf 843877) (lf 843877)) (lf 3277077)) (node (node (lf 13892706439) (lf 9298086840443081441308) (lf 13892706439) (lf 13892706439)) (node (lf 614467) (lf 1004410480452206634) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 11408998442) (lf 16040960235) (lf 16040960235)) (lf 3260747)) (node (node (lf 3959660571) (lf 12482773050) (lf 3959660571) (lf 3959660571)) (node (lf 1071978770998050958) (lf 891820484734795844) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255332403) (lf 129757942218856) (lf 8255332403) (lf 8255332403)) (lf 3187075)) (node (node (lf 6509830161) (lf 9298140915524447191126) (lf 6509830161) (lf 6509830161)) (node (lf 1761367) (lf 134155384815708) (lf 1761367) (lf 1761367)) (lf 68727329235005) (lf 1597494))) (node (node (node (lf 79174032212100) (lf 963864884028997656) (lf 79174032212100) (lf 79174032212100)) (node (lf 16308986035) (lf 81370236551188) (lf 16308986035) (lf 16308986035)) (node (lf 1990891) (lf 945847186716147748) (lf 1990891) (lf 1990891)) (lf 3178789)) (node (node (lf 87970662170760) (lf 1135009369000722472) (lf 87970662170760) (lf 87970662170760)) (node (lf 1630279) (lf 14966882372) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314407980) (lf 129754318340146) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3178841)) (node (node (lf 51129237020685) (lf 14227767360) (lf 51129237020685) (lf 51129237020685)) (node (lf 102158438020455122562727954) (lf 1099000917779185732) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936101522781798484) (lf 9002983993249698086980) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 1008895936393117712)) (node (node (lf 88255274378863047984037892) (lf 14966390792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1549291054346977364) (lf 93467615510536) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 974959) (lf 119857706909760))))) (node (node (node (node (node (lf 155653) (lf 13826023502) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 891817738707189768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123159866687700) (lf 108860778528776) (lf 123159866687700) (lf 123159866687700)) (lf 2105583)) (node (node (lf 9664798852) (lf 524312) (lf 9664798852) (lf 9664798852)) (node (lf 2007189) (lf 1062972117538930708) (lf 2007189) (lf 2007189)) (node (lf 8929278100447367282850) (lf 11945787428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326245)) (node (node (lf 5570453523) (lf 14362001448) (lf 5570453523) (lf 5570453523)) (node (lf 12027736550504384708614) (lf 13556768842) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104127639725) (lf 14093533244) (lf 139104127639725) (lf 139104127639725)) (lf 3391835)) (node (node (lf 85837127663781805736280084) (lf 16912449600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 120410819158163) (lf 1004418178912763974) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980549845) (lf 9002983996548232970314) (lf 16980549845) (lf 16980549845)) (lf 1597464))) (node (node (node (lf 1204363) (lf 1008923975214694486) (lf 1204363) (lf 1204363)) (node (lf 96218878664843) (lf 860280996711710732) (lf 96218878664843) (lf 96218878664843)) (node (lf 51133398294557) (lf 1062924286098538504) (lf 51133398294557) (lf 51133398294557)) (lf 8658067521)) (node (node (lf 9887652990688889487364) (lf 954848888546983964) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1126004372998078634) (lf 115455096930340) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906676933) (lf 1062957271447273508) (lf 15906676933) (lf 15906676933)) (lf 3424567)) (node (node (lf 10182981046450943836164) (lf 119858310889516) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13893197963) (lf 15839256684) (lf 13893197963) (lf 13893197963)) (node (lf 16175194347) (lf 118760544075846) (lf 16175194347) (lf 16175194347)) (lf 3539297)) (node (node (lf 221207) (lf 138552693194836) (lf 221207) (lf 221207)) (node (lf 46734814781461) (lf 1044946171204460618) (lf 46734814781461) (lf 46734814781461)) (lf 2023641) (lf 1080953531236483100))) (node (node (node (lf 9463472261) (lf 1134986279256391696) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723173) (lf 972854491702034444) (lf 59927477723173) (lf 59927477723173)) (node (lf 1827031) (lf 115458116829196) (lf 1827031) (lf 1827031)) (lf 3318163)) (node (node (lf 1171471) (lf 1080949679992602652) (lf 1171471) (lf 1171471)) (node (lf 516151) (lf 1004413778718703654) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 118758396592166) (lf 1908841) (lf 1908841)) (lf 3260741)) (node (node (lf 117657878806662) (lf 116559910174766) (lf 117657878806662) (lf 117657878806662)) (node (lf 44535523139655) (lf 122608834625596) (lf 44535523139655) (lf 44535523139655)) (node (lf 141303419347177) (lf 118761349382226) (lf 141303419347177) (lf 141303419347177)) (lf 3457393)) (node (node (lf 1564815) (lf 9298167932724164952142) (lf 1564815) (lf 1564815)) (node (lf 117112149942421) (lf 1062972121699680338) (lf 117112149942421) (lf 117112149942421)) (lf 16980599003) (lf 11544059948))) (node (node (node (lf 11208417415) (lf 837755296490422296) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 1004400583371014164) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 942187) (lf 118757188632596) (lf 942187) (lf 942187)) (lf 3490073)) (node (node (lf 10035172900632860393480) (lf 9298140883638609985564) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1728707) (lf 93464864456746) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 129753781469226) (lf 16846250155) (lf 16846250155)) (lf 3211601)) (node (node (lf 10537361547) (lf 131953878499386) (lf 10537361547) (lf 10537361547)) (node (lf 62127843434513) (lf 107764957970500) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880275) (lf 108857020432444) (lf 16577880275) (lf 16577880275)) (lf 3359103)) (node (node (lf 123156108116112) (lf 1564767) (lf 123156108116112) (lf 123156108116112)) (node (lf 119311441748167) (lf 7231754255613330292744) (lf 119311441748167) (lf 119311441748167)) (lf 139105067245805) (lf 12483584058)))) (node (node (node (node (lf 155655) (lf 14631329882) (lf 155655) (lf 155655)) (node (lf 126455045701766) (lf 105012487913480) (lf 126455045701766) (lf 126455045701766)) (node (lf 104576584825608357357895706) (lf 118756383326216) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056431)) (node (node (lf 2885902347) (lf 13825064984) (lf 2885902347) (lf 2885902347)) (node (lf 65424633258007) (lf 1564708) (lf 65424633258007) (lf 65424633258007)) (node (lf 7047258181) (lf 13556596772) (lf 7047258181) (lf 7047258181)) (lf 3260715)) (node (node (lf 14161191059) (lf 16912449576) (lf 14161191059) (lf 14161191059)) (node (lf 1035945575865442498) (lf 14094426194) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980517101) (lf 15838576700) (lf 16980517101) (lf 16980517101)) (lf 3178845)) (node (node (lf 86322065875085) (lf 1135026961187029056) (lf 86322065875085) (lf 86322065875085)) (node (lf 8929188018558074372242) (lf 1044943972181205062) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007253) (lf 9002984000946279481426) (lf 2007253) (lf 2007253)) (lf 131952334995480))) (node (node (node (lf 7158066364012550996100) (lf 1135026963804553306) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695816810658) (lf 14966423564) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 68725987057693) (lf 1098953083654471688) (lf 68725987057693) (lf 68725987057693)) (lf 2105597)) (node (node (lf 86321394720907) (lf 94568469331996) (lf 86321394720907) (lf 86321394720907)) (node (lf 35738222026797) (lf 6376095780) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047274535) (lf 115454895603748) (lf 7047274535) (lf 7047274535)) (lf 3473723)) (node (node (lf 14295408787) (lf 8265069181109560524844) (lf 14295408787) (lf 14295408787)) (node (lf 8634058124478159274122) (lf 16375513183) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 13556645962) (lf 16040943823) (lf 16040943823)) (lf 3260771)) (node (node (lf 86441664369572614215221262) (lf 138552827412566) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51133264076821) (lf 122609640030288) (lf 51133264076821) (lf 51133264076821)) (lf 2007257) (lf 102265520603176))) (node (node (node (lf 13221601413) (lf 113259361976336) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856010252) (lf 1044912086343999500) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 106390194929471084095537184) (lf 129751768203276) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3244301)) (node (node (lf 9731956875) (lf 117658213859356) (lf 9731956875) (lf 9731956875)) (node (lf 1441187619047702560) (lf 122606687322150) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16175145191) (lf 134151559610406) (lf 16175145191) (lf 16175145191)) (lf 3211591)) (node (node (lf 84628054144109948558278664) (lf 138550143057966) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 100949364644900102929432590) (lf 122610042732604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541484) (lf 14496268376) (lf 140753663541484) (lf 140753663541484)) (lf 3178869)) (node (node (lf 2214830097) (lf 9298122900026426048596) (lf 2214830097) (lf 2214830097)) (node (lf 134704470204565) (lf 1044953867785855064) (lf 134704470204565) (lf 134704470204565)) (lf 16846250203) (lf 1008900885470511148))) (node (node (node (lf 1122313) (lf 1134992876326060056) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 909808494965243924) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1990885) (lf 134150351650836) (lf 1990885) (lf 1990885)) (lf 3522845)) (node (node (lf 10035389081661512712200) (lf 94562295316520) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1459221259480481796) (lf 12819251250) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930667) (lf 1098971775351881770) (lf 68727060930667) (lf 68727060930667)) (lf 3342673)) (node (node (lf 14698111123) (lf 8265096210403906191418) (lf 14698111123) (lf 14698111123)) (node (lf 1513271052884099088) (lf 972885278027612228) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16309182643) (lf 1098997064119550012) (lf 16309182643) (lf 16309182643)) (lf 734172510832263184)) (node (node (lf 417827) (lf 1004384089891045384) (lf 417827) (lf 417827)) (node (lf 9076798002144061472918) (lf 9002677715489687502856) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140754468946156) (lf 981886984287633466)))) (node (node (node (node (lf 1138821) (lf 16107724912) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 74773166784520) (lf 57727112224777) (lf 57727112224777)) (node (lf 999919527894007962) (lf 134149546344456) (lf 999919527894007962) (lf 999919527894007962)) (lf 2023647)) (node (node (lf 11476770955) (lf 15033171992) (lf 11476770955) (lf 11476770955)) (node (lf 32439015923739) (lf 14965768228) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693605) (lf 15570108452) (lf 7315693605) (lf 7315693605)) (lf 3457325)) (node (node (lf 14161436819) (lf 1008923970718318632) (lf 14161436819) (lf 14161436819)) (node (lf 8486466157489704943750) (lf 14496292952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127590573) (lf 13153992772) (lf 139104127590573) (lf 139104127590573)) (lf 3342685)) (node (node (lf 87971467575444) (lf 119860592590926) (lf 87971467575444) (lf 87971467575444)) (node (lf 51133264076883) (lf 111063492853834) (lf 51133264076883) (lf 51133264076883)) (node (lf 7986667575) (lf 1099005860212703324) (lf 7986667575) (lf 7986667575)) (lf 837759151358033948))) (node (node (node (lf 2483101701) (lf 9663873040) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 891789698409218060) (lf 1417261) (lf 1417261)) (node (lf 12839492374438441861148) (lf 76969840771084) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2105569)) (node (node (lf 9731940485) (lf 837755296893321244) (lf 9731940485) (lf 9731940485)) (node (lf 68723570860077) (lf 129757338239012) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638257863) (lf 1099008059235991588) (lf 15638257863) (lf 15638257863)) (lf 3440961)) (node (node (lf 14295408773) (lf 9298113870836938735660) (lf 14295408773) (lf 14295408773)) (node (lf 15906414733) (lf 1004413779524010034) (lf 15906414733) (lf 15906414733)) (node (lf 16040714415) (lf 129755928952906) (lf 16040714415) (lf 16040714415)) (lf 3342697)) (node (node (lf 1564833) (lf 131956428636256) (lf 1564833) (lf 1564833)) (node (lf 64327672045637) (lf 129757338239056) (lf 64327672045637) (lf 64327672045637)) (lf 1153056760913527000) (lf 548904))) (node (node (node (lf 4764803079) (lf 131951059927056) (lf 4764803079) (lf 4764803079)) (node (lf 129753983303820) (lf 81370236092436) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709958062240) (lf 91269397528596) (lf 123709958062240) (lf 123709958062240)) (lf 3457297)) (node (node (lf 11745222795) (lf 138548935098396) (lf 11745222795) (lf 11745222795)) (node (lf 1441222253865320480) (lf 12819185706) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315742795) (lf 8560199068592405823526) (lf 7315742795) (lf 7315742795)) (lf 3162443)) (node (node (lf 10330573015638421438472) (lf 15033172022) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 131405532684431) (lf 129757338239036) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679251) (lf 15570108508) (lf 7852679251) (lf 7852679251)) (lf 3342709)) (node (node (lf 4362346521) (lf 8855446078252865290324) (lf 4362346521) (lf 4362346521)) (node (lf 9002984002601856041108) (lf 127550328922204) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2072701) (lf 13087653934))) (node (node (node (lf 9739988966106397196292) (lf 123151745089560) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8781505959233624260750) (lf 1004418175557320724) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1990887) (lf 11140382756) (lf 1990887) (lf 1990887)) (lf 3473695)) (node (node (lf 720655664502898824) (lf 442408) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 14295801989) (lf 1826876) (lf 14295801989) (lf 14295801989)) (node (lf 13429788193594314408036) (lf 11946033202) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277139)) (node (node (lf 1286173) (lf 9298167921729048674362) (lf 1286173) (lf 1286173)) (node (lf 50033618214931) (lf 1044942872669577284) (lf 50033618214931) (lf 50033618214931)) (node (lf 1675407238955417700) (lf 8560235113882099269700) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 89619861864464)) (node (node (lf 24741763391493) (lf 860280996443275272) (lf 24741763391493) (lf 24741763391493)) (node (lf 48934106603545) (lf 74772964999176) (lf 48934106603545) (lf 48934106603545)) (lf 1056863) (lf 524323)))) (node (node (node (node (lf 1138823) (lf 1080977171206242382) (lf 1138823) (lf 1138823)) (node (lf 25841543503883) (lf 1062972116733624328) (lf 25841543503883) (lf 25841543503883)) (node (lf 53332555817045) (lf 882780299929878536) (lf 53332555817045) (lf 53332555817045)) (lf 9445859000902036996286)) (node (node (lf 13624500363) (lf 1135024762163740696) (lf 13624500363) (lf 13624500363)) (node (lf 102816351084699) (lf 122608834625572) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906709733) (lf 118753161871396) (lf 15906709733) (lf 15906709733)) (lf 3457327)) (node (node (lf 46731190542357) (lf 11543248940) (lf 46731190542357) (lf 46731190542357)) (node (lf 12175328513094792527882) (lf 1826908) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 127556503011396) (lf 1957999) (lf 1957999)) (lf 3440993)) (node (node (lf 270363) (lf 117661971955796) (lf 270363) (lf 270363)) (node (lf 51132995625029) (lf 972888576562495562) (lf 51132995625029) (lf 51132995625029)) (lf 16577880279) (lf 963859940924637212))) (node (node (node (lf 4630618117) (lf 774698303698042896) (lf 4630618117) (lf 4630618117)) (node (lf 33538124898317) (lf 105012756348940) (lf 33538124898317) (lf 33538124898317)) (node (lf 778327) (lf 765688906493804556) (lf 778327) (lf 778327)) (lf 3219847)) (node (node (lf 10537246853) (lf 8855274910680699322396) (lf 10537246853) (lf 10537246853)) (node (lf 68723839311901) (lf 1004400584578973734) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781959) (lf 11140562982) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 5838675991) (lf 8855419034664868462636) (lf 5838675991) (lf 5838675991)) (node (lf 15839346828) (lf 1062954527366152242) (lf 15839346828) (lf 15839346828)) (node (lf 13577380161132323242088) (lf 753744) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3260781)) (node (node (lf 1564827) (lf 8043735292514105196622) (lf 1564827) (lf 1564827)) (node (lf 119311307530437) (lf 1004421478253002834) (lf 119311307530437) (lf 119311307530437)) (lf 8389615675) (lf 138549404860456))) (node (node (node (lf 11208302727) (lf 9298113855443775946768) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 9932627988) (lf 61026049810471) (lf 61026049810471)) (node (lf 876645) (lf 108861583835156) (lf 876645) (lf 876645)) (lf 3293461)) (node (node (lf 13892968591) (lf 8043735265026314502172) (lf 13892968591) (lf 13892968591)) (node (lf 680003) (lf 891817740988891178) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 107763548586026) (lf 16846266603) (lf 16846266603)) (lf 3293515)) (node (node (lf 6107144219) (lf 1080966172667019322) (lf 6107144219) (lf 6107144219)) (node (lf 1071978770998018190) (lf 1004411581708681284) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 134155988795496) (lf 7718199347) (lf 7718199347)) (lf 3219847)) (node (node (lf 6510092321) (lf 9298167937122211463254) (lf 6510092321) (lf 6510092321)) (node (lf 48934106587207) (lf 1062977062656868447) (lf 48934106587207) (lf 48934106587207)) (lf 68726792364093) (lf 113260637044790))) (node (node (node (lf 79174032212100) (lf 1008900880973791256) (lf 79174032212100) (lf 79174032212100)) (node (lf 1089973376418857106) (lf 122605479362580) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1925315) (lf 1098969576328445988) (lf 1925315) (lf 1925315)) (lf 3195173)) (node (node (lf 87970662154376) (lf 524328) (lf 87970662154376) (lf 87970662154376)) (node (lf 56630687948871) (lf 13289119814) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788191944845590572) (lf 13153894460) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3211609)) (node (node (lf 51131384569877) (lf 14362001472) (lf 51131384569877) (lf 51131384569877)) (node (lf 120410953392339) (lf 909835989198389318) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407238955302996) (lf 1044942872669552708) (lf 1675407238955302996) (lf 1675407238955302996)) (lf 1080953530431176720)) (node (node (lf 10773348921001831055364) (lf 860285394489851912) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 123709622509781) (lf 7231889363602151653384) (lf 123709622509781) (lf 123709622509781)) (lf 909407) (lf 123156241842240))))) (node (node (node (node (node (lf 286725) (lf 14228676692) (lf 286725) (lf 286725)) (node (lf 95668720124038) (lf 1004411577682149384) (lf 95668720124038) (lf 95668720124038)) (node (lf 1794139) (lf 111059801817096) (lf 1794139) (lf 1794139)) (lf 2105567)) (node (node (lf 1138699) (lf 117653516058648) (lf 1138699) (lf 1138699)) (node (lf 16376021140) (lf 1099000914557960212) (lf 16376021140) (lf 16376021140)) (node (lf 1876069) (lf 491556) (lf 1876069) (lf 1876069)) (lf 3162407)) (node (node (lf 10134659219) (lf 14630469672) (lf 10134659219) (lf 10134659219)) (node (lf 127008023109831) (lf 1564752) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726061) (lf 14496235580) (lf 15906726061) (lf 15906726061)) (lf 3440987)) (node (node (lf 85837127663781805736280076) (lf 963886874261880896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 133605361377491) (lf 1004421477447696454) (lf 133605361377491) (lf 133605361377491)) (node (lf 2072821) (lf 1098989367538188362) (lf 2072821) (lf 2072821)) (lf 117658683621400))) (node (node (node (lf 1335435) (lf 1008923977362178134) (lf 1335435) (lf 1335435)) (node (lf 102815948431499) (lf 1004396184787566604) (lf 102815948431499) (lf 102815948431499)) (node (lf 68725718605853) (lf 945830694713180168) (lf 68725718605853) (lf 68725718605853)) (lf 8657969249)) (node (node (lf 9887652997286160605194) (lf 1008892084880736284) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1126004372998078618) (lf 122609640030244) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443547845) (lf 1098986069003108388) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 10182981046451145187332) (lf 123156845821996) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 15772377291) (lf 15838576735) (lf 15772377291) (lf 15772377291)) (node (lf 16175194343) (lf 13288308806) (lf 16175194343) (lf 16175194343)) (lf 3162467)) (node (node (lf 221199) (lf 119861129461846) (lf 221199) (lf 221199)) (node (lf 64327135158293) (lf 1062972121162809418) (lf 64327135158293) (lf 64327135158293)) (lf 2105589) (lf 1134996726765027356))) (node (node (node (lf 10000343173) (lf 94567664025616) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 1004421473555382284) (lf 59926403915789) (lf 59926403915789)) (node (lf 1827023) (lf 118756651761676) (lf 1827023) (lf 1827023)) (lf 3211529)) (node (node (lf 3154255887) (lf 1134992876326354972) (lf 3154255887) (lf 3154255887)) (node (lf 516143) (lf 122606687223846) (lf 516143) (lf 516143)) (node (lf 1621357445551800420) (lf 11140825126) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3293509)) (node (node (lf 48929945346069) (lf 119858445107246) (lf 48929945346069) (lf 48929945346069)) (node (lf 44535523139599) (lf 122609103093820) (lf 44535523139599) (lf 44535523139599)) (node (lf 1153054011731837160) (lf 14093615186) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3482023)) (node (node (lf 1826959) (lf 9298239990318203011150) (lf 1826959) (lf 1826959)) (node (lf 134704470319253) (lf 1099000918718709842) (lf 134704470319253) (lf 134704470319253)) (lf 16980598971) (lf 13087637548))) (node (node (node (lf 13355901063) (lf 85766202163224) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 882786897200971796) (lf 96218744414351) (lf 96218744414351)) (node (lf 106994141370981130044981282) (lf 9932865556) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522841)) (node (node (lf 10035389073414974177288) (lf 8855446047466539712540) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1613893) (lf 1044928579018416170) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 972870983906459690) (lf 15772246187) (lf 15772246187)) (lf 3244369)) (node (node (lf 12550643867) (lf 138550948364346) (lf 12550643867) (lf 12550643867)) (node (lf 62128917192721) (lf 122608700489796) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880243) (lf 1098989367538040892) (lf 16577880243) (lf 16577880243)) (lf 3383707)) (node (node (lf 303139) (lf 127556167467103) (lf 303139) (lf 303139)) (node (lf 9076798002144061571270) (lf 81372987424776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304224719085) (lf 927843788759089210)))) (node (node (node (node (lf 155659) (lf 15033720928) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 122604673957896) (lf 22542605918217) (lf 22542605918217)) (node (lf 138003407855819) (lf 9127559176) (lf 138003407855819) (lf 138003407855819)) (lf 2056415)) (node (node (lf 5033517067) (lf 14227767320) (lf 5033517067) (lf 5033517067)) (node (lf 11437512784544503480342) (lf 778276) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7047258149) (lf 655396) (lf 7047258149) (lf 7047258149)) (lf 3309867)) (node (node (lf 12013723795) (lf 963886874261880872) (lf 12013723795) (lf 12013723795)) (node (lf 963883583311200390) (lf 14093639762) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104396091565) (lf 16375513148) (lf 139104396091565) (lf 139104396091565)) (lf 3244381)) (node (node (lf 88521223348365) (lf 1135039055815114816) (lf 88521223348365) (lf 88521223348365)) (node (lf 8929206032956583854226) (lf 1062958370959122502) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664461525) (lf 1044950569250947154) (lf 139104664461525) (lf 139104664461525)) (lf 89620666974236))) (node (node (node (lf 1089541) (lf 1080987066810892384) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 76972189777932) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 68725718556701) (lf 9003056017858387312648) (lf 68725718556701) (lf 68725718556701)) (lf 17249050865)) (node (node (lf 9731940491) (lf 7822194192156302082076) (lf 9731940491) (lf 9731940491)) (node (lf 35738222026781) (lf 14966030372) (lf 35738222026781) (lf 35738222026781)) (node (lf 6912794663) (lf 1098993765584617508) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 10537312389) (lf 7896161321232462676012) (lf 10537312389) (lf 10537312389)) (node (lf 15906463941) (lf 16376389748) (lf 15906463941) (lf 15906463941)) (node (lf 16040943791) (lf 118760812511306) (lf 16040943791) (lf 16040943791)) (lf 3178857)) (node (node (lf 1319067) (lf 123159932829786) (lf 1319067) (lf 1319067)) (node (lf 64327403610181) (lf 122610042732624) (lf 64327403610181) (lf 64327403610181)) (lf 2105577) (lf 10939269160))) (node (node (node (lf 13221666949) (lf 116557896908816) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 1062954524816015372) (lf 130303739125901) (lf 130303739125901)) (node (lf 106390194929471084095471648) (lf 134149814779916) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3293453)) (node (node (lf 9731956871) (lf 119857237147676) (lf 9731956871) (lf 9731956871)) (node (lf 1441222253865320508) (lf 1044957720237375526) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 16175145189) (lf 91265639612454) (lf 16175145189) (lf 16175145189)) (lf 3227975)) (node (node (lf 10330573015638421454868) (lf 524342) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 131405532717255) (lf 14966030396) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541480) (lf 127557845188696) (lf 140753663541480) (lf 140753663541480)) (lf 3228021)) (node (node (lf 4362346525) (lf 8265123246295321624660) (lf 4362346525) (lf 4362346525)) (node (lf 1098997070630109380) (lf 1062968266563772504) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16846250171) (lf 1080958479508570156))) (node (node (node (lf 13745036271623) (lf 327704) (lf 13745036271623) (lf 13745036271623)) (node (lf 1071961176664260774) (lf 1004413777510744084) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1876163) (lf 7748515297854340235284) (lf 1876163) (lf 1876163)) (lf 3359007)) (node (node (lf 79724190736521) (lf 11543085096) (lf 79724190736521) (lf 79724190736521)) (node (lf 11953940565910645915652) (lf 14966734898) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930661) (lf 1062942977796309034) (lf 68727060930661) (lf 68727060930661)) (lf 3162451)) (node (node (lf 12550627467) (lf 9298113878533520130106) (lf 12550627467) (lf 12550627467)) (node (lf 1728595) (lf 1004421477313478724) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1099008059235991612) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 89619861667856)) (node (node (lf 1368227) (lf 74773166325768) (lf 1368227) (lf 1368227)) (node (lf 9076798001593970114710) (lf 9127100424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139105000128748) (lf 1008908582051905594)))) (node (node (node (node (lf 1204357) (lf 16912769148) (lf 1204357) (lf 1204357)) (node (lf 1333122667058085896) (lf 1044909887320743944) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1126021967331868826) (lf 74772159889416) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2023615)) (node (node (lf 13624254603) (lf 16107044888) (lf 13624254603) (lf 13624254603)) (node (lf 67623924949035) (lf 107758515421220) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564549) (lf 15838576676) (lf 7852564549) (lf 7852564549)) (lf 3359023)) (node (node (lf 7748434236364146507923) (lf 95669054717996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663051) (lf 14967046232) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 115461874925636) (lf 15906676909) (lf 15906676909)) (lf 3318163)) (node (node (lf 87971467575436) (lf 123159127523406) (lf 87971467575436) (lf 87971467575436)) (node (lf 48933972369477) (lf 122609103142986) (lf 48933972369477) (lf 48933972369477)) (lf 2023667) (lf 89620667170844))) (node (node (node (lf 4630585349) (lf 702640709391581200) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898341) (lf 1004411577950584844) (lf 33538124898341) (lf 33538124898341)) (node (lf 1826911) (lf 882782497342259212) (lf 1826911) (lf 1826911)) (lf 17248952545)) (node (node (lf 95118293082253) (lf 102265050841116) (lf 95118293082253) (lf 95118293082253)) (node (lf 68723570860061) (lf 134155384815652) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257831) (lf 93469628776486) (lf 15638257831) (lf 15638257831)) (lf 3473729)) (node (node (lf 954848892909928580) (lf 8265105209906579554348) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15839346884) (lf 122607492530226) (lf 15839346884) (lf 15839346884)) (node (lf 8855513644349823500462) (lf 134153975529546) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178861)) (node (node (lf 1826977) (lf 138553498501216) (lf 1826977) (lf 1826977)) (node (lf 51132995510293) (lf 134153237332048) (lf 51132995510293) (lf 51132995510293)) (lf 2056315) (lf 1597480))) (node (node (node (lf 4765048839) (lf 138548129792016) (lf 4765048839) (lf 4765048839)) (node (lf 129753983303820) (lf 122605478903828) (lf 129753983303820) (lf 129753983303820)) (node (lf 140752589668512) (lf 93468420816916) (lf 140752589668512) (lf 140752589668512)) (lf 3490065)) (node (node (lf 13892706443) (lf 8043708243428550230044) (lf 13892706443) (lf 13892706443)) (node (lf 565315) (lf 11409285162) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 1044926379995037734) (lf 7315742763) (lf 7315742763)) (lf 3195211)) (node (node (lf 1269787) (lf 16107044918) (lf 1269787) (lf 1269787)) (node (lf 1071978770998051014) (lf 134155384815676) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 15838576732) (lf 7852679219) (lf 7852679219)) (lf 3252619)) (node (node (lf 6509830169) (lf 9298167936022699835476) (lf 6509830169) (lf 6509830169)) (node (lf 1098995421161226388) (lf 129749620613212) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 68727329366109) (lf 102265520603190))) (node (node (node (lf 9740061023700435124228) (lf 11543085080) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11289920815357025861650) (lf 972858889748545556) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1892547) (lf 882796790993436708) (lf 1892547) (lf 1892547)) (lf 3490079)) (node (node (lf 79724123619464) (lf 102258876825640) (lf 79724123619464) (lf 79724123619464)) (node (lf 15369543813) (lf 13154902084) (lf 15369543813) (lf 15369543813)) (node (lf 110016824881924623630630956) (lf 118759201898546) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3359063)) (node (node (lf 51129237069837) (lf 9298239979323086733370) (lf 51129237069837) (lf 51129237069837)) (node (lf 102158438020456222141603906) (lf 1062957271447494724) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1675407238955417684) (lf 9002956971651933814852) (lf 1675407238955417684) (lf 1675407238955417684)) (lf 13087408144)) (node (node (lf 10773096719422698307588) (lf 12818907144) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 53332287348761) (lf 91268592222216) (lf 53332287348761) (lf 53332287348761)) (lf 1056831) (lf 1597504)))) (node (node (node (node (lf 1204359) (lf 1135020366734786638) (lf 1204359) (lf 1204359)) (node (lf 58827026571307) (lf 666609717040283660) (lf 58827026571307) (lf 58827026571307)) (node (lf 68725987057755) (lf 8560172030501967134728) (lf 68725987057755) (lf 68725987057755)) (lf 2105473)) (node (node (lf 1155085) (lf 837755296490520604) (lf 1155085) (lf 1155085)) (node (lf 138001260109995) (lf 111057050353700) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443580645) (lf 6174507044) (lf 16443580645) (lf 16443580645)) (lf 3522863)) (node (node (lf 10182728842672787832836) (lf 113261241024556) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12175328519691862294538) (lf 15570821224) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 129755526299716) (lf 7584211023) (lf 7584211023)) (lf 3473761)) (node (node (lf 270359) (lf 119860995244116) (lf 270359) (lf 270359)) (node (lf 64327672045651) (lf 1004421477716131914) (lf 64327672045651) (lf 64327672045651)) (lf 16577781975) (lf 963877533110681628))) (node (node (node (lf 2483200005) (lf 79169132494864) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723179) (lf 122604942393356) (lf 59927477723179) (lf 59927477723179)) (node (lf 778319) (lf 9395732492) (lf 778319) (lf 778319)) (lf 3260675)) (node (node (lf 11610988677) (lf 9297996768450533867548) (lf 11610988677) (lf 11610988677)) (node (lf 68723570745373) (lf 122606687060006) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781927) (lf 107763280150566) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 5838921751) (lf 9298140892434703007788) (lf 5838921751) (lf 5838921751)) (node (lf 129755929673868) (lf 107758515421244) (lf 129755929673868) (lf 129755929673868)) (node (lf 13577380161132323242064) (lf 15570108496) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3342701)) (node (node (lf 1826971) (lf 9298113889528636407886) (lf 1826971) (lf 1826971)) (node (lf 134704738771155) (lf 115455097012306) (lf 134704738771155) (lf 134704738771155)) (lf 8255135803) (lf 94568939175980))) (node (node (node (lf 13355786375) (lf 9298140877041540218896) (lf 13355786375) (lf 13355786375)) (node (lf 11142112669538808283150) (lf 12819005460) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 942181) (lf 111060607123476) (lf 942181) (lf 942181)) (lf 3326229)) (node (node (lf 1187857) (lf 8265096193911231774748) (lf 1187857) (lf 1187857)) (node (lf 1614019) (lf 1004411579963850794) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 11409162282) (lf 15906726091) (lf 15906726091)) (lf 3359055)) (node (node (lf 3959644179) (lf 1135009369000771642) (lf 3959644179) (lf 3959644179)) (node (lf 8781650092016033906830) (lf 909834889686761540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 134156257230956) (lf 16577896691) (lf 16577896691)) (lf 3391869)) (node (node (lf 10805813393) (lf 8855446081551400173658) (lf 10805813393) (lf 10805813393)) (node (lf 103366625961301253300994070) (lf 1099008066416705644) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 114852675792889672658419772) (lf 119857706909750))) (node (node (node (lf 79174032212100) (lf 11677319192) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466517) (lf 1044916484390510612) (lf 1466517) (lf 1466517)) (node (lf 1925283) (lf 11408850980) (lf 1925283) (lf 1925283)) (lf 3227941)) (node (node (lf 1204243) (lf 138546787123240) (lf 1204243) (lf 1204243)) (node (lf 12027736550504854511682) (lf 13288333382) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314358828) (lf 13288128572) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3227993)) (node (node (lf 51131384569869) (lf 14630469696) (lf 51131384569869) (lf 51131384569869)) (node (lf 133605092925651) (lf 909835982755938374) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662549) (lf 1098986069003305028) (lf 16443662549) (lf 16443662549)) (lf 94568939094040)) (node (node (lf 10773348923200854310916) (lf 882810539452432392) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564384981) (lf 97865662087176) (lf 14564384981) (lf 14564384981)) (lf 115457138689183988937637950) (lf 131952334995520))))))
set_option maxRecDepth 524288 in
private def p23088 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6b2339c679035919be33981ac8c8719bc0d640118c86004231fc63f002118e631c80109be7079c2488df285370b0c14d440b8876102a1f0c43d07c10f7e21e83de87c710f41f1434d887e0d3218dc2db06350c7e16d831e86330b6c18c437b85ba0dea226c439089931ce1d88c729ceb077473a4e6d859239b217cc2df05f113ee22184fa9cb307bc72c4e4f8592393a72fc2e51cbd38ce0ed8e329c0b18ac7024e3989b238e2712c56d1c49374616b8dd09ba712546e94e9383c2116214cc2c3053137fe16c8dfe89ff0b2c27f4e91894236da137c2cb04dd09d6165827486bf111c1af422b83e208aa117c1f1045d08b60f8822c8827110c209432d85c60cb21acc44706b10d5e223835686bb111c1ae42ab85920aaa152c2c905490a8e16482a2841b07bc106420983de0822118c1f104610e46172839087170b941c5420783de081a189c2e106250fbe22283ee87db11141f643eb888a0faa13ec1f304f908ce0f88232862b0b8418a431185c20c42186c2e106190c3e170830e871f0b941c743e7888a0f9a1f4c44507d13a3e2948da88837110c20d44178886105a20ac44308291066221841888ab110422a44538882114a22bc44108ad39ee1708e7a87130b941c44e4383e2390a746c52b0a9d3a2e0a7871d0cc71d643314271840e083425d82709d1332642eb8c929d0f09b406c80d100f519c633881ac9d0b0494616cc2d05dd1a263ac86888d4b1d643524e838af20bbc740c6c70ea539fe0808e669cfb19743a94e7b80d2130418a4e7983e6171c2e0827c9cef036406a802c85df0b5c1774e75887218ac2264e7398ce34240bc8c489ce317142f5438d85ca0e32737c2cb01a213fa336c6bd0cd939860ee8e609cdb171c15244518872114217cc04905f139ae2938525090939a621c81d108561132733c2d70082048c61682ee871b15b41c64e65950e2f1c1d28b7a9cc7348463683a51a950e3608a838c9cc310e4315844d1c12369a153c2c9054d397e086838e9cbb395c72c4e5b955e2a9c1ca8aaa9cb301741064389888611141c44e57897e12ec30e4e5584460a92729c24918653946172810d0719393e2e382a69c9b0b941c64e4b8e66192638b86489c1f0b8425a83108e8707bc25b82088d2f031c16285210c4e0d9c70785410e861a5a724c0c704c90aa616482a89c8f0b242e382a89c8b059c0cb4e4389ce02741184e4183be02dc07c4273859609ca71fc48d099514ce299852f09090bae16b82ea9c7b1234177464585b613643228e389c7700f41784e3983d6023c11042f189260bc2363c7170d8d197638b865c985b1b2432fc6af0cbd309e0f0860f0c02115a60ecc27185a0e8c60e4dab898236aa71bc521058e031c1314e3581a203e2169c6230582077415d82d285a318941684e338872189c1b3844e9c630b5c24982ec9beb124401a8df49bcf02246f34e2f8b8618b430e4e2d85c2111c22283149c2b078c70a4e2b8b4616bc30e46a182920ecc09140fd8eb61a8207bc0fd036603da714cc5b029234626c1c0d301e932966528499092a360a652cca50922329a713cc89041e32fa712c1150721191e32386c09c0b0b047024e23806e0bb2710c3f307ee226a70fc4451b6200b40b181c89c3b1ac470dc7670d2d38660da81c501e9385e38d86698ec219a22e1c5c30b82121270ac0d101f5384e6478cc3041e3022105c1ef041536ae0f78daa9c2317142f64e0f8a42080c132435b888e03741ad4e0d81a203da705c43903ba38142278e098d721c8639187209c0f0b14702c1dd05a916fe0258db900590a662df81610531380e22182c90ba218720cdc5850bd506660cc81af033537862338de109f9380624781fc9bff12bc02b83049bfb07ec6fdc0771bf319f4323c75d0c8d37de295854c9beb079c6f9c24503fd37c639d867e9bdf13d4232857a9bdb079c10a81fc9bd708540fd4de98bae13f26f3c03101c602926f2c63b0d7d378e2338de18e6e1d6c3934ddf81be01f26e9c1e70076374a6eec4d509f1196e0f3823703fd190636286410cb604926edc0c3031a063c0e44dd985da13f46ebc6c30e771d5c39d4dd58c821d442bd4dd3848e07fa36ac6d50eb61afa6e8c49700820eec1784dcf8a8a150c30e4dcd874e040c0924dcb893207fa6e4c1251b8f1a046e2c7410cb51546294854c89ff14ac13944fb8b8a105a042c0950185020e042801301051166220845888bb13fc22e84fa8a97152c30285509b87135427e4dbf88c213226dcc109020e0722343cdbf0d0d0d6e29a835a99070b2c13845f1847e320a2f7c5ef0c0217c2004c009000636e26ddc44706b51d0e3b387428d971d6c36a463b8c761b2a003c007000a36ea6e0c6cb1b7f1d6c3974cab866a32aa345c75b0d151b3636686d68deb190437a47318012000425583028c7b18f43984dbd8996118c2b94dbb8526155c13b46a38c821a8a366c63d0d9936e626a831c8c8b0c74322868e8dbb18842a0426d859609b2322c6450db936de1e58db585be0be26d9c71f0cab1d1c32a4db18282050c0164daf818e03aa6d6c54d093a153a6d5c069041936a6221832306b5369e16082d29b4b30ec1238ce49b4730cc64b8da1848231fa6cfc1b10372065a0fdc1e703f53676686853b1a15366e0308065039131ce1cb83a918e53666124823f1875365e11f824518fd) (q (ReplayFast.packedGroup 6 0x86c7874f91885a061a355c6a50d553e3e24d82ee8b7f02540f885be9f1b109c21289d69f170d844694f899896091c64a4f87992235441238c468227075c0a94111822604440e44165832e39140b282309f0b005400e80809f070b240b381c89f03059c154432782d20c9c20c43df83760bec1a883df06de10527bfc42907f239827bec131025600b279cc22f0a5a3ce27bdc53501ba0d727bcc23915193dde6438c3f0472336a7bac6a90d653dce04a869589c208ba348c521055a086c12586910d2a386c35b826303423ae2758c1dd1d6117ce10d82ad04961a4434a8e1b0d6e098c2f98da69ee314647b7c0c104b13db60ec8e370c52386c35882d49e5f189c0ed8f2e8ceb19d40744f6b808a030a337c37d07d5052e337866302953d8629a8f609ed3069414d4f678b76178a0b1c04700f904ae0b1812b03253d9673b827286530ca41be860b082d3d8e17282e308293d8606e827286530df420a83eb065236c27afc35b1c861a3a7aec3231eb93a7e74f80ea9ebb18043028f5b88323d660dd8dba9eaf3b740c34f558cc619ba7a9c48d05d93d4602580849e9f012c0614225844a320a7a6c15d08153d2e0dd84188cf318f433c4f49898201a41894e9b86fa0c4a347c0dd1d350046110805300221a3a7a3c63d0d813d161fc8e749e8702e46c14f1f85923c7a7a0c0471c9200b264fc0471c9201ea60ccc19199e083c64f4f3f837603ea79ec2b91e6d3cee33186b505a93ce62738dba9d9717147654ead879a36d2611c1dd1d592fe61fb813d08a20f7c37c871c97e7308c5f9821117f13cde6d381871e6b19ac35c4f33819203a2798ceeb05dd3cbe28f80c91c793cb66a08245191d3cae3188ed49dbf183476f4e1f8166387a786c15b1e193ca60b1816500593c9e0b581c89e1b0adc7864f258276054a33ac6550ce91cfe328873e9e47086c66d4f218b3a187278fc5cb054e159e2b3861c9e3b148c1314f1b89963c6631e867c9e2f1ae439084509e2b017c03e4f1386fa105c30583ea9e230af4168444f885a188c2274f0f82b63c362de829a9e1718dc22b4f0989c208b2783c4a71b693c1631b8ed49e071894780cda70bc63bfe3a086b29d5f18bc7574efd84360a6a77dce8f0646036c06b8415070a00b277cc5c51def05a47654ef589d60cfa098c0bd0262064a1a5c31706953bce3188ea29de3126c777c04305d23bb60fe8eeb8d0a1b22774c66502a5385e2168e169dcf174420d4e1783a20d9c0508e331c2e1c7c0d3865501d10f8e2ca813f07c53b961b38eac9d57147c7554ee3818e369c75a80e89dc3034476fc22319053b7633687629db701741054ed9847632da76bc4b704153b560f084569da705a420c4ed1837603d2767c15d084e3b362dd840c8a83032428f80eb042a1502765c32308313b266f884fc9c2f074470b4ec78172077c75b4ec586460d6a761c0b901f13b061918ebf82e2174420c4ebd823a061275dc61307d9199e0a686670e153ae63148da69d6f034c07c4eb58cae1ae2759c0d1190509366d3824d0d2a1ada758c62b1b4d163e289858f0bd1385e7198e17030d3abe28685509d3b034474e4ead8c56369c704844e9d5703241a54ea98e8a1502753c15b030d3a06740857c9d4b171420c474b8d761d2a751c1e308ad199633286b89d430dc42054e9f8dbe194a74ec52b19053a6e29a8c829d33148c1324e97981a300c1d78c149d2b1bd43624e5d8b76102a6d9cdb301d539561098c949ca704f40a74e4980b2016c0e4472b835a1caa71ec0e90a7e196632c874a9c4714a41ae4e0b803a01ea703c4971d05380629485469bd303240754de79912125c64c4ddb8c4610b42264dd98746316a6e5c52b04dd36f62f084910bc536be0258dda8ed70b5c6ec4769891636f2138c1ef04e11d9e0f78e5c8d4300cc3504765892237a23b0c2c11c151d7e01b8e3c8c8b023c322475d848a394a3adc2c71c911d661658e5485a30b0416842f185ae0bc23abc2d71c451d461208de68e8f00fc6e5465b8932196a391c1e71c011c5e3158e068e1318b40cd41f783ce07da16ac2c105a9098e1638262844307ac110432185b60c8235ec1d91b5d113e21c844e85ff0b6417f430585b20c12147c2c5051d08160f4820484cb0b1c132425f858e097a18ec2db06390986163826083fb079c0fe41f983ce07e20ffc1e703fd09de0f68276859f0b0416742cd85820b32176c2d705d90ba616b82e886f30b741bc430185b20c02181c2d906050dde16e8376881b10ec206434b887e0d2a339c6bd0ce51aee35e86ba8d3f1af434f46678d7a199a32cc6bd0cb106b639181ac8cd71c8c33546e18e461b82357c7230e11195e39186568ccb1c8c33246858d5e1a12328c6af0ca1004638b80108e271c5c38946eb8e2e1baa327c7170c9d1d163a387448d3b1d1c34e46958e8e1a5237cc7590df11d063b0875e8e0b1d8438246a98ec21aa2349c7610d251ca63b387288c871d9c32147038ece1c0a37bc7670ded1b7e3b386de8d4f1d9c353472d8e821d42388c7410e211c063a087008e1f1d5c38746e78eae1b9a36cc7570db119363ab864c8dfb1d7437e46e58eba1b9233bc75b0ced18e63ad86388ddf1d6c37745ff8ed617fa395c7690bfd1ca63b285fe88cf1cb423347278e56119a33cc72908cd19de3938466835b19dc0d646758cea) (ReplayFast.packedGroup 6 0x8dc7e88ad48ecb08d479847518e5a1cf2398c2bd1fb91b4e029820f1f3d1b3612381fa8217135c3b240099fc60024546810b0d9a010c81046cd821627a45469023091e2d64391410b82162a34811848f157207e433e863d1fee2e0c274c4ab0995042e5469023091e40a4085803503f619ec341867d0c76192431e8734821700245469023091e13a401f810b0d9a27d4369410b8e622ae41658b3d14322a0402e810b08ea082a274d023001213a4546848f03f619ec34186cb0d8e0bb457b8b25066a0cbc5af8a2889d32a34811848f15723fdc274803503f619ec341867d0c76192431e8b0715fa1cd62558055099201dc1b2830289d313a43988ab905920b2c239847b0416007c02e827d13f913a63988aed157227dc16482cb00ba2b54105823308ea009413e4009951a408c2478ab91fee0b2c7f184e9200a002402e820b08e64024583875109ae2b74805873513eb1a140fc4751a04614ec546848f141100267f184e9062e2a344fa8009048e08ec815400989d63f8c27489f5001240145469023091e2ae47fb81fb0cfa18f4583900b140a19f431e86830c9e2a34811848f15723fdc29d900b14661d4456e49f589d600248028a8d2046123c19889ff04762bdc80389f493ff13ac0048a8d2046123c0fd8a3d141a27fa274ca8d2046123c55c8ff709d22e0c5be853b09aa282411a823b04562b72504c1f909f337c427c44e9951a408c2478b0720161cd434281f909d62a342748ab88e632a34811848f03ce1cc45048b6515c20134198902905b212ac7f181fb0cf619fc33e873b0c7a40548058b95176213546e186770bae15745db8bab094e0f0c6da5015941240b4570cab91fee3f8c5708afc9fc7408c5468ab9042a3f8a570d02315c22d943988a8d091e07ec33e863d160e402e2558ffd8a761322570cb2514522ae47d88ae096bf022455c8ff715fa2d7c5814ae196ca1cc45469023091e0b2416589f7042a3ff40fd86830c9e40340528ae1010e4052519ca8d2046123c55c8ff7204e28ca570cb650e622a34811848f15723fdc5128add13ea2b8402a821501c637f25b2c9e9141128e603b8e4b099127a61738a8d1572402c4f48a38941328245b28a2920172ae411a822b151a08e456a4b658e622a34811848f03fe1cc45469023091e2d6634186c705da2bda504ca0915ed28368118ab91fee2d642558a8d091e085402a81fb0cf61a0c33e863b0c9218f4181807709920d945b24a0994121cc45064fe39f6227da51eca8d2046123c7f14a0d951a408c2478fe3151a408c24781fe94132ae47d8873115ee2ae411a822b151a408c2478ff705da1afc3658a3d140a27d411d8a1906662824506808f16bf13641a2831c947b1b243428731151a408c10a872294732ae411a822b151a289411d902093d30cd419884e920411cc654680350076010c55c89e91f621cc419a89fe8d9b2ae48118a8d006a402c01d804300023fdc51c8b5914620ccc5af86cd16c928e655c9023151a00d4805803b00023fdc19a832f146628f43668a3893d32ae47d88009951a00d401d804320462ae47fb89ff13d2281450c8331141a002450447319f6227a2366c345060500261a280090d9a1cc2817caf7205b0cd4592502b944a401451c502995723fdc57e502789561322812c6cd0639408e58f8ab905961d0a810cab9046a08ac57b8b2515aa0cd411c8a28a03f158c726501d8bae1daa80dc5dd1fe1406616482cb202d3bb677682ec8c8f191c177501784b2094480ac4e104653fce7f181fa84570b24165822d1fe608aa808c6492021042e164810b04f9404e36285570e5a15e2808c05500f1401e80381fca01f0254119500d81120292805cff7059612a4255820b00ba2812274c6110592186c1658235201211cc274820b003a08aa804c2c9059608d411d822d15a9401e34186c70ead401616482cb2007139c04e8232a00300d439146798cf2132a7ffc4d906393ff60718b069fcf122c7f346d18dea1b4278dc48f1e361c8a7fdc49903f937e66fc81fa9ff3182430b858d0b693f360808fcc9fcf155c7f34ff785963fd6260806904153fce239801d04153fc624a81ff1be2370a7f7c49b00863f927f0c08b1fc13cc679881fe85ff12ac17f4fed8a7613e27f5c3e51fd3017c1894fe7876615e27f2c1ff1fc71a0c36382ec9fc31a0c32780a89fbf1a0439685749fbb0adc4ad4fdb85923f6608a856d04f93a460278e9089ef1cec27b41f783ee1a7e32680a484c31484130869f0bfd3f4616482cb1fa13f5e16482cb1e113f5604480a88c9b193433f4fbf809e3efa7e9c4a11b693f4604a822a9f9f05ec0924fcd8246371c3914fcb895601541824fc9807e048c6e381fc9f8f12ac71f4fc587ca39427e1c3e5096a0c4a7e0c55d020a0de27dfc4a71d593ef60ff85791f771cb43404fb9879a3ede0278db49f6b155c2bc4fb389420be27d8c2cb1f5f01741034fad858616f43944fab9f563eb44cb836510a53eb61b3836110993eae42a899906c626d2775c04305d23bac0fd456b83e207bc13745678ad6159a112c02d1cee08927d4c6371d453e9e30183ec9f4b078c7d1c63708b13e8605c81df032d3e7e03c8df903f93e760b885d1082d3e6e06680cf00593e6631a8e929f2f3ad416a4f958c6214642f64f3383b60d8c7994f938b2a04fc1474f0f857e))) (q (ReplayFast.packedGroup 6 0x25e2218447012e0cb23b5c447178a2eb45cd8b850a760d144cc466d944e402c51d454997be2f6c2ee8b5689fb2e9c2048bc4867f278c81e89c685bb0cfc16e832f2092110c22384df065a021c197900b16462bec7a986c90ca2411c0548af502fe2c7216eca630a920b7419f900b16461864303844115162abc27e8a9920422a9c3368aab1cb61dac55b83cd0a8e2a8c29d844b13a91dae244855502161d4449e466d9646402c5458aaf09fa3bd454c44fd89ae0904044848905ae00f449c8ab70cda2aac81c8aa7073a38ec35f86c90d861bbc328873b050602a427e8a93084e27fa336c939156e00f426b824101121224220844307521dac17686bf0d921bbc328828301522a4c213842d13fe273c1e38aa68bff19b42ff4a1d9e8e38fa49ec5d70ae524e616b83b50216375c71d454985ba2ad21b9c5550af10b7619f8b23209a2b6416e8a8506e6111422384ad09562a721b9d00b15d200ec1b98a1d171608546f586830c9201dc0718bb486e7111c247900b15d200ec220837303f61a0c33e864f0c7a403426480df0a72412a1b9c211166a2b4216eca6315b2135c19f900b209a2ba401d8b23091e027c30c86070a92095416e8b1120423e7c57d83c7163a407459742dd83ce123c16e8fed16010b7626b84ab16160b7422284430a762d6449c837312792b6619f900b15b12ba6123823915d1413619f900b209a08e456c504d80762c8c247904f0d920bb4826504f96461a14820504d867e0cbc57d504b9f562ed2824c03d15f5411e57a823d15b139d61a28302840b12b40298213040937ae2478dea97171114223805500a62a765c88e7b15a129f6270823094cb12b42558a891cf62a723afc2dd07461d7a4f6c1dd0c560b547048e74867f2c8c19f8b8b14fa29bc4f68a8714fa29a41da848b007a0bbc35f86cb0116299418f8465076a122c01e8e8294cb0ed4245803d05de1b1439684450886102453a82e51c4a3ed45325005888a111c25684ab14b239ec53549ed8c0e18542da904314ea102404f81c7036e110c538904514d6408c80289eca08b110c22383451329410e2228443205b0ef48164fdd802e36d25c5c33f1fba2e2a802c0f501c621427eec6070882111430a85b50796101277ac3cb20092e2e04f833896bf11942308b5e96e7123410a84ca8c7f111422384ad09562b0473d8b5c820b0b6c5a081050c7d2cee2228447159639ec5c34b35808e3f8a598c445088e2b4c73d8b92952b11142218fdc93b7013c457c4a51b690dd62228447095a12ac5668e7b17150cfe591858d1f1e298c822833f17822dcc1ba839716690dd62c68b2314c64114457833f16e600f42468f8f1782022c17786bf0dde0dd44ff8b3086eb2a547c78bc105b60dd44ed4b3185062cea1bac3750c722cc45c583dd166b40145e54b3180a21114223830e952b079c557433f867e2a541ce8afa952b3e3c58848e18ca21b24176433f915e3e3c19f840916212376270851a867f110c04f81b7037e0cfc0cb88dc867f027c19f8f8f02fe410c5988a94915f3e3c5cd8ba316c6123401e839d05de1afc3778ef5115e27fc59a48af97463e3c5cd839d174e22bc22089a0915f2e8c04f81b7037e107c21088af032e2382457c09f036e06fc28c8197168e2a8412188ae9deb027c77a5045894e3eda821c4410886410c4e78931085a14644e950438882110c215842f127614644f05041891e00ec0ff4b41881227fa59ac28316692cc601d848f04862d045a78b4b168e102417786bf0dde27fc1418b308c831904175503f888211144d48361135526ee1fc89ba8607015c25783029cfb155473e8dcca07b0d844dc503b8886111c1a2840911ad18fe37a863ea0730f047cf50378aae15ea81ac13d03ae0fdc3118e8b089940ce20485d713a540c620485d7136540b61c58389002e11b46da502b87863e3a814c4a707923eda811c445088e3c026eacdd50d8940861e28f9e8217090408550158882110c47089d30842275a805c443088e0274273832ca013151c5f25007803a030a802c441088a101277fceff0bbd3fde22284431e6d3fb62228443088e0c341878473003a0cb273ece7d0af53c760658f1c93b711144ce49c9888a110c20f8429139127362228443139a10744ed46fd8dfa1b02754cea905a93f9631482ce9d533aa435b4fe380ba02027eec10d07213e7e22284431f153e3e2b183889f1704341c54f3785ca3892798ca371cf6288a780c05f061d3a4e3188e929da3107c46e4df18ba205c41544881857a0adc4404de38c4a16ec7804be59f1623225dbc3c305f12ec67a384c8975706bc7684b958c6a3a8a5c1c4b704192b861218ae096fb18342094b658c6616d4309854696bf0de4006830496b3378c7f64b3d848607fa57ec5c508252b860bc8dc903fd2b76239820a957312248058f1903f52a0607180aa949f022c0524a3d8116135418e4a33807600d45f24227844e05bc1514a19820a09dc50c81fe946300fc149810104421a3434586a30cf609dc22f81fe944b010c7c74a1981fa19ea506c1cf1e6d1d9624d80430ec927fe08289fe9413126c02181fe940b126c0218f3093ff15741bd49e995e22a344f48a310086126c7f28235046e09145128fd7149d27a654689e915ed27f60a4807893d3010c24d89e90d061b1c4fac49b00860bb24f4c1ff046a) (q (ReplayFast.packedGroup 6 0x3d125a2c4b10966187259dc2231be12ce604a8091190521464d7885106c62652598c169082d2c5e309860d0ade39aa575c063039120d641a83f9109d2b664db89a507f22262566cd3b181a038c6234ac983be033c0e44ac58202118a561c27f032927de004820f13ed2afe0ea814e8f13108422647878f0e1e242424abd8e1e1bca55cc52d09092abe1918aab9eba115c0d781b308322a263068dba94cb07443158f3c8ec318ac3b04a4b81920d9428f834c947702541184a238c5a16d2503c1df1e85272e0ae89ca93e707440c249cb83a2061a4e0c1c7036e03e2392c7250d7638123b5c03f1cf90f1e5d4900b15d50e6e2208443135e233c21689b281ff0f440db81bf098a16b407f902b07361dac5238bbd05ba04640c984c505ba2f2c0bd84c5175e40ec1e38b9e8ed703fc815876b178203fc2538fb907a20f74531839b0ed611140db81bf1496064c4668179169d1dae1e8839b01fe13143b5839507ba110422281b7037e2704466819302320f3416e89cb089628fa4e0c3dd0882111422189a7084226a23b5c0ff20562c421cdc0ff20560f441cd83310c32181c2228447098a0cd42a3876b17662f045d18bd90a760d141ee89c08ed727cc30c8607098a151c17d8445088e1dac1ee8409132640fc5cb49f3888a110c4f983dd134d27ce30c8607098a151c2208443178a2eb429d844b13bd0e6e2d680ff17960cc45cf902b177a10241e882fb066228ec5cf40ff92720a044f98afb0736123473380ff140e040c0808b38940f11142218563072127ce4f9839b0b1a110422289ff933a0fdc4d049f38b5a2c5a231c03f1b9207f21e1c24715710e26510817b155d025e1e18acb0712298c81c8ac9012e16b4569839f1599025e1e18acb098a0e2453182dd14462a2481c8ac9091e079c1e882d90386118c569855513e62b0453282ef0d7e1bbc33b8acd09a6025c5628aab16822af24f9cad320722b24307860708860f2c1988335158a2b3456885e92065118e1e185ad15950e26566839b07a2118c5608a65091a0bbc35f86ef0d960e245648ac313e62b14204837b08ca281c18c49f38736118c5608a65091a0bbc364865f13e61b0c39d8333012e2b1c56884d30a7613d42ee8abe93e72b0c7e78a2288c70e245648acd02320f440db81bf098a2b1c4ff8ac50662288c0c9817b078f18643038441088e0cbc80488d087130e6c1e18acb20862b042468a6520862b04222844305ca389455e8389077e2b4c2ab8e828713410c5608f8f07122b4c2a98e8287870f4430384450c2a13141f883c715822b641cd846313e60524447889107ba2b241e185b495b3111422382dd14c6288c810833115922b141ee8993140f0d1456343c787a20fc40e186070c2a13142468a65140e298c54481e715b22b247cf83c70b692b6616c83dd072e0bbc35f863b0dde2d7c33b85550aba2b4c1418abc940f281c5664ac3888a110c081810115923cdc55e4a0794ca0f44246839b05de1afc31d81190386110422281b7037e110c50389a713520c14210805100aa23344f98193017a02e403e4a0794ca0f44246839b05de1b14396811905ce0fc41ee8ac9140e16341ec4a6580862a22503c44508860b947128f9f1f1e2af45318fe715a5118e1e88119088a06dc0df8acd140e2b4c2538463176e288c0c98ac902f60f744664a0787e2181c30a84c50ae216d2231c331158a111422184a7159a2edc56483dd0812269a1cdc393140e3e3c1cd83b1074a16b45de439b8726281c7c7846316d60e6c2d68b6e940f118c57d846307260464222844307763994569838b0712007c31fc4750419118e231839308da0e242538a0688c718fc23185ad140f281c5ed83a71781281e1dc83a1178d18fe1c9844508863f741c544638726118c7c7863f17b60ecc5e5463f87720eb45e9446388c60eb41d08bbc88c72f041cd8bca87a311142238b011cf62aea1bcc0131b69070e25584ad0952070c59d83790c7e2d64561845b170e0f4477a8a6288b701247f143d1895612b41e88b3103862cec1bc863f08b6118c2228443006629946f686810e5a24f48168b8a927b0e9c2bc43d1895612b40e185ad16750de625584ad06f20f441c983bb074a2cc47c78b8a87a312ac25681c316760f442d68b3087a30de4020845b08c63a0a1bcc4ab095a070c59d845b08c6298c53290390b5a010c5c58b3107463a0a1bacfbb03f9070e30a83f1098a181c2da8dd7095612b422d84a9088a110c0e18b8b127a3e3c1e18563200a18fc1c880ff003e399c71681491586396450341c386ea0dbc6eb84ab095a116c25481c3037e0a141408a65200a045c01f810306f2048c6e2868103fa08545c390231cb22b0a1bcc03f05be18640e38149170e408c0248ac3168a07bc02e8edb15c200b456c809519050dd61ba836f07e20a141e843758c7e375c1ba893908b6118c22081030082399c17786bf0d921bbc32f837906f604941fb85871f19375e25584ad1c76375c5984e3b87560dd26ebc393095612b47c78b8b072a0dd25d3c0431d052e2e2228447159239ec5c24b87888a111c5038e7b13e52d66222844706192d5e10a900095b311142238f30955709fc5314a65888a111c5324a9d812a08ba549c21513f528ee5d79045170d289e4de8429138527fe204904493ab010c776493d878e3e7a49cc28514c5) (ReplayFast.packedGroup 6 0x1ab485449d582a6199416644178372105a092c49b13a9028e0bd8125001e028a731c49700820eec7404dd9a10a37647314c399896084461c50a9a152342a856d0ad18da0ed462d50ad87720edc69050ab991e34fc1088cc2a153321c1088cbc9b07078c6c150a78976082284ed09d20e124561fa89149cb712ec72d4f579eae24a2852cda304763692851cd5b2143304c10a8c96a13f24044848361121542763a5906aa137034407a509991fa23bc84bc2b9114541be8378eb8a12b408c44b506f8e9641ba7ffc08f1ffd339e6288c9d0472339a2aec2930ab930ae1da839d18553a0674082eca12707c41295091940a300a847c4991abd423625d820aa117357c1dd8c6a9bcf12b45f6c2111e352fae6f38499093634825f4d08b17d22fac1d18beca117422c1dd83a51855422e61083a71835422610781fca10f14ec6094e559aa60eec6324cc99a4234641d98c5a97ef33246088bf717dd33266648e5518e9332610a820f1991421673183a70776345a5fbc21504222fda841c72d210315542bd431d8daa0c7283fcc1317de08ec5fd507d934626441b089a0a0f730346629079841e324283bcd410476337a83ac4b1093a1342825c5871f713b266718d0b046e32526fdcd1d140a325266bcc0d192208546a74c7993520fd444a4bf398f22fca654c587144531e66548213042a31e2654cca9041e335a0fec053006a37ec0fe456d848e3b2208ac56d022907de044823903ed3c7601f8be899ab335c1a28cd49b2f124c6524ce58b2217a2461cc8f048e310a45bc8c3116d1ab635688c1123a0acc4ad48c39b2e339411b8c9690d721ac46148b799b6343411d8c868d5b1ab415c82af12351ab645682ad116d1a76356869d1e39230e82588c2a0e707740ea88948f1707740ea878a93e7057421089f2a0db26048368982a0e318a416a506f8c5214fa6eccdd918c505360ea814ca0db0d844bc506b8c5214f2800c32306b125d673690011c9d21ae82581d5039e21aa45dc97505620af445d497592ea0abc4744edd8b7a056c76e440b8b760574213840a9dbb3b742f150698176067a833c27d050d41961118252a0c702ec12c42558a220952830c1f104a1417e09981989d7b10bc75e483985620af441c505d83ba114208ac115071d1c1624d8704a0b7011403e5059835e115a6fccdf900f1415e08683cea0ab04a40c85023a0462252741c1671d060a9a4b4c2af12d1414e0868136a0a30ac445b431589720c52067c0d306b101ae067806aa09f183415390469bfb00d46fe504d87020faa825c1dd03a2075c43350499e6e0f4a823c4e304654116210842b133d257625c830c81e706c407948c5931e231415b895ca07f0af44d64953827a04ec4a94f539ee63d4a7fec1b11ff9230e44481cb118509560f88254a07b02ec07b503b812602440e45039809a030a819c063062140b6271822ea05710644834f3f835e3cfa813c1bb05553fb60d88feca0470d844464e7b84f639ea80ec3f910ed1f1e2018fa48f8b1f1c3e28484a01312c4268500783b60d8c2284e35823a075415e842f05a21ad435c86630cd638d2802c1b107d540060b7822e9ffb070407d4ff3885a22b2095c0b901ee03e45b7812b0326011c7cd4fed838203e21bfc37f07d53f9e28685e89fbb06e427d4fcf87060c8c2094fcd89b6146a7e2c4e315393ee630686050bd538d671a814e957314c455c4f9584f60a9a7c8c38316613e3e0b38e4e9f1b012c09b4f8987d60f9c0a183109ee70b9417083e69ecf07cc172856d0909248e1fb89229eaf249c1b0891e9eab01140404e6583e207bc7324f539b620fb2797c3ed1e5e0f9a7a3c099045d3b7676e81848ce31aa43384f45823a06221f0c13f07c13d0e02f83589d87077c7614f3d835e105a798c42d057a3982797c141071d3c5e1fe84589d4f0acc7534f1180860bba03bc05500ee409a77acdb902893bb67aa814e97fb05c40b5838e8e0b010c7f9464d806a010c5fe44f789ee19fa2ffc7050d65067e0f180f8833b00ec053864d03f5062e0ae8f571ecd06260c4819d0315055621c85ff1b9105460aa819f02a138d60d281848d43040435046878776281229bce350a6e03e2264c0650419081625682050d0e1322775c013200d392e0ee8e4a9dcb1a947c94e0b802a382a771c1e308b13a2e745845081e70704079453781a614da725c62b1e2e3ac203bce4b00ed3b6e01280c2815704441c840a78156000c0534e8384fe064273ec05f1c1d39ee0b382a69ccb03441364e5b84d214da71fc1df01f538ee04581049c5b077c0c84bb197620bb250cc8ff057e22820f6c125001e02a2082c1ed020915762ae8a18844b15ac11243c380760f0a712c4891ff9388e01e82ec95c300ec5704a8180622a0270bc49b1dd537b601f8fcc9bd73e246ad4dd786ca3cba6e4c1d11f2137160ec8ee28ecf3ec43b34b59875e2d623c4c1d10f11272e21089ca8d9b00ec36649cd807e07f24e4c9c913992f6e15f8e1697b3076c7724bcb806a37aa5dbc4a7176d28ce0218a3297830f047e24bb38b8e3e525d1c1cf1e21113e0e8844e8e8f079c3a34b8b849e3dca5c3c4031f312b3e0698e22812f025c5674b6f835e06ec07c4b6b96d62dbc3f982af0f4d2dbe15882bd0f292dae3f18801056e1e5a5afc48d0ead1dae1d3876a96b3125c1774b4f883a)))) (q (q (ReplayFast.packedGroup 6 0x6ac36a82ec8abb08dc2ae4321887e10ec04784d906411c5629d843f08720da4376868516ad0fee21f8439221e0da417bc6e50dad000e00183fb05ed1c3631985468dfb18cc243c59b0b690fee25084a5090e152c29d83fa890f129459343fb887e10ec21c8999136a2abc4d84301887a10e41fd42f780062cb424384a11562293401d84a517ba091c21f843b087a10e417b86fd02ea2f542eb84350e1a1c5431d865101522a04053800b142e037c1808f1517191bf6526843f08762f5419e86fd11920c8c46746fd82fe2d42243c00309422ac42528bdd090e2cb421f843b087201341988bd5174a175c88786db0dae1b2c38886e50e6e10d41b58dc302ea037c11a823b010a2b9a001c00315f100be21f84390a762af41b48b690dc61ba431d871105fe14f45ad83b90756299c5e08b6c80072cb4001802e86370f944f7833706461d1a043c43f08724422001c487087e10ec3a486bf0d9218ec365868505fe1bf418b831b0632000c043808f08ca2a3c5048a1b15fd282611a8a089437121c5548221161e2c5423583e513de3afc1188ae5076a381a4f7c43b087a269a3a4c9f505d20ed455646fd95fe121c1108b05162a1d244f790fb0dfa2a924f7c04315522c3a3a4c43b087a0f943a38323134d1d1e21f843d13251bf61bb86f50d8a0ba231cc6cf0c761b6435f831b00060bb2110c43d08720ebc17486fd07f506ae21f843b221900be596802f164212740d584870eae286c4f780431c6106ae36287110356286c50a83b50a7906ae35f863b08da121c21f843d006e2aa40d583af076a0eec5e48bbf14f62f048198b8883571b143888b270a7a2c6a017cb2d0356121c21f843d005e014402f822105d21afc362863b0e220c0429e8b88844300bc02f8051035610fc21e83b504421afc31d830122222a6a110c9f5155900be0178163044117f61da8bc884430884547453d887610e488942218356057c11084f31cc62982110c9f50d921a143a38a60835700bc03685fd034606ac2fa82210c7227d40af86bf0d921a1431d8ab3093a3a540b18a830e8e14f43a4865701ca090c5a94e95887e10f4028805f06022e3a559c22113ea1afc31d86c90d0a01b421f843d156629fc0b1805100be0c045c64ab38bfa068c0d585f50e8e14f43a4865701ca090c5a84aa987463a52110cab3156100be06f802f00a2017c21f843d087218e41b586e30c760c0454d402f81be11b421f843d0872445c1d783bb074600bc31c836b0dc61b9431d86c11c6200041808a9b14aa2a945e08aa8805f037c243843f087200bc11082eca22f037c24389e69d2b0bbc74a8377887610f42aa8376805f010c0178ab3893a2aca4f3c43f08720dac2b082e8805f010401e802f08e211bc21b89e7149a29fc07880ef1b7202bc0164abd887610f42aa839f222e2af41bb5117887610e42eb839f086144560f1807ca223010c21d843922220bc436287111712444e2eb8430a2230ed45c4510f887e10ec26a831885ff10fc21e82fea21b022c18d510b82f610ca884c53b06d1441e31d8fcaa20b10e421f8996a20718dc229503380aa0c0231cc43f087227d4110c56106d5057e21f843920650236345808d0442057c31c431f89aa0c7a5ecc42d057a2f6287fc06921fd440626784cd0909366e6cd820aa1ff130418850fd8b3e0fb287cc52b09fe43e41374fbd89323ef206ac01d01aa083427f45658ad2159430e43ef8b3a18742b483ee99430e7c65050fb876a32b61d18caca1f30354118503393ea15841b446c39c1e12d4819806909fd158637386c28abf15842af861c9f9f17247e74e77825204bc73b50f78c6637da4b8c9dd056225c274cc0cb1d3143d615e89f2a1e716642cb84848a7f147c1b2853ea1e3166c1ff85b48ccb14a431b854e822701cc08986651c0943be3329070a1d7189c87550ed8c5a17a2875c1db06ce1142874c09f13d1439e2cd83ec9fa701347e950e59aa635641d48d20a1c7137c19644bd897a1872870c33d115e0ce286fcf4904e614d44ae50dd8ad600b473b805d04e509d60f78274a1b707646d34e559f2e03a208fcdc7023d33260318356987b30f472a8cc8a15b42b468d8d590776319a86cc3b71a2d435e23484730a35435603f805900be0d72031c31300c636ea1d2cd1b1a8e0e9463350d38a3217ba868c1cd057e02840c55055836606ec05b8e2d20aa04bc7cd50cf89ba146a866c5910bdd432e0608198a193161c2f750c7899e13342e150c581fe2c8a093c6330a9d048609380050241430e25a84d0a1831374715489f8562227a47fc17b02fe316247bc8a111fe0adc47b48eb856223aa4c7c6270c46263a85fc9b713020af4468476b89321daa85ec48d1c45396e2718e5a9b2f13ac6cb437f8b3a0dfa5acc03716b11b3624a86cc9f2317247c84e7b8b9639ea85dc5c51da50c9e2e6832684c30b1c13043299ec60ca277dcf631df541d62a19074a17326d44d8842111a542960bc819c9b4b0ebc5024da3802e007c0404da19b4642946d282391899366602f8080925f12c425084d090f321e449983f7125d30f666483af076231b243dc3f307f221ea344c6890d6930d66cc8da1186a08ec61e4da1848e368285bc0190042020285ac361102542ce6478a051a2942c66488d4f042233123c6c3f90f1942be7218338a10b41c4332814c9d03) (q (ReplayFast.packedGroup 6 0xbfe735854e83474154720400383460bfc20080030e8d0c0625a830c85ff29340d1d1050007068c7ae80028347068c17f42d183c611520d1c6350005057e19880f2800710e4001815f0635000e0d1815f000610e4191859d06fa2682114c3231eb5068e31c815f82be114c1fe800308762abc4cf415f955e27ba088c1710ba20a9a017c7630d76369a001c02f0222000c21e8439104a209c21d89d90ae217e40d185f50b16161c2c089dd1572262c0af82290ec61aec16842298726177c2758323066e1bfc19e415f887a10e44ee8825104e10ec4ec8971057624dc6f8822921e6380a088caaf13de00be01781b302220bfc2008458822300bc0e284370006057c2af839308720c8c557835705c20c1c2cd861d0b9a044419b84a3101e12120afc02f06aa0d4c2e4402f82be36a40af802f20020f941a7859c82bf0c040174111894e36d400c8484805f00bc22982fe810f0b8c2518a1a805f36a40178323010d00be00183190ac6184c7b9852d0a6200bc24240878006129c24f832b010e2d840888b74810f021c8878ba5153e14ec0af40878d961afc36b86e5010e27d4558432b8006128c59343198c261b6c1f5834f083500be21c8aaf101d000e18c832b08a6000c18c843506561bac30186cf0dce2cb421f83871321000e18c843506561bac30186cf0dce00bc0018b2d087e36d4009804f08aa06c41f68e0f0bfa2642367c6cf0cdd1bae21f843d13261b9e1958aaf086917f65e683b314fd0e1e1c383af07562dc21c3c5fd16d90cae21f8439132e10d418c800308721b9c1728639070e203c55c86eb060e10cc242832b1eb51bae55c835706ba0cac0e090fd09091b9e21a83230b3a10d220dc1b903822a2420d46db87d20f9c0e0861306b91b5622a859b20091b3e0d884548a7b18c4229443585fe293418cc435087610e44d7853d0632172421a86cf087a10e41f289a88d9f14f418c859c8c7310f421c89a88b930d5c1ac860d1e95167620984150c1a3d6229ec43f087210d44cb44f582e23b9a259c63508ad10d620089ef06322aac2008746886717242e6848487f714a46dd43bb89320e7c2ed908086ef3fa479f4319887a10fc18c83231326100421f843906320c8c4cb43518c5e3f9a190c0d306b90c6e21d89ae863327bc180c43b087210044d742ff887610e44d741ab8966167424241118a760fea017c301005e044429d8b2d087e10e40d582ff07260ef45df837714121bc217fc02f0356044400183188357044429d8b2d000610fc21c81ab0e2a0da437487110a7a0e4c1dc8db5009e29520d5c003165a06ac1c983b905f227aa0d5cb2d0916044429d85d70a7a1c44389873d0ea637ba017cb2d022206ac5b88b2d022206ac55e8b6905fe0c0429d843f087200bc1b484750dda3fac3428a0116ae2a5a17fcb2d022206ac29d843f08720bfc18d8b5a85ff044429d83fb165a10fc21d843906d21b8c374863b0e220bfc5c48b7f0bae0cc421a8a3502fe2d0a18dc2ff0d9e1b9c1b44301965a04440d5853b0916000c21f8439162a0da437486e50dd61c0439c87330602131c1c983ab08c213d42ec8b3f06330be450a87151559088602783c51b6906ae24580870dca1b043a44111965a06ac0888b7704420ed45eb422189162ddc1108bcf05d21afc31d86ef05fe0ddc5c7831b178504460d5811108662be41998b05087e10e4596848b06a20ba436086e506d214e436287110d7e1b2c001843b0e6e0c6419084d314c2146c57285d508610d4624583b507760e8c5d08a7b177e1cdc1a882ff17122f0423a847b1fd6298450a8ae50eae1b541904351887e10ec31c411183560ce421981ab165a122c36d835105d21afc31d82ff15fe2cb4515848b13ce038c4fc848b05d21afc3778377161e2794088435183562be2088c05f087610dc21e843907ca3fac780847506460d444ec83910222005c88a46db95f2122c21f8439076a0eec5248a7b007a0bb435f86c10c761b9417f870f06d62e24023805f1bbd10ce58a81ab165a122c1108af88357000c596843b08721bec5938335065e1bcc5228bc9173a06ac36d86d70dea1c443728a1714220be41c9843306ee05ec5dd83c514ed1bce0018b2d0de60e4c50f86e30d9628bc0d58a490772282a517c39317420ee47db8a6c943f000c379839305f22cb438783b91416285c4f54a0b9f6e287a387ca49142e2852379c003165a1c3c17c8a2f06ee1bc437986e50db228ac50b81ab141528be51582f9087a28bc0d58b991416285c371863b1f96299c5bf4a2f85f21b6c36b87110dca285c50a82f9087610e4219817b13d73edc4f54a17887e10e450b470f887610e41e583bd0e1e1bcc1bb8a41177e2e6453981ab02f61b6c38884328e1f10ec21c870f1506292450f843302fa28ba541c70f0db210ec21c81ab1742442c5364a6787ca2672530c43f087628ec54e8ebf06b6265237fc04d1b691bee5938b2d087610e419a832f14c20e4c18086fb0dfe1b2c377870f06ee28ac0d58ba1173210cc1e2817b14d929860018b2d087e10e453083ab14922e840d586d70dca0dac07182f914292986001843f08720c0437d86ff0d961b9c1b58a2b0356038c17c8a0a949b18d42294a1b89be121250bc0e306d51cde2458737049e285c17686bf0d960c8456b4a1780862a3a504c6e506d11cde2458a2b007a) (ReplayFast.packedGroup 6 0x76c29a81f3047e308c758834b0fce01c440c8421083e1e647c7881e847f14d40f882750fce08fc3e0906104a6027c2758dd6847f07c43dd8dd7047e091464047bb83e208f41218c808e571fdc3bd87ba858b0b140f981ef03e218a40ec8cf519be330c14a8297852e0a24145872a903707bc0f88dca8ef71f4c0f781f11b961f4c29a8e650ef6206c3bc877d06c6207240dc47108f207bc26890aa8ef71f4c73287f703de07c400c882f0ef23a1c70947798fee1f4c29a881b0ef21dea40dc7f70fa614d41b38365103525de3b883670f991db63ba8773055e1db23bcc3610ef11d2e835874b1fc9205615887c0902320443c882af0f81204615682b90f2920363e18801056a1f8a404c7c9055a1f9a13ac1f303e20a8c15281bb0c1a09d2403c40308a50e160ec8384900b0ac486d453581ba14d413a47c5890611c423f84790f891fde3e9856b03de07c413687db8366181422b47b397ee1eca3eacc430472323a3dbc1491bd91e160f88f76831707c4129825109d6027c0c542558182095205bc0b720c11dde0f8851904a51bde0f88a0880e305c403846bd83c2064a0d1c01b03451a6e24d90888cc312dc72c45df87ca3d222e8c2a70546139454e45cf81a603ea2ccc3ff21cd131e4db88d1084e26ba23ec4ad091e084426544778936123464a446f98ca17e4633443d8c2618142da43e18b32130a1ccc04900fd0e5600d85cb0b9e4402172c3af073235ca171c3ab07520e546bb42e1884a10bc21589e085bf10f473941538a52049a038c1f303e21744155402b8c523aa200dc01b02a61fda011c1d521de2afa00dc07100460b7c23b82e50f6e2044201880705c2006c10982150b5a083463b8c7b074631f200dc7850036008c0408071005611f416f82e50b5a2fa43fb87db0232177a170c0710806201c00d8023010211bc23b802b0a72134416f82e505c230a460f85ad074630ba170c7b70f0a006c011808108de11dc015853909a2282c23b8bf71c2a08220a9c02b142e0b8a038c47d1422008c00d80808057205401587b7004611dc10687f705c21f6c3bb8acf1cde20143ea80cb0a46080c132869b1c361a943588f930e2e20244f5881080571f6c038847d0036008c06f807f142216b43fb847d0036008c06f807f142200ac16f82e50d7a076440889eb08061e14404880712a6054c2ca8be90cc204dc37b897707c22032171c47d0e4901c64f3847d00da28440118477041a0b842d988150f6e1e143ed8e6f00e21f541018cc10fb6205473787d504060b84567880505c628bc66a848d098d28be16f82e319a20d1466944c7840612ac263872f1d3218ec34d8ee50609282e3bb80730f6d1c96315872493cf1ddc3db80730f091e1e28882528d7b1ddc0ec847d0f0e18ac2288a0b0e3e201432a89e70d7a1f52505c0c906c636cc8034a018b8e1c224fcc623089927be30585ea904f412c2a6482183aa41c21f0c37107c11c96392905c8f3f075c74547878eee0d8c1b3880514162052240c1df016e426a23ec3f113de11f21c2c51f070911f61f88a351402209c7cc83f105be0b944fc8a010f3e11f423b846f09021e1c01582df00360b944108137023a31cc638839518dd28061f88a01145d28d640483f70f09285e17082e306c20d9c50b4a2f8f0a0fd44034a2b839e05740c245e18b7618942f04a0d8142283250fc1bf0c391cf6841873c943b059c1514a1b806a125427c81fa942f20140678776942b441c35f4a11981a008c23b87b720f208346624a0b85c20b8c4ec4a0981760942500c2df05ca27e62c683ce93df166c7b949eb8b3610047b949e78a6a0b8417180dd06bd27966c58d790746364a2f8c9e50be232c24f2c237048a33ba4ecc52906ad25de0b48f6292e336ac7b048ff9e1a3dd45d148eb8aca0e3a470c3611201231626d84dd0c3920de7988836917b145c2838484904b099c7938a7c8ebb14cc24284e119051d4e26d84e11d651d264628749117a0af44bb4749855e23aa3a3c45508a606cc3028c828e73166c82647378b360faa04cc4e101311cce24684ad17611c5612c809504a51c4e2878252813329f4116809904e51c3e02083b71d090c5629483148e03350c69d83af1a291bee06882728de7034c1fd46f189c2093c51d46ed985a0482375c75d192e090c62646e791de211c03988768dcb28745af44cf899e43ca36dc20d0e86018464146d7a0221a0a073ceb501cd061e0ad82b7030d062e213818a8d9f090c502434b8d721b841b2851f01920d2c06483650d721adc32b874501d214fc04f86ab89d60cf2354c4451e411a660688ec28c730df47ce45fd8ace09f21c2c36520dd05b60b683850829068624c8b3c81db077c0ca40e781ce068407645f9875a0eac63645f58c4a05742138a0c8b7b032474f8a4a8537172c7ca425fa14e1d0c2a741a9856a16f410d825f034e06a414d86ab051d097e15a821b0b7a097c34d86990d4a1aa47b4828e82a305440ea8f3a8bbf04ec0ea90848b3b3bd40e445898672438c1a0457f807a2384053427583e209d2054c03902f202a224fc49509f21b3221fc6330a9910f647f8c3102fa30fa21ac445088e0c021c3c34507ba264a18ec31d13e90dd624c837521010d5630c86070a9d0d4e2aa837a8657123c10a8bcb1e3213a218dd0eb1c1241c218cc4251e990c362c4857f0909))) (q (ReplayFast.packedGroup 6 0x55403d87ae82ab00ac0f981f1000e39b403d87ad055a161c86987a880f700840f7801900f62fda015c07103e607c40038e6d018a120c01480210032131431685871ce20a1c09985b3071e01ec74986a3043e09740aa802b0ffa1dd43d786970fb100ae156802a82ab20bc3c68822805703140f88521213a00ac275815484bb03143f787730f5a1fc434b87d6843f07cc0f88c0d1922338467b8d451aa600d424c855c82ab094c4bb407180e2001c779821f02aa009c00c825d04da1e4210fc1f303e2001c7368155043e1e5a0aac25d02aa07cc0f880071cda009c00c82650ee21db4136426580e23bcc003415584ca037c0f981f1000e39b4013801904ba030c169825d05160554132828d02ba10ec06281cd018e0b1c16687bf02761dfa146c0df004e006411a80c306950a2e146815504ca037c0388027003209740618007063a0d2c3e5850d05150d2e0e680c5018e07c40508c350be50c7600381f303e239b4169c7850f810b3632186b105990b3e0f981f1000e39b43f2428d800e01c41468631090600a422984570802100c0d7880b1c9a13ea146c28d018a055413281cd018e001c0388631058e10ec0ae82cf1d721ae40d684530802254c3c142cf81be0b4c13282ce85a7009c00c825d01850b3e00385190f0a1f3a146c0070bde161c003428b8c6238420aac0df04ba07cc0f880071cda1f8c0138019018605543e1426584ca0abc159825d0f8509960f981f1000e39b43f1821f84ba204210ec2530a32001a09fceb11c3a0992038c071000e1464849807183de01c409f8cbd0f7e031410187a8827f07cc0f880071cda20443e1407180e207cc0f880071cda031410d87ef03e607c40038e6d018a086c3ca821d043e04fc15c87e2827f07c445b81f3000e39b43c28c8706660cd42868d0119fa1fc46818361063901c609f81f303e2001c736825d00e21f0a12ec777000d04fe0f981f1000e39b412e813f0fc509760f8825d0566336a12ec28b055a1e5a0aac2b30f0904fe11a81f303e2001c73680719022336a003c0270032001c11a828d027e09b40388007018a05547d4825d04361f9212ec47108fe001c11a851b027e01c4146881703e233ac27987f10f4a23fc3ff4155827e05540388817000e031412e8795085a1fba145c1f119b504fe0628007027e097610d81f1051a336a09fc00700e21f8c40b862502aa0a3411a847108fe097428d8f050fde0b4c214840d0d6a1ae43f481690df2195c7d087730f0a031404f83331b8a3ccc20a841908961f9c1be860d1d1e0d5c3f583df027e1f5a0aac28d1a1101c628e81f303e20a9430082a302ce01c440b81551d460d2c216828a82ab07cc0f8800702aa205c15285b7051a0b3c27588b6859f18942f187630d760b3a28ec00703e607c41518167051a08d4013801904d90d2e3d0841f0f450a2e213882a82ab05541a5425d8a3a001a0aac1f303e20a8c0b3809f0f2e205c03887fb084e1f640d78157054a18042db828d018a0b1c0f784571ac633a466787fd05160974311815486970a343c28006851b205c003823503e607c415d82bf101a28743cb407f83e633c2003c0c5000e0a343d787c30fc601fc149c29304061f62149c1f303de07c465b8293197501fe83087af017601fa146c34b0dee0314146800703de1f44346853486970a34003834b0fa21a34322434ba0c201fc0608b6a80ff00840f78019197a321c107807f18010a3600380c5058e07cc0f781f10f7a1ea43d6834b0c4a1bdc3b78cbd15e6336c67880c703b2201412e82950d721ac40d68fad051a1eaa351c78b0ffa075c3c0468d902a1f0a345c4d12151191606281ef0a6b32f410187be881b1fcc20f87ec86971ef415887ac839f03043ca418b81820942003c0c503e607c403882a5054616dc3008157035e059c0c588010f7a1f8441687a7039e080c003834b081a108422b883086971c1c38586a50d763e4c7029071105220c441984011f45001e0c587bd0fc20a44062820303e607bc0f880071979062e0f981f10546059c0d78157054a180414880c503de062c1a58535040619143cb8717000f31d465b8cbb1c7213640478a310d1a1a2c62a86a30cf60a140038ccc8e2f01c43d084570f46107c38b85ff1d99001e003865a8c8b03140f981f10546059c0c5834b0a6a080c03882bd0ff6109c0f78cc68a6b1f6415e879286971ebc15e878e831703141a585350406062c3d4434b83e607c41518167054a16dc03887d90f7e1f7c3c981cf084e0d2a0c5c1f303e20a8c0b380710f5e1ee43c78625039e062a1a5c5f506963c0a29ac29100e207cc0f882a50546059c0f78cb9035e055c30080c50a6a1e5c3d08625059e1ad435c86b10d4a1abc70d8f931d321e7439586451d991cae20f84230f463c5c3cd453583de333c0f981f1054606bc152860100e210b42138457105514760f888b6869713ac04f8256858b11c423c84d084eb07c43c3426d81861e12062c7d30e560314732877904ea0d8c40d877c818b1dec3e980c51cca1dba11fc41d0ff10316062877b0f5d031639581db08721f4c29a81ef03e218ac11f87990fee3ac41a5856b04da147406282c50fb91fde11f87bb83e607c467a829319bd1e6640d8812847f1f4c395823f03e607bc0f8856b1b9609b430690270fe109d629a81ef03e2372c40e423f8c56) (q (ReplayFast.packedGroup 6 0x40408184fd15dd107639588d485c30fdc4d640e985c2161c0744371848605fc45842e18c0e183c07483710bd103a607482e10bee4052170c44108860b8432a841d084623a232ac44308820b84472842911c50dc60748441088619541b8866d0e3e0b84215850d13bd1c7e22188ce8cdb1074211842511d2143447343718caa11042218371084a10ac4d743718caa0dc407484410cda0d84468466d8882110c22388d9083a235a1b8c66d175a3e7c5dc83b906e119b61cf8bb88cab03a430786070bee17ac80a45f781d2110422185f71da2237a2fbc441088610b421389ce886f032428f84f31c790dc621b83708bdb00fc5f64451892e2e9a21bca87073e0ed453a904314d10dc61d58a7881d306dc0df8443032e03042f6837101d210dc49a841f126110de214841d127d03a60df81b7032e17b43b183711392027c7d08443088e10dc214841d07e6270c33681db019217dc07484508bef18ac4c64437837e06dc0ca85ed0ec60dc44e48b491f421db420f885d088e26fc06481db086d03a638f865501d110de0df889b027a38840db81950232183c21b8ac30e720a9c2fb896f02c23bb23b6c60f037e110c4e982b50eee25aa1b8c763037e06dc0cb80c10ede0dc43b68b4886e311042228443126e24ec1b889328edb17b43b7876d036e06fc0ca860f08820ad43bc840908461dc44b6900b1f011de63078441037e110c4b9877784fe0a9a3b7c763036e06fc0ca8f9f17591d8e2f681b7037e06547cf8fa108821d8c3b78b4b0ef61ddc3bc89d68ef7110422189e10ef3176c1428bc68eef110421189b68edf17b40df8fa10ec611043b789a08eeb175c3b9c5db16a91dc60df81b7032a2d1c2ed828517511dbe3b1876d0882110c223842310a11db62208445088627744f0837113ad1d8e2238763083a107c4df836310b91d8e22184470cda0d8c513466d90b610a442f45ed836e06fc0ca8f9f032e027c7d0860f0c0e110422385ed09d60ccc28683350cda3eac2218447172e2d9c5d68409073a26f44e88dd710b519b60df81b7032e183c30385ed066a0ccc0ca8f9f0882110c3368b9716ce2eb4204839d139d19b60df8fa10c1e181c2f6850d0882111c7d5419b8c1e181c0cd44fd9e6e2c42120c66d09fa402c5748ab504822a2a27ec4fd048e1d8a336ca511442290c11d84090cd91d8e5508409154d19c63388efc8ebb2e7c2048bbc8e7304f43cf45c187b22a541e745638916123c55b438f871e158c2e085ea8e57414446047179102219415888668bc705a477d82f50bc51c4e280850905a51c1e28c90c88b17110c82585870c5a17142f4861d0a06144c28e44b187ee0d844dd437f8b161604169437993260fdc4464311896212844ae831106fe0de237bc497076a175c6ea82f08c97192c7ea40e983b603a2322c4270c891a7610d869d1e1d03b60b480ec8dab127428d46bb90f221ec43e83f5126d1a8e0338aea8d2f109c86844e7813a139c117468d81b600b2345c41f120d19d61be8fdd0cdd19160ae8e5d0bfe2e8a321cff506b643fa091c05f07310006000800d024517d6081837a8be70ff422c81b10cdd17c601989fc897b12e425e45e382d23bec19180bd0671006e00d875c8b87006c45e45bf80363d92267c01b099d0c3600d830c8867006c21941ab803606aa17fc01b05fd157600d90dc8a83006c70f453580363ca2299c01b218d147600d90f28a1f006c73b448580364402241c01b157104ae00d812a88ff006c58b42258036089223cc01b1f3511c600d8f7c8877006c2df440d803614ca1efc01b1e810d2e00d8e6a863b006c717431b8036170a172c01b1b6100b600d802c85a7006c24242cf8bae1172166cce3042232da14cc03f052f155c7de4295900642d4407429383aa2752146c60d0a9d0a2e0de8a1e85130eac1724275857a17d2136c5c50bd109960ee831a84bb025482742578c6a201a12ac3ff0e7108fe4fb8a8c834300ec0d0421f83b241c210ec4010da907de315898e839f000c58440a38072028a05bc3650a8101fe15b8edc80e300ec0fb402b83963af2013d077191d00663ea8cde800f03140f8802b059e3c8c03f82cf005601c406282c704aa095c10f843b02c2009c3b880c703b6006404f80070f92148c1b18f330cea194c70d86a70eb60a6414487be800f01fc75780068033001c038807f0a1a17bc238801903323ab41a04027800e01fc31780710a1a3844013847f1d8e02e4196833c80ff01fc03880b7039e00ac23881ef08f21a2c3d4407f83e20874015807f039e0b3c06282c703de07c43b887cf0f86031c29081d90c52336c65e8af3052a0a5c3df41cf859e00ac06281f11e4500ae0e787c5059e031410d802b00e207c405c823f048630ea11fc1f118fd073e37b802a80f7034c6dd402b805601ec0e7823f055a09d43d44257800e18bc03882550a1a38443e5423f800e00ac317823f0ff61434708423f805609d43e182570ffa001c0f8850d0bde17c42c8823e84af3c1403841cf80f603141498257039e1eec03d41cf839e0d8c003802b0c5e01c40f981f11cda095428685511011095e015807b055a087e03882551e0a1f320e7c07b000e00ac0f88775055a1c4c3b8407b83e607c40038e6d005601ec3e0850d116d055661d8237186501ee038817503e607c40038e6d0a1e073c12b402b8056) (ReplayFast.packedGroup 6 0x266c1b189b68e4f10cc20c42db8922175c39e82ce83d300240f48b2516062c6459582db16191bd60cc86d985be22b2233c2c9072a110218fcd511a8a34bc6628d4d063e354a1b8c40906e10c7e0f482db8922135416d84090aaa1c9c23386d90dea0c7a3b9c44b098d1dc628890628edf10b420f88ce82df05bc0b5802c8edb0124040476789421d8c02486f68ec714a4804475d9c8e1ab23a7c45508a606c47d347398aa21cae19986f28e3f37c408a468980e6074c774821e842f085c3448e048def0c8486a46ed92162104484832111c11b4e24e90c28da3019403081c88d83085477846a3893639fa34fc18d03910b8616582e1001119b62948dbb06b63d1a32acc991aba085460a4641892a07e202bc0570d4512f602b84bc8c7f015c412461d80ae231230cc05711d5167602b859c8bfb015c2fe43ef80ae0fba30ac0572075159602b85648abf015c2af460f80ae366a303c057218117de02b8ac88b83015c5a2456780ae159a2b9c0571f0510ee02b843a87bf015c1ef456380ae327a2a4c0571e3d151e02b8e4889fb015c6d7448780ae395a231c0570ecd111e02b8e2a863b015c18e444580ae373a221c0571b71110602b861c8393015c0e4412b83be04aa055c0570aca02aa1f9c88907e6221a21ac435088224441fb890e88830fe448a443590e221cc1f9887487a30d6c79c43c780ae07bc2f285e70a06395c169439b8c6a1004243405780ae2c721c4c05d1dad0d5615e8c2286a7374c01d869e867f11d423684d085c32554101894885bb00d478d42d998f20a6e1f983f91121079e4be83f71109070e01a86d2837f0a6c16941b78a021532081c84b1072215a07fc0250461022e1ee808b0da23f02074c893112a107c44c405781fe03a42c681030baa015c0f383d880af015c07f860701d2163430a85b5096e040c0f7860f05e6134416e827f2042070c2b78712833712dc268410381d206dc0df819b05c20b6408c817d02050b6616c8a6283cf04cc0f342d981d204cc16c42e181d2066c07f82e116990b76074858d01fe03a4222844320920a1a16cc19b03cd070e3ba854881ff015c0748445088603fc0e1845b00ba2cd46d183d70c7e0e420e1c0570b6603fc07486190c1e181c2208443088e070c1e583bd05b20cc419a85470bd2079c05c8fab17722eb45cb903117690b660db81bf0326183c30385eb03cd070e02b85b3164608041e882d9038603a41c9848d05d21b0431e89f115263f1a0e1c0e9072616cc591848d05d21b0431e81c316e62a4216cc5b314062a645918215006a070c78d40ff840216a486240579522015c07f85ab164503fe02b84c501fe2c8c0e185ed1271042e02086ec812f0104320408b87ba37fa02bc0970216015c045849d01d216cc2e08475138202e4268850d03cf110422184c70736108420f88d4838f00ec7de408b80ae020c04541058b660f62045cabb152227ec10780e907262fac5488eef15f5015e085832f01d20cd40f38393038e40841e582d915462eb451f8ac7172e00ec0458057020a09fc59b42d98882111416c8345173e2e6c22583dd13510b662208443088e265c4ca844b0eb9071e085832f066a079c0db81bf088e064c0e38a5715462a841c482dc838f06fc0858335036e064c19781e7088e071c5438bb917520cfc52941c782160b640f38097093216cc0748335036e071c07a81bf03260f4c7fb835314260d545074353837e03a419a81b703260cbc1c9835306aa28fc5388ac7166e05ec1078ac486ab110422184471f56112c28684c686a706fc0db8193088e2ebc53c8a47173e0cfe0bd82dd868a232216cc10b066a071c0db80f90105079e5808435012d042e04b8445088e079c08583011725042e0f38a9105ba025c074839309320b6419f843514d62e4481085d7170a15542b9874d0e9e1b2c377873b02162e04204831f863e003c1a9410ba0160cc456f810b146d0cfe222844706022d7216cc1e7012e111422382d90bae0c045c842d99522126407483931e221b1439682e703ce025c12082d90b660f3a16cc445088e3fdc1808b328483126481b41e795220b7404b8241067e0d542d982d901d217042a981e7095e2b4456080430ded079e24c81e701d20e4c1e38f1116f215ec3a6867709aa135c5b1900b15b50f1e24c8dd486ab025c16e8a9104820b640f380e907262b4c5ef8b7b095e365c78886bf0b6617042a98354867f025c2d982dd1522090416c81e701d20e4c2e08553067e365c2eb8ad316f612bc78886bf06ab19dc26a84d7078d0cfe3b98bde8483181c30785e901d211042228241150a40841e58bc517a20f741aa82e0848303a416c81e70c0e183c2f48443092a0cfc1e583bd150e296453a85d7095e15544d98a75081229bc80583310482296a19fc6070c1e17a42208445067e2a1c5e9902105c22f1c1ee835586aa107c4d44355888a110c4d3433f85b2110c2eb82e1159629e42579021177a15544d9875d20160cc457182418482135c6f042e18882111419f89dd05c2227219fc441136e0fdc44c42dd965e181c30785e915ea04640db81bf02fa176c081c19511a9025e04b8b2f02062c8c2b180e907262a4457d82111ddd040e591860f0c0e0d5408183350bd211042238b0b165214ec2eb833e82072c8c2b180e9072611142218a91145a084416e817b08c6))))) (q (q (q (ReplayFast.packedGroup 6 0x32f22a4c007087617b40ef8e2d0ae604bc2a444c7898e1dbc46a842113651eb64868909085a228a29ac5350b390dfe2d0837e8eff10b446540f58172077c70c80f3175603d42fb877e89fb02e427e4443888604da1f7c3ef21fa0b4a3d5c0491b311ea6437879b027a2412065c20301950e1e6a38d31070e349a3d3c51d08cd1e966928d3b198a33840478d2e8f47389c60145239882322411c8cdc89b3143417b44119db231d2207c043095a0844208436d8426103a17bc633046a1bac2a690f71f8a22da09fc34506da0bdc7ff40cb8196148c09f408f89b2023c1a290251ce91e8602f8f548f3f323c68182451a810ace272822c855b0acc15688b5056a231a3cec8fd0e4a24223cdc8fd052621ba3ccca29164a091c5464077990e342c600821500ed1e5e6438d0b042a3002156c2ad057622fa3cac71710d91e4e2f68279054d0ace15c82bf0566257a2f6c5ed130a0ad44ad45ed85760ab44b34077990e342c6008cff091e00d403b4279887609e40ef80b308f215ca1eecc87197a342c62c84ad0bd9043e08783dc847b321c0928cfc846f2b5411b8a8c82ab3ddc0aa8243047a31fa3c8cc871dde33f23c5c2351fae1e2a3c7c29f0bf91bae3758c87187e091c686478d9922049468c478b95aa3de451440418082314a3c3c495211d1e1631788268f07159c24247819f1207046dd40d5846243e425b80d4892f125c24d8d971969009e54e80268eff0334238477d896a43f23bdc12d00591de62e582aa8ee714742da437f8c3a0dfa3b6c61d0a35150605685408ebb3f641eb428d8c020a32395c6d1040d1aa60278db684b710b481a40c58a56096c06282cb0c661474220420d890e083226ec4dd0b960b4a2cfc6a90b3e0b4a1f9c3f3111e261c1fb898887e70fcc1fc83f5131518fe2d085a7088109be04c826e863b140c18e41e783ce26022eec5a50b621102297c52f081a39ec1184569a0963f322b0c0b90875045e13c81168abb268482288ca8a9304a423c44fd975638b2049c09301850c7618e851a887f161c8764195837606cc0ca443b887610fc460443b85760ae446a401b800e034400d852b1d3a3cfc2a486f082d7025421d8f4e821f14ac59c80450aba0b2c378863f02d6043c33082a70c02153a257c8d30572260a23fca1905720aec45542eb88960ea41b5856105d5028e1db80a28877025427e818f00ca10ea18ec51d063910fe15f8984882312345d8440f80a612b451c43dd80ba2b7454e43cd8e5643fa1b8c72b1cf90cf62eb85dd1a1d016602c8f42865b230c6a0402180421a0a117cc8f1886090c68140f9836a071407c40ab8156211a0f6c4330825008601c865d0c9e07b2001c083004202ec12c832f1cfa1db402d8371003e128401085ab0b663ecc001811907a61444268847507223afc83340218042020a055c3cd123d00862d9876d00b6016405580f90b5606d47d98021003a39f41b8801f0006128408c83d30b4616bc11784d1036e0b4c1c18569065a111419e422f88ea13342e08391081e1714867833c81571db473e805b06e2007c00181191f66128419880f10b6608bc268892f0b56168c2d7847507a602ac1c885470c221062117cfb30eda16cc0788335004204ac250845b00b20f7400e822f003e000c08c84cd0c6616ac2a681b707a6183430d834b1ece151c1c182a502e50f361b1892686a712644e6431f84ae3eaa0f4c2e507d106f6057802c82ef091c1a9415192f20d944c14003810639f43b6805b06e206f402e801f004200747d98393094201b40958003066a0cc407885b305a205dc1e683c5063e1044268892f095207a41ef8151087d10461e68410863f349466284af063d1046319847f0a9905de00185b305a20cc419a8177037a1db402c805d07ba007473e84a1045e319462e8c5318ae319c6358c5f089608ec1a2892c800716cc250876d003a016402e83dd02ee06f473e805b06e2067c07c822f1f6606d45b78021025601b4208877309a2000c1e28f571b420cbc86b875d087d1dce2c684a10ee6000c23fc3c504fe11fa3b9c633036e1214250851d0a9a119c2b2832f0d5a10fe6808d05070e33fa0dbc525036d08be34a822f205a11cc21f84d088233ecc3b681770b1a2dbc010812b0726319413f841105461ab20bbc0bb16de1db402c9069046a00847d9812b1cfa016c1b881bd072601b400183cb079a0f1438381770ef21dcc6ac8d47192615547de803b18911de620a832f04b105de11a8c471aa635142aa81c71921000e62e8c3114ba21ac00185b318ca1de444a89a911a2265c09e8349029605dc63347798896319a1b8c5991f6506f60418c611f660f2c69d8fb307960b443b6802102560f340de8707191e340c2f78fb3078a34e469e8335065e2dbc20a8d2d06e2310a0dece7d0eda016c8738d03217e06f4466903f03cd1dde23f854c87bb13fc497827283ef241448483f710dd06f60de83f7113221a42168d3c837b3ecc46889b71a460f7469c8bb7078a350c6308d3d02f6175c62183351a8105460de844720da07dc0b985c50e9222ec313815083ef41b45008777057a42fc4dc81f702a11dde5f290be882335b46288c9d1ac2339c1454151a0da408c1b0837902a10a2e01d8296815706f43b6805b00b239f47d990e707a602ac208828a8eeb21041b18900842f080c10b473d90ae) (q (ReplayFast.packedGroup 6 0x29c7da8179190a09fc629410f80e2020c85b8f8501da096c087827d8c6a100c771425b84a2138480c85150c5a412c3b986fb0f261772087c083216e01c40d18393046a085c07680df021e0fc41ff825b217e23f43d689ec84b737ec10b8783140a30cc22d90bf091a3cc40bc888504b625f2087c083216e01c40d18fed072608d410b80ed047210f408785490026017c37b859903ee42ac836845b217e0af45f240ed8106037c6d18071046a3ec47f18b350cc239647d7804908e611d425d80d11dc209f414385ad0b0e163431f819f0e26174c04b8ad901da1cc420e4463857a256a18ec5970b8509c687282711a320ed46a642f78c5a0bda138c3af0756346a115c5f908de0ecc6ac408b9986348c67a808b1a7101c60388239093a430c2bf8083216e3e1480484d101f20c8486b858b0b1101c60418b95010603e47c290b7047208ac82582710df61a5403884a50f560f8418e40718b0e01c2115c0831fda03e406f90b70472435c1bf822b094a1eac17c8569219e23742cc85dd02aa0e24389437f8b4e0dfa115c23921ae396404180f91f0a01b423183f10b4a16c430e822b0d2a1bec29181df014610ec854879b10de04ec47a422b8472435c72c808300e3037c0388beb045501c66208c8919ba1e0c038422b845630cc63f803d1c461b2432881552019118e11c90d71cb2020c7c2843d0df61a5423145bf88da146a231c083216e118c0aa88ee88c703e4854856102aa103e207891c88b72fac3c190a90f4230cc64c8e231cc61b14629872d04fe16fc2ba42718c5a39642608faf08c63dec2e385c508b60ce42c48e4304e2382a3c1c7831a391e863d08fee88a3155c22847bf8b7e381a3dec391079d1eee241835c80731ee4620803918b51ee67f787a68f5f323c7f78d148f4f00f461947a1848630e23c9c5c7202d01fe0e5811d085e01fa3c2c60313dd021e0438338812f321c7f78cfc80431d9c04b8fef091e310462d8d1b02f6008204bcc3318a63224649817b012d023e3ae8fef1a22344c65f8d15011e33723c1ccbf042232223b3cd1d1fde3252138cfb100ba3ebc06882708e27353c6238d0719224104341864f014e05fc6a6465fa1521e422dfc557190908e600d8082845708e47f7416b845605aa233c63308cd0f1e28983c685bb085416e4569803615a22b5c56b0b7d181e2e5865e83a307446ed457f8ece000a29bc0070e2509561b28eaa8283050412a413f840204fa046c1eb0119148e00d853689b70ae4506448d891a15fa24fc247093d0b3626d8606840b084c1024021812e3224620802103fd025e50280970202321211cc523024a30e411c82cc8ee3322468f824718811dbe6488fef1a311d766458c8d18ea323c0478c7e8ea730f408742999a4233cc644829918b507ce31981f30a861e0a2b0c1df16de03dc7168f850ac11cfe2b283ea8e731eb44848c2311f91bce527873f1bb91a6e451890d057a23f234cc69911ee0af415788fa8d3322ac44f88a08cbf09ec15243cd8c4a0f32170c2e1121117b63ae82868ba30a7c14345cf85ca0faa2cfc37d082908ce157896680371dc400d409b813608ca2b9cc0f198e083c64945338b3e1102065c533088d006e00d80cb11dd150629590a685ef14743b985e50881028e49589271fe6028a059c0ad016600b210bcc87140a33f2087cd19140a3242065c0cb0036247206ac1430a81032e06580cd8a1a1e12065c0cd0036032c7d287c707e2043a065c0cb0c6607bc12f8e9d0a5643dc3a98e8d1b5a1e9c06a40cb803639bc06582f70b6613146628c91041e085a17bce6f0c66006c2a7852905ed032e066801b081e006c1c483f109b2163431980cb0de62b3c2a8873906120cbc07b854987b204d404040cd9e0a001c095863303be006c26c85490ae616cc066457380363a3417b40cd83be001c5898ec3017206ec06680f7032215866d183de8a933adc56787a10b9d1366490901d124d0bde49389171232247c702820305ed121e094812f0059103e49582bd11590f3677f8da68197247448b8919124e032c48f438990ee248c49342f79c3a3a62023c0471b4604da10bc91d11de245c4938217123109e61008209027f0024243410f925621dc48e88ad1c6a2482051c91d13da249a03bc92b123a22b413a892480370bdc28680a3000e0bdc11a8077021e3cfc7fe801b171604fc2f682790ba1006e2a2849d1cde12dc00d413f821e028c17b833519fa340c643853901be3a7466d813f1802037c7fa869b19790dc61078cbc821f0bdc03b85430a8a12740518007021e140405c87a70559043e0878e9d0712028c17b837106660db21b8c2f706e2028a1b6ccdb1a0632f467f808f1a0101de05182f7081e0db45c584d91cde028c17b853901be0f3403b436d881e14e406f8e9d1d920db426cc0a3081e001c1468f3f1ffa1e4a1b6cc87180201dc24780351fea0db465e440f8146158405182f7021e0cd4022853919fa3f8c64385731d91043e05180f105ee08d45c5810f1cdd04fe1998cff027e3402051c0f709b2028c7f68b6f0a91028e17b850d05ee05542708007046a142405185450a8619843d38098814708d40aa82f709c21a645b7853901be342c14680a319fa0cbc7d48d090832131a051cc87187e27d420786c9197a197c3288b3518b2028c68446998d323d1c7614573881e) (ReplayFast.packedGroup 6 0x5a420a452382761a2228ac60b0c2614ca27bc27f09ee3762282c3b5073a32ba27cc39f1ae113de38f8fd881ff139414f80ff0bf913563058ce4897f007453e44bb8d361ce21f4c3e911dd10ae21589ec8973005c76d440f8876103a189cdbb01de036c189447f88fe23ba259c8f10e4a23b2258c8ad095b0adc48d448d9a1e34342eb8d0888fb30246478d3f0d823452235c83f108620dc422445f861200b20d5c77d05a606ac39f4363892a13e40ff42d9909e26841b18990854f0b64153445b89423eda180c4d51435018e031830085b70e7c16d445189ee07ea21ac7170f2a222c157888287df210447e8901070a242a1f4c8410142228a1efc90b09e624321eeca3b116d0f5e3ba8908879b42445f741bd816a06f21a4c0a111a10a8609983d88533112c44a4297896e1b6a149c86f12120fe44814173803a05cc368427d8942066a03ac03700e9085e27989b683eb15f422f8576826b04d43bd41e9895a1b920b8cdab0992439a0a5cdab07ce0fa425f84c881e3128486140ef89060d5a051c47b0b7d01de48688fd056223e202fc97b134a0af4465405b87de016c43083651389016e1b0836710b1011e15e8968808b141410b4021808a2a340108f5500be020c58380090c3603c400d80df21d215fc2598b1f04221bb2022c02100b60cd47aa80450106028c0788547031a011c86683cb05a2017c85b8f85078a07a42bf8fe301760cc414b838903ee10ec854405b8146008404180f11eaa151c0c6804704fa00847aa805b0106028c02f80f10a8e06340238599050a09fc077801b01be368c0368077067e16cc05d8beb0726063408c8157086a052c68a8d43191e114467a414b90d6073c7ab906d212a06fc16089530572052c683879119fa342467f8c87069207d4175407780423d540228083014603c42a3818d008e0a145f58fe301760e4c0c6809f0cbe1ab40b88a01087601da051c021010603c42598021010602ec14c80a307e200847aa805f0afe020c077801b008a3f8c05c833106b20a848558f57052641b2150c909121624041b0879c8533008404180bb00423d5402f805b21ce028c2bf808301de006c0228fe301720cc41ac8297071207dc0f390ab052706fc15c90a88147008404180a301e212ca051c021010602ec14985b300423d5404180ef00be0a4c1f880b900da0a6405188ef11fa425c3d440a38526008402280831fc603bc7aa805f003602e414c84050b5a0f5c1c990ab0542028c7ab90011e6d0a8601080451fc6020c0778f5500be0a4c05c8299080a0f747408a0108750a662d683f100360ffc85689a112f6268c465872513da0d84822900113210a4e0108f5500be016c873808300da0a642d58c3d01720f344d0897b12422674465888f07ee04f415c8292853300840228fe307be00847aa8083008a3f8c02f801b00b6439c0fb90ab0532184c2d086f7187a0f6415090948533008402280831eaa017c7f1805b21ce02e41c481f7215232a421d40a38532028c5028040887f14648664435a0021ef2208c4111995103629d8c6a87e7185c30485b487df218c4f18363138d0f7e858878c879b16ac1ec43c3894618742f2851a8707316c1ce8c628607196429f42f7990e385c67e42a793fe223a150c9a30962268214dcd15191e350c3438c60852f34ec6978cc51a9e32446928e751b8211f2145c49d0335028e5f580a284b73aec1f742398c5a17aa10bc51505ed067e4b88f7a82ef010c3d3410588e611ac26840f989ca17441184081885610a446a40218042096404040a3853228141778c9920263212040c021020a02042d683f1010642dc6d1804908f203e42b0819f01460f2c02340a38dd60a1c0518e79087d020608280210dd60124040805b01063f8c3d5857f21ce05da0d1cc610772350a0bbc2d10712068a082c08301be008408285b30b562fac375817704fe09c414541778dd62fac61e821704b6347c6208c8918b60a5c0bb4105804208e437581048517085c12d8c41191233cc1458d20820b0414494810f0a761eba14bc00f15c107b630586010b69068e6238d511a9e349469d90b1078632420cecde50605043e64b8fef1a3d04166f5876681db0e746c640a7870607b2038c60717fa0a8a01cc6991a05008604180df1f0a42dc038823501da029c2b885a70b5a16842d584a30b0e16042c68281050a170c17c8713020a0f8404b80390c1a103480b82a7022206ec0b38f2f033e42fc14d8020820b3e1480c90b70b86368c04184eb097a12e42db86fb0332405c70186191fda0b4439b886b15b210d41f983cd057a1e0c63988ca814f041405384a505f1029e08280ed0106368c7c290b700e208e4053849d09a216bc80486fb2032094480b85c1053e0a84143804703be0f7a053cbeb020a03b404180df00e208d4087804702ea068c0538c89033a3102053cbeb014d068e5f58783014f1ee41768fef0d9230cc32880a6821f2fac11a90ad0cbe096c3c18c891882429462d410581da020c06f8da31f0a42dc0388235047209442708105094a1eac2bf804908f22dbc0d1832f033e033c087843d07960b7c0df8c431a7e42ac647848f033906fe5f288d0821f1bec1f081bf202d04161c9808301be01c411a8beb042e096c6908c89188200ec14b8cf3021e09fc082425b940a30cc64c803d05de1b2436286510e5a))) (q (ReplayFast.packedGroup 6 0x173a220c2a502a90c563198314846f08dc57844379a363bc4649439d876a0e746a54315862a153a21ac3b118c1107638090b287d7144402843e199fa31641db8d08875f180c26140e583b23e5c07243a39a8e0e8c6ac4113827a044a1d0c4f9086901e6324800d00f10bde0f882f685db188417643718c6217aa18ec0070bc50c3e3c5879884d7138c13542f78a5e40b2176c365086d0a2e145846d1ca10b8e0608f8c85bf09cc13781bb1c9d0a9627089751e1103fe07f8440853f18c4738426b84d63d1a112c4dd055108361ab87db06b101f63b58d3880b3016403e4039844a16c42d980510072432c19a832f0042129416f829f0806115c6da81b50026005c1438251041a2fdc451420d8512396c3c7820c853f014419a803905be08942d983f1219614641978021054a2fdc23588a711520994450422580a200e48658519149a0a7c19a832f05be24bc369835704490a7e0288039149a432c28c8335065e008411a82df053d0abe46888cd07ee21a2152c289044b3eac1528224853f0a7c14485bf1f560a960f688d4853f2fdc2cb422b845611bc6a983b91a99068e0d18d3c85130d6c2d342278afa120c6dd42259a0620ec4698365119107b66a185db1a7904265fd8c3b01c6337a022cc0f01c6312201cc2250266014401c8021044a0f141c98007094a09fc1978335067e1b4c077831f00a900e60288225078a0f2c0f68007087a3fe4022832f0826008402784a504fe04b419a850704ae14740f2856f0212170c1448bf707c20a7c0fb83070b9e0c7c1138038851336ac2d3831f05110a7e566846a85173e2c0b48606851307bc02a4233982a303c1cf8c0a844b276c02841f9980a0d1460340559812323c6918d3d19ea34b46218d39006a015471d41ef9a8634f41cf8d3880a30084028418b8aae3f7c0fc4173876a3bc206ecc53140a316a06cc3cf02e60e42047c6351da9017e86f80d901ba0c3a028c0510b66023c7cc8519011e014424e82350b56066c0c5869b20f61e8c30e83af04ae017a0cbce29180505de64c8ccd041e3052047c05102ee093c11a849d06661b4c0cd808e82ef01442d981768317321c600837103dd05de28c80510316127411a817720be13443b782a71b3e1df20bbc2510b5e16ac11a84d10c3a025c3b7869b046608fc3d185c102ee3fbc1d7829f0f7d062e145805082e7415c1ec413f8f020faa097c12f0a6904263ac856b02e6089203bc403055d0146084805117ee1464060869b0bf9014607b80770a0e042428c8051046a09445fb8097032e1a6a03bc1090a3213ac7b0825117ee088c03b411184fe0442084c51900a208d409f8109049e0304144410982120144283818b032e09420c5c519027e042407b818a85130a0415280968317094410c8235050a025c2e982df116623047b6883a827f40f4084813f0a32014411a82e3049e062c14442e38212014417181e105d90b8e084813f0a32014411a8288854b0a94119428987e2080400480970d3618d42018401214e148c14482e285db094404dc4e101350abe31a877283df33f468782f7075e341a0cbc1e10137065c722809a821304242d681ee84d33fbc31f41ef821214641348051046a0a042c481ee84d314640288235044607be7cc8612821304fc028840307e21464134825102120a1c27b80bb0a450426128827f01823e3408481ee84d304fc100800900a218d4200840307e214641118269051207bc11a84810a460a747f7850483df08d4309413f80a207bc31a81ed0b6a04fc18e429d9a2e34841cf8d1a84b70abc6004065874a0e8486c4051883a093c07b841d09c2093c10c82350c2e19445fb823f0c7e14640bb84770a2e0bb435f863b00a20e4c0bb82ed0d8a1cb42c6905f012e3fbc30e81e504663ed4395829d1909014610c86510c7e2fdc0f8823500ca3fd41048fef0952081c2028c8b00a21962032cbf70ede081c153806504b519661ed83048ca323f448588411eda23ca30bc235033e185a2dfcfab21fe16fa31fcc891a3a08546014289871a0a24143461d993218667f78d20883b094405d8251046a1464060841d0c2f3eac3d7441d883a184e11980968b2f16842cb410982120a8a303ce511f1611d439341e99a2a34fc60481e9198517f66858c0119fa07a465e441d9d82131c15b841c8bf306ec0d981908bbb323c69f8215181107be0f787b288c72fdc2d0441d99261c1468d42b79926355410a8c0e84671074119846305220adc20e45d3930626e415e88d28ba326e44db8361133516fe6b48c1719360cac6b245a79fea081c853806106bd1686420890b06ce24222cbcbf3097515f606b868c8ad33eec0fa44c38c0a130a2b0c4991fbe07fa18dc31b0bd50a9615282a30c0241622a4c85713720d944cd45058ac214142be407780ee0fba171c5490ad20b8a2a4cc1d0ac208542a44589854a0a8c30081af08b1148e4a889a312f6240c4478523109d15de4d288cb084e267a144c5651ca103b607682888ad315dc2b482150afb328465345779fde14122b4cd75073e3602119c233130915866598cad194515266ca8d7d0746363a27cc07302050b8e6158c1b073e3082076c2e301da0ed427c40ed85c603b46bd4547911e240c039884e8a2b180c28a425b840236ac00483ed0c06096a038cdf1022a01c2144c9e5051235fc1cb8d908a67) (q (ReplayFast.packedGroup 6 0x407a159cc4d01c63502152c10119f5084e1098732852f236c15888b884df176422e875103e90946248856c849f16cc00c423f921a23e4480869d114508e62cd838884570a247d541f79bee0822002c00503fd01e601f83531f9201e434141f18bb207d20f4c6810e5a022a012c0170049029e23a80a6822310a408841e387fa17320efc50b0a09026e00d809a83af012c061818f00b61a7a0e6c4830625062e24c818a814f11b40534063896a018a0b2c169000e3be477b8323155e0c744dc860d0a6605b44da81cd0c4605841b7837d02ca21544d5835f03b60bec5fc8896839b05a40958fab1dee0c8c306816d1b5205960d981310af90586191807a826b02ec00d825901360942088c1d707f227e2084c8ef039a0bb431088ef12022f6c34b890901db2abc48340d98b0e18c406c85ea802b139c00a40d98b8e095c068c6f11c8629f400ac01521c1027629e845503c2026c46e84a509460644207809d155e13ac0888384813b2374229861f08aa0784252809b0946028c0f884eb01a20f6406c8f510e9e0ce404e90e3061204d2068c0ed1cbe08ac068884e81db03b408480d1933e24844d286971195026e04d81e302c2059204dc09b0b3a0344378409b82ca026c12780211c19026e27086d511ba129404d8d551a36324c4fa86c90d0a00845ab8c0e81372374252809b03231bc4857409b8136131c75f83330b3905965c5859c81a306442e382388137026c0ef84e101a202e40b240d181a2390204dcb8b03be026a0c8c0210322128c46e8fd70b060a0482583c705be0a920c8c24f01ed048e09185311b7606cc1ab8307096a130422a819117e607dc69d41918a6236ec0d9845502460d5c183830b096a130403d831508c5058e4c083671305048e2988357061601ec1cc812302c614c46dd80d700f606440288f6b067106462988357060e0c2c25a831482c714c41ab830b00f636ec0d981bb20b6058a091c53106ae0c2c03d905b06ae048c19d416382c606420f2cbf711dd0716247853b1b7e127a049c1990b4d02460998eeb1e9e0ffc048805b0806012c04981e4836b123419e84c282e72fcc0f4405b80b62bdc14280fb151a2cac0b98b1881f7008411f405b80b607140da80fa80b70a5c137828506622cac17386110c360714304851d205e2c1c6dd8b190bae016a14bc609036a115a137c61b0c12153c2d980190c3618242a6426b8e0a2a320f9cc931892091c6ab41ab820206a60be870e82c3034407d414b82960edc1d88d4c829731941d48c66827f0d5c1358358825f04bc221410981da0f3c42740cb9dbe1d62045c5551279017e04f825880ab04f40e584250bc6047433340198a2200842808007090a032c28080550a86172c00c813f04dd0066065850100aa172c15985430a8a157c2b3856508ea006402f801b041215bc0aa8a4d066627643d280ed079e0b64045409992c2248442789450436042200cd1030031015600384cf08890066288801b0afe017c19a80550196150c0038447072a0cbc4ec813f159a41ec04c883d07ae006209fcb83097e0a5a02ac01b0afe032c2a28543093a001c280805f00aa14541f385650909015615380cb0a86151400d80070a0215fc286805f090a15942d5832f07a6150c2a2801b000e12142b284cd093a111c21981f313b20cd42bf839300aa1cf44288387084e04cc15740cb960e15140da845916260b842258b1880bf12d428885a30a8a150c065805f066a052c1978565027e018a065c4b50a6d017e25a8543000e14442d184670a8a11ec02f822d0352032c11f88ef11f223cc10d8ad4819711ec2a1801b000e168c23385ab0a8a127422380cb0aca06ac2db8433043a04e407683cf134226944b08945109e24844cf843903b60ad40b082c28353150c2a2805f096a001c28885a308ce16ac03183330296032c2b280ed079e26944a88961128a2484481899d040616540d4414b861e08fc477405f859617a402f85650295182e25383c90dfd042e0a483b1021515fe091857e8b87371c090445181721672073c0e7043d0c0629d83008747014c10785c2873b1254228429d853a0e741d140d5800e03546cf426780763f841334607807600d45f145fd8726393407645f3911e268c011897a8bd33d8436145e382ba3a820a8c1511095173e4da89ed1305167601080f681f7008407d42cd859a1b52196cc8f1de23452013c027065907960f2859c85870b0c06386708b9b0df42f984590c163cf2133c03b03f505ae133816a8b8700d46fc45bf9252211c1b389268b6b26441b2884e8b4f055436c459799f22ffc10a8c84870b0f6485689a312f626441c2884e8b1330cc5f18215189515be3738e9707990c6e3188513063515b62eb81f50ea2370a2b5d08b1a3d14d643482bd110914be1f884dd0d75148e19a85ee8a3b0cd42f4450793020ae44684225a1ae23741124505894a014227cc98311a626c413a89b8828b019c0a244f78bae420226ec59b14450cf62ed833d1abd130e6ab85d91ab1022e0f7808a896312542b686cc8953014419a80f6892f356c64a82451a15120624b8ca4844b001c11243df87be23ba03ac075006e191a23bc42114c911be26382b6855b0ab4258892a8787182c30083c288d712646fe42319f3a390c11885cd082510d668a84351a750e0623b8c89091e3472012c0250702) (ReplayFast.packedGroup 6 0x3f4c2d983d30b5e1284198804d000e0bdc09184cd00ce05c45c18541003e08dc17384330721019e7e982570b6616bc19a833100ce1532091c4a109a2048c18f406780421284497876300ce0a6217bc09501f2021417b8236853302ac11dd07f0822083c3ae4231846231b411d82990b6621bc0a48d52853332641188c6d047600846a18fd306620a643218176853312841ab8d2b041e095c2d98383068a36146c3814905310e0e2d9888d029201cc66c884d003609f21abc76306ad08ee0108c148463008460a83311fa604cc1e28e911a860cd402682311932357c69b8035036a3fc2118cc991ab217bc1c18231087635ba118c235047609146768d6d1ad6025404282310896102416889ae870736241228d66824f16cc093437f993228146904127824e006487b437b8dce3002147c0210131049e2958126838b08540e2420384061d6c2fd828e807b00f401b804317c10dce22b84048213242c486884111460fa4084435f81363aca03cc48b042a01e21acc39f06e5001624c8555077610243a687550dde1a14002837a840f067c103427b84f61de2188c14b18b60eb468c4067800e0d2c2948e0f00ce0c42155cd57048a3422130c0351e3909760eb80dc8437097413d9046804f08d4013421389723e320f2c705192d04be063812e80fb161c03e41d798a631ac1228c58839f073c7d641c7839e09820d6c1cf035904560e7867281a3073c394404181a2010464440d1808600fc62d407d80fa11447958115026609fc7c785ef0a32075c286845b01a216cc0e341d7822a17bc28c8021026601f479581d70a1a07920ebc22f0a5e075a0f2c1150bde114403e851904fe3e3c79585bf08823d7c7d541d7991e302469f8215096504560cc807d83ae0a1c0ca85ef1f7201f419a8a010bd901f62288f2b0baa05d419990bb1b76045403e850d1f5501f66478c6100fa350a0ebc451025204cc2f7802106660cd485d862d071e05ce14e80998a8e0262032c06507060e92040c081136e234421789a0810302043bf89a480c318cc03084a30b56001c2c082fe80c30cd412786330a22049c2958fc50036149c146808300c209e411681e503ae23cc10d88f904f614da030c01b049e049c04185110a563f14146815300c208b40f288f303ae086c47c82ab035e3c2c1eb817283af14e46718cdd196e2fec63f864d042501861278511024e14ac00d85270992423400e806103ae0a1a161c3bf058502ce086804b20a6001c0c6818f016611e40a181c8857f128c2f38503060e0b4a0f1c1e30c06180415f435582d21af2120c5d70756090208fc03f023e07fa097c1d91ca903fe1b7840a812714f42d6812f0bde0cd486986310f0a3ee414380ff012504be3188453025e1aa219dcb57006a1b5a097c513094e17ba004c009025d0b3600482cc81ab002406a432b8012183a07fc00901fd0c76004876c862b00241e1431380120dfa187c0090da10c2e004858a860f002425e42ed80121852173c0090ac90b86004855e85bf00242fb42d980121702165c0090ac5072600481c88227213c4d0897b111e2674153811312050b260ae8476857f19bc1be841680af00240c68487031e015a15ac13321950a8e1e48f0684cf099c494426b98a63174634832b17cd099e05088d284b700241e3424983aa3c9211bc009088d0896216835483c30ffc2cd866e82cf1bac37a40998132304c12d82488133026428889210a1a26940b388cb057e30020b3cc0f0036302478289a105b2112c20f8529181a267c6d483231da614cc2e480db1f860a3204ccc091346059c5f180f7109e16d41b389a1155e0894603832f181e08dc0f08c2700a23a0c0688f5f013108de465857701421464490422582ce0c5c19c83171812268c0b380f7109e16d41b389a1155e267c5f188af13b6005c5f38c0f041a05ec20488cb18163e641f2838a82cf08dc19a8267181e24844d28c01057e0ad42ed88cb12c230540b384a30449099e11a83cc84b708dc4d28c091826099c4d184f304b624844d0903d018216d46078aaf0aed099e2a58fd312f608dc4d283cd0576300212dc36709e6213c05d892084932f8c5f78247124213ac12c4237981209244658f2b017208da124cc09049225ec1338bb304b62582133c92105723002124c175013e268411b801b01763cfc83e89211d96267c2ae815d14ca25ea11bc9a1109e0b641b38eaf134506860bc85c3034108b60108bf6827f3dec273813e838b071478c86cc842307b468141c782aa16fc20e418b82c20c8c5be40cb84460a8c0dd80ca81f734fc2558d2280bf12542478d5a80b70f1422d400980be2cac2d5805b14be2a3401f80091bce2c7a02fca8d00b6297c01f80090932017c58f82110e461a0439680fb161a3f6c57685570af20ee458c40fb80122a3402f8b1f0422016c52f803f0e461a0c32e867b0dde15541d383750bea37342138b1880bf017c2d98b1280bf2a3402d8a5f09320ecc07d83530d0207a43968b0d1fb63ed4576405b951a03ec02d830f038e09fc576805f1f7e2cac1f9818b0796276c59285d71631071e13f8aed00b628a402f85ab1656155c0e3839308b5017e11b8af705920b2c5788ad520062c0c02f8f091fa208b45928a2909a6124c12482c901f62a3413384ad0961017e1f5805f13d108de10c8af701f608dc13542c387ca)))) (q (q (ReplayFast.packedGroup 6 0x3e840c7818d01aa02b47cc816b065608b401d416b815a0a1421e818f031a001c28781c9099209ca06ac0ad01aa0a1400d818d031e0b2c37e800304e20262089c2ed00ad035614280ad1f32018400d8b65000609c408940ad81aa02b40c785b106e5035606a80c1012103560c68fa0815b001c0c6816b01aa02b416f848682d71004025818d000e063c2d980b105ca07240b5806b01b6121a0b5c0610a95059e05882e480870a2c2994037806e010c5f740d583620352033c58500cd00a60218260804b00a4012414f87fa078a02ac3f500a903560e080d4826f001c18d40878146435c04340bf800e3eac19185c9017e11a417983370672145c09b860d1dee104c7758e9a826f0c8c6d48cc90376167a05fc32302da3f3c241822704520bd42198337067202fc86b4123824604dc191816103161724306853106fa0ddc20c41378036112401085d1085a06fc096c13309f9048e2e2859106a2112409185c5000e3eac7ae8fcf0452163c2414123a096058414a830a821736ec3068ed281f70c3c24340e98e3a1c6c3318669029e06940c1402b97460af479a802a81871c840e8844f0d5e19ac0e589f302ba3b3c0a38347035902562cd867480f30a241164075812a40e2035cfab001900f627184e5046d00ee2d0800c805f00f45198bf1006230da00ec9b713da261200bc625005e1782009c01312121a2c486401380e603a2006c01d0076318400b8d3b19ea00340358074801b00346a18013094e33d417c8393004201d664780751a7e00ec63080171a7630242ee87b680eb00342d58d4280d70eb469e40138042004a00ec00d0502350a009c0171a7600ec6308c09029210d468a800d1a86323c351819c801b00ec63080171a7615c41d98c8f093201ac68a80790042302423e8e130292042c14d8e6702ea08d40068b8300ea004c00e822f01be030a03cc06b0076318400b8d3b07660cb2035cd0300d60084604406b8076318464780171a760ecc2b8814900b634fc00181a11885016e0a483b300f100ee09b8167066a04dc07d8cf50506350c69e805b191e34fc247812d078a34e40358c8f188600ec02d81230e4634fa096c13713b6059a07dc13702ce016c09180fb191e34fc096848f1f6a1d543428ffb00760cd4621416780b6059c6a18d41024603ec6478d031e5a17642b4864082cf3efc09bc05b024603ec19641238042177207dc0171a760a146a183ab1a79016e00b8d3b00b634e40918393072e03ea091cd3d0b56008400b805b0246350c68a8d39191e34ec6048b590d8a1cb41dd8d028247016c69c8c8f002e048c00c8fbf0042302401a827d1c26350c10883748247048c096cfbf1a85048e02d8d391a82175c09185390f3e0b6a091c05b1a72323c0108c09006a09f4709837480b7323c09682851a86008402d8c09006a34f46a080171a760eac68a8123144904b669e8c8f002e34ec24e8019050a350c1d580210442066c68a8e131de1048e364868502e103ee22d8d14802f03ec00b85a902463a440d1412381f6005c2d48d43025a345200bc0fb02d604dc0d18021181234fc647816716ae1a0c16180170546048a0b5c2851a8634fc647848f0042302413f8d0319ea2d5c2ab86810e5a07b42ba41378042302469f8c8f16ae19f431e848f0bba13a469140fb82d600842ee80fb18c205ac0dc804f02ce0f040868285026e340c03e81ed122506e6010847c82d7008460480fb18c23a4468a8037050a350c6478a250d921a140dc8d030d9e196c7788a051886337c70982351716026c0b541b98042302468a80371a8205c66f98d0281f716cc0108c091a7e323c0b880fb05b905c60dc8cf51a7e323c0b8848f0e5a16b47da8d428373059c1f28021071a0ef423e419d850233d20b8c6810042302464781711a862d5c2d48d3e82e3323c340817082cf34e42d68d43191e12640b38c6103d2059c6308c8f0b5a350c0b8c02106a616cc2ee41678042302464785b31a7e2d5c2d98d3f0b5a350c69c8021181219ec34186c702ce1d7c68a41678dde34e42d685b3004217746048c8f006a350c13f8cf51a7a07bc5a083751a5a175c1978d40825b0ed469e41239a7e1b1c68a8b5f181103e61c990ad1cbe0a72077c07d0bce179428985030686001c09f858305a6096c3dd80ef05b206ec19783331c8e1ab467e8cff187e342c65e819d2179029e116822b0bb901ae7dd835880cf18b4136406384b2059a013c03f048a406a00fc3150bce0b8415f400380063f4c198804d09421d8c1ab8dbb00c6001c0354003803e08c4033800700063f4c1c984a1066a24bc29c801b0696149429582570aa60f5c681802704de029c6554067866a007c1188fd307260cc407c8d031e5a019a07cc0f90036153431b83d681f303c412b831f01be1bb2053cfbd006a3092035c1410af9019e69e8d2d04a2350200fc01f0042384c19a84b704fa18cc0fb401f80423f4c19a8331009a007c1e28133025a095c033801b017602bc13e82c5125e03c4016807b00d63d5c0df906d0bde06e415c8415098e3062033c335003e09fc7e983c50662001c25085af0eee03c41ab831e803f3f4c2508257003e02ec00380c1066a17bc01083310b5e16cc09184cd1bee08242a6834b014e131c2b9401f80423f4c19a833104ae007c00d80af04fa24bc078823700f603e411d8f56803f) (q (ReplayFast.packedGroup 6 0xbe42a8983005e26e47798056817f0084096402f90aa225c0068021000e03d40174057801a26d402b81230b9d015e44b89b507ee015c4d5409d81be3f3c1918f5d017e172457e85c5060e0df404e40c3801a00be0ea86250baa174c6d386b90cd61c84469802f09f202b44d18257136a07442168dc907e20fdc0c48187034e26ac08c814912ca16340f0837d07aa039427a88550042057a056c42f1e89028618b86aa805f00bc0ea86250baa174c6d386b50cc6234c5ca885501c6293412b814b07e2268c4d5811d027a0532017c09f03aa18942ea85d31b4e1acc3a086b90e42234c4da8f7f03a2268c1fb89ab014200bc4d881e1015a00840798faa8143075431285d50ba6369c35c872111a607441fb89ab1efe268c04f82c10142215401080ad01e626640f080c3136102b60ea86250baa174c6d386b90d5e1c8446980c5013e02b40508855004203cc6c189b51efe07444d183f107ee26ac0f0873701fe26c2062c1d50c4a17542e98da70d7219ac46984f9155e26d421681871d822592056c34303aa18942ea85d31b4e1ae435788d3015a26d41b48aaf0dc626c43658ecf147a007a056c1d50c4a17542e98da70d661d0435c872111a63dfc0e889a307e20fdc4d5859b005e26c4191866f06fa106a017c72103a21abc33581d50582057487a802f028e03840d640ab82b63a9c0c0811d0861020622490c9010100f6003803d0909029e00a8df6814b00542a6409b814e029404d801b001a0a54095409b87e2029c00a80a51f220c9c003806b090a026a053ced51f320d5430083c116610296191853302160ce41e285f8814700542a5409d8b1e073204dc70d16ca001c29385250619021e23785a0810700542f7407b842e249a03cc4891b7e0e72027c04f078a3dbc8294077892a07fa034c0150c66049c7004029805207fa030c01504b2006202ec01504b1002e00580a480b3005407d40518606059a017c5bb0c4a07540ae82bd084e00ec13a801f0226061200fc03b081610246f14015802a146400f80150c6200bc2d68452805f017400f801501b2024c02885030a26001c03b8137053e11d407c828e802b0054003802f21ae0c4c0178015059a0164051801f0c6a0174041839b00c2169418e84a502e63944856828e80c3114c00f405984ae007a017c01f005e16b452640398f2e08f2017c01500ba00e200ac01f0c6e0054127828d1d1a09e200ac01f00421444782850d0a72017400a82ad00321e5c0948c871802342c65e8665091e08fc1024015803e3c2c0d984ff035e18dc88185090a22001c2d9840300c20bfc13d80150d29007e006808700d20ccc03d8059005e01e400f4087803e00bc03d805d02a602aa034c01f005e01a403cc5090a020a34062406980d2017401783d7045a04e400f4069805e007c280850d00f60a241fd866d045a035c06d88ef00d206cc0dd8509000e01e423881931f6e0ce203cc009032901a602e8155207202b200fc02f00ba3eac2d0807900f600bc02e8fab0b7e1684041801f0a260c941918333000e08b415b84c702aa066409f8069090d007e19783330646137c28d801f00fa195431f82b7076a15740aa8a01032100be03d805d093a00647d585b301de0cbc017407b83be01741f58511065e3eac2d0828901de08b202ec01b00ba0084254405d8042026c00d84eb0b3a3cfc006809f066a02e4028805d0c1a0aa43568797121623f447788f90d2223cc70a868f213d0176010859d066a026c02883810172037c02e8bf72132300464381fd197901761af80210036167419a809b00a202e40068f3f1fea0c8410490d71c8e3bcc3568797213d00be1f58105014e01ec00385a11f5616fc116809d0686017431f8cd7056e00bc22583a900fa268404382a080bb3eac02e8206805f00bc2c4863f19ae0adc175844b069101ee228859d0042027c199809d1e7e23bc47e88a3213e242403d82c90c1a40aa053c2d107d614f486b8f99020a13ac084822d1cb23e641f5853d0265027611684eb013e0ccc0108cd7056e112c05382d11f3214f404e8eeb21ae1d1c10540a7845a0a2432180a71eae41b44da899708a218a428f90730a0e09343a5821503f104161f582cd00a21b4c29e809b027e3eaa028c49d20ea093c3698105033616cc02886d5046e14f403e85c7001a1ab4684836d1a0e0ccc2258155124d059e1b28de8829710045264145920221041b2890a827318cc12f4133881e1e5a077c6d306ad01662738154803f146400380ef069e007a024c04900b1046e0a583111a35044e08d8dbd0de5041e8438c1081f7094c00cc01b0b66006407d8113020e18bc2a880ab0019041e08385b3003203ec00d840f025300841bd4127800e168c23341138b66440a083c5b300fa006c00c80fb004216ac3738c13180230542ec892a81f708d437588b701f6049c54e40fb807a22da06ac3dd1f0d02b623f823c812b16441b8405787fe025201dcba30bfe3b3a008c75b0022098a004c133015a001c025811300120a1406a80ad1f32046401d8139020e000c19f82a70bfa17ca01dc0d5015a063c0c681c91f32001c02581290afa11e40354009850a012c0568007031a063c01d846908e61dcc0b3800905da015c0c7818d000e03ec1d740098382041c0048145061e0eba0b3c0070096044e0b38007031e044c873403b831a) (ReplayFast.packedGroup 6 0x325c03090a31ab631ac60980330e461a0c32e8649001e35442f88001075a355a007c0591abe008464b8061214631ac60980331ab61c8c341864f00d2017c3058c4d001e343202cc021192e01848518c6b182600cc6ad87230d021cb403480f71a52017c02d8d51011635242ef805880d3008464b80612146017c6ad8c6b182600cc0a48d510e4619ec34186810cfa003431d86490e5a18f439a8d290b5a357c030805f1ab631ac0108c130066022c6a485df1bce332a030cc6b0042304c03081490b663542030cd57003231ac2d58d5f077212840108c130336332c10783530d061974090817b0006313202ccc971826332c0e1805f0b561e1a01ecc97024a347a00cc01900c2028a00cc0a30b66006400680a30b56033400a803d00d206d4070403d8c6606dc0518059014e403a00cc63708b206bc051801501f2006402c80a50e2a086c01e400f848605e4054800f023d0046046864b018e056c0ac801080d314a403440a183b2028207cc01521ed00161cf800481ef085419d40f582c6026a074c0e918d103ce16380c7022903be44c890d00e60202074c40d0019038e61e8e1701c503960f28d1e81c7300c65f81970745006e00d81508133006c04c40bf803602fa043c01b010d038600d873c8093006c02440df80360512021c01b0251001e003804280d7006c0354075803601d206dc01b0425036600d854681ab006c2df409180360242069c01b0741033e00d8548818b006c2d040bb803612e205cc01b1dd502d600d81028167006c1f740af80361b9a055c01b106902760038328810b006c042409b8036212a040c01b10ad01ee00d8840805b006c423402580362122011c01b10a5007600a8c971a3e03146ab401b803600bc5ca8015001a006c00e909520da075431490710d721c840118361004a174422888c9005a0de4734878920fa019c4ca402d801a006c14a80250ba241b484a802d061601ec4ca8b4f132101ee31680150036161404d90f0805b006c006906d052a027c05d80b91eae2324164830b1329009600d800d20da425414a8021022241f409588c91e620fc41bc8141004a03cc0a181bc804b1cdc0f0836f0c8a2652011c01b001a007401181351ead008e0128057001a007401284510a0e006c0df906d212a075483886b90cd61ad433189a1023a02744d4859d013e3d140c08425034a055c4d780231d4a13ec1f883310166046a012c01d00360034836909503aa41c43598693046a01ec00d800d20da174415d80150b3a027c1258219116d007601080f7000e034c0108e3f0156189c06a88c10176247400e8421010225fa00ec0250176247444288c110d6027c226871d0e321c6c07486f90e0619a408c811d1d4e25ec4ad802d0642033c06c904b062e25fc767801c805b02ec48e80af016a027c17d80db12fa0b94184802d037a05bc1f2811681b70f8c4a7402d918218e4016897f0876272a012c0af016a22141f881e707f2166c7a9897b004a037a06ac0ab1c0a1ae43908627001a02ec06a88ad01b627b421587891242048c49240db815e02d405d83f10712136411c80e081ab02ec05780d3002a036c19183d1116d02060b0852d06460054006844b1d82062c19b80d5077a020206dc0ab1c0a1ae439080db119e21a45a788cb01c627b402b84c6805b0054184802d004a180c26a40e3815e02d41f880e3055d036e05780b51c0a1ae4335809f05720b2444980db1e8a27b44cf83f107ee269c071c59b01c300947a980df861206f206dc015098e433482240ab813e00540108895130202ec50381d51042249c46885070d721ac433586a7015626bc13a815d136e060408e90cd134102ae1a1800d01be0dac3748711124e0084503850711a2260444a81d5080e3b144a48ec112c63c3c05540d981a6400206bc90d114610bc48140c5802a03146af8a250d8a1cb40da81f4818b126c5028015050216ac12e84970d82031412282a5035103160108c00818711847124099987a026205fc009042502f604f905e8143074c442409d87ea394a017c02f1372025600a90c8805f225c01789a3012a26d41fc84290b9d025644b809507e2260c0ea862505aa1ad43318b951216255c42a80730491025644b8f990186260a017c09d005e417c050402f812a26d401789b11372107c05f8983000e027c27c80b1018202f449482bb184639847d583f1112e0fdc4d582e50b36050422f83ec814302544da802f136226e420f898303ba234c2e9803b0142378a04ec07d017e215404a89b5130618ac01789b111a642e40ae84db013902fe4c18095136a00bc4d88897017e234c85c80c3137204d449482c9095e39841f883f70b0a26ac00a84dd013e026e01080f30b3203c41a04095970e225c4c18057018626e202bc585010500be0178057137100be01785c50129015e02b89830186225a02bcb87005f260c003802f136a015c315809b018a26e42e982b1057625944948b3b20be252c04f812e818b1714384409d887e24a204dc007005e26d402b8e4b013602744dc832315fa0df44d583f7112d027604d802f136a076c3158da70d721c840038057089e0594469409b805e26d40ed862b1b4e1ae432b8721000e015c72589991e66027c04e89b9089e026c469409d80fa26d401781db0c56369c35c865713323ccc133851900cd015e06f809d1f55))) (q (q (ReplayFast.packedGroup 6 0x18d476a8011012a1a6a008c8a310de0254003802500f6243402581d51d72004400f801d009a240c5578017120d0076003801d155e0d6c18b803b120d007635b8745000e0074025401f84ae009200ec7b10f6a00744804011812a1a6c010807b004a21bc04a805f0026012c00381d51d721ac470d8e370d72228c35786350072007c26b88070096031c0ea8eb90d72195c3da86b11c3638dc0f5866b0a42035c481802b015a027c008804501d5007e00382bd0046007c0764025812a0094484804b00f60d9c25d402580661e7414982b5002a025402c8000803b00c400e401b982216ac60a4013804a23cc009807310fd004e0098949012a253400381d9005e006c4598ba30d72195c0b38943155e251c00b82571289006e01c891701820172009c02f000e00e4009802517b2006c48b4013800e004c4a288b300fa381435c8025129a1c842148e328027001c1c98025005a099400988b2805b001c0128367044a00543b08421129a019c4a3401d8a3e1b7200cc047052d005e5d186b90d5e19ac15e842f0b76005c51583a70631000e00185b31499000e00180390031000e2d5800280371c1c02f4019806e0032001c01500060962002c285002a00040028e890bde017a009c013009e00e415a80488027004c0558039056a00b2009c0070032006c1b383f1002602f40734013800e1d84224805300fa004a00dc449003200e415a83888033112400a80390042136406c8f7115b200648658c01050a0cf200cc3670ec2001e00380190019001e00388fd013601cc4424007800e023c4604007805e025402f86210072247404d80a10fea001c16b801d092613b401e8427085e25fc4bd82e9155e053c35f801b12f225f428f81670b7a0bf432986770dbe164c12a81cf062e3afc4ad403d8072001c0108fef17e9007604a805f0c42026c050805112f22abc442825712fe25ec2dd815d00aa01fc4be895b043a0dbc038894f0816088c09d870b01e62502003c021005e015c00381b3001a0054083803d003a0d7400d40578042300a003c455004200bc60784030136028404a805f12f6108c217897f11822abc4bc81670ca600e436f8401123a09540608317000d014e0b48f13036204c404e4007800e0d52018c0c90a3e18a40ec82c10d721ac435b86570dc21d140b3834d0a7e01bc25584ef09da19e426585b90e5e034431d8593060900463ad8053011200c400840418b560262005c0390016012201cc015000200e402f84f3005d00e601c801500fa08d40304039802a1bac03e823501723d54041807d046a015c06d80bb002a000401c811b00ca16a480f82c307b6010412283e08073020c03e823500ae036c00a8001009e13c40eb80690b560a0401c85970c7e06ac15b4069802a08d403e805701b6075c21b8069007205f445240698b56020a004c00300110106649804118a632245f78c9519160edc50a82f080c322dc03a86ea80bf2264040802f130a087c35c865703a603bc0b3899b121a1ac470d86b50d4a256409d8203033e253202dcc1517ce37446014019803203d200dc0190035016600c83de805f0064017404f8032268a026c01901bd012e00c890a80930064494403d803203c201bc01901a900ce00c80c480470064059401d803224ba007c0190e910026198800d002a06d40048049001d002600a81b50a46007400c8331001a013400a800f06b6008c0588009032a3ce46dd88b70c0a3b5406a4023802a021445b892a803b00540da800d001e0cc429180c1003a190c116890c803b0064198820d0b92021a007c01900d6024c00c80ce801714ec0004005802a0074010800f00160cc4002401d8042005414287870002003c60a801d006a07fc341867f0d8e1cec01183311a6e06d46e140238eae3482007c6eb001e1bac0008023050a186460a8e911aba071400640238dd6181c000849517c6313c2d4858903f61a0c36390290eae3102007c00d0002124430381ff0cfa18f433f873b00163a44007853b059e0d8c15b80c2801f002c00680010922181c0ff86830c9e3a446088d5518962a040bf8d0a800b3a44000800d003a001460782b71aaa0c046984005803200042eb800d00163a4400284910ae2003c08389a31252013c119400f806a07fc7f8867d1a6618f410a853b00f1002e000800b1a36300c002834119fa37d4340872d0776345c05f810d05c5002e005800f0dd62812007c00b076a07cc7f7400b8002124400583b5055600dc0ff86830d8e1d5c607400b803a2812002c39307960f040108005006e002c3b280908017000424882ef140a1b1412381f30e5a13dc6224005800212446018d1b1a2e00d42eb85550af61d543428077003a1dc2000c0010042304a000c0050dd600041428d5f000a313464b8035001e01b48518d5b17961a0c32782b3001611aa002c00f00da428c64b80010096008c01e83cb0662355c69a8285001200748298d5f1a9200146864023801e01b485180010046007407240239aa200040078d57192e01b48518d5b003a2f2c340867d0e5a18f40118d5f075606d43b440239f7e0002007c001001e0074375400f801e043a00ec009009608d404288b6801f00047488d511aae003c22d800d0566112c12b8022801f00047df8002800300040078d5b0b5615ac00e400f8002347c64b802121420492000c0690042) (ReplayFast.packedGroup 4 0x6c0108001000e001414280130012000c3b7801719e6300c6908cfd006a37cc340872d0482346a004c2850072006c01085970caa155c3cb800f0bb200243038560800f000424a80390036008400380030b5600a4341865d0d8e007402d4007802200e401082690022018c0038001007201240108331001a03a415b800b1b3a009c6994013807223bc003c007050a001412c80c1002200e4004876f001e004c3a1801b019600e401080951fde025c0698c02802700e401087a31b4a05da007c039004209a2003c0110036008414385ab0b2e08b410090a304a6086401c8007001e0a4483280131fea09ac01f810100ee19ec07e827708ca15642ad83630c52071a007c0070042004400d82870b561e5c116825304320964060801f016a003c0ec821f0c523db435c86b70026195c3a280b7003236ac7bd401f8036161c143401d8b661d4c61e8a0501ba0dfc3508cf280370a0400d8009002a09fc031401b8072008400a827f0502120401486810e5a008c61e801f003a005400084c5007202bc02181f10035007600e828104fe008c00a90651fb20f5400f827f00460084020401d802a0084140827f090200e40118c3d003a1d0c50287a301c5007661e801c804716cc00fc27f050242b400ec0390042281431f8010802f00e47f74011804a)) (q (ReplayFast.packedGroup 1 0x1c010800302920054004858700be3dbc29a8004801716b4004c70700be00540da400180023242003c00118a500160008c8680072fbc000c0150072) (ReplayFast.packedGroup 0 0xe40108003015e0024142800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23088 : (runProg 6 (evenMask 217) (s23088,get4 s23088 0) p23088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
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
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h82 h88 h90 h92 h94 h100 h102 h104 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u92 (R u90 Z1424 90) 92) 124)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1436 90) 92) 124)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23088 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4550 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,Z5991,Z917,Z917⟩,⟨(R u124 Z2274 124),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4991 u76 76) u96 96),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z6162,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u113 Z2537 113),(R (R Z7195 u82 82) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3493⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1787 u36 36),(R (R Z6368 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u102 Z2782 102),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3729⟩,⟨⟨Z692,(R (R (R Z5713 u36 36) u96 96) u100 100),Z692,Z692⟩,⟨Z2113,Z6572,Z2113,Z2113⟩,⟨(R u124 (R u90 Z2995 90) 124),Z7767,(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩,(R (R Z4078 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4652,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1048,(R Z6036 u82 82),Z1048,Z1048⟩,⟨Z2352,Z6847,Z2352,Z2352⟩,(R u63 Z3266 63)⟩,⟨⟨Z261,(R (R Z5062 u84 84) u96 96),Z261,Z261⟩,⟨Z1493,(R Z6204 u82 82),Z1493,Z1493⟩,⟨(R u113 Z2570 113),(R Z7251 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3553⟩,⟨⟨(R Z482 u26 26),(R (R Z5375 u36 36) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1897,(R (R Z6391 u24 24) u88 88),Z1897,Z1897⟩,⟨(R u63 Z2815 63),(R (R Z7530 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3762⟩,⟨⟨(R u15 Z728 15),(R (R Z5770 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2143,(R Z6615 u110 110),Z2143,Z2143⟩,(R u124 (R u92 Z3101 92) 124),Z4170⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1086,Z6079,Z1086,Z1086⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6949 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3324⟩,⟨⟨(R u102 Z293 102),(R (R (R Z5138 u36 36) u96 96) u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6256,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),(R (R Z7311 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5454 u36 36) u96 96) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z6496 u94 94),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R Z2884 u24 24),(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3823⟩,⟨⟨(R u79 Z751 79),Z5825,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2166,(R Z6660 u110 110),Z2166,Z2166⟩,(R u127 Z3151 127),Z4266⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4900,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1151 u24 24),(R (R Z6115 u24 24) u88 88),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u49 Z2514 49),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3432⟩,⟨⟨Z357,Z5177,Z357,Z357⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6322 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2733 113),(R (R Z7406 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3686⟩,⟨⟨(R u15 Z634 15),(R (R Z5665 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2038,Z6539,Z2038,Z2038⟩,⟨(R u113 Z2943 113),(R Z7583 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3875⟩,⟨⟨(R u79 Z788 79),Z5865,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2212,(R Z6714 u82 82),Z2212,Z2212⟩,Z3200,(R Z4466 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4568 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z965 u84 84) u91 91),Z5998,(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨Z2300,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2300,Z2300⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z200 1),(R (R Z5008 u76 76) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1355,(R Z6172 u82 82),Z1355,Z1355⟩,⟨(R u49 Z2542 49),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3510⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1809,(R (R (R Z6375 u24 24) u88 88) u104 104),Z1809,Z1809⟩,⟨(R u102 Z2791 102),(R (R (R (R Z7518 u24 24) u88 88) u94 94) u110 110),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3739⟩,⟨⟨Z696,(R Z5734 u96 96),Z696,Z696⟩,⟨Z2130,(R Z6587 u110 110),Z2130,Z2130⟩,⟨(R u124 Z3005 124),Z7817,(R u124 Z3005 124),(R u124 Z3005 124)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1058,(R (R Z6046 u24 24) u88 88),Z1058,Z1058⟩,⟨Z2360,Z6871,Z2360,Z2360⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z272 u38 38),(R Z5070 u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1497 u94 94),(R Z6215 u82 82),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2594,(R (R Z7275 u82 82) u104 104),Z2594,Z2594⟩,Z3591⟩,⟨⟨(R u90 Z491 90),(R (R Z5379 u36 36) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u102 Z1906 102),(R (R Z6396 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2840 127),(R (R Z7537 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3767⟩,⟨⟨(R u15 Z735 15),(R (R Z5775 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2147,Z6628,Z2147,Z2147⟩,(R u124 Z3111 124),(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4803 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,(R Z6087 u110 110),Z1096,Z1096⟩,⟨Z2454,(R (R (R Z6955 u24 24) u88 88) u110 110),Z2454,Z2454⟩,Z3357⟩,⟨⟨(R u15 Z309 15),(R (R Z5149 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6272,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u36 36),(R (R Z7317 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3641⟩,⟨⟨Z580,(R (R Z5469 u36 36) u100 100),Z580,Z580⟩,⟨Z1984,(R (R Z6508 u94 94) u104 104),Z1984,Z1984⟩,⟨(R Z2907 u88 88),(R (R Z7555 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3831⟩,⟨⟨(R u79 Z757 79),Z5838,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2176,(R Z6675 u110 110),Z2176,Z2176⟩,(R u127 Z3162 127),Z4282⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,Z6132,Z1168,Z1168⟩,⟨(R u113 Z2525 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3452⟩,⟨⟨(R Z377 u24 24),Z5189,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6344,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2750,(R (R Z7440 u94 94) u110 110),Z2750,Z2750⟩,Z3692⟩,⟨⟨(R u79 Z648 79),Z5686,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6547,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2955 113),(R (R Z7715 u94 94) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3885⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5954,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2237,Z6738,Z2237,Z2237⟩,(R Z3224 u110 110),Z4486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4576 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z974,Z6011,Z974,Z974⟩,⟨Z2340,(R (R Z6803 u24 24) u88 88),Z2340,Z2340⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1447,(R (R (R Z6180 u24 24) u82 82) u88 88),Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3527⟩,⟨⟨(R u65 Z447 65),(R Z5294 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1814 u100 100),(R (R Z6380 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2795 102),(R (R Z7522 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3746⟩,⟨⟨(R Z718 u94 94),(R (R Z5761 u36 36) u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z2135,Z6596,Z2135,Z2135⟩,⟨(R u90 Z3010 90),(R Z7839 u110 110),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z4126⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4718,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1074,Z6062,Z1074,Z1074⟩,⟨(R Z2369 u38 38),(R (R Z6887 u24 24) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u102 Z282 102),Z5083,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1504,(R Z6223 u82 82),Z1504,Z1504⟩,⟨(R u113 Z2621 113),(R (R Z7288 u82 82) u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3614⟩,⟨⟨Z503,Z5398,Z503,Z503⟩,⟨(R u102 Z1957 102),(R Z6408 u94 94),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2849 127),(R (R (R Z7542 u24 24) u88 88) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩,⟨⟨(R u79 Z743 79),(R (R Z5780 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2151,(R (R Z6638 u104 104) u110 110),Z2151,Z2151⟩,(R u124 (R u92 Z3116 92) 124),(R (R (R Z4213 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z4863 u36 36) u100 100),Z88,Z88⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z6096,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2479,(R Z6987 u94 94),Z2479,Z2479⟩,Z3380⟩,⟨⟨(R u79 Z334 79),(R (R Z5153 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1629 u28 28),Z6288,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R (R Z2696 u84 84) u100 100),Z7354,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3647⟩,⟨⟨(R Z589 u28 28),(R (R (R Z5610 u36 36) u91 91) u100 100),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z2016,(R Z6523 u94 94),Z2016,Z2016⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7559 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3847⟩,⟨⟨(R u15 Z762 15),Z5844,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2184 u110 110),Z6684,(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u127 Z3166 127),Z4310⟩⟩,⟨⟨⟨Z149,(R (R Z4930 u76 76) u84 84),Z149,Z149⟩,⟨(R Z1179 u88 88),(R Z6144 u104 104),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2529 113),(R Z7133 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3462⟩,⟨⟨Z390,(R Z5204 u84 84),Z390,Z390⟩,⟨(R Z1737 u38 38),(R (R (R Z6358 u24 24) u88 88) u94 94),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2766,(R (R (R Z7490 u24 24) u88 88) u94 94),Z2766,Z2766⟩,Z3699⟩,⟨⟨(R u79 Z660 79),Z5694,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2084,(R Z6555 u110 110),Z2084,Z2084⟩,⟨Z2965,Z7754,Z2965,Z2965⟩,Z3986⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5964 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2242,(R Z6754 u82 82),Z2242,Z2242⟩,(R (R Z3229 u94 94) u110 110),Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4630,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z6022,Z1023,Z1023⟩,⟨(R Z2345 u110 110),(R (R Z6835 u94 94) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1470,(R Z6196 u82 82),Z1470,Z1470⟩,⟨(R u49 Z2550 49),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3538⟩,⟨⟨Z459,(R (R (R Z5342 u36 36) u91 91) u100 100),Z459,Z459⟩,⟨(R Z1892 u38 38),(R (R (R Z6386 u24 24) u88 88) u110 110),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2799 102),(R (R Z7526 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3758⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R (R Z5765 u36 36) u100 100),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z2139,Z6607,Z2139,Z2139⟩,(R u127 (R u124 Z3049 124) 127),Z4158⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,Z6070,Z1082,Z1082⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6918 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3317⟩,⟨⟨(R u102 Z288 102),Z5130,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1514,(R (R Z6238 u24 24) u88 88),Z1514,Z1514⟩,⟨(R u113 Z2632 113),(R Z7296 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨Z512,Z5405,Z512,Z512⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6428,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z2859,(R (R (R Z7546 u24 24) u88 88) u104 104),Z2859,Z2859⟩,Z3811⟩,⟨⟨(R u79 Z747 79),(R (R Z5787 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2155,(R Z6652 u104 104),Z2155,Z2155⟩,(R u63 Z3125 63),(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4882,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z6108,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R Z2505 u104 104),(R (R (R Z7084 u24 24) u88 88) u94 94),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3399⟩,⟨⟨(R u79 Z343 79),Z5168,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6296 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),Z7391,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3665⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5616 u36 36) u91 91) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z2025 u104 104),Z6534,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2927 49),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3861⟩,⟨⟨(R u15 Z766 15),Z5853,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2188 u110 110),(R Z6696 u110 110),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3195,(R (R Z4426 u91 91) u96 96)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4945 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u90 Z1267 90),Z6152,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2533 113),(R (R Z7181 u82 82) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3467⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R Z5248 u36 36) u84 84) u100 100),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1762 u100 100),(R (R Z6363 u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2776 u38 38),(R (R Z7498 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3719⟩,⟨⟨Z688,(R (R (R Z5709 u36 36) u96 96) u100 100),Z688,Z688⟩,⟨Z2107,Z6564,Z2107,Z2107⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z7759 u110 110),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩,Z4018⟩,⟨⟨(R Z886 u26 26),(R (R Z5975 u24 24) u88 88),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2255,(R Z6772 u104 104),Z2255,Z2255⟩,(R u63 Z3239 63),(R Z4526 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4558 u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,Z5992,Z922,Z922⟩,⟨(R u124 Z2280 124),(R (R Z6796 u24 24) u88 88),(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z5001 u76 76),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u90 Z1324 90),Z6163,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2538 113),(R (R Z7198 u82 82) u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3495⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5270 u36 36) u84 84) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1788 u36 36),(R (R Z6370 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u102 Z2787 102),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3733⟩,⟨⟨Z693,(R (R (R Z5714 u36 36) u96 96) u100 100),Z693,Z693⟩,⟨Z2115,(R Z6574 u104 104),Z2115,Z2115⟩,⟨(R u90 Z2998 90),Z7768,(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R (R (R Z4082 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4662,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1051,Z6040,Z1051,Z1051⟩,⟨Z2354,(R Z6866 u104 104),Z2354,Z2354⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z269 u38 38),(R (R (R Z5063 u36 36) u84 84) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1494 u94 94),(R (R Z6208 u82 82) u104 104),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2572 113),(R (R Z7253 u82 82) u110 110),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3559⟩,⟨⟨(R Z483 u26 26),(R (R Z5376 u36 36) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u102 Z1899 102),(R (R Z6392 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2826 63),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3763⟩,⟨⟨(R u15 Z730 15),(R (R Z5771 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2144,(R Z6616 u110 110),Z2144,Z2144⟩,(R u124 (R u92 Z3106 92) 124),Z4174⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4780 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1093,Z6080,Z1093,Z1093⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3325⟩,⟨⟨Z294,(R Z5144 u96 96),Z294,Z294⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6260,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2645,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2645,Z2645⟩,Z3635⟩,⟨⟨(R u79 Z556 79),(R (R Z5465 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1977,(R Z6499 u94 94),Z1977,Z1977⟩,⟨Z2886,(R (R (R Z7551 u24 24) u88 88) u104 104),Z2886,Z2886⟩,Z3826⟩,⟨⟨(R u79 Z753 79),Z5831,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2170,Z6667,Z2170,Z2170⟩,(R u127 Z3152 127),(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4902,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R (R Z6116 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2515 49),(R (R Z7089 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3434⟩,⟨⟨Z366,Z5183,Z366,Z366⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6332,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3689⟩,⟨⟨(R u79 Z645 79),(R (R Z5668 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2039,Z6540,Z2039,Z2039⟩,⟨(R u113 Z2946 113),(R (R Z7584 u94 94) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3879⟩,⟨⟨(R u79 Z793 79),Z5870,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2214,(R (R Z6717 u24 24) u88 88),Z2214,Z2214⟩,Z3201,(R Z4470 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4570 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z966 u84 84),Z5999,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2318,(R (R Z6800 u24 24) u88 88),Z2318,Z2318⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z201 1),(R (R Z5011 u76 76) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1356,(R Z6176 u82 82),Z1356,Z1356⟩,⟨(R u49 Z2543 49),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3517⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1810,(R (R (R Z6376 u24 24) u88 88) u104 104),Z1810,Z1810⟩,⟨Z2792,(R (R (R Z7519 u24 24) u88 88) u94 94),Z2792,Z2792⟩,Z3741⟩,⟨⟨Z697,(R Z5739 u96 96),Z697,Z697⟩,⟨Z2131,(R Z6588 u110 110),Z2131,Z2131⟩,⟨(R u124 (R u90 Z3006 90) 124),(R Z7833 u110 110),(R u124 (R u90 Z3006 90) 124),(R u124 (R u90 Z3006 90) 124)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4694,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R (R Z6047 u24 24) u88 88),Z1070,Z1070⟩,⟨Z2361,Z6873,Z2361,Z2361⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z273 u38 38),(R Z5072 u84 84),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1499,(R Z6216 u82 82),Z1499,Z1499⟩,⟨(R u49 Z2597 49),(R (R Z7276 u82 82) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3593⟩,⟨⟨Z492,(R (R Z5381 u36 36) u100 100),Z492,Z492⟩,⟨Z1911,(R (R Z6398 u24 24) u88 88),Z1911,Z1911⟩,⟨(R u127 Z2841 127),(R (R Z7538 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3769⟩,⟨⟨(R u15 Z739 15),(R (R Z5776 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2148,(R Z6630 u104 104),Z2148,Z2148⟩,(R u124 (R u92 Z3112 92) 124),(R (R Z4202 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4849 u36 36) u96 96) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1100 u24 24),(R Z6088 u110 110),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2465,(R (R Z6956 u24 24) u88 88),Z2465,Z2465⟩,Z3372⟩,⟨⟨(R u15 Z320 15),(R (R Z5150 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6276,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R Z7318 u24 24) u88 88),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3642⟩,⟨⟨(R Z586 u28 28),(R (R Z5470 u36 36) u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z2001,(R Z6512 u94 94),Z2001,Z2001⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7556 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3832⟩,⟨⟨(R u15 Z759 15),Z5839,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2177,(R Z6676 u110 110),Z2177,Z2177⟩,(R u127 Z3163 127),Z4294⟩⟩,⟨⟨⟨Z139,(R Z4917 u76 76),Z139,Z139⟩,⟨Z1171,Z6136,Z1171,Z1171⟩,⟨(R u113 Z2526 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3456⟩,⟨⟨(R Z378 u24 24),Z5191,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6348,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2753,(R Z7442 u94 94),Z2753,Z2753⟩,Z3694⟩,⟨⟨(R u79 Z656 79),Z5688,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6548,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2956 113),(R Z7722 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3886⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5959,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2238,Z6742,Z2238,Z2238⟩,(R (R Z3226 u94 94) u110 110),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4578 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,Z6012,Z980,Z980⟩,⟨(R Z2342 u110 110),(R (R Z6804 u24 24) u88 88),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1452,(R Z6184 u82 82),Z1452,Z1452⟩,⟨(R u49 Z2547 49),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3528⟩,⟨⟨(R u65 Z450 65),(R Z5297 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1815 u100 100),(R (R Z6382 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2796 102),(R (R Z7523 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3747⟩,⟨⟨(R Z719 u110 110),(R (R Z5762 u36 36) u100 100),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z2136,Z6600,Z2136,Z2136⟩,⟨(R u63 Z3030 63),(R Z7845 u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4138 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4726,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1075,Z6066,Z1075,Z1075⟩,⟨(R Z2370 u38 38),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨Z284,(R (R Z5092 u36 36) u100 100),Z284,Z284⟩,⟨Z1508,(R Z6227 u82 82),Z1508,Z1508⟩,⟨(R u113 Z2622 113),(R (R Z7289 u82 82) u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3615⟩,⟨⟨(R u90 Z504 90),Z5399,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u102 Z1960 102),Z6416,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2850 127),(R (R Z7543 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3799⟩,⟨⟨(R u79 Z744 79),(R (R Z5782 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2152,(R (R Z6640 u104 104) u110 110),Z2152,Z2152⟩,(R u124 (R u92 Z3117 92) 124),(R (R (R Z4214 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4864 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z6100,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R (R Z7039 u24 24) u82 82) u88 88),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3392⟩,⟨⟨(R u79 Z335 79),(R (R Z5154 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1630 u24 24),Z6292,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2700,(R Z7355 u104 104),Z2700,Z2700⟩,Z3651⟩,⟨⟨(R Z590 u28 28),(R (R (R Z5611 u36 36) u91 91) u100 100),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z2019,(R Z6527 u94 94),Z2019,Z2019⟩,⟨Z2912,(R (R Z7560 u24 24) u88 88),Z2912,Z2912⟩,Z3848⟩,⟨⟨(R u15 Z763 15),Z5846,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2185 u110 110),Z6688,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3175,(R (R Z4330 u36 36) u100 100)⟩⟩,⟨⟨⟨Z158,(R (R Z4931 u76 76) u84 84),Z158,Z158⟩,⟨(R Z1180 u88 88),Z6147,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2530 113),(R Z7159 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3463⟩,⟨⟨(R Z400 u88 88),(R (R (R Z5212 u36 36) u84 84) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u102 Z1755 102),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2768,(R (R Z7491 u24 24) u88 88),Z2768,Z2768⟩,Z3701⟩,⟨⟨Z669,Z5698,Z669,Z669⟩,⟨Z2095,(R Z6556 u110 110),Z2095,Z2095⟩,⟨(R Z2986 u60 60),(R Z7755 u110 110),(R Z2986 u60 60),(R Z2986 u60 60)⟩,Z4002⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5968,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2243,(R (R Z6757 u82 82) u104 104),Z2243,Z2243⟩,(R u63 Z3234 63),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4634,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,Z6023,Z1025,Z1025⟩,⟨Z2347,Z6842,Z2347,Z2347⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z237 65),(R Z5041 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1471,(R Z6199 u82 82),Z1471,Z1471⟩,⟨(R u49 Z2551 49),(R (R (R Z7241 u82 82) u94 94) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3539⟩,⟨⟨Z470,(R (R Z5353 u36 36) u100 100),Z470,Z470⟩,⟨(R Z1893 u38 38),(R (R (R Z6387 u24 24) u88 88) u110 110),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2801,(R (R (R Z7527 u24 24) u88 88) u110 110),Z2801,Z2801⟩,Z3759⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R (R Z5767 u36 36) u100 100),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z2140,Z6608,Z2140,Z2140⟩,(R u127 (R u124 Z3050 124) 127),Z4162⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4758 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1083,Z6072,Z1083,Z1083⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6932 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3318⟩,⟨⟨(R u102 Z289 102),Z5134,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1515,(R (R Z6240 u24 24) u88 88),Z1515,Z1515⟩,⟨(R u113 Z2633 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R u15 Z518 15),Z5408,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6436 u110 110),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2871,(R (R (R Z7547 u24 24) u88 88) u104 104),Z2871,Z2871⟩,Z3813⟩,⟨⟨(R u79 Z748 79),Z5817,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2156,Z6655,Z2156,Z2156⟩,(R u63 Z3127 63),(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,Z6112,Z1129,Z1129⟩,⟨(R u49 Z2509 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3417⟩,⟨⟨(R u79 Z344 79),Z5171,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6312,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2727 113),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3666⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5653 u36 36) u96 96) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2027 u104 104),Z6535,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2930 49),(R (R Z7564 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3866⟩,⟨⟨(R u15 Z767 15),Z5856,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2189,(R Z6700 u110 110),Z2189,Z2189⟩,Z3196,(R (R (R Z4432 u36 36) u91 91) u100 100)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4946 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u90 Z1268 90),(R Z6155 u110 110),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2534 113),(R Z7182 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3488⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5257 u84 84),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1765,(R (R Z6364 u24 24) u88 88),Z1765,Z1765⟩,⟨(R Z2777 u38 38),(R (R Z7499 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3725⟩,⟨⟨Z689,(R (R (R Z5710 u36 36) u96 96) u100 100),Z689,Z689⟩,⟨Z2108,Z6568,Z2108,Z2108⟩,⟨(R Z2990 u26 26),Z7762,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4034⟩,⟨⟨Z887,(R (R Z5976 u24 24) u88 88),Z887,Z887⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z6779 u24 24) u88 88),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,(R u63 Z3241 63),(R Z4534 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4560 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,Z5994,Z940,Z940⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z6797 u24 24) u88 88),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z6164,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u113 Z2540 113),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3496⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1789 u36 36),(R (R Z6371 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2788,(R (R (R Z7516 u24 24) u88 88) u94 94),Z2788,Z2788⟩,Z3735⟩,⟨⟨Z694,(R (R (R Z5716 u36 36) u96 96) u100 100),Z694,Z694⟩,⟨Z2116,Z6580,Z2116,Z2116⟩,⟨(R u124 Z3003 124),Z7811,(R u124 Z3003 124),(R u124 Z3003 124)⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4678,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1052,Z6042,Z1052,Z1052⟩,⟨Z2355,(R Z6867 u104 104),Z2355,Z2355⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z270 u38 38),(R Z5066 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1495 u94 94),(R Z6211 u82 82),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2573 113),(R Z7255 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3575⟩,⟨⟨(R Z484 u26 26),(R (R Z5377 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u102 Z1901 102),(R (R Z6394 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2834 127),(R (R Z7534 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3764⟩,⟨⟨(R u15 Z731 15),(R (R Z5773 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2145,Z6619,Z2145,Z2145⟩,(R u124 (R u92 Z3107 92) 124),Z4178⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4783 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1094,Z6083,Z1094,Z1094⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6953 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3326⟩,⟨⟨Z300,(R Z5145 u96 96),Z300,Z300⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6264,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,(R (R Z7315 u24 24) u88 88),Z2647,Z2647⟩,Z3637⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R (R Z5466 u36 36) u100 100),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z1978,(R Z6500 u94 94),Z1978,Z1978⟩,⟨Z2896,(R (R Z7552 u24 24) u88 88),Z2896,Z2896⟩,Z3829⟩,⟨⟨(R u79 Z754 79),Z5834,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2171,Z6668,Z2171,Z2171⟩,(R u127 Z3153 127),(R (R Z4274 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4909 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),Z6120,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2518 49),(R (R Z7090 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3437⟩,⟨⟨(R Z374 u24 24),Z5186,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6335 u110 110),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3690⟩,⟨⟨(R u79 Z646 79),(R (R Z5669 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2040,(R Z6542 u104 104),Z2040,Z2040⟩,⟨(R u113 Z2952 113),(R (R Z7698 u94 94) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3880⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5899 u24 24) u88 88),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2217,Z6721,Z2217,Z2217⟩,Z3208,(R (R Z4474 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4572 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z6002 u104 104),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2319,(R (R Z6801 u24 24) u88 88),Z2319,Z2319⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z211 1),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1357,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1357,Z1357⟩,⟨(R u49 Z2544 49),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3522⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1812 u100 100),(R (R Z6378 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2793 102),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3742⟩,⟨⟨Z702,(R Z5746 u96 96),Z702,Z702⟩,⟨Z2133,Z6591,Z2133,Z2133⟩,⟨(R u124 (R u90 Z3007 90) 124),Z7836,(R u124 (R u90 Z3007 90) 124),(R u124 (R u90 Z3007 90) 124)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4706,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1071,(R (R Z6048 u24 24) u88 88),Z1071,Z1071⟩,⟨Z2364,(R Z6880 u110 110),Z2364,Z2364⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨Z275,(R (R Z5078 u36 36) u100 100),Z275,Z275⟩,⟨Z1502,(R (R Z6219 u82 82) u110 110),Z1502,Z1502⟩,⟨(R u49 Z2598 49),(R (R Z7279 u82 82) u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3594⟩,⟨⟨(R u90 Z495 90),Z5393,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1923,(R (R Z6399 u24 24) u88 88),Z1923,Z1923⟩,⟨(R u127 Z2846 127),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3771⟩,⟨⟨(R u15 Z741 15),(R (R Z5778 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2149,(R Z6632 u104 104),Z2149,Z2149⟩,(R u124 (R u92 Z3113 92) 124),(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4860 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1102 u24 24),Z6091,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2477,(R (R Z6957 u24 24) u88 88),Z2477,Z2477⟩,Z3375⟩,⟨⟨(R u79 Z328 79),(R (R Z5151 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z6280 u110 110),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u124 Z2678 124),(R (R Z7319 u24 24) u88 88),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3644⟩,⟨⟨Z587,(R (R Z5472 u36 36) u100 100),Z587,Z587⟩,⟨Z2002,(R Z6516 u94 94),Z2002,Z2002⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7557 u24 24) u88 88) u110 110),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3842⟩,⟨⟨(R u15 Z760 15),Z5842,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2182,Z6679,Z2182,Z2182⟩,(R u127 Z3164 127),Z4298⟩⟩,⟨⟨⟨Z141,(R Z4920 u76 76),Z141,Z141⟩,⟨(R Z1176 u88 88),Z6139,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2527 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3458⟩,⟨⟨(R Z379 u24 24),(R (R Z5197 u84 84) u96 96),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6350 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2755,(R Z7443 u94 94),Z2755,Z2755⟩,Z3696⟩,⟨⟨(R u79 Z657 79),Z5689,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6551,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2958 113),(R Z7726 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3978⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5960,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2240,Z6747,Z2240,Z2240⟩,(R (R Z3227 u94 94) u110 110),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4580 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,(R Z6015 u110 110),Z986,Z986⟩,⟨(R Z2343 u110 110),(R (R Z6805 u24 24) u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1464,(R (R Z6192 u82 82) u94 94),Z1464,Z1464⟩,⟨(R u49 Z2548 49),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3531⟩,⟨⟨(R u65 Z452 65),(R Z5299 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1817,(R (R Z6383 u24 24) u88 88),Z1817,Z1817⟩,⟨Z2797,(R (R (R Z7524 u24 24) u88 88) u104 104),Z2797,Z2797⟩,Z3749⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R Z5763 u36 36) u100 100),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z2137,(R Z6602 u104 104),Z2137,Z2137⟩,⟨(R u63 Z3037 63),(R Z7850 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,Z6067,Z1076,Z1076⟩,⟨(R Z2372 u38 38),(R (R Z6906 u82 82) u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u102 Z286 102),(R Z5127 u96 96),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1509,(R Z6228 u82 82),Z1509,Z1509⟩,⟨(R u113 Z2623 113),(R Z7292 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3616⟩,⟨⟨(R u90 Z505 90),Z5402,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u102 Z1969 102),Z6420,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2852 127),(R (R Z7544 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3800⟩,⟨⟨(R u79 Z745 79),(R (R Z5783 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2153,(R Z6648 u104 104),Z2153,Z2153⟩,(R u124 Z3118 124),(R (R (R Z4215 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4865 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z6103 u82 82),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z7054 u24 24) u88 88),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3395⟩,⟨⟨(R u79 Z340 79),(R (R Z5156 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z6294 u24 24) u88 88),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2706 49),Z7374,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3661⟩,⟨⟨(R Z591 u28 28),(R (R (R Z5613 u36 36) u91 91) u100 100),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z2022,(R Z6528 u94 94),Z2022,Z2022⟩,⟨(R u49 Z2920 49),(R (R (R Z7561 u24 24) u88 88) u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3849⟩,⟨⟨(R u15 Z764 15),Z5847,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2186,(R Z6691 u110 110),Z2186,Z2186⟩,Z3177,(R (R Z4332 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4933 u76 76) u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1181,Z6148,Z1181,Z1181⟩,⟨(R u113 Z2531 113),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3464⟩,⟨⟨(R Z401 u104 104),(R (R (R (R Z5237 u36 36) u84 84) u91 91) u100 100),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u102 Z1756 102),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2774 u38 38),(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3703⟩,⟨⟨Z671,Z5704,Z671,Z671⟩,⟨Z2096,Z6559,Z2096,Z2096⟩,⟨(R (R Z2987 u26 26) u60 60),Z7756,(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩,(R Z4006 u96 96)⟩,⟨⟨Z876,Z5970,Z876,Z876⟩,⟨Z2246,(R (R Z6760 u82 82) u110 110),Z2246,Z2246⟩,(R u63 Z3235 63),(R (R (R Z4513 u36 36) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4638,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1026,Z6024,Z1026,Z1026⟩,⟨Z2349,(R Z6844 u110 110),Z2349,Z2349⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z239 65),(R Z5046 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1490,(R Z6200 u82 82),Z1490,Z1490⟩,⟨(R u113 Z2568 113),(R (R Z7243 u82 82) u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3540⟩,⟨⟨Z472,(R (R (R Z5363 u36 36) u96 96) u100 100),Z472,Z472⟩,⟨(R Z1894 u38 38),(R (R (R Z6388 u24 24) u88 88) u110 110),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,(R (R Z7528 u24 24) u88 88),Z2806,Z2806⟩,Z3760⟩,⟨⟨(R u15 Z726 15),(R (R Z5768 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2141,Z6611,Z2141,Z2141⟩,(R u127 Z3056 127),Z4166⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4768 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1084,(R Z6074 u104 104),Z1084,Z1084⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6935 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3320⟩,⟨⟨(R u102 Z291 102),Z5135,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1516,Z6244,Z1516,Z1516⟩,⟨(R u113 Z2634 113),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨(R u15 Z519 15),Z5409,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z6442,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R Z2881 u24 24),(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3814⟩,⟨⟨(R u79 Z749 79),Z5818,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2164,Z6656,Z2164,Z2164⟩,(R u63 Z3128 63),(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4888,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1142,(R (R Z6113 u24 24) u88 88),Z1142,Z1142⟩,⟨(R u49 Z2510 49),(R (R Z7086 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3418⟩,⟨⟨(R u79 Z346 79),Z5173,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6314,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2731 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3668⟩,⟨⟨(R u15 Z622 15),(R Z5660 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2028 u104 104),Z6536,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z7565 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3868⟩,⟨⟨(R u15 Z768 15),Z5859,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2191,Z6703,Z2191,Z2191⟩,Z3197,(R Z4438 u91 91)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4948 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1287 u91 91),(R Z6156 u110 110),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R u113 Z2535 113),(R Z7187 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3489⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (R (R Z5258 u36 36) u84 84) u96 96) u100 100),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1782,(R (R Z6366 u24 24) u88 88),Z1782,Z1782⟩,⟨(R Z2778 u38 38),(R (R (R Z7512 u24 24) u88 88) u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3726⟩,⟨⟨Z690,(R (R (R Z5711 u36 36) u96 96) u100 100),Z690,Z690⟩,⟨Z2110,Z6570,Z2110,Z2110⟩,⟨(R (R Z2991 u26 26) u60 60),(R Z7763 u110 110),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩,Z4038⟩,⟨⟨(R Z888 u26 26),Z5978,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2269,Z6783,Z2269,Z2269⟩,(R u63 Z3244 63),(R Z4538 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4564 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z5996,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2295,(R (R Z6798 u24 24) u88 88),Z2295,Z2295⟩,(R u127 Z3251 127)⟩,⟨⟨Z194,(R (R Z5006 u76 76) u96 96),Z194,Z194⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z6168,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2541,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z2541,Z2541⟩,Z3498⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1808,(R (R (R Z6374 u24 24) u88 88) u104 104),Z1808,Z1808⟩,⟨(R u102 Z2789 102),(R (R (R Z7517 u24 24) u88 88) u94 94),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3737⟩,⟨⟨Z695,(R Z5732 u96 96),Z695,Z695⟩,⟨Z2121,Z6584,Z2121,Z2121⟩,⟨(R u124 (R u90 Z3004 90) 124),(R Z7814 u110 110),(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4680,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1057,Z6044,Z1057,Z1057⟩,⟨Z2358,(R Z6870 u110 110),Z2358,Z2358⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z271 u38 38),(R Z5069 u84 84),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1496 u94 94),(R Z6212 u82 82),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2575 113),(R Z7256 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3589⟩,⟨⟨(R Z485 u26 26),(R (R Z5378 u36 36) u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u102 Z1905 102),(R (R Z6395 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2837 127),(R (R (R Z7535 u24 24) u88 88) u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3765⟩,⟨⟨(R u15 Z732 15),(R (R Z5774 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2146,Z6624,Z2146,Z2146⟩,(R u124 (R u92 Z3110 92) 124),Z4186⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4789 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,Z6084,Z1095,Z1095⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6954 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3352⟩,⟨⟨(R u15 Z308 15),(R Z5147 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6268 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2668 u36 36) u60 60),(R (R (R Z7316 u24 24) u88 88) u110 110),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3639⟩,⟨⟨Z569,(R (R Z5468 u36 36) u100 100),Z569,Z569⟩,⟨Z1981,(R Z6504 u94 94),Z1981,Z1981⟩,⟨(R Z2906 u104 104),(R (R (R Z7553 u24 24) u88 88) u110 110),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3830⟩,⟨⟨(R u79 Z755 79),Z5836,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2172,Z6672,Z2172,Z2172⟩,(R u127 Z3154 127),(R (R Z4276 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4910 u76 76) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,Z6131,Z1167,Z1167⟩,⟨(R u49 Z2524 49),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3439⟩,⟨⟨(R Z376 u24 24),Z5187,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1712,Z6339,Z1712,Z1712⟩,⟨(R u113 Z2745 113),(R Z7439 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3691⟩,⟨⟨(R u79 Z647 79),(R (R Z5671 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2050,(R Z6544 u104 104),Z2050,Z2050⟩,⟨(R u113 Z2953 113),(R Z7711 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5943,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2236,(R (R Z6734 u24 24) u88 88),Z2236,Z2236⟩,Z3214,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4574 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,(R Z6004 u104 104),Z973,Z973⟩,⟨Z2338,(R (R (R Z6802 u24 24) u88 88) u110 110),Z2338,Z2338⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1366 u28 28),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2545 49),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3524⟩,⟨⟨(R u65 Z446 65),(R Z5292 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1813 u100 100),(R (R Z6379 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2794,(R (R (R Z7521 u24 24) u88 88) u94 94),Z2794,Z2794⟩,Z3745⟩,⟨⟨Z708,(R Z5751 u96 96),Z708,Z708⟩,⟨Z2134,Z6595,Z2134,Z2134⟩,⟨Z3008,(R Z7837 u110 110),Z3008,Z3008⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨Z35,Z4710,Z35,Z35⟩,⟨Z1072,(R Z6059 u94 94),Z1072,Z1072⟩,⟨Z2367,Z6882,Z2367,Z2367⟩,(R u127 Z3292 127)⟩,⟨⟨(R u102 Z277 102),Z5081,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1503,(R (R Z6220 u82 82) u110 110),Z1503,Z1503⟩,⟨(R u49 Z2610 49),(R Z7282 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3613⟩,⟨⟨(R u90 Z502 90),Z5397,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u102 Z1956 102),(R (R Z6400 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2847 127),(R (R Z7541 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3793⟩,⟨⟨(R u79 Z742 79),(R (R Z5779 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2150,(R Z6636 u104 104),Z2150,Z2150⟩,(R u124 (R u92 Z3115 92) 124),(R (R Z4210 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4861 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,Z6094,Z1112,Z1112⟩,⟨Z2478,(R (R Z6958 u24 24) u88 88),Z2478,Z2478⟩,Z3378⟩,⟨⟨(R u79 Z331 79),(R (R Z5152 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1628 u24 24) u28 28),Z6284,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u124 Z2684 124),(R (R Z7349 u94 94) u110 110),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3645⟩,⟨⟨(R Z588 u28 28),(R (R (R (R Z5598 u36 36) u91 91) u96 96) u100 100),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z2015,(R (R Z6520 u94 94) u110 110),Z2015,Z2015⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7558 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3845⟩,⟨⟨(R u15 Z761 15),Z5843,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2183 u110 110),Z6683,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u127 Z3165 127),Z4302⟩⟩,⟨⟨⟨Z146,(R (R (R (R Z4927 u36 36) u76 76) u84 84) u100 100),Z146,Z146⟩,⟨(R Z1177 u88 88),Z6140,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2528 113),Z7131,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3460⟩,⟨⟨Z380,(R (R (R Z5198 u36 36) u84 84) u100 100),Z380,Z380⟩,⟨(R Z1736 u36 36),(R (R Z6352 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2764,(R Z7484 u110 110),Z2764,Z2764⟩,Z3697⟩,⟨⟨(R u79 Z658 79),Z5692,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2083,Z6552,Z2083,Z2083⟩,⟨Z2961,(R Z7732 u94 94),Z2961,Z2961⟩,(R Z3982 u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5963 u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2241,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2241,Z2241⟩,(R (R Z3228 u94 94) u110 110),Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4586 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z995 u24 24) u28 28),Z6019,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R Z2344 u110 110),(R (R Z6832 u94 94) u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1465,(R Z6195 u82 82),Z1465,Z1465⟩,⟨(R u49 Z2549 49),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3536⟩,⟨⟨Z455,(R (R Z5317 u36 36) u100 100),Z455,Z455⟩,⟨Z1871,(R (R Z6384 u24 24) u88 88),Z1871,Z1871⟩,⟨(R u102 Z2798 102),(R (R Z7525 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3756⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R (R Z5764 u36 36) u100 100),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z2138,(R Z6604 u104 104),Z2138,Z2138⟩,(R u127 (R u124 Z3045 124) 127),(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4751 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1081,Z6068,Z1081,Z1081⟩,⟨Z2401,(R Z6907 u82 82),Z2401,Z2401⟩,(R u127 Z3298 127)⟩,⟨⟨Z287,(R (R Z5128 u36 36) u100 100),Z287,Z287⟩,⟨Z1510,(R Z6232 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2624 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3617⟩,⟨⟨(R Z507 u76 76),Z5404,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z6424 u104 104),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z2855,(R (R Z7545 u24 24) u88 88),Z2855,Z2855⟩,Z3810⟩,⟨⟨(R u79 Z746 79),(R (R Z5785 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2154,(R Z6650 u104 104),Z2154,Z2154⟩,Z3124,(R (R (R Z4216 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4867 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z6104 u82 82),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z7068 u24 24) u88 88),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3397⟩,⟨⟨(R u79 Z341 79),Z5167,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6295 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),(R Z7380 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3663⟩,⟨⟨Z618,(R (R (R Z5614 u36 36) u91 91) u100 100),Z618,Z618⟩,⟨(R Z2024 u104 104),(R Z6532 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2921 49),(R (R (R Z7562 u24 24) u88 88) u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854⟩,⟨⟨(R u15 Z765 15),Z5849,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2187 u110 110),(R Z6695 u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3194,(R Z4422 u91 91)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4942 u36 36) u76 76) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1260 u26 26),Z6151,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2532 113),(R Z7178 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3465⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5247 u84 84) u96 96),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u102 Z1757 102),(R (R Z6362 u24 24) u88 88),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2775,(R (R Z7496 u24 24) u88 88),Z2775,Z2775⟩,Z3716⟩,⟨⟨Z680,Z5706,Z680,Z680⟩,⟨Z2104,Z6563,Z2104,Z2104⟩,⟨(R (R Z2988 u26 26) u60 60),Z7758,(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R Z885 u26 26),(R (R Z5974 u24 24) u88 88),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2249,(R (R Z6765 u24 24) u88 88),Z2249,Z2249⟩,(R u63 Z3236 63),(R (R (R Z4516 u36 36) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4646,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1027,Z6031,Z1027,Z1027⟩,⟨Z2351,Z6845,Z2351,Z2351⟩,Z3264⟩,⟨⟨Z247,(R Z5061 u84 84),Z247,Z247⟩,⟨Z1491,(R Z6203 u82 82),Z1491,Z1491⟩,⟨(R u113 Z2569 113),(R (R (R Z7244 u82 82) u94 94) u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3543⟩,⟨⟨(R Z480 u26 26),(R (R Z5374 u36 36) u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1896 u38 38),(R (R Z6390 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),(R (R Z7529 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3761⟩,⟨⟨(R u15 Z727 15),(R (R Z5769 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2142,Z6612,Z2142,Z2142⟩,(R u127 Z3061 127),Z4168⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4773 u84 84) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1085,(R Z6076 u104 104),Z1085,Z1085⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3323⟩,⟨⟨(R u102 Z292 102),Z5137,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1520,(R Z6252 u94 94),Z1520,Z1520⟩,⟨(R u113 Z2635 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨(R u15 Z531 15),Z5411,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6495 u94 94),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R Z2883 u24 24),(R (R (R Z7549 u24 24) u88 88) u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3817⟩,⟨⟨(R u79 Z750 79),Z5822,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2165,(R Z6659 u110 110),Z2165,Z2165⟩,(R u63 Z3140 63),(R Z4262 u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4897,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1150 u24 24),(R (R Z6114 u24 24) u88 88),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u49 Z2511 49),(R (R Z7087 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3420⟩,⟨⟨Z353,Z5174,Z353,Z353⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6316,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2732 113),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3680⟩,⟨⟨(R u15 Z630 15),(R Z5662 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2029,Z6538,Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R (R Z7566 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3874⟩,⟨⟨(R u79 Z786 79),Z5863,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2211,Z6712,Z2211,Z2211⟩,Z3199,(R Z4450 u91 91)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4956 u36 36) u76 76) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z6159,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u113 Z2536 113),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3491⟩,⟨⟨Z406,(R (R Z5267 u84 84) u96 96),Z406,Z406⟩,⟨(R Z1786 u36 36),(R (R Z6367 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2779 u38 38),(R (R (R Z7513 u24 24) u88 88) u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3727⟩,⟨⟨Z691,(R (R (R Z5712 u36 36) u96 96) u100 100),Z691,Z691⟩,⟨Z2112,Z6571,Z2112,Z2112⟩,⟨(R u124 Z2994 124),(R Z7765 u110 110),(R u124 Z2994 124),(R u124 Z2994 124)⟩,(R Z4058 u76 76)⟩,⟨⟨(R Z889 u26 26),Z5990,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u124 Z2271 124),(R (R Z6793 u24 24) u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u63 Z3247 63),(R Z4542 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23088 ok23088)
