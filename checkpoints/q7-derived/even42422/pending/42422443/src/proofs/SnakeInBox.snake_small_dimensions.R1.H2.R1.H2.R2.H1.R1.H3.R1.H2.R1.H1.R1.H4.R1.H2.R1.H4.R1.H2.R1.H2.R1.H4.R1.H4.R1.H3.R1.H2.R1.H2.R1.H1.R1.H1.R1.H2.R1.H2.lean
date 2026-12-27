import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s26738 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309941) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 119860995244116) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605092909203) (lf 891813887665029176) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 1044936275599491108) (lf 16712130803) (lf 16712130803))) (node (node (lf 11611021451) (lf 119856431841296) (lf 11611021451) (lf 11611021451)) (node (lf 26941189365777) (lf 131956428636256) (lf 26941189365777) (lf 26941189365777)) (node (lf 50033349713947) (lf 127558314950730) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227553852) (lf 8560136020396645777450) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 712727) (lf 138549740404776) (lf 712727) (lf 712727)) (node (lf 136902151184553) (lf 105013293121556) (lf 136902151184553) (lf 136902151184553)) (node (lf 16376463589) (lf 7969741112153366380552) (lf 16376463589) (lf 16376463589)) (node (lf 3178761) (lf 972878680487968824) (lf 3178761) (lf 3178761))) (node (node (lf 1564815) (lf 9150593961442522431532) (lf 1564815) (lf 1564815)) (node (lf 96716463925156082222497824) (lf 1004411579695415334) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040943791) (lf 1098959680723877908) (lf 16040943791) (lf 16040943791)) (lf 3440961))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380318609451) (lf 116560447045686) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 64327135043605) (lf 1004411581171810364) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445145505848) (lf 134148203773988) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5301723143) (lf 7822194192156302082076) (lf 5301723143) (lf 5301723143)) (node (lf 62125695639569) (lf 122604673818632) (lf 62125695639569) (lf 62125695639569)) (node (lf 16980385949) (lf 972892981051457618) (lf 16980385949) (lf 16980385949)) (node (lf 1007711) (lf 1098979471933243440) (lf 1007711) (lf 1007711))) (node (node (lf 1269787) (lf 138549740404776) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 1099000914557960212) (lf 103916399648923) (lf 103916399648923)) (node (lf 15503777959) (lf 1098953083654111240) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 103361341374524) (lf 3391773) (lf 3391773))) (node (node (lf 15100813469) (lf 8264961095818015064110) (lf 15100813469) (lf 15100813469)) (node (lf 56630687948871) (lf 105014769565738) (lf 56630687948871) (lf 56630687948871)) (node (lf 140753663541480) (lf 1044916484390387732) (lf 140753663541480) (lf 140753663541480)) (lf 3195211))) (node (node (node (lf 11208302727) (lf 8855193839290336739344) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350187) (lf 8855365002464456196160) (lf 33538393350187) (lf 33538393350187)) (node (lf 103367511432038939215151126) (lf 115461539381316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136904835801273) (lf 6789167522324991524902) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 44533509529617) (lf 8265006121918684200988) (lf 44533509529617) (lf 44533509529617)) (node (lf 133053122240658) (lf 122604673695752) (lf 133053122240658) (lf 133053122240658)) (node (lf 12987084341976450662480) (lf 127556167499880) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 1958111) (lf 108857020432432) (lf 1958111) (lf 1958111))) (node (node (lf 10478020867438799962132) (lf 119858310889516) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 33539064438813) (lf 14965833764) (lf 33539064438813) (lf 33539064438813)) (node (lf 136905372803241) (lf 74772159954952) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309863) (lf 1098993765584617540) (lf 3309863) (lf 3309863))) (node (node (lf 10847144907794660253702) (lf 119858981978166) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1486246156383641610) (lf 115461539381296) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16443662547) (lf 91266713174052) (lf 16443662547) (lf 16443662547)) (lf 3490139))) (node (node (node (lf 756683911430455428) (lf 1179664) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 25841409253391) (lf 138552290541646) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120901719) (lf 108858027147334) (lf 8120901719) (lf 8120901719)) (node (lf 16980599019) (lf 828753598149492774) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013756563) (lf 94569274638376) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1044909887320743944) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 74770012209160) (lf 1925351) (lf 1925351)) (node (lf 17249050817) (lf 118754504278064) (lf 17249050817) (lf 17249050817))) (node (node (lf 221207) (lf 9298023798844391161900) (lf 221207) (lf 221207)) (node (lf 1135012671898730668) (lf 127556167467044) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 68727060930605) (lf 81369229459476) (lf 68727060930605) (lf 68727060930605)) (lf 3195187)) (node (node (lf 57727112241189) (lf 136352327729216) (lf 57727112241189) (lf 57727112241189)) (node (lf 1513262256791076880) (lf 122607492481074) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 139104933028083) (lf 4966449188) (lf 139104933028083) (lf 139104933028083)) (lf 3211625)))) (node (node (node (node (lf 1161938600137375748) (lf 3424633) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128105521160359) (lf 131955757547606) (lf 128105521160359) (lf 128105521160359)) (node (lf 1089990970819895442) (lf 105015709139000) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16577880279) (lf 891816085010481188) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537279621) (lf 138548129792016) (lf 10537279621) (lf 10537279621)) (node (lf 62125695688745) (lf 138554572243056) (lf 62125695688745) (lf 62125695688745)) (node (lf 1126021967331868826) (lf 134155384815690) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980598973) (lf 9002983978956046925866) (lf 16980598973) (lf 16980598973))) (node (node (lf 12282159239) (lf 105564391079976) (lf 12282159239) (lf 12282159239)) (node (lf 136351858475176) (lf 1004411578487455764) (lf 136351858475176) (lf 136351858475176)) (node (lf 7047274535) (lf 6789167505832317108232) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 9002956965054864048184) (lf 3375377) (lf 3375377))) (node (node (lf 270365) (lf 100067235512366) (lf 270365) (lf 270365)) (node (lf 106115557171361) (lf 1004421475300212774) (lf 106115557171361) (lf 106115557171361)) (node (lf 8855513644349823500462) (lf 7969822183543728963604) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 6198808649475800924176) (lf 10000343173) (lf 10000343173)) (node (lf 96218878664843) (lf 105565599039546) (lf 96218878664843) (lf 96218878664843)) (node (lf 119311307530389) (lf 972882535489667132) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775456473) (lf 7248363556) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11745239183) (lf 8855220867485170778140) (lf 11745239183) (lf 11745239183)) (node (lf 91882494649641645491159056) (lf 127558314950719) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 2072733) (lf 115461539594322) (lf 2072733) (lf 2072733)) (node (lf 2105595) (lf 945859281344233520) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 9298239969427482083368) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393243) (lf 122606955348004) (lf 138001394393243) (lf 138001394393243)) (node (lf 13282196226605860044900) (lf 6936804508817045258248) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 8560262131081817030716) (lf 3408159) (lf 3408159))) (node (node (lf 1008911880453062800) (lf 113261375242286) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1468229559387742214) (lf 105014769844266) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 17181843688) (lf 972858890620960788) (lf 17181843688) (lf 17181843688)) (lf 3211601))) (node (node (node (lf 11208417415) (lf 6862963493724590800912) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723179) (lf 8043744292016778559552) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311441649815) (lf 122610042732612) (lf 119311441649815) (lf 119311441649815)) (node (lf 9187586568371679461560) (lf 91264028901414) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 87970662170760) (lf 117658213859356) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339772796967) (lf 105012487815176) (lf 31339772796967) (lf 31339772796967)) (node (lf 106390194929471083827036192) (lf 1099005867393450088) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067569) (lf 1098987168514752560) (lf 8658067569) (lf 8658067569))) (node (node (lf 1279055281669775380) (lf 7084369473998944649260) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 68723839311917) (lf 12818399268) (lf 68723839311917) (lf 68723839311917)) (node (lf 1117020816129425576) (lf 1098953083654275080) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3457321) (lf 134148204101700) (lf 3457321) (lf 3457321))) (node (node (lf 96218610196615) (lf 138550679928886) (lf 96218610196615) (lf 96218610196615)) (node (lf 61028331806795) (lf 127556167467056) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846315731) (lf 846770192460890148) (lf 16846315731) (lf 16846315731)) (lf 3408225))) (node (node (node (lf 1138699) (lf 123154966773776) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122137102) (lf 131955623329876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8120967257) (lf 1004421477447696454) (lf 8120967257) (lf 8120967257)) (node (lf 16846315707) (lf 828755793683021866) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 95668786282536) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 1098983321566609416) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876069) (lf 74771354386440) (lf 1876069) (lf 1876069)) (node (lf 17248952545) (lf 134148204101680) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319067) (lf 119858310889516) (lf 1319067) (lf 1319067)) (node (lf 1135012671898615964) (lf 7248535588) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 13429788191944845590572) (lf 747678905225494548) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408183)) (node (node (lf 31338833174537) (lf 1753174) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618231379) (lf 1004418177570586674) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641205973) (lf 127550328537124) (lf 136905641205973) (lf 136905641205973)) (lf 3178861)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 127555698237606) (lf 131956428636256) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327403610195) (lf 1004418177973239864) (lf 64327403610195) (lf 64327403610195)) (node (lf 2039929) (lf 1044938474622779428) (lf 2039929) (lf 2039929))) (node (node (lf 1417361) (lf 9150512881256066826256) (lf 1417361) (lf 1417361)) (node (lf 35737416605737) (lf 9150593983432754987092) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586269) (lf 118760074313808) (lf 14698586269) (lf 14698586269)) (node (lf 16980549821) (lf 97861903990832) (lf 16980549821) (lf 16980549821))) (node (node (lf 5972877333) (lf 9298023796645367906344) (lf 5972877333) (lf 5972877333)) (node (lf 33539064487979) (lf 122605479264276) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040927463) (lf 828737101985349640) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 891816085010546748) (lf 3490065) (lf 3490065))) (node (node (lf 270353) (lf 113261375242286) (lf 270353) (lf 270353)) (node (lf 9445602264933595545760) (lf 1099000915765919782) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129722695729) (lf 7969840197942238478356) (lf 62129722695729) (lf 62129722695729)) (lf 3260741))) (node (node (node (lf 2617319431) (lf 85771570872336) (lf 2617319431) (lf 2617319431)) (node (lf 129205167022219) (lf 113262583201856) (lf 129205167022219) (lf 129205167022219)) (node (lf 16443449557) (lf 108864469516356) (lf 16443449557) (lf 16443449557)) (node (lf 141303956283609) (lf 134148203872292) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11745222791) (lf 1277980) (lf 11745222791) (lf 11745222791)) (node (lf 1378164161762451474) (lf 74773166325768) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 778331) (lf 1099000918718709842) (lf 778331) (lf 778331)) (node (lf 2105535) (lf 1098981670956531760) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 7822203208151649861676) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 105015306240036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13282196226605860044840) (lf 8560117987306438590472) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178789) (lf 108858899480644) (lf 3178789) (lf 3178789))) (node (node (lf 1315106069458231300) (lf 131953073193006) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 117661570228358) (lf 105015977410608) (lf 117661570228358) (lf 117661570228358)) (node (lf 7852679219) (lf 1098959680724369428) (lf 7852679219) (lf 7852679219)) (lf 3162451))) (node (node (node (lf 1140924423) (lf 9297933711458680799248) (lf 1140924423) (lf 1140924423)) (node (lf 59927477723173) (lf 9150666030031676768320) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798002144061571222) (lf 12818677828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615731) (lf 1044926379994775590) (lf 8389615731) (lf 8389615731))) (node (node (lf 3422773267) (lf 136349911810076) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407757334) (lf 74773166637064) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942181) (lf 666607514862911496) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 134148203823152) (lf 8658034785) (lf 8658034785))) (node (node (lf 10805813397) (lf 9297978762848117375020) (lf 10805813397) (lf 10805813397)) (node (lf 11658900734477227884572) (lf 6375997476) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7449976939) (lf 972852293551194120) (lf 7449976939) (lf 7449976939)) (node (lf 3408175) (lf 1044953868054364248) (lf 3408175) (lf 3408175))) (node (node (lf 1035927981531660455) (lf 123157785346106) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 122059683840142) (lf 134153237332016) (lf 122059683840142) (lf 122059683840142)) (node (lf 2007157) (lf 972870983906312228) (lf 2007157) (lf 2007157)) (lf 3514795))) (node (node (node (lf 5033385995) (lf 100065222246416) (lf 5033385995) (lf 5033385995)) (node (lf 131403384971407) (lf 123159664394326) (lf 131403384971407) (lf 131403384971407)) (node (lf 136904298930389) (lf 122608834936902) (lf 136904298930389) (lf 136904298930389)) (node (lf 9298289549712696230074) (lf 93463454810154) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85771907383428) (lf 8855220874082240544808) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639543) (lf 1004393986301149204) (lf 8120639543) (lf 8120639543)) (node (lf 7047258149) (lf 972852292208590856) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 7748479288848530505784) (lf 3187075) (lf 3187075))) (node (node (lf 1826977) (lf 138550008840236) (lf 1826977) (lf 1826977)) (node (lf 516151) (lf 134155384815652) (lf 516151) (lf 516151)) (node (lf 7584210991) (lf 828743699055116308) (lf 7584210991) (lf 7584210991)) (lf 3391803)) (node (node (lf 26940786647049) (lf 2031736) (lf 26940786647049) (lf 26940786647049)) (node (lf 12470404365078758055954) (lf 1044957721042681906) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1117027414004498644) (lf 97861903990820) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 3211631)))) (node (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 105565330604086) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 122607895412792) (lf 64327135158293) (lf 64327135158293)) (node (lf 66527500640313) (lf 5369266212) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 774704907479498884) (lf 92369446043676) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 62126769446957) (lf 8855446079352376918102) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843413) (lf 127558314950736) (lf 1843413) (lf 1843413)) (node (lf 1056879) (lf 101160438923312) (lf 1056879) (lf 1056879))) (node (node (lf 5973155849) (lf 119858042454056) (lf 5973155849) (lf 5973155849)) (node (lf 94902964506261946789871642) (lf 105013293449236) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16040911047) (lf 74772159791112) (lf 16040911047) (lf 16040911047)) (node (lf 3408153) (lf 1098981670956597308) (lf 3408153) (lf 3408153))) (node (node (lf 6509830161) (lf 131953073193006) (lf 6509830161) (lf 6509830161)) (node (lf 178126521409540) (lf 860288695306485802) (lf 178126521409540) (lf 178126521409540)) (node (lf 62129454063665) (lf 945837291111743508) (lf 62129454063665) (lf 62129454063665)) (lf 3211591))) (node (node (node (lf 4764917767) (lf 7084306408210998558736) (lf 4764917767) (lf 4764917767)) (node (lf 1053944578930204810) (lf 123158187999296) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1098997070630109332) (lf 14965882948) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905641107641) (lf 127550597431332) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1187857) (lf 131951865233436) (lf 1187857) (lf 1187857)) (node (lf 133602945163411) (lf 860280996443275272) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827035) (lf 118754504335448) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 118753161936944) (lf 2056383) (lf 2056383))) (node (node (lf 14698373275) (lf 105564659515436) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 103358321360932) (lf 1548349) (lf 1548349)) (node (lf 136904835915945) (lf 7969840191345168711688) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309861) (lf 118753162035268) (lf 3309861) (lf 3309861))) (node (node (lf 56628540153895) (lf 102266795671606) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979639883) (lf 108858027065392) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332403) (lf 91264028819492) (lf 8255332403) (lf 8255332403)) (lf 3424599))) (node (node (node (lf 92918464454791) (lf 8855220860888101011472) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 119860592590926) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 134148203995204) (lf 53332287348821) (lf 53332287348821)) (node (lf 8255332411) (lf 828753595465138214) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013707411) (lf 6420241649148895789096) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 945860934235734024) (lf 101717107859607) (lf 101717107859607)) (node (lf 1594336947366314084) (lf 666607518889443336) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 8657838145) (lf 7248412720) (lf 8657838145) (lf 8657838145))) (node (node (lf 1286293) (lf 105564659515436) (lf 1286293) (lf 1286293)) (node (lf 106115557073053) (lf 122609640030244) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040943787) (lf 81367081975828) (lf 16040943787) (lf 16040943787)) (lf 3244337)) (node (node (lf 1384489) (lf 116561118134336) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 1004406082942500914) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936103172250681428) (lf 101158828245028) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3260771))) (node (node (node (lf 1400971) (lf 8855301925681393827856) (lf 1400971) (lf 1400971)) (node (lf 1071961176664227982) (lf 123159932829786) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136354006221012) (lf 118760074313802) (lf 136354006221012) (lf 136354006221012)) (node (lf 70926889558077) (lf 93465736511530) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 954848892909928580) (lf 116559507521576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639529) (lf 122605479002132) (lf 8120639529) (lf 8120639529)) (node (lf 7852564549) (lf 747672308155727880) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 945857082321043512) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 8855392013067104190508) (lf 1826971) (lf 1826971)) (node (lf 1564855) (lf 860288695038050342) (lf 1564855) (lf 1564855)) (node (lf 16175194343) (lf 945837291111579668) (lf 16175194343) (lf 16175194343)) (lf 3277117)) (node (node (lf 57727112224777) (lf 119860592590926) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605092925651) (lf 1099000916571226162) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147479) (lf 891813885987192868) (lf 8121147479) (lf 8121147479)) (lf 3506545))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 89464347826477860678582308) (lf 131955623329876) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1089990970954121427) (lf 1004411580903374904) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16712130791) (lf 101162317971492) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 123154966773776) (lf 1187979) (lf 1187979)) (node (lf 62125695688749) (lf 136354475212896) (lf 62125695688749) (lf 62125695688749)) (node (lf 12765696389844703002650) (lf 12818677834) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020102025498824900668) (lf 846770195682263082) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 5838921751) (lf 7084369471799921393704) (lf 5838921751) (lf 5838921751)) (node (lf 105565532897448) (lf 122605479165972) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892455) (lf 8560036922513145774088) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 972878680488017976) (lf 3211529) (lf 3211529))) (node (node (lf 1826959) (lf 9298167914032467279916) (lf 1826959) (lf 1826959)) (node (lf 96718788228421268288241696) (lf 122606687174694) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911055) (lf 6936804515414115024916) (lf 16040911055) (lf 16040911055)) (lf 3473729))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783114616842) (lf 119858981978166) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12544308436063486623764) (lf 105015977525308) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 113643749955257345633878072) (lf 108858899480612) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5301985295) (lf 8855211860285916020764) (lf 5301985295) (lf 5301985295)) (node (lf 62126769446929) (lf 14965792804) (lf 62126769446929) (lf 62126769446929)) (node (lf 2072789) (lf 1004421478253002834) (lf 2072789) (lf 2072789)) (node (lf 974943) (lf 103358656905264) (lf 974943) (lf 974943))) (node (node (lf 1946378259) (lf 8855364989270316662824) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393267) (lf 105014500835364) (lf 138001394393267) (lf 138001394393267)) (node (lf 1908841) (lf 6936777487219280986120) (lf 1908841) (lf 1908841)) (node (lf 3490077) (lf 1044938474622943292) (lf 3490077) (lf 3490077))) (node (node (lf 12953329809) (lf 9297978763947629002798) (lf 12953329809) (lf 12953329809)) (node (lf 1468229559387799623) (lf 1004418177033715754) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16175186152) (lf 81371108868116) (lf 16175186152) (lf 16175186152)) (lf 3244363))) (node (node (node (lf 13355786375) (lf 9297915697060171284496) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416811) (lf 9150512907644345892928) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311441748167) (lf 122609640030276) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360920) (lf 765703203366191142) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10035244966473436872712) (lf 9298023790048298139676) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 133053390676114) (lf 860288693024784392) (lf 133053390676114) (lf 133053390676114)) (node (lf 12986944728738332016672) (lf 127550597431391) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1958079) (lf 972886377069330480) (lf 1958079) (lf 1958079))) (node (node (lf 1279039888305635348) (lf 123156845821996) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 68723570860077) (lf 108864469516324) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117024664621465828) (lf 945830694041976840) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326247) (lf 118754504278084) (lf 3326247) (lf 3326247))) (node (node (lf 10847144912192706764806) (lf 123157516910646) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12175328519692063694858) (lf 122609640030256) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16443662515) (lf 1098969576328445988) (lf 16443662515) (lf 16443662515)) (lf 3539291))) (node (node (node (lf 92368171745412) (lf 113259361976336) (lf 92368171745412) (lf 92368171745412)) (node (lf 61026049810471) (lf 117661971955796) (lf 61026049810471) (lf 61026049810471)) (node (lf 66526963769429) (lf 122608834707526) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599003) (lf 846767996659007526) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 8264916056523206393896) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 105012488142856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 801715503818375176) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 1098997064119550000) (lf 17249018097) (lf 17249018097))) (node (node (lf 778267) (lf 113261241024556) (lf 778267) (lf 778267)) (node (lf 1135012671898730652) (lf 127550328922148) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13429788193594314408036) (lf 972858889278357524) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309875)) (node (node (lf 31339370061863) (lf 138551351017536) (lf 31339370061863) (lf 31339370061863)) (node (lf 1513271052884099088) (lf 105015306485810) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 136905641320661) (lf 5369102372) (lf 136905641320661) (lf 136905641320661)) (lf 3228009)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 128104447402121) (lf 123159932829786) (lf 128104447402121) (lf 128104447402121)) (node (lf 1089990970954113170) (lf 101161445752888) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577880247) (lf 103359059558436) (lf 16577880247) (lf 16577880247))) (node (node (lf 11611021445) (lf 7896134284241535614992) (lf 11611021445) (lf 11611021445)) (node (lf 35737416622097) (lf 138555109113976) (lf 35737416622097) (lf 35737416622097)) (node (lf 1843419) (lf 115461539381328) (lf 1843419) (lf 1843419)) (node (lf 17249050869) (lf 1044928579286925354) (lf 17249050869) (lf 17249050869))) (node (node (lf 14429642887) (lf 7600923341861002149928) (lf 14429642887) (lf 14429642887)) (node (lf 1116998273120780456) (lf 105013293170708) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7449927719) (lf 6936741458422261956616) (lf 7449927719) (lf 7449927719)) (node (lf 3408145) (lf 8560262128882793775160) (lf 3408145) (lf 3408145))) (node (node (lf 2214830097) (lf 102266258800686) (lf 2214830097) (lf 2214830097)) (node (lf 141300197728441) (lf 1044940128051331110) (lf 141300197728441) (lf 141300197728441)) (node (lf 1974385) (lf 828743702544842772) (lf 1974385) (lf 1974385)) (lf 3178821))) (node (node (node (lf 1220741) (lf 6346382602065745772560) (lf 1220741) (lf 1220741)) (node (lf 129205167038635) (lf 123157785346106) (lf 129205167038635) (lf 129205167038635)) (node (lf 16443416787) (lf 1044957721713770556) (lf 16443416787) (lf 16443416787)) (node (lf 136905775456441) (lf 118753162035236) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13892722831) (lf 100066027552796) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 134155384815679) (lf 1466419) (lf 1466419)) (node (lf 1135030266031145116) (lf 115455969452114) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 2105591) (lf 972880879511109680) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 95669054717996) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 12818186276) (lf 102816351084699) (lf 102816351084699)) (node (lf 108807751488355205487820840) (lf 828737102790721544) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440927) (lf 9002983988851651575868) (lf 3440927) (lf 3440927))) (node (node (lf 1315075283132653572) (lf 116559910174766) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 127008023109831) (lf 1098983323848310826) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990771) (lf 9002983966861419020308) (lf 1990771) (lf 1990771)) (lf 3244369))) (node (node (node (lf 13355901063) (lf 7084324422609508073488) (lf 13355901063) (lf 13355901063)) (node (lf 33538393350181) (lf 8265123235300205346880) (lf 33538393350181) (lf 33538393350181)) (node (lf 135804116164807) (lf 127556167467076) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302006923448) (lf 891803990382477350) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1204243) (lf 119857237147676) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 122604673859592) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272225) (lf 134153237332076) (lf 15101272225) (lf 15101272225)) (node (lf 8658067553) (lf 118753161986096) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361557) (lf 100067101294636) (lf 10537361557) (lf 10537361557)) (node (lf 68723839311901) (lf 6375948324) (lf 68723839311901) (lf 68723839311901)) (node (lf 1117024664621465768) (lf 1044909887320621064) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3162411) (lf 1044953867785797712) (lf 3162411) (lf 3162411))) (node (node (lf 127005338443943) (lf 105565599039546) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929432590) (lf 12818677808) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 93463052107812) (lf 16846315699) (lf 16846315699)) (lf 3440993))) (node (node (node (lf 2885804043) (lf 131951059927056) (lf 2885804043) (lf 2885804043)) (node (lf 91277957943849737030778894) (lf 136353669906516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709622509781) (lf 1044943972181205062) (lf 123709622509781) (lf 123709622509781)) (node (lf 16846250203) (lf 846770192460939306) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946329107) (lf 7084333443002902364200) (lf 1946329107) (lf 1946329107)) (node (lf 4362543159) (lf 105013292859412) (lf 4362543159) (lf 4362543159)) (node (lf 7315726437) (lf 891787497707962376) (lf 7315726437) (lf 7315726437)) (node (lf 17248952513) (lf 846774593728774194) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319063) (lf 123156845821996) (lf 1319063) (lf 1319063)) (node (lf 1564735) (lf 14966161444) (lf 1564735) (lf 1564735)) (node (lf 1957999) (lf 6936723450620822208532) (lf 1957999) (lf 1957999)) (lf 3424567)) (node (node (lf 57728185999399) (lf 1785946) (lf 57728185999399) (lf 57728185999399)) (node (lf 63227757764691) (lf 972882534818578482) (lf 63227757764691) (lf 63227757764691)) (node (lf 9298276040563618513108) (lf 7248150564) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 127554691580040) (lf 138553498501216) (lf 127554691580040) (lf 127554691580040)) (node (lf 48933972369429) (lf 972882535221231672) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306077785) (lf 103361341259812) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11611119749) (lf 6420223628153316507676) (lf 11611119749) (lf 11611119749)) (node (lf 26941055115281) (lf 8265123247394833252438) (lf 26941055115281) (lf 26941055115281)) (node (lf 2072795) (lf 118753631862864) (lf 2072795) (lf 2072795)) (node (lf 1153060609606975676) (lf 1044932977064558640) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3825377289) (lf 113260972589096) (lf 3825377289) (lf 3825377289)) (node (lf 32439015923739) (lf 945860935041040404) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577798375) (lf 846751500763267080) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 972880879511175228) (lf 3293461) (lf 3293461))) (node (node (lf 532513) (lf 116559910174766) (lf 532513) (lf 532513)) (node (lf 1153027620231151776) (lf 105014769352746) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 70926084186193) (lf 8560136008302017871892) (lf 70926084186193) (lf 70926084186193)) (lf 3293509))) (node (node (node (lf 4764803079) (lf 6346436645261274316816) (lf 4764803079) (lf 4764803079)) (node (lf 837765199746654346) (lf 116561118134336) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14564368533) (lf 122608834625604) (lf 14564368533) (lf 14564368533)) (node (lf 141303956283577) (lf 1044953867785797668) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892706439) (lf 113260167282716) (lf 13892706439) (lf 13892706439)) (node (lf 1378164162030886930) (lf 122604673597448) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 778327) (lf 1044953867785855064) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 4966613040) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 8855220876281263800364) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 122607492284452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13282196226605860028456) (lf 828737105475076104) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3195173) (lf 1098987168514752580) (lf 3195173) (lf 3195173))) (node (node (lf 1315106069726666756) (lf 136351119769646) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 126457663250566) (lf 12818350128) (lf 126457663250566) (lf 126457663250566)) (node (lf 7986896979) (lf 91262686642212) (lf 7986896979) (lf 7986896979)) (lf 3277139))) (node (node (node (lf 1140924421) (lf 95667175669776) (lf 1140924421) (lf 1140924421)) (node (lf 11068316686594672508964) (lf 9298239982621621616704) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 9076798002144061472918) (lf 7248535620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615723) (lf 91266713255974) (lf 8389615723) (lf 8389615723))) (node (node (lf 5570453523) (lf 138548935098396) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 122604673908744) (lf 101717107957927) (lf 101717107957927)) (node (lf 876647) (lf 6789068426640514777096) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 115454224498736) (lf 8658034753) (lf 8658034753))) (node (node (lf 12684894365) (lf 7084387488397454164012) (lf 12684894365) (lf 12684894365)) (node (lf 106115557187757) (lf 14965932068) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315742795) (lf 1044909887589253128) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 1098997064119713880) (lf 3506479) (lf 3506479))) (node (node (lf 1035923583082487942) (lf 131953878499386) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130856783569038) (lf 134148203995184) (lf 130856783569038) (lf 130856783569038)) (node (lf 68727597867109) (lf 93465736462372) (lf 68727597867109) (lf 68727597867109)) (lf 3539297))) (node (node (node (lf 5033517067) (lf 8855256889685120040976) (lf 5033517067) (lf 5033517067)) (node (lf 855780147877691534) (lf 131955757547606) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1117015867454570708) (lf 1099000917913403462) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2072701) (lf 93463857463338) (lf 2072701) (lf 2072701))) (node (node (lf 954848892909928580) (lf 100066832859176) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543145) (lf 860280997248581652) (lf 4362543145) (lf 4362543145)) (node (lf 7852630117) (lf 1044909887320260616) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 7969840217733447778360) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 7896161321232462676012) (lf 1269911) (lf 1269911)) (node (lf 516143) (lf 105014500917286) (lf 516143) (lf 516143)) (node (lf 7449731119) (lf 846758097833033748) (lf 7449731119) (lf 7449731119)) (lf 3440955)) (node (node (lf 57727649128485) (lf 2064508) (lf 57727649128485) (lf 57727649128485)) (node (lf 12470512451469814947858) (lf 105015306715186) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1135041812513980628) (lf 97863783039012) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 3285391)))) (node (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 32438747504683) (lf 7600923349557583544374) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327403610181) (lf 1098983324787834936) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950943288) (lf 118753161936932) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3154255887) (lf 8855193845887406506012) (lf 3154255887) (lf 3154255887)) (node (lf 62125695672337) (lf 9150593984532266614870) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101239453) (lf 7248535632) (lf 15101239453) (lf 15101239453)) (node (lf 1056863) (lf 972878680487821360) (lf 1056863) (lf 1056863))) (node (node (lf 10330573028833030750228) (lf 123156577386536) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 94905178124558541550665754) (lf 81371108990996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911015) (lf 972852292208689160) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 891816085681651772) (lf 3424537) (lf 3424537))) (node (node (lf 6510092321) (lf 138550143057966) (lf 6510092321) (lf 6510092321)) (node (lf 178127595151364) (lf 860290894329774122) (lf 178127595151364) (lf 178127595151364)) (node (lf 111225898279995991999184976) (lf 972858889278619668) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3227975))) (node (node (node (lf 4765048839) (lf 92368640737296) (lf 4765048839) (lf 4765048839)) (node (lf 1053944579064422538) (lf 131954281152576) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1761367) (lf 12818448452) (lf 1761367) (lf 1761367)) (node (lf 141303956185305) (lf 1099005860212703268) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 26939175854089) (lf 138548935098396) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213598867) (lf 74771018940424) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827031) (lf 122610042896472) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 127550328700976) (lf 2023663) (lf 2023663))) (node (node (lf 8043618171440365453450) (lf 1409068) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026797) (lf 105015977410596) (lf 35738222026797) (lf 35738222026797)) (node (lf 136905372803301) (lf 846751503984590856) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326245) (lf 7248412740) (lf 3326245) (lf 3326245))) (node (node (lf 30239724199943) (lf 105565330604086) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829174300683) (lf 122608834625584) (lf 58829174300683) (lf 58829174300683)) (node (lf 7718199347) (lf 91264834125860) (lf 7718199347) (lf 7718199347)) (lf 3359067))) (node (node (node (lf 92918464454789) (lf 100065222246416) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941189349415) (lf 123159127523406) (lf 26941189349415) (lf 26941189349415)) (node (lf 5973401685) (lf 134155384815684) (lf 5973401685) (lf 5973401685)) (node (lf 8255266875) (lf 828753596270444582) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161191059) (lf 94569274638376) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 1004418174752014344) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892581) (lf 9002677715489687502856) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 134148203872304) (lf 17249050873) (lf 17249050873))) (node (node (lf 12684861589) (lf 7822284272944942678060) (lf 12684861589) (lf 12684861589)) (node (lf 139101174472877) (lf 118760074313764) (lf 139101174472877) (lf 139101174472877)) (node (lf 16846250155) (lf 828743699055018004) (lf 16846250155) (lf 16846250155)) (lf 3309873)) (node (node (lf 26940786663461) (lf 119859653066816) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843434513) (lf 105015306387506) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724918087124272316500) (lf 103358119936036) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3309923))) (node (node (node (lf 11476787339) (lf 113259361976336) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 131956025983066) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136354476007638) (lf 122610042732618) (lf 136354476007638) (lf 136354476007638)) (node (lf 68727329366077) (lf 1098971775351783466) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 116558702747780) (lf 117659019165736) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115288719529) (lf 860285395295158292) (lf 106115288719529) (lf 106115288719529)) (node (lf 7852564517) (lf 6789149491433807593480) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 972878680487919672) (lf 3318163) (lf 3318163))) (node (node (lf 1237135) (lf 9298113870836938735660) (lf 1237135) (lf 1237135)) (node (lf 1564847) (lf 1004403883113906214) (lf 1564847) (lf 1564847)) (node (lf 16175194319) (lf 972858889278455828) (lf 16175194319) (lf 16175194319)) (lf 3350935)) (node (node (lf 31339370061833) (lf 123159127523406) (lf 31339370061833) (lf 31339370061833)) (node (lf 118211795902611) (lf 1004406083345154104) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147447) (lf 101160438923300) (lf 8121147447) (lf 8121147447)) (lf 3539313))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 89464347826477860678582280) (lf 138552693194836) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 981902380739747986) (lf 105015709089848) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16712130775) (lf 1098979471933243428) (lf 16712130775) (lf 16712130775))) (node (node (lf 11611119755) (lf 131951059927056) (lf 11611119755) (lf 11611119755)) (node (lf 35737416622121) (lf 138553498501216) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846119123) (lf 7248535626) (lf 16846119123) (lf 16846119123)) (node (lf 16980599029) (lf 93465736773674) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282159251) (lf 100066832859176) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780456) (lf 891817739512496148) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7449944167) (lf 747672312182259720) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 1044936275599687736) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627507527822) (lf 9298239971626505338924) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 96718788228421268288176160) (lf 91265841102886) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911023) (lf 828743699860488212) (lf 16040911023) (lf 16040911023)) (lf 3506497))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380184383498) (lf 123157516910646) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14564368595) (lf 945860937725395004) (lf 14564368595) (lf 14564368595)) (node (lf 136905775554793) (lf 5369315364) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731956875) (lf 95667980976156) (lf 9731956875) (lf 9731956875)) (node (lf 91882494649641645491191848) (lf 14965792816) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1745053) (lf 1044950575089516626) (lf 1745053) (lf 1745053)) (node (lf 909407) (lf 891816085010481200) (lf 909407) (lf 909407))) (node (node (lf 1946378251) (lf 8855392010868080934952) (lf 1946378251) (lf 1946378251)) (node (lf 103916399583387) (lf 122606686879780) (lf 103916399583387) (lf 103916399583387)) (node (lf 66527500754985) (lf 801715507710803976) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522845) (lf 103361341423676) (lf 3522845) (lf 3522845))) (node (node (lf 15100813457) (lf 105564793733166) (lf 15100813457) (lf 15100813457)) (node (lf 1468220762757849094) (lf 972882534281707562) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 17181843694) (lf 7969939277134040809492) (lf 17181843694) (lf 17181843694)) (lf 3457359))) (node (node (node (lf 11208351879) (lf 6420241635954756255760) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898341) (lf 8265096213702441074752) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311441748119) (lf 118760074313796) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360888) (lf 828753594659766310) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9731956873) (lf 113260167282716) (lf 9731956873) (lf 9731956873)) (node (lf 1089973376620322962) (lf 828737104602660872) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12987084341976450662432) (lf 127558314983528) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445859000902036996286) (lf 1044943972181000240) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478020867438799962132) (lf 131952938975276) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570860061) (lf 108858027065380) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150666052579048063144) (lf 972852292208853000) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375401) (lf 1098997064119550020) (lf 3375401) (lf 3375401))) (node (node (lf 10847144912193109417990) (lf 131953610063926) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695823) (lf 118760074313776) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 93461709930532) (lf 16577880275) (lf 16577880275)) (lf 3318163))) (node (node (node (lf 92368641532038) (lf 116557896908816) (lf 92368641532038) (lf 92368641532038)) (node (lf 61026049777679) (lf 119860995244116) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510288981) (lf 945864779774967878) (lf 6510288981) (lf 6510288981)) (node (lf 16980598971) (lf 1044926379995037734) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161436819) (lf 8855211866882985787432) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 74774039224328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 828737101985251336) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 127550597431344) (lf 17249018081) (lf 17249018081))) (node (node (lf 778255) (lf 116559775957036) (lf 778255) (lf 778255)) (node (lf 9298023808194401632412) (lf 127558314950692) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 110016824881924623630630956) (lf 81371108507668) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3326259)) (node (node (lf 26940786663433) (lf 1687630) (lf 26940786663433) (lf 26940786663433)) (node (lf 1513271053890756624) (lf 122607492530226) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 139104933028069) (lf 115454224236580) (lf 139104933028069) (lf 139104933028069)) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 131956025983066) (lf 128105521160329) (lf 128105521160329)) (node (lf 1744981) (lf 122607895183416) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 103359462211620) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187973) (lf 8265069165716397735952) (lf 1187973) (lf 1187973)) (node (lf 62126769446959) (lf 8855401042256591503444) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794261) (lf 115455096930384) (lf 1794261) (lf 1794261)) (node (lf 141304224719037) (lf 846774590507466800) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429905047) (lf 8855301938875533361192) (lf 14429905047) (lf 14429905047)) (node (lf 136352328261800) (lf 122605479215124) (lf 136352328261800) (lf 136352328261800)) (node (lf 7986798631) (lf 765686710691774472) (lf 7986798631) (lf 7986798631)) (node (lf 3440913) (lf 972878681830260792) (lf 3440913) (lf 3440913))) (node (node (lf 4362346525) (lf 105564793733166) (lf 4362346525) (lf 4362346525)) (node (lf 869299194305118368) (lf 1044957720237375526) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 62129856946281) (lf 9002839851673342902292) (lf 62129856946281) (lf 62129856946281)) (lf 3195205))) (node (node (node (lf 1105927) (lf 6420169578360718196752) (lf 1105927) (lf 1105927)) (node (lf 102816082649227) (lf 138550948364346) (lf 102816082649227) (lf 102816082649227)) (node (lf 14295916693) (lf 105015977803836) (lf 14295916693) (lf 14295916693)) (node (lf 136905775325369) (lf 127550328799268) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11745222795) (lf 102265050841116) (lf 11745222795) (lf 11745222795)) (node (lf 63225878470707) (lf 860268901815189512) (lf 63225878470707) (lf 63225878470707)) (node (lf 1826911) (lf 122609640243282) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 1044938474622779440) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 7084333445201925619756) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109995) (lf 6375735332) (lf 138001260109995) (lf 138001260109995)) (node (lf 13282160193960349040680) (lf 828737103596027912) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490079) (lf 1044938474891575356) (lf 3490079) (lf 3490079))) (node (node (lf 1315106069726691365) (lf 117659421818926) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 118211393151111) (lf 122607492284464) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986913395) (lf 1044916484659019796) (lf 7986913395) (lf 7986913395)) (lf 3293521))) (node (node (node (lf 13356032135) (lf 94567664025616) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 9150593972437638709312) (lf 59926672416805) (lf 59926672416805)) (node (lf 9076798002144061571270) (lf 127550328922180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854496202495295672) (lf 91264834207782) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3422724115) (lf 123155772080156) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 891787499385962504) (lf 65424633258023) (lf 65424633258023)) (node (lf 1153045214564909216) (lf 134155384815724) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067521) (lf 127550328750128) (lf 8658067521) (lf 8658067521))) (node (node (lf 12684861595) (lf 7822239236948668891180) (lf 12684861595) (lf 12684861595)) (node (lf 68723570745373) (lf 14965882916) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117024664621449384) (lf 945830695786921992) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3375405) (lf 118754504278096) (lf 3375405) (lf 3375405))) (node (node (lf 100616656707719) (lf 1523770) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532684431) (lf 7248535600) (lf 131405532684431) (lf 131405532684431)) (node (lf 16309182643) (lf 891806189405683748) (lf 16309182643) (lf 16309182643)) (lf 3473761))) (node (node (node (lf 5033287691) (lf 138548129792016) (lf 5033287691) (lf 5033287691)) (node (lf 96218744414351) (lf 138552693194836) (lf 96218744414351) (lf 96218744414351)) (node (lf 136903762043093) (lf 1044957722384859206) (lf 136903762043093) (lf 136903762043093)) (node (lf 16846250171) (lf 93463052156970) (lf 16846250171) (lf 16846250171))) (node (node (lf 5704491029) (lf 95668786282536) (lf 5704491029) (lf 5704491029)) (node (lf 66524816023607) (lf 81370236092436) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852597349) (lf 74771757039624) (lf 7852597349) (lf 7852597349)) (node (lf 17248821441) (lf 945853783786258482) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319055) (lf 131952938975276) (lf 1319055) (lf 1319055)) (node (lf 532543) (lf 134153237332004) (lf 532543) (lf 532543)) (node (lf 7584211047) (lf 765693307761541140) (lf 7584211047) (lf 7584211047)) (lf 3506487)) (node (node (lf 57727112241161) (lf 1835104) (lf 57727112241161) (lf 57727112241161)) (node (lf 63228026216531) (lf 1004421476105519154) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863588) (lf 134148203610148) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 1044936279962468488) (lf 138554572243056) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135158341) (lf 1004421476508172344) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306077753) (lf 1098981670956531748) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1417349) (lf 92369446043676) (lf 1417349) (lf 1417349)) (node (lf 62125695672361) (lf 9150566962934502342742) (lf 62125695672361) (lf 62125695672361)) (node (lf 1794205) (lf 122610042732624) (lf 1794205) (lf 1794205)) (node (lf 1056891) (lf 846777889042399280) (lf 1056891) (lf 1056891))) (node (node (lf 5972860937) (lf 116559507521576) (lf 5972860937) (lf 5972860937)) (node (lf 67623924949035) (lf 972882532805312532) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638257863) (lf 74771354484744) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 1044938474622844988) (lf 3326229) (lf 3326229))) (node (node (lf 794657) (lf 117659421818926) (lf 794657) (lf 794657)) (node (lf 1153027620231119008) (lf 860285396771553322) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 70926084186161) (lf 846758101054357524) (lf 70926084186161) (lf 70926084186161)) (lf 3342661))) (node (node (node (lf 2617368583) (lf 6420223621556246741008) (lf 2617368583) (lf 2617368583)) (node (lf 1053944579064430763) (lf 117660629778496) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 134704738771093) (lf 12818399300) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641238745) (lf 118754504278052) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 13892968591) (lf 116558702215196) (lf 13892968591) (lf 13892968591)) (node (lf 102816619585683) (lf 860278797419986952) (lf 102816619585683) (lf 102816619585683)) (node (lf 778319) (lf 1044957723592818776) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 5369266224) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 100067101294636) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 105015708942372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136905372803303) (lf 846751501300236296) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227941) (lf 5369315396) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 138550143057966) (lf 1368103) (lf 1368103)) (node (lf 126458200121478) (lf 6375899184) (lf 126458200121478) (lf 126458200121478)) (node (lf 7986896947) (lf 828753594659684388) (lf 7986896947) (lf 7986896947)) (lf 3293523))) (node (node (node (lf 2751602697) (lf 7084333429808762830864) (lf 2751602697) (lf 2751602697)) (node (lf 12684992683) (lf 116562057658446) (lf 12684992683) (lf 12684992683)) (node (lf 9076798001593970114710) (lf 14966161476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 1098969576328527910) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 9298086840443081441308) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 74773166686216) (lf 101717107957911) (lf 101717107957911)) (node (lf 942183) (lf 6936642379230459625480) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 118753162035248) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319069) (lf 8855274919476792344620) (lf 1319069) (lf 1319069)) (node (lf 106115557187741) (lf 115461539381284) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315742763) (lf 1098953083654602760) (lf 7315742763) (lf 7315742763)) (lf 3522863)) (node (node (lf 1035927981128999046) (lf 138550948364346) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1071978770998018190) (lf 134155384815664) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867093) (lf 1098971775351734308) (lf 68727597867093) (lf 68727597867093)) (lf 3162467))) (node (node (node (lf 1171595) (lf 105562780467216) (lf 1171595) (lf 1171595)) (node (lf 1071961176664260774) (lf 136353804124246) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123159866687700) (lf 6375997514) (lf 123159866687700) (lf 123159866687700)) (node (lf 68727732084845) (lf 972870983906361386) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 116558702747794) (lf 105564391079976) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524816023593) (lf 105013292957716) (lf 66524816023593) (lf 66524816023593)) (node (lf 7315693637) (lf 74774038741000) (lf 7315693637) (lf 7315693637)) (node (lf 3252619) (lf 846777892263657528) (lf 3252619) (lf 3252619))) (node (node (lf 1269903) (lf 8043735273822407524396) (lf 1269903) (lf 1269903)) (node (lf 1581247) (lf 122606686961702) (lf 1581247) (lf 1581247)) (node (lf 110620845065368920025317422) (lf 81368424251412) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506491)) (node (node (lf 31338833158153) (lf 116562057658446) (lf 31338833158153) (lf 31338833158153)) (node (lf 12470512453668838203410) (lf 122607492759602) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 1135043461982748884) (lf 846777889042399268) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 3457393)))) (node (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 25841543503883) (lf 9150449851752004452406) (lf 25841543503883) (lf 25841543503883)) (node (lf 48933972254741) (lf 1099000916973879352) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445950812216) (lf 127550328700964) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301739535) (lf 94568469331996) (lf 5301739535) (lf 5301739535)) (node (lf 35737416572945) (lf 9298239994716249522262) (lf 35737416572945) (lf 35737416572945)) (node (lf 2072801) (lf 134153237332048) (lf 2072801) (lf 2072801)) (node (lf 1007735) (lf 1044936275599491120) (lf 1007735) (lf 1007735))) (node (node (lf 10330573028833030750216) (lf 131952670539816) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 94905178124558541550600218) (lf 122605479493652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781959) (lf 1044909887320358920) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 7969885255928744820796) (lf 3490073) (lf 3490073))) (node (node (lf 10805813393) (lf 100067235512366) (lf 10805813393) (lf 10805813393)) (node (lf 1459221260487139332) (lf 105014769516586) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 111225898279995991999184944) (lf 81371108769812) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3293511))) (node (node (node (lf 9597689991) (lf 7600815242275805528080) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 136352327729216) (lf 1417261) (lf 1417261)) (node (lf 48934106587207) (lf 6375997508) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956185273) (lf 134148204101668) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 44533509398543) (lf 102265050841116) (lf 44533509398543) (lf 44533509398543)) (node (lf 102266796662930) (lf 105012487651336) (lf 102266796662930) (lf 102266796662930)) (node (lf 1827023) (lf 1098997069152944216) (lf 1827023) (lf 1827023)) (node (lf 2023647) (lf 7248314416) (lf 2023647) (lf 2023647))) (node (node (lf 1286173) (lf 113261241024556) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 103360468844580) (lf 35738222026781) (lf 35738222026781)) (node (lf 132506789388457) (lf 9002857859474782650376) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162407) (lf 134148203872324) (lf 3162407) (lf 3162407))) (node (node (lf 56628540203047) (lf 1490998) (lf 56628540203047) (lf 56628540203047)) (node (lf 1486246157188972619) (lf 14965882928) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16577896691) (lf 972868784883023908) (lf 16577896691) (lf 16577896691)) (lf 3391835))) (node (node (node (lf 756683911430455428) (lf 102264245534736) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189316623) (lf 131955220676686) (lf 26941189316623) (lf 26941189316623)) (node (lf 66526963769431) (lf 108858027098182) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255135803) (lf 7969822193439333613606) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013723795) (lf 6862963506918730334248) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1004421473286946824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925349) (lf 747672307484622856) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 1098993765584617520) (lf 17249050865) (lf 17249050865))) (node (node (lf 1548445) (lf 8855301941074556616748) (lf 1548445) (lf 1548445)) (node (lf 139101174472861) (lf 118753631862820) (lf 139101174472861) (lf 139101174472861)) (node (lf 137454927306922) (lf 846758097832935444) (lf 137454927306922) (lf 137454927306922)) (lf 3326257)) (node (node (lf 31338833174565) (lf 123158187999296) (lf 31338833174565) (lf 31338833174565)) (node (lf 62128917192721) (lf 122607492431922) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724936101522781798484) (lf 4563796004) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3342691))) (node (node (node (lf 11476885643) (lf 116557896908816) (lf 11476885643) (lf 11476885643)) (node (lf 26941189365801) (lf 136354072559706) (lf 26941189365801) (lf 26941189365801)) (node (lf 136354476007636) (lf 127556167467082) (lf 136354476007636) (lf 136354476007636)) (node (lf 14020102025499227619436) (lf 828755797172748330) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1237015) (lf 123156577386536) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 1004403881905946644) (lf 136902151184567) (lf 136902151184567)) (node (lf 6778560549) (lf 747672309497905160) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 101162318069816) (lf 3326211) (lf 3326211))) (node (node (lf 1564823) (lf 8265105209906579554348) (lf 1564823) (lf 1564823)) (node (lf 1581121) (lf 105014501081126) (lf 1581121) (lf 1581121)) (node (lf 16175194287) (lf 1044916484390125588) (lf 16175194287) (lf 16175194287)) (lf 3375425)) (node (node (lf 57728186064937) (lf 131955220676686) (lf 57728186064937) (lf 57728186064937)) (node (lf 133604958691475) (lf 105015709040696) (lf 133604958691475) (lf 133604958691475)) (node (lf 7986798647) (lf 945857082320945188) (lf 7986798647) (lf 7986798647)) (lf 3178869))))) (node (node (node (node (node (lf 155655) (lf 3408249) (lf 155655) (lf 155655)) (node (lf 101716168335497) (lf 123159664394326) (lf 101716168335497) (lf 101716168335497)) (node (lf 1089988771796639890) (lf 122607895134264) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16712130743) (lf 103358656905252) (lf 16712130743) (lf 16712130743))) (node (node (lf 1417355) (lf 136349106503696) (lf 1417355) (lf 1417355)) (node (lf 26941189333009) (lf 136355548954736) (lf 26941189333009) (lf 26941189333009)) (node (lf 14698569883) (lf 134153237332042) (lf 14698569883) (lf 14698569883)) (node (lf 139105067245757) (lf 972870985248866346) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429642899) (lf 9150404808059149271080) (lf 14429642899) (lf 14429642899)) (node (lf 136352328261814) (lf 891794096455729172) (lf 136352328261814) (lf 136352328261814)) (node (lf 7047274567) (lf 765686706665242632) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 7969939296925250109496) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 9298276000423524368428) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268019740704) (lf 1004418176765280294) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040714415) (lf 7748461254658811691028) (lf 16040714415) (lf 16040714415)) (lf 3522881))) (node (node (node (lf 1122437) (lf 3539327) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 131953610063926) (lf 102816082665643) (lf 102816082665643)) (node (lf 134704738771155) (lf 1004418178241675324) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554745) (lf 118753161986084) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956871) (lf 95667980976156) (lf 9731956871) (lf 9731956871)) (node (lf 91882494582086001678942224) (lf 12818571332) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16980287645) (lf 1044957723190165586) (lf 16980287645) (lf 16980287645)) (node (lf 115457138689183988937637950) (lf 103359462211632) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 9150666016837537234984) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 105014769303588) (lf 138001394393259) (lf 138001394393259)) (node (lf 66528037642281) (lf 9002812823478508863496) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 945859283089244220) (lf 3359007) (lf 3359007))) (node (node (lf 15101075617) (lf 8855301942174068244526) (lf 15101075617) (lf 15101075617)) (node (lf 1468229558850871302) (lf 1044940128319766570) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 140753663541480) (lf 9002956945263654748180) (lf 140753663541480) (lf 140753663541480)) (lf 3178833))) (node (node (node (lf 13355835527) (lf 94567664025616) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 9298113881832055013440) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804250415303) (lf 118753631862852) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 846767993437683750) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10805715081) (lf 116558702215196) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 1004403881100640264) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450596896) (lf 1099005865245966440) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067577) (lf 108858899480624) (lf 8658067577) (lf 8658067577))) (node (node (lf 1279055281669775386) (lf 138550008840236) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 35738221912093) (lf 122608834625572) (lf 35738221912093) (lf 35738221912093)) (node (lf 1080992019110461608) (lf 74774039003144) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424553) (lf 1099005860212703300) (lf 3424553) (lf 3424553))) (node (node (lf 100617059377319) (lf 136351656640566) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523139655) (lf 122610042732592) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 828755793682972708) (lf 16577880243) (lf 16577880243)) (lf 3375457))) (node (node (node (lf 92368641532036) (lf 119856431841296) (lf 92368641532036) (lf 92368641532036)) (node (lf 91277957943850287122169870) (lf 123159530176596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8120901717) (lf 1004418178912763974) (lf 8120901717) (lf 8120901717)) (node (lf 16846315739) (lf 8560262118987189125158) (lf 16846315739) (lf 16846315739))) (node (node (lf 7748434236364146507923) (lf 9297933724652820332584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 122604674187272) (lf 1515577) (lf 1515577)) (node (lf 133056612319460) (lf 846751500763168776) (lf 133056612319460) (lf 133056612319460)) (node (lf 17249018049) (lf 1099005860212703280) (lf 17249018049) (lf 17249018049))) (node (node (lf 86441664369572614215221262) (lf 117659287601196) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1135011022429847708) (lf 12818677796) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 13429734148749317144620) (lf 1098959680723779604) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359031)) (node (node (lf 57727649128487) (lf 1736788) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 945860937054306354) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 118753161773092) (lf 139104933028053) (lf 139104933028053)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 101166412513416) (lf 138553095848026) (lf 101166412513416) (lf 101166412513416)) (node (lf 48933972369477) (lf 945860937456959544) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577650871) (lf 972880879511109668) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286289) (lf 8855364976076177129488) (lf 1286289) (lf 1286289)) (node (lf 62125695688721) (lf 8265123246295321624660) (lf 62125695688721) (lf 62125695688721)) (node (lf 16980336853) (lf 122609640030288) (lf 16980336853) (lf 16980336853)) (node (lf 17249050813) (lf 97861098684464) (lf 17249050813) (lf 17249050813))) (node (node (lf 963870385950048390) (lf 9150449844055423057960) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1531963) (lf 81370236452884) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 801715503818473480) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 9002983986652628320312) (lf 3457297) (lf 3457297))) (node (node (lf 6509830173) (lf 1425454) (lf 6509830173) (lf 6509830173)) (node (lf 1153027620231151800) (lf 122606687453222) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129722695761) (lf 846758098370002964) (lf 62129722695761) (lf 62129722695761)) (lf 3227973))) (node (node (node (lf 1006706695) (lf 85771570872336) (lf 1006706695) (lf 1006706695)) (node (lf 129205167055019) (lf 8043744288718243676218) (lf 129205167055019) (lf 129205167055019)) (node (lf 134704470319253) (lf 1098983325056270396) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303956283625) (lf 7248412708) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892706443) (lf 105563585773596) (lf 13892706443) (lf 13892706443)) (node (lf 1378133375436873746) (lf 105012487553032) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 794719) (lf 1098993770618060882) (lf 794719) (lf 794719)) (node (lf 2105567) (lf 103361341259824) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 95669054717996) (lf 10537361547) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 14965669924) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13282196222757368004648) (lf 7969822176946659196936) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522847) (lf 108857020432452) (lf 3522847) (lf 3522847))) (node (node (lf 10773348923201055662084) (lf 123156980039726) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 126458200178887) (lf 105015708942384) (lf 126458200178887) (lf 126458200178887)) (node (lf 7852679251) (lf 9003056024455457079316) (lf 7852679251) (lf 7852679251)) (lf 3342673))) (node (node (node (lf 1122313) (lf 8855211853688846254096) (lf 1122313) (lf 1122313)) (node (lf 59927477755949) (lf 9298167925027583557696) (lf 59927477755949) (lf 59927477755949)) (node (lf 8191327264458147414166) (lf 127558314950724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 972868784883105830) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 131951865233436) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 1004411577682149384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843877) (lf 666607514057605128) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 7248363568) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286299) (lf 9150404810258172526636) (lf 1286299) (lf 1286299)) (node (lf 11658900736126696767532) (lf 12818448420) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1925227) (lf 8560262102494514708488) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 9002984000946279481426) (lf 3359023) (lf 3359023))) (node (node (lf 819750800968704134) (lf 116560715481146) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 130856783569094) (lf 14966161456) (lf 130856783569094) (lf 130856783569094)) (node (lf 9224480056519836713138) (lf 93463857414180) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3490145))) (node (node (node (lf 2885902347) (lf 7084369458605781860368) (lf 2885902347) (lf 2885902347)) (node (lf 131403384971431) (lf 119861129461846) (lf 131403384971431) (lf 131403384971431)) (node (lf 136904298930391) (lf 108858899685446) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846119099) (lf 891806189405732906) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981046450943836164) (lf 7600842277067709333544) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3825655849) (lf 122605478903828) (lf 3825655849) (lf 3825655849)) (node (lf 7047258181) (lf 74772159692808) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 846777889579302968) (lf 3162371) (lf 3162371))) (node (node (lf 1564833) (lf 136350985551916) (lf 1564833) (lf 1564833)) (node (lf 516155) (lf 134148203995172) (lf 516155) (lf 516155)) (node (lf 7584211023) (lf 9002776801278559600660) (lf 7584211023) (lf 7584211023)) (lf 3359035)) (node (node (lf 31339370061861) (lf 1966192) (lf 31339370061861) (lf 31339370061861)) (node (lf 12470512453668972429395) (lf 1044940128856637490) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1135043461982863572) (lf 828760191729549348) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3309933)))) (node (node (node (node (lf 80273610948740) (lf 3416479) (lf 80273610948740) (lf 80273610948740)) (node (lf 127555698237576) (lf 7822257256844736544822) (lf 127555698237576) (lf 127555698237576)) (node (lf 46734814781461) (lf 105015709368376) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528305946681) (lf 108856349327396) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1417373) (lf 7084306414808068325404) (lf 1417373) (lf 1417373)) (node (lf 35737416605713) (lf 9298140915524447191126) (lf 35737416605713) (lf 35737416605713)) (node (lf 16980336797) (lf 127550328922192) (lf 16980336797) (lf 16980336797)) (node (lf 1056887) (lf 101159633616944) (lf 1056887) (lf 1056887))) (node (node (lf 5973155861) (lf 117659019165736) (lf 5973155861) (lf 5973155861)) (node (lf 67623924949019) (lf 1044957719029415956) (lf 67623924949019) (lf 67623924949019)) (node (lf 15638257831) (lf 74771757137928) (lf 15638257831) (lf 15638257831)) (node (lf 3375385) (lf 103361341325372) (lf 3375385) (lf 3375385))) (node (node (lf 4362346513) (lf 123156980039726) (lf 4362346513) (lf 4362346513)) (node (lf 178127595274309) (lf 1004400584847409194) (lf 178127595274309) (lf 178127595274309)) (node (lf 62129722499121) (lf 9002857866071852417044) (lf 62129722499121) (lf 62129722499121)) (lf 3162439))) (node (node (node (lf 4764852231) (lf 92368640737296) (lf 4764852231) (lf 4764852231)) (node (lf 1053937981860438154) (lf 119859653066816) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16443416725) (lf 6375948356) (lf 16443416725) (lf 16443416725)) (node (lf 136905641238713) (lf 1098997064119549988) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7600842263877932630150) (lf 123155772080156) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 1004393985495842824) (lf 133603213631667) (lf 133603213631667)) (node (lf 1843423) (lf 118760074477656) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 115454224400432) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 102266124582956) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 122607894986788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 132506789404841) (lf 846751502105542664) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260709) (lf 118753161986116) (lf 3260709) (lf 3260709))) (node (node (lf 30239724216359) (lf 9150593962542034059310) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575865442438) (lf 14965833776) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8255332435) (lf 846767993437601828) (lf 8255332435) (lf 8255332435)) (lf 3424597))) (node (node (node (lf 9740061023700435124228) (lf 95667175669776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12617883818) (lf 117661569302606) (lf 12617883818) (lf 12617883818)) (node (lf 1777753) (lf 134153237332036) (lf 1777753) (lf 1777753)) (node (lf 8389615675) (lf 6936804525309719674918) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 8043744272225569259548) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669491) (lf 122604673957896) (lf 135802102669491) (lf 135802102669491)) (node (lf 942187) (lf 666607516205088776) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 127550328799280) (lf 8657969217) (lf 8657969217))) (node (node (lf 12684861589) (lf 9150422824656682041388) (lf 12684861589) (lf 12684861589)) (node (lf 139101174472891) (lf 115455096930340) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181262891) (lf 765693303332306964) (lf 7181262891) (lf 7181262891)) (lf 3178801)) (node (node (lf 1035927981531652230) (lf 1572928) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192783) (lf 860288695843356722) (lf 62128917192783) (lf 62128917192783)) (node (lf 112434676557187077582389332) (lf 97859890708516) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3195235))) (node (node (node (lf 1269899) (lf 7600923328666862616592) (lf 1269899) (lf 1269899)) (node (lf 1071961176664260750) (lf 138552827412566) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1117015867454570708) (lf 122609640030282) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 70926889558125) (lf 1044928579018031146) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 116558232961156) (lf 1376296) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120705081) (lf 81370236190740) (lf 8120705081) (lf 8120705081)) (node (lf 7315693605) (lf 1098953083654012936) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 9002857885863061717048) (lf 3285391) (lf 3285391))) (node (node (lf 1564827) (lf 8265096202707324796972) (lf 1564827) (lf 1564827)) (node (lf 1564859) (lf 1004400584578973734) (lf 1564859) (lf 1564859)) (node (lf 16175194347) (lf 81369229557780) (lf 16175194347) (lf 16175194347)) (lf 3522875)) (node (node (lf 57728185999397) (lf 117661569302606) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410953392339) (lf 1098983324385181746) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 101159633616932) (lf 2023543) (lf 2023543)) (lf 3482023)))) (node (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 113261912113206) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327403610133) (lf 105015977476156) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643491687329514818043960) (lf 7248314404) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5301723147) (lf 94568469331996) (lf 5301723147) (lf 5301723147)) (node (lf 62126769446953) (lf 9150593986731289870426) (lf 62126769446953) (lf 62126769446953)) (node (lf 1843357) (lf 134148203995216) (lf 1843357) (lf 1843357)) (node (lf 1007727) (lf 101162317971504) (lf 1007727) (lf 1007727))) (node (node (lf 10330573028833030733832) (lf 136350717116456) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 103916399648939) (lf 1098983322371915796) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781927) (lf 74774038839304) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 891816087560699964) (lf 3375389) (lf 3375389))) (node (node (lf 12953329821) (lf 7822239238048180518958) (lf 12953329821) (lf 12953329821)) (node (lf 1459221260487139332) (lf 1004411579963850794) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 140753663541480) (lf 1098959680724041748) (lf 140753663541480) (lf 140753663541480)) (lf 3162443))) (node (node (node (lf 10134560903) (lf 8264898028930557345808) (lf 10134560903) (lf 10134560903)) (node (lf 26941055131685) (lf 138551351017536) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834326425623) (lf 14965932100) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956054201) (lf 765703199339659302) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 44533509398537) (lf 105563585773596) (lf 44533509398537) (lf 44533509398537)) (node (lf 133053390700723) (lf 74773166424072) (lf 133053390700723) (lf 133053390700723)) (node (lf 1843297) (lf 1099000919121363032) (lf 1843297) (lf 1843297)) (node (lf 2023615) (lf 134148203774000) (lf 2023615) (lf 2023615))) (node (node (lf 33537319477269) (lf 116559775957036) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311931) (lf 12818350116) (lf 68723839311931) (lf 68723839311931)) (node (lf 136904835899561) (lf 891787497708224520) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211559) (lf 972892974139195460) (lf 3211559) (lf 3211559))) (node (node (lf 10847144912193109426215) (lf 116560447045686) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1486237360290619402) (lf 6375997488) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16846332147) (lf 1044926379994693668) (lf 16846332147) (lf 16846332147)) (lf 3440987))) (node (node (node (lf 79174032212100) (lf 105562780467216) (lf 79174032212100) (lf 79174032212100)) (node (lf 61026184060967) (lf 136353267253326) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510288983) (lf 122608834658374) (lf 6510288983) (lf 6510288983)) (node (lf 16980599027) (lf 8560118003799113007142) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161207443) (lf 7084324435803647606824) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1044940126038065160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990885) (lf 765686706262540296) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 1044953867785797680) (lf 17249050849) (lf 17249050849))) (node (node (lf 778273) (lf 9150449846254446313516) (lf 778273) (lf 778273)) (node (lf 864795044787617948) (lf 122610042732580) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 68726792478765) (lf 81368424153108) (lf 68726792478765) (lf 68726792478765)) (lf 3162419)) (node (node (lf 22542605918217) (lf 131954281152576) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513271053890756686) (lf 1004411580500721714) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13724936103172250566740) (lf 108856349163556) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3178857))) (node (node (node (lf 10537279627) (lf 117657408552976) (lf 10537279627) (lf 10537279627)) (node (lf 35737416622125) (lf 138553095848026) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794139) (lf 127550328922186) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619388) (lf 846770193803214890) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 450583) (lf 131952670539816) (lf 450583) (lf 450583)) (node (lf 136901614297257) (lf 860290892853379092) (lf 136901614297257) (lf 136901614297257)) (node (lf 16443580645) (lf 747672310303211528) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 1098979471933341752) (lf 3350935) (lf 3350935))) (node (node (lf 1826967) (lf 9150548925446248644652) (lf 1826967) (lf 1826967)) (node (lf 35738222010417) (lf 122606687125542) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040943823) (lf 81371108605972) (lf 16040943823) (lf 16040943823)) (lf 3408193)) (node (node (lf 57727649128457) (lf 138552290541646) (lf 57727649128457) (lf 57727649128457)) (node (lf 133605361377491) (lf 122607895085112) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 972878680487821348) (lf 7986667575) (lf 7986667575)) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p26738 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf421e7c4bd079d0f5625e83d485bf0de416f42e386f20b8a172c37905c90cde1bb833686630ddc198432f86ee0cba22ac4bb08a9114e25d845288a312ec22842dd86f20b72170c37905c13dae1bb8f6a889b12ec226444f8976113a1c7c375071d0e461ba8390871b0dd41c64489897212221aec19f06b93e7e25d8f9e9f530de47d4507989fe17b283bc0c9008a074a83ac11b20e71f2c38dc80b0e3509de0e781d50a3609da838c0db01f11ca63948166a0df138c2f6474790161d1a3b5c80b0ed541b602a8d10a0d7176c834c39d20cf1e4c4005065833e0e4a831c51f0a2e1912830c04d0a420eda79fc0b1015a005a6d2c4af0db213126cdc293052a21e26cccd9b0822107c20d8d989b37369420c84151b3536966d284211e7d241683082f305d62412830ca1905de242282fc347143941761bd80a91f211c963c48724943b066c50e505ba0b620cc14c8840a0b70a5c15188e4899312bc26450598a2e152282bc5790aee139a82ac7cb1013202c4044f45895e063c262490385f20bdc17889029e83367c7a284131e8141462e69050a0a71b743494b21964232c420b8c5a9dbb3afc6c084171db941460728406943b12bc36c84c51fc20e12199c37706650176020805c920f287417982eb120d287648782ef1439413e06d8408a09b12ec25b8476a09701040ea5049897212ec20150478a3e146c362504581b6101a821c66506653f5e36e8fd6a0831f94382c7c50e0940fe171810900c540f628a83b2a0773b2476883c71db540e628b81d08137026c134433586ee0cd281bc3770cca0cd213cc37b04f140d61ba819f071940ce277852ea06309d4817c5850b02139a816c46108be2a0a1cac6ed072940ae277839ca05311844d98a3d0516221a813cd711a22045474d49c7a04e26ec17b89c6a04f0bac4f0c2f113c140961bb85bf0b860cda811c07304490e7e27a839e8f271f143c947138f8a1c4a810c2f90bb5407e348901d886217ba80dc7950e2b1dec38a467189ba137c3384f6d8a423db280cc4630989405e1ba86ed034e0e4280ac6ed034e0e4a2b8c57106e60a3c04d826686bb0d74809c6e1072540463668382a01f12bc36a83dd098d40360d18392a01713d41cd4f7d89e63df2804c65f0db61b12803c4bd09760eda802c1a51fd5133637684cca00718ac31e86c4844701cc111475f90221d7a266c4b7034e1332800d00109f613dc7a450019c3e13cc7104db983e207946dc4fff9bba077c7244ffd81ca102a167c371059d3fee381878c9fbb0db47ee4ff9803e0e6a7fbc2d31ed93fd600b8f6f05720b827f9c4bb1ee2005c09681848e9f20843a74ff18f921c8640b87209fdf11a407d465f8cc2197c2734fed83463fae05480c89fd3378c72681df1a313f9e1ba86e705fa0e527f2c37507290f4e25e80b507a53f8e257819b1fba131c7f0c7850f9f1f443e74fdf834603227eec19b070d3f6e01580d5002d3f661bb866d1faf15dc3624fd589720ddc33786c49fa7173407282c09f8713647e185689f57108406680ee9e1f13c40d84f078a1e00ec1d44f01826a005a779c1af1b13015c399870390261c0a3f6c57d0b491bd62748dff1df6009437a8fad03651bee12881b28deb1ce437d87930dea362477946f58e6a1bd43f68fab1e1637fc27f8f0f1e1a13a433d82510ad2154c7804d899f563c2c77d84ff1bfe009478784e91f4a0e7c6c4840d0056055c78380f88c9b055c07846498c9a1aac3244fd19f6e1cd27e7c1f903613f360fc81ae9f971bc43c54fc983e608fc0d74fc78a4614027e2c4d91f871fa440887d49f8316442b34fbf8aa6159a783cfa5073e362420a80db1e0d3ef601f803d00163ed47ddc32503093ee63c78fb790061fb27dac153018e02627d9c67b0bb93eae2748dff1df600947d58fb18e723ebe37d879307353eae6ff8efb004a13a47d58fad9bfe3c341268e9a9f5706bc0f98e9a8def1bdc3ff85dc9f53183c08682e08f3f1e7c408878a9f4f0044006805e9f4b13e40118421073d3e8e20c80cf01dd3e8627d81b29f3f183c08684509f3b063c0b384c50e4e20843e34f9b8c4a18bc3624f99820217e408e86211f2f1c743e8880c9f2b15ec2d24f9382da05ac13c86bb05c53e462be827881f70dc407f85fb05a218843b38821100903d607d800f01e9019e03c809880cb019c00580649f1f12dc2664f8d8c5218ec3624f8b8a2e08247c4c2d91f0f01240ea45a981aa03c22d1c5a30d5a16a27c2c5530ad1035606b80d503093e0e3af88110ff90f4e2c383d29f030dec13b476180061d823a1c4bd07a51bfe37f87428f3b1f143ce479790221e7a378c6f10f2d3dfe000850903811d2e408874a8f331e643d04f7d8cf615a27bdc099002a03c23d9c6f70f651f860008507074d1bce37987e08f331bcc3cc47618aa60f0239fc73f10261d827bcc79f10221fa27bbc4ff1c4109ce1bd82728e7b204439e4f758a1214ba7b9c0db085203e2387c7f70e1d3dc6083810b002d3dbe0848105002d0e4e1ba83929edb01340ea4f6b86aa067c1c9438586da0e127b4c0d9058117d602c805b002d17be2fa84df0bdd3d9e06c8f658b860b027b1c2d3060d3d8635886a902620cca7afcf5f0b2e163c7564f5f9d5e16647964f5d808a01240c24f5b805603e27acc41d07313d5e124824f04a237127aac19b0705) (q (ReplayFast.packedGroup 6 0x40463659010a2a71b943235151814a029c00b431b824e195c18d514f86b20e4a8a6c5ff02060b428a5c1a322730c0489c514984f2426c3568f6aa28f0d3410d90aca28b0d341a28954a28704042fc8440a283384c69d81f11d5d44fe39d872e9aa73b946a981f11c7144f60fa8de8a27713f41ce51398dce3f922a6c127068a15348564d319a6244e470081f11d3944e60ff81f91bb134c66888d3103e6339289bd121002d3f6e03c8fdaa2234444543513587ae233a899c18f0252420684084c4a2470bc4891513185e203fc2fd82d0a05b40b453850d98caa4362897c45f122d44b62b08682a257043422a509f832a427a894c1950239449e22f846914e944962fc861ca24703fc88d512181c6037c0c2511f88ca29aa88ec00d0022018a88dc6d1032a11a484f51198a7a168a88bc3770262061288ac6a90b49444e11b857f0e8544461eb8a5ea21f161c05a83d4a1d7040c875510d80f208da885c88707b2297a872c5c30be1153687281468a97152c26d854ca213009c04c510787ee11427ebc4af08be04047eb84c8838700c40e150ed8b0e43b2882c55b0471440e32a8680a203047438e876ca1ff43940a250fd8052017a16ec10505b943ee139822d1edd43e67e4805ea1ef0ad479f47a58f4a1f32878c19521e143d606c82bca1e7043422950f188ca404626290110cfd43be79f8278a1db02d413c50eb8bfe0b3a874c7c7098d439e014805f0e4f004c07847198e4e04720a0c7190281436e17d8fe50d561ab486d50e58e461dd23a8c7710ea11c9e38d87268e531ca40a250e389de0e6a870c02b00cd437e392867ea1bb00ac04c47bb8f76051a114c2291f014366094848284eb071c13a82730d76436286dc1c704f243660bd82e2a1af148402683b4903b0d4c40e50d5844e40ae05a902aa1a71bcc3c64f2b88ca36926c8cf2b1b22108478950d1a0221312867c175019143361a390c8823f0624076811f0e32050a839c18f08ca03b48398f44a19703b40a150c9870a051c863c7230f094316848839ca1873b641288de2a15f1ba43f6481d903a089c1c9816902da42ba855c6eb20193fce03f80891fe504be09390aa825b04b40978016a1570d1485550138346404a839d073023d430630486c48b8f171c36250bf833e42f637583928ae715cc13350bb8a5e42e63798732a16f1f3c26450b58086017a859c34b0d9a0e12858c6cb098d207611386a90d5a0cd40ba881c8ae308642b850af903a1ad419a50ad824e42ae32b831ca1531b3485250a78dd6169a852c38521471a04850c7f30efd427e26490730239427602781b50425426e13982790b0208e284cc4fd212f009484ac397212706c4848c73b0f2917f61c1903f0239022e33784888103022c04080168adb1d7c3ea82b10bfa15b43ec508f801e0b0215dc6690575423605380c8857704d415d8336903b089c7c047bb8f761c7a394c7210e511c96392881ca11701040e95089848e38fa843c51703a51dee3bd881aa10b03b40a2508381523e02840cff1028d41fe0549030a0fb13fc2a4507b824e051a833d0670bbd1fee3c387fa8e331c8438c503f8e3a1e12030c0271f920182818c57d1f0140ae2c38f8084d315cc13447b38f661e4280cc655090540463f987c89fff07b46f4439586ea0e527fac39b0e5b1e4c3964fef8fb21f1a7f1c43301e93f5e37e87c69f9300f401f81849f7b059c3ed4fb58af60f527d9c4f920d53eae3f884d89f4315ec2cf4f9d882a35d27ccc7770fa53e4e07285cd05853d66005801301f13d561bc8ff49e8312bc7ce4db980223ef26cdc379207d241e1bd9030920711847cc48279b323d02412cdb91ffd208e368901881f70bc407d482189f63eca1b6c36d1fc5207e1788fee902f0a446cd4815803e40aa330c6611fad026e1b9809a9027240c483481186da4042111c5570445202e37585a4900705bc7c947ff80423e823fbc0271f691f460118faa8f8b13c47e4438786da0e1a133c37304cd131e25784c685a30dc4168426986e609a2135c37304d51f061b68f5487070db41c1438186da0e023c4c0231eb11cae3c4872a8f0f1e243c347778f121dda3aac7890ea9059e3e881668e471f44391477b8fa21f02388c7d10e211c763e8871c80131dec004475d8ef61d7239dc77b0e751c1e3bd87068ecb1dec3b246f98f8a1be23d6c7c50f591ed63e287b48feb1fdc3fa47a58fee1e923a4c7f70e911ede40587b68f73202c3dc47f3902e20523dec8170f791dc640b87708fb320843ec46fd90421bf23ddc8210f751dbe410876e8ecf20843b347f18fe61ffa3bcc7f30ef11eae40187aa8f47200c3d1475990061d622bac8130ae91ea640987a88fab20443ea46ef90221bba3d8c8110f611a9e41386a68fbb208c35347db904a1a9a3ecc81f0d4d15d63f8857489b31f6426c47d78fae13623eac7d509b11cbe3ee84d88e5b1f6c26c41678e5a059a395c72f02cd1c9e39581668dfb1c9c0b340098dfa002237cc6f900111bbe37780088df713cc37d431986de0c6218dc36f06350c761b7831c890712c42414441896611021e5c4b50795131625784c4898312bc26044c3895e130a6d2c19b1b490e560d38394a0870ddc8214ff78a423fda807c199201d3f7636c8fdca047155c8114ffd8b9a3ff27c8c37b1f2109d61bd827484f70dec13d43d1897a) (ReplayFast.packedGroup 6 0x73c0f08f0f0e721e4c7d28025039e07847878b2306ee0de46189195195d30c639c8793082e0e725d3c1cf0a1207841bb837906f60af487a82bf002a2c042d584e5004208ec7878b9d0e621f542aa8c5096932e7455cc25b17652ad628380330a5a015c1ed83a6955b06b443bcfd10acd1e6601987988fc3141c2c7852c8faf141c57145ed849a091c5c943eb80ae410429641cf90ee0fac2f684f1156a2ab43f08ab91592073c0ec8bb30fae06ba571c5990a592ae62f68ab5234a30c428383eb09e207e401981af0e621ce439986f10e0a1bcc1d380570a5a0f6c61d47e1955a21dc1f585ed09e22ae40fc915f0fc12ae6556887707d617b42788ab5157206bc0ec81f3039e2af255cc3eb0bda13c47d84aad90ee2ad45568ab9039e07641f585ed09e2463255cc877155a2ad411e91a107d617b4278839b16922ae41238ae296931e5439d887707d617b456fc1f91e1d2ab655a8aad07d521de1f58ab5004a21dc556d1e3176521de55a85ed07d600942788aad039e07640d6887717652ab61f5801d004a2b2243bc3eb004a1f5e39a8fb707d617b42788c511f82154c61a4799878e0e9a2f6caad10ee33043cc83eb09ee2ad43eb81cf03b206b439a8fb70ad219cc1bc837b0082075c28187310faa138c26d91c50d621afc8df8bef0b6216ec6638ca50bda17cc213864a955b21dc55a8bc907d608f411f8aac8faf21dc66083eb10ee2ad43eb823d048e2ab23ebc87715be2d2462587e10f2a1cec1f5801d0fad2d2643b91d6955b46845d347e187d600741cd47d7a3a606ba3ccc55318f91d861e387610f321f821f5c3eb155a479459f43eb967e2ad40e78b2b16ce21dc5b0859109d60de41bd804103ae140c27191a516860764556800100462bac8e0852d16da1f7c3f286f30de21e4c1d48397087647245aa83eb0fae154c5a449a785020a5c4d351d18a0e14b2447c3c7111d2ab65568b3ea3631e641e04aad90ee2ad48d28aad039e07648eb8b6116860e6c3c686f3230618448e84c09851e2d3e15189a4955b21dc55a91a523ae2d845a18b2b155e00cc0ff8b4e90ef2ad41bc837b2072082c1048877155a2abc59a811315d52ab643b8aad09fa2c0455a837906f640e45568c0909fa082c0898ac8955b0de455a837b2072082c43b8aad03b247a40d84aad804246c455651e990ee2ad41bc837b2072082c39c879323d22ab4010839b159147ae2e08406a3d31ce43c98ff9156a21dc8f48c0986f20dec81c820918122ff28f4c11316012d3e1cd87950e0e015c05f8b4e90ef21dc55a837906f6145c0eb8013001640e41048b3f1766478c5fe837501e2055c04b8c1f23cf0dfc49c487790ee13f41bc8ab506f640e410591e503b2464243bc379156a0dec28b81d70026002c43b864d167521de1bc8ab506f640e41058aaf234a2d0c1048b3516561b0c0c0816f06ea0dfc1ea8b4f019202fc43b83c716914796012801f155d27864f08a18a3c708f411f91a11739478631a8542a3bf18442ed51dd803e0e747fd8056a3b73ec40d74c0986f20dec81c820904162b0c59a802509fa2ebc28b81d7005a07646048739036130263828057017e30228ecc2010f1a1bcc178903292930bc417b8948a3430ddc1bc837b046a468411951d7a3ae13c42778b3ea3af312c27e8b60a3ab236414588dea3a707c45e44f979f2e046a8b8c7f10bb523ce8b888f2a3a30de41ba89c7060e2cd28e1c025238606c28bdd17b13ad473e30a89f0a39b13942f651cb8b82472606d842f080d471e005801301ed471610381cea3871ccc3799182a383174436186b10d7e073c10385a116562cd432285910c2a2a1a8dfc37706f20dec8dec2bf057a138c8ddc01303ad46e61bb837918ae46545ed51b780f208ea8dac5910a5946ce2ab83c0a363007400d8aeaa16f1bbc39881b08edb42dc3b651af88d22a4a8d4c4ed235142ee27890bb1e1d46b627d81b0a35712d40518166a35316c48ce47b58f6a1ce28d3c6f90e7146961bc837b2347148402681d6a343138400881d6a33f010c1da519d8c26107c2ed519b8d8e03ea591c37706f203942e682c492bf0ddc1bd9184929f257c175894e8ffb16c406682ef05621d7c3fe9020956b2ad4591519993be0a2c4cc519789d63f028cac5c3057d275619e89d4a32710dc8b6c15901e92e2e33985f296fb0ddc1ba916d01e92de61bc837516e718e41834ab596fa2de45b98b8b041a2ad400e81d909fa46467d881b0a31f13fc2f84b8b96e607645c584f116fa00948c6cfb11e1d462e0ac8f5aa31322bc456833f1175461e30989f0a30b01e411951838a0e40ca822c443208946062218515076945fe2dd80d307e545ee4c7828d13dd2de68bd8b78a2fb036c07b517b86f20dd48bcc9bd05d6275a8bac1b30bb61fc439b4b7386f245d41ba89bb11e60dec5b98988a2eb0de41ba830322e945de2d885daa2eb0dd48b88b78a2e71704827517185de0bac47a516f86f20dd4181516d8bce0d8a5b9c28516e5073e1bc837b0082073a8a1c461228545ae1b786570fb145a64eb833f1399459e3b3877ca2cb45948b38a5b07b6220a8b3c3dd07ae21ea8b2c88514ba0f645405163804a45861cb915fa12206ba8aec4e3076610062008454a2b71b8c2a085a08b8f172c2e351598cae1a02114c0171e7e08a28abc1a50dd23e3a8aac1730911))) (q (q (ReplayFast.packedGroup 6 0x2c6210fc073039e0dec1578bf3019a087c2b2899309fa00940db81bb216d15961bb837906f6285c4cf821b12990d4627e802506a2320a26cc23f1795087e27e8025047a087a1a8c2470a550d3e27e802503650abe1238262843f06cc10f873084c713f4012852a84c30ddc1ba815d0d220d8a037c03500de307c01284fd044a1ce43c98c2d073e30b401284fd15fe089439a8fb7082e10846128c2f0b8209845cd895f1862308c11e84dd17163e12130cc2d004a13f411287310e96073c1238c2318fa088a10fc1cf06ee0de41bd89bf139e264c156821e844b073c0d881db176101be01a84a709b201bc580413f847a09144af8b9c80df129c5ed81cf06ee0dec0378b9d06222ae44c5406f819a00846188c510a9e137427284f7115a1cc439d875f027e19cc037413f839e0dec2f98c570b6219ec39782b1037a266a037c021154e13dc12888ad0e621cdc39a874b0ebe1de47db806f173a2d0c618406f819a073c1b583110aaa088411282b3069e0d44157856504c6098403785b50b721b5c09f82cb1f7922b60e781b10366076c11e824512be2e4a3b2c23d0a5743140d944d989b20ddc1ba89cf13b20cec19e893f012e22d226cc37906ea136457d8421083a2fdc5f5852b16e62f5a295cafb08422fdc20b841d17d613f401281cf03ba06c439a87331f6e1bcc3b282450a5619cc5f985698aaa15a2295c1cf0bde184431a8bef17e61424295858f17c51d965fb8be70b822e544af8c3117e608f42a784dd22be17ca26cc1cf06ee0de41ba84d90eca105c210841d115a0b244dc89bb16460cec04b8934915b13f40128b2715d609440d987351f6e22b2598c33f12712bae6658c17195232dc5d485c10c722bac61848ad8aa622b2593cba11862321c63c8c0509ba139431c85f095d713742f848ad8ad219cc4568bab17322e944e5c6390bdd22b62b486730ace162c61884e109ba13942f98c1b17a232f47e08cc70c82150a3b2c4fd004a2bcc4af8c31047a2c642a784dd09ca06cc39a8fb71efa15a45c58b1e89b3073c1bb837b048a0c444c5825b15ea0c441bb893701da025c456417d8f0e203a01ac4a706f20dd45988b3f17922cd401a84d915d605f4210841d16da2dcc5ad417d96762cfc0e7837706f605f459383110ec905f659d80cd02f91fbe81987e50f260e5a26cc377006a2cec2538b31167e2f2459a84d9164e0c440e7837b0ecb3f444c544d98056257c618823d0a9e13742728b2b09b216c42dd8b6d16aa10bc06d904f0be6125c07c44d996ce13d459d81cf06f20dd426c8b6d060e18dc5b085091f8a3f0226cc1cf0d721ac41bc837b0ba219ec349899b1f8606f44e4417d92be08f40be425f85661d94397425d839e0dac12e825f1f7905f66188b670a9e13d44e54035894e2cfc1bb837523ca2f2459a87ef16f205f45758023006a45820becb7906ee0de41ba802b02ae0d8c0be8b7d060d05f63398b6709ea2cc45aa85bb0d721afc2e78fe316da05f435883790d7e0dd4228830301e20c1c00986110c86175c29c853f0fe2136427347ef8fde2bac015815721eb036c21680f88fdf2de487a87ef06ee0dd48b0895f06c22c9c3398b6709ea15542b48243165545863f7837706ea08f412a8b67164e13d42aa809706c6457e3398568a1eb008c01ac793073e2d9a004c06b006a00225bccb7916aa10341bb837502ba0d8c3488b6d08422bac06d8f5a96f3103c20a8b5b16f22db25e4cb3117922cec0e782c906f20dd44dd837f16552f2659881cf05920ddc1bc837b06ea05741af825513123f445934b438a9e15a2591c37706f20dd44dc89bb067a22aa37fc6ff0f291f160df84d50561129e3e28bc9094d272e011837706ea0e743ca878f0e2a3edc077856906960d144e544d9839e153c27084d9076a143c5a144a796460ddc1bc837b06ea0af487a82bf002a13942e1823b164e129c8af815d06c5457e5b68b3f15d60ddc1ba867323ca08f45b38555238a1fbc2b444a786ee13941bd823b164e2d5459f8aeb082e073c59d84a71fa3096c59544a786ee0dec1ba89931316263419f833d1336129c4524c7d84b62ec25e4c7c5179213e459f4bc98f8a0ddc1bc919516d91f1615587c509fa13ec8dc47c58f8a3f448af81cf22c231f48df91c903b62f228e4c025239146fe8df8cc698fb31f430880251646073c8e984211f4a1e543c8873b0fe206c42ed81db0b5e2f028e9c0251646073c8e9839d0f2a1cec8df81b103b62f428f4c5550acd47960ae835ea3a7107420b8ca10c6a32ba63ecb2318fa105c21091bf195d31f68e9909718fa073a8f1c39d1f72159a8e9c37906ea0c1401281d9212945861bb8379057e2c8c58991bf163e105457a84e518622bcc01281cf03b608fc8b051c983621ce48e2c7931f494706106837906ea190418551bf86ee0de48ca515f9fa2457c58051a583b62eca8afcbb322be08f48d28b9d186231442a781cf03b62ab461dc597187546960e78bb303b600848af823d035e1cc43a5825b231b088c61a515f839e0dec4af8b9d047e096c4974fd186ee0de487a421f837a087c3ea4cc1836231f60ed81dd175d30c61bb837b236d2e9e20a8c0e8f8b0ddc1bc90f5174e2c8c1bb837918622c4c3e28415232a2c7a3e2c02506ee0de41bd82bd057e0054272823b15e60e743ca873b0f8a2bd2618cba7004a) (ReplayFast.packedGroup 6 0x282a088c4b7189e0fd43c587b1014206fc21b8b170856329c0678023081a2aa425d83f109021d640888a068eb312ec25e89f68223033c3d883f1097612b408883d715390fd662780a1037e10dc58b8023081a0e620dfcc4f014212dc25c83f515ea2c5c0df8c2b0d2226e20dfcb6509fa00946628251037d120e01d850f074d044632a86cb08be06543d880cf02220fcc04f85b30e561f4c35383c921610fd625b84bb08ea298c533845f196902866278cc907ea103405043f587ea00945b243f5999213e41ce87910fe20fd42d784830bb512062408c80890733241fa875909051dde0ca86d1098a41543104759896e12ec30885af09f20e743c587b1019e0fcc2308afe890712dc25d8b17090618445478ac91969185e01b86ee890733241fa85af1f650fd61fa8cc909f20e743c887f10f161d7c3ca8aa9097612b425c8ca71ffa2fc42d88009162e2dcc65a8ae90bb500262d8871509f21f4406685dd0bb60624094875905660ac4241834501fe1efc3e1876b0eee1cac898800921590fd666484f9073a0fd430b8ca696e710a44e74a9f896e12ec25c8b728c2f332425d84b91ffa2fc42d887910fe21e5438a84f9096e185c3398a9f084a32d42ed8b7388c246ba54fc4bb09723ff45f884b7139e12ac58b813d0fa1185e66484bb09723ff45f885d78b6217721faccc909f20e743c887f10f161ec42d783ef07ea033c58b861716e6175c3088461153d185e66486af0d7a0b9c322861708be2a7e65a8a8f8866413230bc4b709722a3c54f84330c2e32d25b9c4b70972282c5b6c101032a117c365907509890286210841501422c5a5b0c63920992d5625d84bd11591bde37b879096931a442554b438b860b0a593c01101312c7e25b84bb08e902864e78ca6813f027c05086ee963320243104b13894612a407a4b0b897612e47fe4b0585ca0c1a580c4bb097a32d421e83af18d92bfe23d8cb495f7191423d4573814615ca260d05509812bd621084171992285c6534af3858e0c22575c04100c52ba625b84bb159311a455cc461140d2a9e3088476939f12ec25c89ce942f170482449cf81b61012152c5b1019a0e743c587950f221d7c38a82a49373056c255499f858e0ac24a6c61108f522b602183b0904713bc0f991628f8b19bc09c83348f331b3432a90a48ecb154c27a91e28eb316e432b82b28e7f12bc2ea882320aa187238fd13511891c4e869852c8bdb07fc8da456d89da4672295c30f0471136601d81c088ff145c16643c387e6001c1d4436b846e13840e943518266122218ac50700660e9a189c5070f310b3616981d485970b4c16042ad8c1e44aa112c1db035d06fe7d881b2827f009489d406f806a01bc09f81bf09fa009420682ad218a0892156c4fd004a103486288ac854b1fc415987d104c30d142ee425d89fa009466081ce837f00d409f81bf00dd087e1c1817d0c3906fe20684fd004a06fc295856509b22ea20dfc56509fa009486285ed036504fe037840d006a129c0e7837706f20dd45ed8b010042033409f82c905960b345fe81bf0aca2e7410f8c51048e06cc39c871301de04f412e8c5706c6179c183425d8042129c5ed80cd0aca2e7412381b30e721c4c07781890e6a1d6439b87f10e621d7c2aa8339154e073c1b585b10566177418983150cee0d440a38bb304ba1c7c0ed856d054906fe5ed81cf160204fc1648bfd0042307c0df88ad043f13dc62841bf97b62c04206837906ea1cc439b87330f621fc4379916f037e315c18384fb0b62477a0dfc1d9019a10340e7842b0862310462285bb07e604542308ac9041a475c7ba8c4a827f073c8d280cd0042142c62b81bf183e087c09f81aa843f0334398875f056216ec2158c40837f008406681cf08fe06fa037c035094e073c037821f17b62c042b28021019a2e741308c45055a0f0c55c81be8a1713ec2d881b105621d7c39843c3839e07740f081df17fa312c8e08ac8837f0f0c39881b109a2133c158873f037d0f0e39e875f0f890ab601a8c450aca2e742538bdb00422a9c0e7837706d60de41bd837505920b345fe83c30eca315c31c898b131a0c144f88315055a07643698c510c3a13dc2aa880503621f64398850b0fa91d962b28b9d02ba1d9411e87ff0e621d2c8c6476586ee0dd41af447f8aca2d22130c37b04c2264c1e1c565173a2ae40e742619602107c1308c56843f01bc01a84a7043d088631c901e843f087c1108afb084209845fb4221843e1d94110847f07851de627f85c10c6a17c223fc421083a03343b284fd004a073c23f81b10e6209846638cbd0ef2470457480310dde01cc6434779839e0de41bd8c1b0592262412d8bd088ff073c0ed826117a10f0e0e78261163e0f0c0ed8af48787106c58a8415162613f401281cf03621de439884d30a06143c3cb8b0508860ebc1da83c50026101423f8b0b00e60f0a110c1cf03c21424110877904c22c7a3bcc4fd004a16c40d887310faa155c5854221884205740e781e109fa00940d887310e7a1d2c39d837706ea08841af472f831a4322110c1cf0a1208f41308ccb17a2155412d872f04420ab40df47658aca2bcc21082611755087e10f85650eca0dec1ba89d9132624fc13f8b928ecb13f401287648acb09544af435185620acc1648313028e431c408421f89fa00941a8821f073a1e5439d834f048e)) (q (ReplayFast.packedGroup 6 0x2e1c1e183f517e62dec17181f71ece2ddc2dd8b7f080a06c45c7873107da1f521facb91082a2dfa1e1c3a91712148c1dd81bf164a2dcc5c384f107862e442d78b7f080a2e8483543c387522e2429183bb037e2c942788bf316f607dc5bf840521290eee1dd8b9107860c541dc8b7f080a13bc1ce878d0de60ea45c4817f0d7a4134308863923062dec17182ef137d0eee1e1831516fe1014277839d0f221fc41dd8b8707522e242d787e687872e3c1dd8b87062a2dfc20284ef073a1e2c1d48b8908622e442d78b830822154c3ea43bb862a0ea45c48b7f09de10145bf84bb09723ff45bb84b70776109c5c885b10bd90eee5bf84bb096e11cc50b90490c222e442d5906a87532dfc1dc845708221abc35e852309de10141fa81bf07522e1c4e7842f0c860eec55443a9887a103c1ce878b0de21ec41e183a90faa00b42d785bb172219345bb43f5880a13bc1dc84bb062a0e743c887f107ea2e1c21e89e887eb12ec25c8ffd17520fd2202c02516490fd65bb91a917210eee5c8861317110c562068315142e0fd401084f10776107420b8ca316c230440fb91908777103418a8a1707ea008427884b70976310c2098c4916c22ffc0fb81b1154e1ccc37984f1082214ba18ac3f5004210341dc8411097612e41dd8b7f18b610646218ffd080a41245ee80cb09c616ac61c831515961f0c60b82c713ee142a3e1cc5b0d5e1af42918645239e2ffa1ddc3f5004213c420680e9077212dc25d84b9084210745908b91197e3ff4202904917f2032c00984e30b561f0c15882c703aa076455391c2862b13c40198fcf0e621bc437787d507760c523e1cfaf0ec50fd61fa8b4108422dc21fac3f5081a285c5ac43f5881a105c20983f487730ee429245ed929a41aa292c4bb097a2bd21dcc3b9156e104429285ed0f851f9e5cd85da8bdb007427885ed049a1f9c39d8b488f8712ec25e8b168a4b12ec25e8bbb20c22dd21f6c55317050ee65aa8c6316aa2a746108bbb0b321abc29186c10b4e14942088b4709e207cc1258c5f07721f0c0df43b9897612e425e8b1d185627f45048a0d035a0ee41f6913e953b148c2928a9d160206fa54ecb55168e2eec3e1c0210822267a3acc24d16e914ae0ab90dc8a4b1d642928b550a55149625d84b90b5e16c46158ffd0a4914ae5a38b8100821d6427684110a462bec3e181bf153a00a462f87d50aae2e7c03c8017019603645dd852b0a491f0e5a38759004213b45dd81f303621cdc3f8919d0f86120461986110842176a57dc73109da2a740d88025186514ae03c8afb04aa1d7c3ea82b30a9e14aa57dcc5f1842092c0d687310faa154c6384a9d83e62eea4cfc4f103e62b8c85c81b08a4b12ec25e8c3088232a742838509133e10442068421082e1d6450b8c2a88232bec283850908221f0c29287590c72141c284841109021f0a292c99f0046149457f4af180460e743c5875f019a44c41584525899e1354292499f8a0e142420887c315f6133c26a8523037e2bfc5b98bf3004a30ac3ac84150a4b41ac1ce852521251046283850908221d6422b8c228823104457d85070a12133c26a8503097612e460f8c2b1ffa2c742e08af1153a102c01180cb00260e74803878b022a2e045678bdf0ebe267a617c5e706d1267e4cf8c16983f104426784d5153a307c21b8af1019e008c1ce878b0f620fcc22f84b713d9307e4f384118a0e142420684110eb2285c6208c2a8823141c28485230822107c615842d037d2bee283850915f61f0c6178c2b183e31062078a9c983f14242838c1f15fe07dc2679097153930be2918c2f15fe06fc2848507183e2bec3e18619099e135458e89cf0eb22a74206802520d530c65ef906116ed30be57d85070a121f0c08b8c1e985712ec25e8b8720c2319a57dcafb15e230ac0108afe98572bfc2848507183e07dc26781b10e721e4c26784b7097611d4206839d15392ade25d84bd159e418455b4afb896e12ec57d843508e92bee29186af096e12ec35e8afa9847174428385090d5e1af42918643230e1f0a60fc4bb097a300c8308b7a982f081c8254c058e7a1c025fec02b02b203c257fc4bb097a2bfa5f9c63917e52fde0f981f91581193601586b702f20364088801700f2193419a4bf3886a41325f8c02523212c7621789ce837f06fc58e4ae389e207cc5714bef804a0e6a0dfcaef01422c0c278802507361e5439d81bf035e093457c4be3830605c40644bdb878e29725ebc15b01e92f2604b80f49763025c7ad4bab82ae0da25d4c42b142d2e862198b9b8c2241325ccd0d320652e5600a80f8971703640784483878e120a5becb55168d2de609e867309552d96284803103da07025a4c4f11f992c5e6389061171d2c060ad84b7097210dc5a44a8f951e2d7a216c42d139d2bfe284850715eb2c948308b468337066c36c83871fc23692578c4bb097a14242838af120c22c22554c4b709762a0c22f8a748787135c26983c2953b12ec25e85090a0e2dfc8308c3293ef07cc5db49b983fe2f1a3e1c4bb097a2e248308c688f7f00a41038aea8eb312ec25e8b9120c231ca240c4b7097611ea1facb1f189106fe0f98af88223170c06c82c2814306fc0508111086232d2088c1bf094602840df8c4f07ea1e2c66284f50856329c22b86c10d5e12dc25c8c811932167c2a9811108be2c0428187d507da) (ReplayFast.packedGroup 6 0x9046e980790c3220a43fa829912ad20a635a86ad0726419417d81690346026484783328feb384c35689571c260a6c3fa47cd928a384c35a86ad0d260b3426f882912720a8c3e68946905702a413948298d6a1ab41c9906505f605a40d18bdd066a0ccc160800f00cd1fd64f1834d115e023c42f47cd8696211c047889c859b1ad435686931c260b344ab86ad052a2e3441442cd8d6a1ab434982231c7a25141668679853e236a166ce391c261ab42b582cd1b82256480a8393034619e40f28a8d19e919e647388e3106619e480783dd0b371f343fa859a859b1ad435688971ba625641c98169066a20ac46e422389ba148c1668c2b130a093c1218dc900f208dc137821104463832620c2f713e130c6145893298571ab4166838f0a4613746158e131c0609040fe837f1ba601e411b826f04222434493c5991c5d243e4938299121d30ae35682cd071e384c8f38e02984709bc2c44c0581522fde0ce80c897bb384c4a38937067e0d1449c906511392e7e0188b65180a015a46ecb9f11ba0c446f947e98202427a166c4dd09d22f742cc82cd03b2308c5fb824f0486372403c823704b209bc6db87e91c0d308e0ec859909ba13a47098bf70482374c03c823704b209bc6e087e91c3d308602183b28fd314243f442cd97ba0b34111824f17ef16644a242238b32137427482230486372444b80791b6e08dc28481e704b2381c3f4c52d0fbe1f9439e87931efe0e6a111c59909b623940f381ff1b6e339c44b908b1b9209642aa91970fd21d2c1118e0a91471d7c15942cd8b32384c16682411ba6225c6e081e711fd0b3670986b50d5a23940f381ff1b82228c16685e50d252fce2d880cd0565255e50a8349069a22e483289de92ab161c50b47138e260e6a4a9c5090a59225e26e84db17ed20a614c829b112e0e4c0d18843069a20a244bc911069a225a166c4dd09b633d4020908b059a09bc5f98df31ba60c444aa852712ad228e26e84db0d5a33d4020908b059a09bc5f98df31ba6228c4158311053e254a60fc0cd07d9303614e895c930b16444a248a3930a2554451833f20ca25725fbc26f03a6004411b4bf38d6a0cc4199826f109301f411b482b8726419445182a1034620ac424834510a12fbe717824f1c192fb60f38dba97bb38bc7068591049e25125d0c28912d9228e451914513092e7e26f84db05a60b3400982c4971b023c82d9065121a20e414d88de955b13dc5564b898d6a44525bfc1951fad2dee277909688c71b1c2314b7789fa458a5bac6c922592dce36590f096c3106c55447e788ce1f9a5a4c02103612c861b991aa963b11a488f481f8da2207a58bc4fd17dd2a6e1058a9a95ff1bac7f249f7821227da200c60908010c6e1a2831a95f710a48224af5831a42ca574c18f21611f0636c87c095cf10bc8b94adb81563ed21d4c3a917192af6125823f1cfd2ade2778ff8956b34c40f781fd19e52aa627c839c954f01e412a803d008236e4550d09b046503e606a80f881ef00a407b4a9d8c1e43ca54dc4ff0c6a41623d2c5110a261b1239fc19f229d118e231873e859f17ec16744c780f201d47c043cb898e1e941e5488194f222041ec8a589533004c083915c951b08340324a178a320eca504c6c30d7612ec085845313fb011c0c249f7839a0b8a4e7c1fb040244f249ec847127a0f644a149b9839e077c0ed8abc88bb12f40558184882711742094815915e03b44ec47e788ca116c54d47e18afe139a3e1c6b50e8519360c786d921990db636c836c8c3301e411c46138db6190a2dbc1290b67063c0a344138da244921f6c5b105610eee20284110a46104c27783ed037e2c742d983bb16be32ec6518bed004a16ec7fa855318f50eee29183ed037e2c7420284130a460eec0df43f5887a45fa1ddc4ef07720ea425b84bb15d20eec3df83f50fca1e4c2db8025073a119422d8a708b6f2acc5ac840f10290fd62778411230614a41fa859117ee2cba2d9c52307da06fc58e84050772104c1d48f6705a60eee35e85230d5e192c27785b316be32ec60a802503ee32541dd900a8b671b0435784b7097612f4291859f0b66186453a8a83222210f464745b38d821abc291859f0976304460c8c0d087a163c53943ed875216cc0208413062a10141dc84ef00460e743c686f3097612e41f685c10816003c2db8ae900c607648c145ed8082017a2dbc4ef00460e743c686f30b6e184a1f6c413062a10142778023073a1e3437983ed0bda184e208852d16be07cc5e345ed87da10142dbcbc70b3232521f6c413062a0ee42778023073a1e3437985ed08c210f41f691828b672ea41dc8413062a13bc011839d0f1a1bcc3ca87070f161ec437884b7097616dc08a8adb087a033c2d98a708b6f1bc401184ef080a0ee456e85b7156a32522dbc405137116ce0ca8411095a11a408a845f0a522b6c55083a307e615bc1eb86d50b6616dc3ec90e88827101462484130c26045456546138826101425d84b90c26310c2e0840b001e0ea40208c49022e2ffc10380628c270ee42028c49087a17b625d89e88827101462483b90a4606fc58e8c43087a10dc62a8c490d821abc25b84bb0a462edc2d0859115321194546440588622c7a1facb6b03f22b9a1f6cb5903e62f0a1e1c6d122650eee3c686f30fc10ea6208817f0d7a148c1d48b89077606fc5928b7309e2)))) (q (q (q (ReplayFast.packedGroup 6 0x211e22488d911ca213c14389328f9b205c42388e5181a213a13ac3b3016209ca111ccc9009a25520e0c22311c61f340e0827498fb00041cd479d891212aa0e0c6ad0fea39fa01dc50f00761e740e04911989e24ea451c47d08f6109422a427592221f34471893b0446009c64380c5018e31f427f853f0416228c6d6885904e931f6488893b11c6249c6d68211038e09bc63e8c8f94760bac5134c87844639fc3e64c7d9c06315e1218dc697bb04d42fa4aa782ba0da213ac9c709ba315c13a49118f9a238c49d86ad17ba3312451c02709ba1b0c3608e031c0a37dc1218dc70c3201e4553830f063e005c7ed8def0196356c2d88fa511461e2a41fc1fd03c636fa41ec9f105e2216a3e6c8e31276088c26e86ad0f9a0e543fa883d041e31f48b28c8f0b0e215c14189a6907b1ab47f287f50892161c1ca883d122200ac8b28dfb19de044c6b0483d8d5a1fd42248587072a137444b8c7d191e321c66e81fb108220f41eb883e8f9b238c49d8dd1041e137426d8c7d191e1f342c48dc310f11f360ec84e909b6161c0e4826f0766321c6dc87cd1b9921e643c829905360a0c42a4cdd89d2380c6fb8ce50486371c44b8db503ca318a528c1fb03c63372487c90f05220a5452848e384463ddc4718da1004e083426e84db00ca018c0628a4100860f442c44f7791c6368449d820d1989315e62b86188bfb064c2fe4f7588f6126423c4f67844214026dccdb91c3d37366e682431c452a3603b8a8c9e9718641aa80669cff3e9c0138a8d1f4e1b0c36080270fee43e270ac9ef11bb0a5447b444988920a6c14182951069205e46e881705320a6c41c4df3804e2906054838914813746662893a94832bac52048e39276137426d8ca711c616246e1c0ab1b85372e4c7828313dd370e06481a31b5936e61218dca9b5b277c6d1c29905062692471c2231276329c6d08da3041214fc26e86bb1fda238a6d1c4dd09b6368c2c480ab0192068c6624da39fda331665a8cc49b43249c4f74cf382720cda664c04d03a5331e66e81e719e5331648e8cc1852228ea65ac29505322422654ccf103ca36f2647c0bf191e09bc6434ca7990224ea64cce35048637424a8c29b107502b60568950991f02fc8868c8799ea320e1218cde990331a44f74c7d98e209bc8864c4198d231024c1c6d30326260a638ce2f0486373a627cc69189d31b61c1817d0c4131a614d886098c700c42d649578bf6118a42cc17512ae09ca224c449108209f442c444985020a4c47843b5809611241da49a7934e221262dc3210585315e62b817b21f5315e36186c10d76061487b82e493bf277c13f8998934f0a044cc4879934e21e413f8858989f221414b8a3a98832214149891c91bb237440b8840973f006c5cf4c2b988230aa548cab91521312e4f889ed116227ac23483c2988b3d2c2c88f4c9887128c23e4c418b32165c6d64c2b9b4616446d04bdd8fea01925c6c5fb01fe3ef259ece3303ce36f259cc6390a012c9e368819508d2132258cc00b164d2606234846112f925fe4c0845f12fd2a360a6809891b3236414482a110891cb6015872c91cf137426d88e68f3b1d043ce8f069483018c36186c100223f24546882a91b320cc14788d8924f249c2cb8a40924f249c71c4a8d864a426a529c46b075d29062c88e2c930f0a844264985806647724c1d13122ce0e0a4b0c01b19d1255e192807d2135254603c8272922305b40a9806704e5243683a84c891cf3fb406480ab0b11238e054882b0192186418f816b16091f066d28fe10f812146820805690870a3449747f583463f923e6c0330b59197632e8fee8e5b055c7bd4595802a0262166c2cd051e0a3442542cd925a0a8c422429f811e0da2111c223059a0a7c2ca824f1c2237d439687cd0fea14fc62047f5849e090c6e484dd00f208dc1378db703c624723e6c6ad071e277a396c24f10a1165611182cd128a1ab414f838f0d6a21442ca84ff0d2625c427f867b23ce381214fc29f09fe38441278945053e13fc2cac5971c59157e31c847c8a1b1034255429f8a1a093c4b686b50d5a1a4c286829f049e0b9c2cb85950e5a0c0480a839305f6061c2af89871306254423487f509911cb635a86ad0d261434396867b0f9920a62fd86208feb1f2c2fd8b188f9b093c35a86ad0d2625c2396c29f1c76083467b82091b8600c47bb81d9049e13a44ac82a30b590a7e1278945049e1ab42cb829f0abf19ec718450d8d6a1ab434982e709be13742748e111c2a381c3e682431b92186403c823704de36dc28681d9041a20a467380310abe28ec14b85ad803e1fd22afc2990ac228fa286c2431b92137403c823704de36dc35688430a1a0e4c83281a32212339c0f28841017e3832286c6ad10861434494829114a5143635688430486372426e8079046e09bc6db85871c0e2cf459c84e90ad6157c33b86751c16238c1488b8d113606341c187850efa1c8c3ec81490b5a14343968fa491c7243452081e519ce38341e38e0911bf010c81e48dd852e0a4c486484385320a6c2b082951086403448847cd90a225b214fc8e70f9a0a7c806896090a3165c70646798cf224e2423c84710960a7c419484785420a8c46f47f580ae3fec7fc47cd91ce0a8442842cd84461ab470987cd059a0e3c701837f13ad1f3627f8e38859b384c26f84dd0d6a1ab434982cd0f9a) (ReplayFast.packedGroup 6 0x21260f88d009023138c27285888247187427681228df303b40c9834b10221e043c2871b0e461be23b3c94f20ad048e2fd80ff06e61b1c0c487670dfa1f6489882cf024624b241cc0ff0bf620e219ec33d126d042617082df0212074a198c2b706622124199507782f6032283ac10d07f20b9466482aca0d7128c1b350458d6a1aec15b904505c92cf659e84529f870f9c7e15061856e415a82dc3f908a141562bc85489fe306940158ff0a0930ecc156504582e60cda820c46912d51d8e2348195095e17ec07f83710d9e13143e587c70e361dac8b587d902360b3c898865101d6006c159803100ae1c143b150078b1636c42c89006a03f00ac078500f8ab24432806c189098a1f2c3e4871b0e421be637c811a86370c6c1a2812721fd401e6d78ffb8a22150a498c931051a256a3f0c2fb0fe9160e2c187e0929f11ac4a74ff58d8e175430e4fd1821a3f441564ff18d861b0407c4fef834e44e27f0c1a50d5a3e3c802808308f2161c35d902f153217d27ebc96f08ce2592081c809020617448924fd18b9a0b927e7c46d129d3f360e38fc5021a3084172896705593f160e382129f8717442e7494f87f2042e228844d02160eca4a4c949129d2e7e07f8a1f0eda2e7c41449678b9a139a4b1c45f12cd200e17d90db038e200a2ffc96b07ae258a220c02700c5040e2ff81030d6a1aec3dc876b08813f0608e81ff0c41399e232819501da41d47a24b3d87f211f2311c62316791a5e7b884528c4707cc3114441888243ac1f382ab0b9d188e0ed8e668c3f188c34b861e956b2ad40fd8d3099333ef413f8f6698e332646384fbd931a3ed6140885e9f2f02dc0c24f6790ae0a5c4d244c1898220a2261cf67098535be2298d6f08993a1e03d82369d0b44bc8164e65a21a2dca681c48902e6115264cc24d1a052dce5b98c9897db03b4452468397da1a0a6eac67f0e4b1c940a24bed849a2fb22fec1010bf9340e742823f1c5d1a0e36386830c4507060e08d029b7f43448ac41c1927609f40e0911911ed340e0e0857d131d2fb6121910d1ba923b6476829104fa2692476c8ed04fe24225b9c23f049a3a1a4aec1f303b6340a496c65311d706f412f484b909638b40ed8e6490ab422c83b484b83e62fb2422c1ff03ca07c46df469d847e3432231c19508c6175434e8b728d07257434148399f2e187241ac4690da21322419c8eb106620d4148827d10a920d64258285108920ce4758833106a09fc41c48eb91d60a4c14e8287125923ae8ea8297050223aa473c0ed0baa239a7d8c10d05c93ebe7d7829304fa214a7d7c837050223a27d5c0ad21353e1645c80ed14053dfe44e80ed127d2e7e5cf890c9ef742748914f77838e08427b3cff10b651fa636a87e8944b11a44f64a1f81fe1b3c89191290b321c74406882881fb1b0c360899d144a161c0548859143e06141eb80fd22353a2e2338a689c0b067422e4dd186961f026b7c10708112ce659c81ff03e633ba6a5c0ff059d30c61a0907a967338b40f88d4a94831b443b6495d8fe6201a3b6c1950ed905060c481410235239e6b7823f1acd213e7d585dc8edb44c4234876c859b21e4166884f18622572471c85903092146012839c8cf300cc116c85123a107064f78e05045a070433c8ca712760a641808b39147107061168e051276070411f824d194e19e436186c10d5a3a2c0d1839311ce238c0548a41040e21640c2820700b602b46e88f7108f640b47a685991ea11c0e00e803300ae1c0c3998ade91c724ec0e0823f049a1374471910d1d09239e0d1820d11cd3a2e49d8e7f8532275a4ddcdad1275166e0468f6e845b3814173893b0532070433c86ad0d761b54116853f06020bfc6d18dad1d16084c027859b08ae119432185e91465166e84f80ff137508b670282e7038224ec65386790d861b04356859b045a068c1c98c0d01523a2c1098859030a03f473f804f0b0e1b5484f83d713c93a2e11f824d040e2902606c93b0506263a471c599221a3a2a116c1950daa0b9c14c84db0d76368c72184c91b5a1f2c2c3871b11c6084c415804f184244a407f8101146a08b450c459b9c0a070449d824d194e19e4291820d181a166a73fc46913e1166e0ca82990ad6368c2cd8e4388d228f2702c93b0532329c35687f513ad37de2fd82f10c41368e14c83d71b46161c518459b8daa166c2644def81c2061259cc1a50d5a2ce47c7422d840e0ab408682e501ca3e4c11685f49ba31ab40d183931ece3e3a6e6c47d07ee11ea6e3c9a718d225b26e1c10d05c531a6634893a9b7310cc5eb4da1804a06c266ec0f71983004c02f4c87871e3f940cf83669483084c1378e850b323a2a4c0c02523b5136628784d892ff0b0419948e3838e0c1a44bc98112fd1ef60c6834b10211dfe3de877e8cf3238c0e08679049a08fc6608c8703b607c444b8a4109ba136c886908b1c85321e48e86790506238c6608c8711d92ce63208b38998319e465a8cc119b9225e68688971a09337633c8cb5123919e64a288e1051219e44974a41811a1ab40d1839314821fd233cc8e30cf2321e35681a3072602343fa8a41181b068c47346798cf225b24c3c49d06d1255601081ae92a310dc07a46f982c20512092c1250df124ce3b582ce91c7238c4998945052621aa499c295130d238e47188fe91cb18442a548e392a2238246cc42104c5)) (q (ReplayFast.packedGroup 6 0xa042b5814504d60c66431885d10b6086c09382cf81fe040a135c6ad072605a42bd83730d6a410c431885b1fa6028c07f84890826219a0dec57b06ba24ec14081c10d5a15ac35d81bd11523f941c7816b06720b841718863105e217415581b50146086c093826b0ea20c620dec5770d6a0d5c19890568257034449d803b0f6e03f46e38a1120260d5c35687f505ce0d7413e83730ad61b4423488b911fe274c0a287e1140627142fd8123091e2832091c4af0cba3d12081c5fb06e6028c5908753101a1f6c13588290c3a196432d81bd09da213a068c9ed020600ec3db80fd0d5a048c2bd812b0fea42ac173833901a20d9c4f98463094a279a12fc93b0bde11f4744823f1c6d034607e87b7024615dc2bd857902561ab43fa82e7038215ac7b582cf11a60c3c23486d1032a12bc1b988b31156028c2fd80ff09ce16ac26287cb0f8e1dac40487d90dfa44c46a588290c3a194c06881bd09da097a167c6ad034615e42bb87e1079504ae49d82810d5a15ac1678c8705ce3ebc17d886d0da20654257828106e620bc42e885b10c6195c2fd80ff12ae028c3ed886502ce12440958866859f0a043568f6b105d048e6e3808f1171040e09e84690da224ec01d827d06e61edc07e81c10d5a040c0d187f507260b9c1b38145059e15dc2bd836f20ae16ac0918a0513fe272405180ff08261234507441382523d02091c6d108d204f41b3830f028a0ce40ca856b098a1f2c3e4876b0e42048c1e18413024216ca209c6b5221a104c19b45d3809e0472209c2ab1a9612344e04123832a1b4423484c50f9620243e384af137e27d42fd88290146048a1b7c57905ce11a436881950d6a1aec17d88f920ae131415b87cb20ea1ee440488fb08263f0c8a142cf827a1ab40d1839306ce0c3c19c87f505ce11a43688195095e0dcc2b58a1511fe1f84262900d138a1f2c3e380eb0bf603fc3b588090fb2187489882cf0ca2194c2e988ea820704f449d82810f6e03f40e086ad134e0dbc173883d071e3ebc1b3810320ad0dbe2bd84690da20654257893b050207042b5886d1f5e218c82b80a3098a16ac3e587c710121dbc8a3885d0206216c2fd81231051040e35686bb05f60adc7f2816b05c100ee07e899700760d7407e88a500761edc07e810306de0bc44c4436f81fa0dbc01d41038d5a040c3fa82e706df0514251899282c3355c1218d64820726642bc857b0aee1b440e086ad0d76226c17d89f71fca0e3c0b5835705c2259c429899113160f6404e836f024e41245bf8994807703f44cb80fd0076040c35681a307260ce43fa82e702c226ac25288a48797139c88688552089040e356803b03460e4c3fa837d0f6e03f44cc8103027a0ce417380b90f6e03f40e083670612076415487570ebe26bc18781890da211a44c4905701fe131480685ab0f9603ac159893282071ab40d183930fea0b9c3f08997031211a40a289930da215e409e81c10d7623a4262810320ae1f2c38d880920ea26542fc81011f8100ee3db80fd00760b9c17886ad071e3f940cf816b127607044d389890d76224a081d06106cd00ee3db80fd127620b401d89a7132e266c42984690da212bc2bd86ad0ad622947b589890bf626444c584c922d61f1a01dc82d127607044d389af1f5e076442984690da215ec0c4856b13122644262905707b202743e581030eda00ec1e5482d8d5a230c423893b0d5a20b40cf8fe511530bec7d7482d9276070435686bb115220b2461cdc7027a24ec0e086ad0d763ebc454c2fb1fca0e3c0b5889386ce4184170482d905a0a4c44948479152211c0cf82fb1fc9226e7d7893a828b1b440a24819893226aa11ac55904691ede07e8c0c82c3118c4cd414588d206540768f451cce1f240b08721028503f607e849d167903f646e857d1276070459e87b701fa243c24c8fe081fb2cf424c81c10afa24ec46e80fd167a1edc0a282911d163f8417b8929124a1be424f889a828b15f451d40fd828a127449d829911ba03f451c414592760a6446e80fd028a127c51c47b7927623742be8c4e828b24ec14c88dd01fa051424c89dc828b24ec14c88dd147a070449d80fd11ba0a646348145015215f43db88c3148e03b47fd8ff118551ede46e893b0532070440a80f50bde401c211c5d513b1051635a8a4d1182293c5228189069a119c07685d516ea206440d87b70e46108c0a283e7024204a42448a4a98d324ec14d829910be23764f8857d11ba27ba5cfc9c51172285450188398d8e20e246ec0fd11ba127c4f648dd81fa237424e89ec91bb23743568c690fea0b9c59e86cf137a27cc45888390932279a41cc18908ce03b42ea8838967b03f44f648dd8d5a31a43f088dd1275161659e845481fb27c407e857d13dd03f60e0893b01fa32d414c857d1ff6161417382f11eee28622c2c93b01fa368c14c8295194e02e412c8585173e28622c2c1c1127603f46d18cb5053215f47fd85810b0a161c35d8fc51f9a013c88d8101146903f66538469097e096435681a30fea0e4c1738df310063fb40278207143e03f26f9c6ad194e068c1c987f51be63fb2653c57d194d424e1218dc8a11f1ad435686929adb093411f8d6c973f065441a87cb101211a436a8b9ea1171aec4fb8fa9021a285c4b38454a0f7178c2734cff894611d24a7ccff03e236ea496c5110a8d13260cc83d90991) (ReplayFast.packedGroup 6 0x27c443a86b50d06414c2e8861f101a1f3c6d288688d071a0c4448dd1105d0ab644a803b055a1d5c12a88a89157065c14587db0bf62672454c53d0412415c24e88a8855b225432d869d007606a423e847b0eae09542bd85770a7a082428886bb060e0ab408680471156214a3abc8950076095c29e88b4855b0c1c08682ad12ce1d5a40cc9ef051e22944c4899b10722062492c3dd13dd243e543828f1365240634e88608cb700ec04b865a91ff06847c7476794661d9c51a41038af61aec08189aa91fb0a2c4c748eb899a238a32dc65b11d6133429e820900760c1c45a825711f612741b148fba08a415a475c65b099a226e14688eb051e226a475c28d169e26c2473c5fb06961f6a146c69d10ea0a3444248e3947a237614589b2918326dc1458a4c917730248cc428d851a215a45bc48d081610e209ecb1d027a119c533465b8d7622dc288803b0d5a22ec29e857b0216021c04a865b05f623741c9835311820ecc2c248c18026282482b83ff0275196e288820d0a7a15dc2bd8307021a196a45dc8b70076230417d8087012a22ec46ec6bb02d205ac1c4845104ae3f4c3dc48c384ae0e4c03c81690f71230645b869d007606a4043809511771aec36186c108c63dc434b8451075a0f3489b48b7841a197245ac3070d5a1b0c36086b50f4a1aec2ac80790476139c15b87b902e61d5a459c4a30be122be7f2816b05c522ae25188a88cbb00ec32c847b0d3a076411e865d10c11a0e4d7828b1105197632e80bf0d05207e2cc881e91530d8c822830691370a2c51d48958d3a224e4c789ef051e218243fc9f105ee275a431c6b50d76340a42ec5531559130e09384c28b0b3dc42c248538d861b0435d82e5030a211c62d484f916226f44f9883913cd211e36186c101ba37ba41ec13717b920b6170820705c9205607085f4900b3c943f3c5911e451f8605583d08fb71b4c63647c9824e42023dcc6b504aa0ccc11d47b7803a3bca0d5c01d1b1206aa32eccf11aa219746a240fd809203f23b7c3fb08a11d6e62285990b2e3d423abc20916091d4e4e386f48ea3119c2308a628477156411d47299ec6084a38dc1a51f1d1c5e27f8ffa8e0b14641d7469d812200ea34ac04d142d1a0e7158f4d1e72197627b89808cb71aec085845312ce285c0268b05041d1966893902c8ca7161423d465182d641da2c2c6bb0b0a415a2d9c0250ec915e6382875a898b062446044918fce2c74548448f94d20a344d544638d861ad436086ad0f4a3fec26e8588884713d42d643fd8d6a1aec2e783fd002d0f2e452836f8696266a07ec6c30d6a1b0435680fc857b01dc03a818485031b0c360826f04e2238a11ac6c30d8208d47438fba84bf038419082bc808f011c1d941bd8d3a33d2095c559046d046e03e818481fb411c0eb40d182d2433a01dc0d112761edc07e89df0076034409589f080771274068893b023609f43db88ff01a224ec07e8dad037a1ab40d1839302ba27c435681bd0fea0b9c3f0803b093203443db8b9e84430aec82b40d181a227c209ecb1d1505034606884a30279086e55e8e0d0482373a09ec93b023609fc10d80d10aee03f424e813d08fa399210dc21b01a3088449d811b04fe034412f84a5115d09ae234826a84bf088424c803a844303440de80fd04be00ec24f88bb22ae115c35687f5215608842bb833905ce24ec14085a30a461a0a140c5d51169097e49d811b04fe28fc068893b023609fc12f849f115d097e49d811b04fe15dc07e910d13b224ec08d827f027a175412f413d88d2119c52240d181a212640de80d101fa15dc886857b1276046c13e86ad027a42ac5eb8339050224043f0848b140a06241b980ed13fe283c4e484b5014604a407f87288503455c35687f5215608842bd893b04fa239c140833189162802140c6ad0ad60a0447c87e1137d0a0632a812909621b1c0c4837301fe17ec3ed8b2113e904f649d811b04fe278c49d811b04fe04f418c83690bde205407a84231b2d034649d811b04fe034418c828113ba24ec08d827f063211a449d827f078612344ed4319869a278a140c0d11276046c13f89dd127609fc4ec84690da205260c480ed1e8a1f243908148837b0a0407e82cf037a27c2167c93b059e3d9c49d4281863224ec07e82811ecd0c66140893b059f09fc7da428193e2086e24e803a837b00ec1ca82e70f6e03f449d81c10d5a15ac08d82811152269c2bd812310da218c42d86c7096a17ec24c886510723fd441788051ed645ac42e41238af215ec35d846708c221f43b3887e823703f44c741038ece26b201dc93b03821ab42b5803b06e609f4068867306ba04ac2bd81bd0fea404c173833906ae048c45b89fb11fa27440c484b501461f8410d8127138609ac07f8b210dfa1dd438b831d02361a54076810284d715e42bd86bb08ae119c55c810b14ce05161fc9056824703440de901306ae1ab43fa82e702560d7449d803b04fa09ac3f088b10ad615ec4e6821b08d21b440ca84af0ce60dcc0a28127059e26f42fd81230632123c4fc431981fe11a43688195095e040a167c9bf059e27d2135c895028a128c47c41bd927600ec1408869025615ec068835d0ce624ec01d828101fa15ac25781950da211a40de826b06ae20bc41e8145063109ae1ae893b050220bc356838f05ce06f423486d1032a12bc2bd86731276))) (q (q (ReplayFast.packedGroup 6 0xbc46a549ad8c1e3f424d1c6091531268600f8b60933b183c6e1499b8a423322200c1070801265e01187648a3739440ee8de88447146c111499588aa11ea4c8c1e11c89146628c84e693173ee41cb47eb8ac61ea43f54977801e004c031497392ee117c4b9491f9136106c20e8d809097212c48f498980fa0cac070813a92bb010c50b45898a2216224abcde304c63ad2499c8271b3210742078da69253379c76f81e11c9d047608e903f0701239e27e8bf090db13e4011842111cd166e436859b1db9247e6f18ed703c23932310c51b03a1130e261862090d33a6c78581ff1a5d21164228868921f242417b891e921b146c61145ff8bfe25b2480c90d1c06240467a490d921a24040ee8d04921b34cc0ef8e60920307d40f48dc08ff7347c0fc8dea89871fec26148fd921223841a3889891df01cc8d948eba1220d3a473d06707352116422895d198d238e27c8e3a835707c40d548dd9b0a363420a8d86918307d467c48bd869e424458b48bb882a3eca0e9c51b03a522e677484211afd22d60f090ba9157007c7d948a989f613f475f44198832108420b8f0888333bfc20c8ef88fb7077c3ed48a79cea091c77048a59dc610846bd489b9d7e3ae420f8d74912b00ac87a4869912a34744348ce0912b22547ff8db2912b07e40ef8e5090df34740fb8ce090db3b7420c84211d6d21a60fc81e119f121962d785dc8f3f1e7c1e0485f84fe23ba42dcd1f19c2091c68348479a36393c0ef8de6906b3b641238e7290533aec1318de89033194406880c908ba011a406cd2f1bfe077c72e47f3923e11a448d47db80621d9a3e4c26f02551db66b181131bfd1d9e00e8d8903611d8e01184211f651d5e01980311c9503062e680c08ea3008466b474189ea4002392cd3b1e5a384c78b871d803e2adc8488ade8da334241238ce48d03346c74d81131af51976340865c8d3b37a473b82471dc91a0e73682471bb90d066ef82471cdd0cf619e88bf12b20d0451446819eae39e41228dea898b064c262465d9cd63abc1238dda8cb71d3c2b9433d8cb60d1c19e465b913e0cec45e44c5832a1312329c75114d6116c53a45859472161451d46218dae0e1a30fceb9109e379a2f6c4530cb1174e066850a8b373e746bc458587ae28c22b5c469147113260c490ca89871b5c2ce44c18106166a24dc46911990f7623e83fb08f50f2e35a8135108e0cda1b9c7250d010dbe5748f99025d021622b8084851b128c872426b87b228c2092c8fd13ad048e05f9100817b0b4c10b40bb851e26ba042c6970cb1014602880850b45014601d809700a1014e34a821280a3014434e803b00a6226c1ad9015051a00ec1ad901510d1014e44d805113e2240402980bb072a0bec40c40bb80a20a32029c2e7072a0a32028c0850b46021434e812311360dbc17382fb0d5a00ec39f89f10da202142348051017e02f41ee8999138a22e41b980ff20e6104c501848d14190146028826b138901460cc88350f9620243b587c708d21b44257828f114a26241b880ff143e1db46a58829121a02ec028805316ca033437e81250e810dbe01d889b0d3a27c417d82e703b211a4356873f0da215ac417885b10d603fc50f8e670ec62194251886c855b1fcc33e426b8da23dec3b64145908e005a091c2170422009c2f6408593e205142bd853d1202021415683950a4609ac09184c105e226f2091c145055a02141ca869d0d76048a0a2c901055a02141ca8145051b265c1478a10828b240435682ad010a3f940c3803b071e0d4c19c873f028a1b44234828d13a61f2445c428d851e0f7445284c3131505164878900824727dc32986950cb9040e06c901e810b048c35d82ad010a27dc081412391760ab435d808513ee0a34081c53d0d7600ec82b8087012a3d52060c0e508110216288869d113614f404284570182051408181230af61aec81484670ecd048e22b88ea82070a2c08188dc818303040918886818309ac4434085810a12740608085113615ec4e385230d060dbc35a86ad032e0a2c3ed83390d26174430f880d0f9e36944d740c1810a226c291869d093a271c01d809710ea1d5c19c88a8810b030415689c7010a238c29185d28183271c04288e30076025c29183ca8127011c22a40858d3a217c356803b0d3a226c2bd80c113e215dc29e85110a461b0435d865b012602140d088ff093605740a7847904ae46dc3dc8f711fa6115402391168183226c2bd89c7055a148c34e803b0c421a0c2c280c106df28642648a3881830304145809706dd1a0e44d857b138e0ab434e88c1221616162c28f028c43271c34e803b012e1a0c4eb45d38322286451f85fb01fe1b1c31085d301f5040e81484670205196e0c9865b0246222443888e71061174e0da880d041e1c742e9484f89fa260234ac02700bd194e288853d0aee15ec845458588f6144429e857b0ca6083c7d3802718421612329c57b0d2a03f432941458af614f428886bb027a19640a2810a8cb70bdc178886e855b1a7401d86ad05ce196c44a82ad05f61cfc43088a7202a0d6c7ba846b109e27c241cc9e7116220e44f948a78af6115c29189f1098326f44f289ed0da20f6426042ad8076025c15644c98da220a4518880d0f9e13221e5c28b079622aa3edc7db0f8217ec4d0436f914e0dbc2fd89a11ba2268a1b7c36f0fb522a63e088688eaf) (ReplayFast.packedGroup 6 0x12cc17b8a48830308140c087a6840b122c102431b8a2a467a102c01903030604223417d870e05f430d4147800213fc2c78147189906061a282050926122c0c084ad000216f4206831b027a17ac23e84ff188e051c65c431b868a124c00086a102c6057c34d84af0c0a3f5424585d1092a0c6a1a2c20502f612bc35d83cd08a60d1423789ec868b1aec102817b079a1154229848b1b9908163a184470d6a08141a283d10886022c1a880010ba21a840b1815f0d3612bc249831b950a233418d8a2a868b122c223431b868a437c842429b89fe17aa102c001096212bc10287430d760a6c2e0845102d63e3c53c429b8af60004258858309fe0a3c0a3829b14f50a3e2068c53197210742078b1b209e32aa102c743040a0a3a14dc58f18990a3e000828f0b82160a102c00109fe08140a38c370b3a31320a3c14715be31fc5a5858f1401051e3cb878b0f421ea40a38b1716c5081600084ff190a0814661428f8d761d1c2284001888e122c25a84af14b6111c0008981095a1a6c257831b0f4e0fdc1ff8a670b061eac22583ab0cce139c1e98743135e060405586c511061984540828f0536124c54285d515061b9c51c89b313921df42ae874f0ae1198625684af0cc21b8c54285d515050c6e25984af0636281a3a3c17302f61f0c244431b888e0c6c3a386bb0d6a455422847478e8e05ec3a147478636111c22886b30e171d0c0ba84888cd7428c1c14447896227aa18dc70b096212bc53c870b063612bc2498a8486371c2c25984af140e00043d187470f461ecc335844701161e6c385800102be12bc35a8351119a28ac2c185cf055603b418d47b380021c2c3d187a708860ffc3d5c583079d1e9e25984af140d1e8e25a84af0e1627ea045c13901151e6e38584b1095e282c246870b095e299a385c48b00322604235846f093a12c4245870a8e8f0f3c3a18443075605d433384888cd7218c1e746678cce19ac27347218af61d0a388c0ab07a91c3625884af14f11c2e5328a7f0baa29f237dc00d172916762c7859c800712d42588002840b2f341028b688d4b1eac3cd459d896a12bc56f83df09a71ea43d0429b896212bc24a849f14f1000600084b5095e314c14d87a716420f7a1dec2511ef90a6e3cb8adf186d099e0ab8102840b12d425884af0b320f7c3d387ad0f2e1f941de84d315c5051e25a84af1571006625884b314dd000e3cd86f10f461e2c1df8003073500067e38001028e1e2c3cb801915ca2b7c56840198f1a1ea43c58797096a12bc00c8adf07c22d2c0b2c05511cd051e2748ff915ca2ac4012900a80332da453a80bf179900064c0829b09d212d42598001005a010c00c83970f161bc43cb83a5163900660008043005a0a6c25a84b30842105400c878b0de20e945a28b0718c9006658b8aed112a2d5a000c29b0002051c3c5900b0032017a0a3c00121fa0a6c25a84af028e2bb47d2878d0f520f7c2cb8b2c828f0a6c53a8a010b2e009458b87950e761bec3c887f10e2a1cf402784e90d4a058c0af816501861c34384870b0e8e1dac3a7872107de099c2ce856111ce2bdc210886d0bba051c26a85b101de26c400382f9038a08122cecb170f2a1cec3ff8af687df091c1a7429b809e13a4352815f02ca1a6c5b4802507de29d458b8a010f161e543cb873b0de232ac2ce871105362c6a388c4b5096200a406d801700d20efc642459d896a12cc0168043074a31ba14dc7ff053616743fc871101850fbe20a83ee800302e426f84b5096612bc3d9841b084210545358a7507c21e9c3d486f10f1a402c00083a5168a2bb45ab8afb16b929ae05c84e9096a12bc5b08a6b07351ece05c84e9169d0fbe1ce87b3096212cc2d783ee96c300945b44b4f896a12bc1f085bf072d2d260418016967b031c22e4b3182b23f8a590c59717692c1e0128b07073e1e2c3cb8b1d95be3172583c421112a2c1a4c0c98118b12b7e25a84b10aa60ef23d7c0570e0e1eba55ec1f716910fc625884b3019e0fc255cc58f07bd2a6606d8016952312d42578a5a94eb12d42578b1714d716fc1f0498197a62dbc27e84b5095e2c5c500878d0f520f8414d82a11301280625a84af1401293e2dd82b094971b841c7422589fa08920e1c5090f16476439e81c2948f17842f285828bef0de430386c485a317dc35d82d1036a09e2494c04d1251291629d853509cd28667ae81d6942b015443049298a420eca311c623125128461939104941f138426e8548941b27cc50189e6941313ec8ba4a058afa202a501c5d513e117162e485c50d89280658b85bf07bd011e81e8515008e01347c849ff8a2e07522dfc7ab0f1d16f62df85bd0d8927e6104905893ef199419b42698dc61fb2051c0a304d127d660a8c130309180e301860109cd278e37387f48c27178430949df8c0a114a4a3c4db09be042c6b7840900260eca28dc9470a3607dc0f58db293bb1e942a149db8dda1cfa4ecd0d704f2161c38249d3802e3cfc020827893a3076c0f78e5e87b727bc43083db13c927260cb8384923f138c2f848a589c6150a44dc91f114a226a4e2c9d7069227ca4c8c4e3008d251e74e89911bb124de49b8b31128d270e7af8ea687770eec05049c18dca3e3a4dfc5150a8d08b6019859109d607fc11649b78a2247824d9ca8514720d2c466490d8ab2243244ac15911291826304905a9363)) (q (ReplayFast.packedGroup 6 0x386c678801f1c6a1d9471345318ab6139a267c533099e14c22d9ccbb192a312463d824d0b2e16ca242c5c9090a102a548cf9b0ab6057a50fc7f12041282e01085b1141104760c9811c831f063c54b49b9831e282a4dbc2f1143d21de1be88768bd30d2c2f4449583b612520e1c1e9038508960128224850313fc4db4235850208d23dcc0790f7118063008a908edf11b43b7461b9372186a188c0b306210f3627e83cc957b13c455e46138c02184a508c079142100060008b0e964300045df4b1d800230f256ac00115a92c6e0008c96962b00045c24b078002302a57dc00116a12bde0008c9a95db000463a4ae580023232568c001193d2ae60008c608963000464940098962002254cc37117192a5e3658dbe943f11a450f4a958312421211ac55904691ee63dc900e9523138c7e7498384aa3d2a381c1f90e050bae17589828e1f119c6d98dd903d23382384c8351bc51a6605587428137065c384870f0e9e1e0c04d869905160e1a541c1df1a2529d60f48dbc905b27dc1af4815a126384a086c46d220d01de1bc810d0c1e20b422e8077102929be27e87da94d7145c105904a8ffb13e43fe493386660cbc413c55b221914be28484f103c214ba321c6bb0d5a190a3c3cd99104e24cc3c346698cd219b45224a4f821a183c4518a9c8ae30c042b84a1184aa284245dc5af1175292e3688d3288cf12542334a498c0e0b8a517c6e10fe9288e7348dd9048e3a7a17cc2f913e10fbe05483ee91eb37644278e968cff1954366867e91d7406c1cc48a796e6229c6f3461789fa368216fc60705bd01b6036861690ef23d447544138d96104a0d7c01d09ee21dc0d74a0b8d964202503c6e7071d2176126885c940313d47fc48499952076c42449c98d661aa432346ff89b21bfc58b47879b56105c7a7451b8f0e146a499c45712650d561aa89c893f70b6c0ea49d5833e44e21adc35b202927462bd83ce93933d8483249b385fa181c170816b1fcd0cfe26d84e30a6a0cfa4d7c60705be418c08449819eda43b2495c6eb061923d61a5918891d727548c448e9a1da285c13c45bf8b7e0f8a41fc28910ad1e6e1eb89128f0f1e1c41f879a91c7010c22048dd834a270246bc2bd1f2d20de47a8837051623a2460c4dd2399218e508838b0d89213637288fe9037041c3d048078b8210223b7c6050edd20162f085e509cd112e373844a8fff36443ff8d8f0836365a3ffc41d083e3c623fccf5f10091f0e3e18da9083636c23e1c41d08423d4a3d9c23704661eae2ad83328f4f1bcc4a947a3a0d217723d0c60508a11e7e27785090e251e6e3c38db503ce38023c3c1f313a11df62be80508e9701e412b429591ce2c5c14a88ea8e8f07bc84c472b83de239a386cf931f511c2e05482788dbf02ac39046a391c20154426469b8c1e3ec233ecb99156d15a627184df0a85018e020820b00c50fbe0e38278862315ec1d683d4855f096c65b837706f20abc65e8311232a2faa188cb5b06221d2c398869b07de2e92188cb5b00de056434d8ba5048e13d401281b30e6a3edc2b482470ce619f46148311204631e2350c2c916451a6e63c8553039e257c5ad823d178a076c5568597192119f61bb837506c50abe157840d08422c5420a8ca101b6462a157c2af174a257c11e826316b50abe1578b5a8ccf12ec860466189c6137c2a442c58b8e0b12325c6e90b4918c60148a988c3b0dc407f872a8c37073c55781e5165517a636681290e5d168618682e28b3b1bac1c7457186b6292a257c6eb0fe9046e119807b023512560ee81df1a21119e4608e4488970bf4303864a8833106446e444781a6293a102c28504090fde29c853f09cd0f3627788e287572954506903a870b138426e8542820b0de40828def06a3181c17043458d6a0cca19fd0570b41096e5d981cf04b62cfc0ed823d18a230d42a98c3b1559096e4af8c5117662e7412d824306f624aa12dc1cf04b62e72174c6e30b490a3e31a907c840b0ba40db8e44830310f47834019897612f400c417d8f3e2c5a0b1c6050899057e2f4907a828f063c84040198a2a0eba000c001096a12c452c848b0031050e31a847c80332a44000c001003213fc2d1828f003208140c084af150200040be85d10d42058c0af869b0d160d440a38a85092a32e433e8c53119a206c20e8723028500660c0817d00320004345848d0be50ab637186dd0bd50a3e0c080010c621a2c80e4205891605f60c084b1040a05f438686ed05ee28da10fc1a3071905f625884af14f212c42598a6f03021ba42588a7b03021bb436f82050c22006400085d10d4612c434d821f08ae11ac30e85eb101e13fc3c38a3702be1a6c0be83870b32330a10fc1810dda081400c84b1146e05f4147849914c905f600085d10d46057c34d858f0b2e05f2102c70d03021b942588a7c803306041c286df0dca000400c85d10b860d143768457040a11ac2f742058d4612c40af869b09662a5c5248a95067e081410f4019868a0ab400c433f896212cc19c834b067e235c7b08a2e855b06041c286df0dd21b941a280010b82137c2718f9f0a86126400085d10d461a84258869b14ca29f453d8a7f14460bc4233861d1966201c2c782ac870b1c341a2c0010b82060435686a90e150cc6850838483030d141988181095e0d462468a66868b1c34198c499030212c419842058962) (ReplayFast.packedGroup 6 0x6ac27c802308420e743c887f10f161d7c3ca80070a4605942d880cd07da1d8c2ee87d506e21b1c0dc8009153e03ea01bc1ab09f2008c210839d0f221fc43ca87150f161d7c01b85b1019a1f4415985dd0312153201bc039035613e40118421073a1e3c7db800702ca07645a78553006e158c436858b11c900161e08005074d00de01c81ab09f2008c210839d0cf622ec0ae88bb006e1e343d487950e7606ac596834f04aa09342b084bd0032001c46f817f169e009c0338bbb01722bf201cc1ab09f2008c210839d0f221fc43ca87150f161ec4003852302ca006402785af1f46219450f85fd0ec6062433b8902806f2e5c5d14007880a05f4050816516462a8c0bf81ab00460284871878d0f521e443f8878b0f2e1bc4277841102ca0ee41dd8315078e2dc41d38b5b000a001c01c80370ada1d8c2ee83bf01de149c20983de82fb05fc0d580230142438c3c686f30f161e5c378841102ca07dc57181e107720eec18a83c7074e00140038039006e05f41df80ef09ae062409481ab0046028487187910fe2006402784ad17aa2a942b68718880b2d34050817f0356008c871878d0de610445718bbc82cb06ac0118165080a438c050440582ca10140d5802307321e247d2840d082e0e8454b8b70874332fc5d48ca282cb05941d0861108ee1e34379840502fe06ac050841109de14b42cc8b2e87431e3437981ab074202842089032874305941d084778f161bc42028b7117522d6423b8b7f16bd11de25e801911be2d1c25b84bb1d0a06041058b24874305942028b710c6a18dc5af8117166d0596294840508ee12040d584f90f1600645ad8b6b16ae0e84105816516490e862028b5b035613e43c584bb097a244c48b83a10fa914a6202878d0de611dc24081ab09f205fc05087d7165d12065a3840591ce06aa0bfc40502fe120464a44738356108401180e9096e12e41f38fa310ca10e45bc440582fe11cc2028c9488e7184435784b709761af4294864708ea10342198425162206ac01185930ec616bc60884730e8e2d6a2c9c1ab183a11cc3a38b708a53164c1738611035612dc25d84750c82103421980a1037e10442778023073a1e34379852902fe006402784b7097627a43f489ec8b2705fc64a447796aa00621f0cb950355070e020820b210d06ae00c8b55186612f44f28c3f078e30e20b8c4e309be151a0b2c50f0fa900660b88165003206ac0b88acb11ce05920d5c1ef158105c60d5801902ca07d447381c3086605c20e1cb1f035700640b281f502fe2b1a09cc5af027105c60898b0282cb0064559816502322d7a0b2cab30032044c2408611156627d40b280a10c6a2dc45a08b5b082a22aa0b2cab3003208042088523168219f40e1861516e101c649c87c11285006600c8ad715ba00640b88b510142104461f8b53004a07e484c90bb081a2e6a00cc01915a62d3461c88e703e22ef200cc6c10d5e12dc25e8be30032169c8b24019803201c45658b41186600cc5db80bf0356093462a4071803201c45598acf09fa00941e3839b11ce1e543c6873b0f520d3c5608147852a0a4c1f1407182e22b745f18071017e059459740718c8200642918457096e12ec25e8071168e0f1c445888d112217e43bb40718c8212dc25d88e703e22f3c0a3847700e1051e47381f100322eea038ca010f2a1cec1a782510f1a1ea42a98457097a0f1c0be83e307c201c42c98561209a051c25188d495fb0f1c1f14add82fe2d7c56e8ac703e22f1a563c8e7189116ee2dd82b293fb137c2a249f596b210b457748bb984e2c2c5ec449188be28d2239c4bb09722f545d285b10b5e27f20bfc4b7097605e64f4845f13d905c60b8817f08e6060c0bc8491161e27d2248c4b7097611d42188b7288e72cdc563818302fe12dc25d817102f22bf424889f5086611cc57e842d182200743088b010c6a307445d8bfe96030074050841103f242ea248c42d18222cdc35784b709761af422b8bb30922191c5808bfb17fe103c131825118312ece21b8b73983a12dc25d8b73084a10cc23d8c1115fa18442d7876317fd2dce0c1817f0d5e12dc25d817102f21af43238b72929b16bc4a68762974b2edc7d98bd4973f23dc4eb829d10c12e5e5858b9688ef129423b447f8082082423f4b9d96162fe25ccc01504711c9e00587268a4b2d6421e852481ef10cc07b4b9589e2078484b4b8d859226f25c2cfa50f161d7c2d88c1f09f23e943c882f122e12dfe31a848096eb14541db4b738cb227d25b7c24d03e206ba5b4cffd18cd2d8e263801691d7145c2a340ef804623ac0774b61896e12ec32c4a71887a29c25aec1db1775175e27d85d696a312dc25d8b5096b716bc2d88b2d965a2d625abc55316992d46320847a969f12ec25c8be11ffa31da5a5c4bb09722fd47fe8cac967f09440d687370e6a1fc47db85dd09ae3df2596cb0b166527f64fe8bac94ef117c53b4b2383ce07845974b0f822a045c5634ab797c22f941e38bde838702841dd81c3156d22d601088b4952f18d482649fd9ffa2f0a4bec99b15391e8e12a815300cd17f6067841707e504e627e8025082a1e8a045c1390cde0ccc7e9808a88c311842fe497389fe17ca22cc9e913da11644f3445b92e6119422d897c8097012c4fe47bd8166005a3bfc12920321dfc3de4765849a213a2f8c4ff085e170431b85f08a67))))) (q (q (q (ReplayFast.packedGroup 6 0x33d2360c0c7018a27043a184b71c5d1af610f8217018e03142fa89270d6f041464746af847a20cc2ce84488c2b1854125824f1c05036606c80168cfb18540f781e303f607f46db8ce70386384230acdf5049a3bd22fec4f51316159a2fcc659114d17de29c815f06ee20f43368007066917ae42189448bbb26744e34231856a08c400b45d7944a27c22e6cf7108a9171e4f184af0a95144e7b782e30a26171635586bb0b4916f609d80ee8b67037408745138a2600fc02f451394920b8c2898542853b0a1c14e898c86830d0476345a9810617d22d3c18500bd164e2cb885c80db057c036454d846e1534507456d8aee16922a6c2370256138417485468a633a6c6ff81db1cb914b66fd8e9903b6396a294c91708be246a292c1e303de36ea28ecc710e110a1642b8875050a20ea0dfc1bf0581135e41d83d9122509ae135887489ab222453083d9150912f61bb866901f512ee49d827d91ee09f44c744b986ea1bac13044b793de27941eb89ec895b04dc78044818af624b223fc19d037111de48e883b12361c443cd447382521b241a691030ef6406221fc049008a03ba21ec0e50b9a0b2a158c42100422aa43c887f10f161d7c06685b10bae466c158442d83f24262208c023073a1e2c3af8411058e0b4c2238eea8827108484c441194d63cb460b85031e2e008c7928e13133e3aba202c4210fa2406c554414b829603ba1f6c029028d0f864cd91a305fe3ea216cc37505b60b641d383df80fa03ba025c0c7018a012c07743c186ea26cc14a81bf0a610efe35d851d0d320eca1dcc3b907770eec08c81151ab50eee6728117199d0ee63b68cf080c322942f54005800a01821d4c00511ad0e9e0028862874700147c6411b800a046a162c005058904160028104874300144ee42bd800a0af218ac0050b890ace00285bc8557001450c4295800a17da07cc00501f1098600287a4837f00142e341b9800a445a0d5c0051fb5063e0029120830b00147e44183800a411a0c0c005200505fe002900882fb00147cd4165800a3f620a3c0050b51035600280d481f7001436240ef800a0612050c2e7139e2ad4437406d8c06191a025c005029616a201bc3d3222500661e380330f5e0f8a004c00500960eca003c0050ab22a42002c005000e05fc0d58019097a002446f806d161a2c241e380a111ce2c5c3ca878d0e761ea401b834e8143001c577406d881a45b2004c40d096e12ec0368475001101b625c84b7000e06fc0ac84ab0356028435b86af11ce07841dd8bd70d25002600381ab13ea103c5af4005800a028400481ab07c242640ec83a9003200e60138aea800b12f400c88df001200e421681ab004a009c360909922761e2c3af800518ce03bc5c0804114d6070c163844700da2f7a077c4bd0032237c5ae4005801206ac012913b0f161d7c3789099007210b40028c7701de2e0c0ee8181180e2d4463d40ef885a31dc00c80270d82010453581c3058e111c5f0806d81b22d8a002c0090356009489d878b0de2098c0bf8483000a1d645c7400582fe06ac004802522761e2c3cb86f1078e00143c687a90ebe098c11e803900321b040c181c31f02006453582c700820564013817f035601e403380170172032c06c83e305620a545d64039835613f4003817f003212f40df8b0d11be2c2484b826310a20f1c3c687a9006f051c57c40098356002427a8b6a8013001c0bf81ab001202840df8411085a2d341cb878b0f221bc43cb87f1006e0ee41dd83c716e20e8c00285db0a4a18445474037835605fc1cb878b0de22d3400c848316f9002625e801911be009c003817f03561b040048a6b03860b1c5a38b4d15de27d41cb83c70f161d7c3cb844711de2ccc59480d900f2274a004c4bd0032237c5928b4702fe06ac5a683971f96120a003c037019e06ac20b8009097a006400388df004605fc25b84bb097200e46448aab18e60f1c0b2839901de1e2c52c8a5714aa296c21f84a300da104c5304039807206ac01b8417097a006400388df00460e643c586f10f6203ec63d8c5f022e06041fa8c07170611fc5f040fb897a006400388df01f6045c0b28c030c6e2d820b2c1ab006e105c01183990f161ec43cb86f102fe10f41e380050bf903ee0d58037082e00e45e385b316bd00e65bf8006806f002425e8019000e237c0d5802302fe00dc805878b0de21e5c01c8ba918ce31dc1e38483000a2e1c0b28a6b15362fa416983a1022e304201cc1ab004600dc805878b0012322465880fb173900de0048037001206ac01c8cb116162fe407d878b162e2dc207dc0cd02fe002425e8019000e237c63983c70de21d7c3cb8483000a2e4407d82b0807312f400c800711be05fc5d48c67078e05f43c586f10f2e001401c816517d1001626b84d5000905f65d481ab162e2d620b2c0cd097a006400388df18ce05fc378875f09060ac45c380fb858e29aa01bcccd175231da004c009035613e40118421073a1e443f887950e2a174425b84bb129a11ca004c037169606ac27c802308420e743c887f10f2a1c543c5875f000e148c0b28019009e12dc25d84b90b6203343fe83ed0fa20acc3b185dd06e209840c486c70012240c54f818f152500e61558b4a806f06ac27c802308420e743c58797097a006400388df007200dc2aa80fb02fe12ec25c8b4f11de2adc1e38b6881f7) (q (ReplayFast.packedGroup 6 0x71c104838d071e40d40b486a90dce02642a1800f09ba137c4bf86188247043402e8927036a006411e8c41122222140e38217202a0c0451382e715022a1c52080ff033211a40919130821b00647f68c05021a092c02e8019198a071c10481651c2638346fa8597191d05966628209038e08f4127824304fe0cf47018299045e059429f89e0821b092c00c826d0192061c6028fed200a194402e8927036a331454082431476233c0e382170db2289c173838305d603fc3c08785150e399c3b5872314d2453416885b714e6043453d429187d602fc43d427f84fe0c6445f427f86920d1c469424b80ba185440a422d803608b2121c8cf068e28ea10dc889069221d20d5c6a507c5017600c824b049a086c02e81ab1cc6076c12141458d6a009c0638059107a051419942439e2e398c87680b904b213f41218c631a7506ae00c805d049a092c11f8e831e2e06ac8a08d3b09fa09bc05480b90e8609fa0d5c4fd04de02a403c837b004e010406389d30356063c6ca8f270482105c0f784111de9017610d824d0496006402e8f251e2e398c0ed90ed04b213f41218d3b006202fc2d6424391be1bfc78f405d80ba45044738f1680bb009c105805c84370934125801904b208f479681f3043643b47318243015209e401d861105221cf43ef852e85232d9426c8d3b12ba3c7a121c019043643b4125824d047a3c942d180528437086c126824b047e3a0c121801884ff16b449480331e3d090e392826f04da3cb40f9807906f6009c02089d3018e06ac0c78d951e4e3c5c120c4172131086e2d18019049609347968f251e2e16640da81f3049a092c11f8e8304b2009458b821b0f2a1e34283875d0de63c7c26782411a7602fc42082a9038e0bac439424180f208f488488e3040e40d448841d785220a4c43a41bf92120a5c41d416586f609bc28b8164833f02c434a41658a86180c0bf4053a2ca40544884019847a09fc0eb801906ea42ac85e86eb217e05a4029900f221a01e4119806702ca24cc00782d7037d014e029861500a6205200cc01900a609fc11e82430482093c6e98b67201e44342ad81811c3e138426e8549041a33d44fc8dc1006207642728cf5033e38ba121c053003209fc11e8b3b1c26090c6e4900f221a138426e855b030215244fc81d9041a36dc6738031193202e42118e0683af0064029827f047a0b2c120824f1ba62d9c0eb42cb80a6006413f823d1676384c1218dc903af403c88684e109ba156c0c08542833f02fc00f80570b5a1c1c27c87951c7a0e64206918e8033014c11e81d70482093c6e9910d09ca38a471c819f19ea07fc03c823304fe168c49382cd1c5e0344499891d0032084a0ebc5b304fe014c0cf8e130486372411e900f214e075c0d1910d09c22cec40c867c833f014c11e82cb0482093c6e98b67201e443403c82331c5213842d990a7033e1a644938e2f18422f6c71142cb80a608f459d8e111c2616441218dc9201e443403c823309c216cc853819f0d32383461083eb14b9067e013823d2212067c09885a683af08f488684e509c201e4119844904260bec0eb800b0026019c1658354803302e4169837f1ed2388c6b2801b00310b3602989270b4609fc11e82cd0892084c18082fb0076468c33e824f19ea38bc71180bf1c520f3c447467d80a638446738e131c1a382405f822d0ec2382a30ac2410d790fae70583c71c11086e277871280a709fc11e824b047e0934029821b1d0630b4807910d09c213742ad818113f2152473181d9041a092c1268d3b0062007405c80570e0e1e5458b8f168437014c126823f049609fc11e8e83185a403c886807909c213742ad8233030215242a18c9905f642f437590bf02d2019c499800f037d014e125824d0b66405402990ab1e4a068c1c986ad0d3212da029c5b3202a0934125827f047a0fac18082fb0076429c10d80791e4a459488983cf0166468c029421b8b6608f413f83eb060200ec853823f0496086c7408599134d16ce2d18dac87d7168c224437f85a6468a178c0310a120faa13fc61506fe083c11e86c1201e16cc1788e0b0d5e087c7068699125209fc7044615847a1b0417885b31c161abc10f867d0c2a403c8868079018e0314709869909c2383461085971c120f1c38486c50bea456c35b45b38d5e087c36082f1049a16cc476820f047a3c848078f250d3224a478f827f878e26a413f8a308b670934357821f047a1b04178867d0c2a257c807910d00f2031c06287191e421a64270855b04663c946108f1f078e1c2402c82110d8a17d441e83a3020a063c49980ef103616ca357c6c1047a1abc38a8217041e145c88684dd193216741c786e70a851c5611e871519311c6601380410d8d1c5681a8fa722111c2642f890a8d8f443403c84e10d8e08ca360c2f1102a0bc411f824d1d050bc6120824b05e21af61278dd285e30bc41bfc6af043e23b2178c23d00f208cc886855b09c2403c30a824b049e1af4360821f0d8a083c67a82f10056044c6b242f1849e092c714837f047a1b1c05381cd009a0f547118e2f078e290c1788a1a8d8f005c0eb8135056a24ca362c079046644340138059107a24cc11889c68d831b0430a837f1f791b0611e8079049e092c30a903521ba44246b2811319e91af68ad86bd140e21e235ed15b049e092c5b386150d7a0e8c71a86c10232) (ReplayFast.packedGroup 6 0x314063805b003242ac002823d0cba00ec4af8079230a1b148ab8e9b0922196200cc019033315042d140198b46066429e8019047a023404781d506ce0da40d1880b044203220eac49d0946075211ac0050d05075609e847d114d06660cc85a28383379c4738eb8837b37644738e9683330834257801920fe070c06280c7047a0664325815d079616a20ccc161095e17741f54161800a288a087c0231ab101762b58a4c8033006482e805d0412168a02ec01920ba08f4257805d0fda3014224405d8416168a00cc23d0032403c40540198b4608f48c2831f201e006410682090ca216943558b04803300642d14053818e0ee200cc005047a257c8078079230a192c18f801900b6082c06380c5007617d424882dd0cb2271c74d4019a30a0c7c192895f041e006435586dd06d219440ce82e1049900ee02d895f201e01e48c280c7018a192c248847a8033403c2d240058076014c14b8019047a136413e837b03321904396810f114e058402e8389000a04540de410f847a006402982970c8218ac31b837b00f228440c081c10afa1604817826f04e2205c30c898322920e2417e831f06ae002c007823505a2173c266810f07fe12aa0ccc27d06f6136411e82970076014c00c81d50dce3f941e082770a5615740cc823f0c5228442df80fa84ef00ec00c84d904fa07543738fe502da0dec0088079015a141c13b82671365066601d8053003209f41bd823d0a5615740cc43c182da1b9c29d85350afa40c47c883c10f46002c4ff41d584fa0dec26c823d052e00ec02980190f9a15f403284c70a5606640ea823e8abb1fdc00244d984fa0a5c01d854b140a017601d805300b909f601d827c85070c7c15f84e50c3100ee0298c810076281400c815d09b100ee11e82970a8200ec40582828977157427343a7849a083a141c0531931093e1fd844e80a708f400c8297049e0a0c25d85f900a60e9c2df837b210628440c043a78076131c054837b00760c2413c908305b60e9a2fcc4bb06f60a0c14b857d003241fc5088181049e16ce502830c897708f412784ba85070a5c029824f0b8d014e14180a906f6093c11e8297003216cc0ce807f029a0224029827920ba16fa029c517087e014a2d9c283049e08f400c85b3198916fe0e0892c8b6711243f645a7a21a13742a64507888208fa141c8ed049f00641418157005608f4127914b0076068c1ba850701ea051c24c817b0156202c00c8157203e036c3938297047a0e1481e910d07d63f8c227450783460dd405481468773031406a85f48507023c2d98507047a093c8a5803b052e0ee4104870b09320a0c2d3816085073e141418bed132516de27c84fd0e8238f22d9c24f22960ee414b823d0076082438585070b6608340d1837501a21944638845d096d16ce11e82970b4f0e148864507849e08f48a5803b10150ee612783b9047a0a5c401914b00761c2c5358fec8773093c0d18aff1b95093628b82aa83ab28441d14199877209340cc81d487970d7c80783ca847f06f4283823e88e7158423945998d761ab4323452f8c6201bc0c7450782260582127c24f011e136611e82970a8200ec00c84490b490a4e149811a844308848a844cf81063dc2248c83d1ee203ba1aac66f19e508fe1aa8e7d047e380a1aac24d18ad00160138a8d00090cde1aa8294826b04d407780dd066d0a5e2d1829688931b741b444118e1a3e7a14bc2971b950fae23d85f887bb1a241c1438d91460214453438383060aaa0dec1bd049a320a154c68905510cce8d0816d1d0e1384155429786660a5c1c1857d20fe429c02e4383852e38521aac6b306460b82199c333052e0dec00c823d00f21fdc013844115d621640c242d987120b62199c38306aa0e3413890a706650e361c6829707063e44620438d86aa0a5c13790a718820e0e7f683558b460a5c6624333852e310218cc57d06f61b8c30180fa852f168c14b42ed8cce183427342eb89ca08e2168c5cf031e0fe408741998332336408b8d50859b063c20342a98d1e03ea14bc297190105866b68160852f0aa4027823d049e200c8a5803b0e16072c60b8395052d0b2e3e18f4285533fb412742998c4e18cc07d429793e227bc4de89b713d90a4e19280ee8523124451c424f9cfe27ba125c81f1481090e316863f01f508be41e833484370f744ca41d7817e108a0eacd8b1a66045478641bf80f21eca0cfc51f13f5066608c81131b51048e2cb87e6821b1b6c349405d83ae06fa029c1d5025a3dbc0774019849601e400c823d0436014c02e90ed021a442424f9165033e3e42086c01900ba014c1258079047a02a4063905d1f5609e435681450726331202ec05300ba168c031c20b00710176029802700ba27bc031892680a7086c02e8019021a43b409180530afa168c2d28a05008e1b740cc829119cd014e00c90ed047a014a10dc05d17dd048e00c810d21da08f4054905d01a240147f68c051f5609e435686b5038240bc19985c30d26017413f84b71c190436125805d003209bc08685a30b4a09a450286dd0246075c0cc8ce71c1a02fc44388751076071c104887105da37d20ccc24f19ea38bc05f821a82470064602824b0172043413785a50dba28142c5805d04fe339c7098e0d0246381c0b2c4f50b7e3fe2091c05d078a24a41f5410d821a048c28b823d0032092c03c8c411222))) (q (q (ReplayFast.packedGroup 6 0x94a153c005054d0c8e2e58322844b00141124107820e1dba0c1c1b5030506e6002893a833300140cc8eaa82ab46140aa81b88bf3379c45e8eb88a63103c20e8d86853b14c42924205935628cc1028a20850b0a7414245ed90ee17b22eac0ed0baa3752170cf6f05c10d561aa83628bdb45a451f45dd8dde1e2c1ce45bf9a5a07c46fd45ab83e63c122d3c4570bd9160607080ee8ad71b34335455d9e52383c69c87031e39155e8d182128a9b3dc422844bba0ae12ea296c05b0bea3dc40c784548a5722c44eb834b13e5006604880188a4b3bec4278dfe8a3340f446f908c85db0bb407d433f8dc60cfa020c1b5039e0104068843e8a0f119c6ec8ce503ca36d226ccddb1506391a24ac57d0c41119e233849503e207bc67d432386460afa17ac52d0a4a0bd2269c849108d131e70782631e2511fe6ed82631d450d861b4847f06c112be72286411c9d12ae24e8c428033006449d44919a5e07c46ff448586d23a521c3c96508ca25aa0c6c18d070d120e159918e889325c41a5889e87ff258c4b541dd905a0da2096c1cf025a07a40ee8aae87c71e1c49f43cb8b86415a096c1cf1586077c59a4049825a01221e3d04112dd0f160fa81dd1a01060e0e7818287831be44b243b992b2066c4b5438d92e2256444f85e912d10dde4be869a86530adc181432586f23dbc00b80ef01c20b92099c32906ca04cc33840a1814234c2127c107049d0c161928101122d0bd66f18e4d03ba3a62178cec31daa393c73a80731d950ba61bb80ee8493209468a40198032168a016c02d19e903e601580f8805b00b4686424581aa063c21c4235800a42246d9403989e200e2101ca4f08f504c60988cdf0492339a098c24704a2342a01dc27f026200ea01cc01d007107b60f682f0809312b41b2403983f219e200cc005047a00e430885350a7609a400c804905d21b0c2bb857b201e285c382895d1bd61974009881901a214640d1819d0b5618041af8f5b204a08d46ac87631bd9012600c803904d208f4002858b01720ba48078ddf1bc237140d5851c805b091469d401980921b7c46f803904d200644cd802d000a02e410142e985d200e2051cd471aaa10546a64049805a012405180050b1602e47638e7903563b3a051c03904d214ec11e801900f21532024c02d000a3b62016c03904d2006405c80490dc63e5481e8011005a237c4cd8247047a00142d38d071c7e077c2118e6c8093091c27b80390a6a1b8c11e8019000a162c05c85a504d2403c1a0851d0cba39c42a983c7011e01241828e3f0ce6028c1b442039d7a0f2c68f41ab878e0f8c26988ee82cb001441a408988d21dda024c483078e06aa01cc005078237ac00c803920fe022428b80a300920a5a051c1a310a901261dc803920fe00640449087005a416427481b50782148c002858b0172012417382f502ca108c7fc82030f1a1d143a487a90e9e1e0c1f280a31fba269217ad07f0386001467040498772022401c907f0032421c02480110016266c56d905909d2070c1e0858b01720bd47fc878d0f520f9425f85c507190bd667586d119da0f1c518891305ea297a044c3c1000a02246f540738aae01ca182c7eb07c502261e08035077200e40028b891b8a36cc2aa80891016068c25c857b1bc201cc1a088df103101ce03983c72362120a044c0190072171418286510b4202221e0c3c1007241fc00c908700920044005899b0a2e21542e281a507190f061e083c5007202e40028297079729bc72943c1807241fc1e081c304f90f0601c827d060a001400c8661101600e432e80c5018e009c88e83c11ede214a1e0c6eb0fea006418443058b8a006401383c1060a44747b785a0860b006418243c1804e00e400c81610782204c2d286bb1b350f161dc803920fe00642c58247078a0f2c1ff899b000a02e414b834102ca0f1c73843ff8b1600e483f83b9078a0f2c05c8247000a38fc14b83eb8062077c21143cb807209f21e2c247000a02e40e18e3f052e0094805878b0f1a1bc43d483e507c612fc1e288df06823c1c21d83ea8773147401cc019141e08f488683b90fda1b74502801920ba00e4602827f047a00141b48eae87730064507823d221a41741e587ed0dba281401c8c0504fe00142c580b907720ffc02383c502ca0da475143ff8032283c11e910d20ba01e401c87ed0ca21aac857808d010a228c00c8a0f047a443482e87ed0dba281401c8c0504fe00141b48eaa87730064507823d221a417401c8c050fda1b74502836907710f2e3f686dd140a006482e8039180a09fc11e800506d23a9a14bc005052d0f0600c907f0386009c3558d9b01110ee60028ce11a3e0944689433b8b6238c2192c11d12110b4674a8dd904a23a7a14bc2351d7909f6002885a84ef379c68d8edf0e063b0a126c00517262f2c1238b2a847f121421c408990260c2c0b0403b807628fc1a18a2880770d2419d8a2c8033168c044820920ba00ec00c90ab03b2001411e865d201e169436e89c50172391c7578d130062108c75141cd800a0752044c03b042e083c00c90ab03b2001411e865d00f21f242d286dd03aa08fc0e681c70d8e022413f423f800a075411e865d00f21f242d286dd215609fc06881b5039e0674602824c83333b841288de68077066401d42218a1222d201dc03b0b4507566ed88e71d4500ee105905d041a) (ReplayFast.packedGroup 6 0xbe6387850708ce294217ac26109cd05fe0bf880c84f7161c05a827a85df426467041198232045c66842d189fe15120bec5590ab605f2166cf8708a50a4e094837283d3177c26885d882ff0f141494179887e421a0b1c62f0c4a05fc1598972825b24ec09682c3025a0b3409682c3025a175c168412d825a1af437382210896181c32388f70ba2058c09686bd06ea07a411089ed05de065432786850cd227cc4e683432021058e09686bd0dce058c4e48599052a08820b1c12d044205e44f681631f3d04b60968fac847f0064430412d91ee001409686490a4605e44f68605032a191c37386e30db6275c4e289ef13e61584261869f0ad504b609680a082c7119421589e6825b0014096801902c508067cf8f6d089a113c28f8f8682c741b4430412d9f5a18bc27f81710a8e145c47b812d05ea098410085151bf20eec0b191cb047e29c46fe41638a2a13fc0b1842f15ce17cc24b80f4847f119422f8a7314c615842f38a7684030804123825103be39045088e56840308fc5088a4a83d307a41e281f503ee0be46a741e999e208040f48e331b7a0be627f88ea85eb13fc2a3851712010bbe27f817d079626ca168c6f510d2416440642cd8fe63eb447042c385f223da149ca7519e10a460548e86847f339469482511a6508864de82ef11ed080e06e82c283d7001416841bd83461b9c1c8405d9c8601720dbc3e908e5053e219871a824323340908a788283299c5348a3302822952025c04b064905061eb836c826f0cec6f841218efe284a032c2d5064203ba025c015026e03ba01dc065020200ec1bc8375009624145d7404ba2de00ee220803f00ca009c025803a823f19e474e403b83d6019406380c5003200ec46e846f08e2047c0b88635059a019446e84710202166c4f3411f80ca031c2208185007607ac0a788dd08e2115c090803f004e2bac027814113c6292428d8905023d050603280c70882061401d81eb029e237423884570242013c1738140823f226408f8914828322c408f89e6820302440dc403b80ca02440f58065018e11040c28019004e2bac01d86e7072621643338065018e11040c2802715d600ec0f586e707262164062803f02a60ce434789e305ce184409080190202115c2e38639137a22c44f688f7131e03fc4dc8631036e05044368e5482030194220803b03d6278c01f8043003225dc4ef81010c6e08fc08ec89b13cd04060f5802715d618440808d7b1c9e379c1108ede82031104021803f03d6277c0bc403b83d60194220803f0086031400c802715d606e4080803b0c82292438482f507a212da01dc441004e2bac01f81eb037200ec5248905037900ee080802700ca25dc57580c50882010c01f80c7030a07ac00c81b908ae023c08e8475009e0b9c09084a307720f4401d83051096080c2c2411d8c5a11542368487081226b4181410180ca006422081b903d6031c0c28121007e010c062802715d6277c0808a49120a3a6474d808f07fe080c14841018882010c01f81eb13be01940dc8977009e0a4c17380190c6e226c047823f14ce28cc4b28a63118e117c080834702390a4e0dc802715d6188c0f5802700ca006406284410086031c0c2812103722bac01f89df011e0ffc14885291096080e1e8866f068e101439786d7150107ae032809103720c2c03280190a96031c220803f0086031405c802715d64474101821f072a3f9419c81530d561ab404281eb08fa123462541eb9d363b547278edf03d611da101c0650122110402180650032152c18580c7030a00fc062802715d6080c80a88590526149c30a42038b420c2422080430405168603280190a961bca185c06501221c3403280190372152c326802715d6168418581bc8b43110401f802715d616843078f74837b146c0de470d80ca009c88e8aeb018e1104021803f037219343868f8f0d56126434b86530b420c2c74d470d8372019400c854b0c9a009c575830d0a361fcc74d4235846a394a0a9c153029a03ba384c8f303790b761bc80dd05b91c1e26d906e8b032ddc6ec40dd81ba160233cc58f1d3d191635f86b10c890dbe4f989cd06de22c211fc637047e22dc33c8180881710e40c7848d08151c160028822826f0b9409b8b4285e724e417988da8dff278c35e46f38a4e175c76f46e59eca170c174c0e101ba0ba415f452793e223dc29389ee8b7b0dd41c483530b790fd66ef8de507ea375a36fcddb16ee3a8a36cc6db0c891b4e74d8e97083a35c2368c81105651b1e2c187108b8f01942a586410b8d1b1624c8a0c83fb07f40f78e2c8d8328cc0cd8a668d7b23dc17989d68d6f1e6453245ab8b5637ea311cde71d72188c47346af8dce1cfa352c6a5050e0a844cc46a5907e21aa34ecd611c621d8c70c468f8dce181c30646898ab6156414c444988922562341c981221d19f627084dd0a8d19e626f892c8ce3138c4fe4205840a2452337c71f119919ae37284710e3518c63188eba8ccf00144978ba111c119762c183d484f340bc13c464d85f2243a319cddb117a3a8a318ce4903c23772230c6d308c1188674b88bd1bb118567628e511dae39dc0398ecc8bfb154c2fe460d85fa22ba25ec6e309790d06002834088c30bdc2304603800a1a72202c0050c990a0e12a8282866709b4199428b8046101204dc28b01351806002865c8b97001482f4253800a)) (q (ReplayFast.packedGroup 6 0x22e0e6862d0c7e0bfc04881310236039c00c80b9042608b412f91bd06fe022c29489bb1ebe11aa12fc32d04263f4c0ec801901720afc137858703723a9c689859b1252135c2ff422d8426039c0e682ff1fa6184404881310236076400c80b9200a11a41bf89bb0a0608b42cd84731d59073639480e68237039c048836904260b4c0d18fed04bd039e07382ab012207340d1914b05f640541c98fed1fbe084c068865123461aac08d82c6839b0244155813103b2073449d42ab81ce02441b481a322960bec7f68fdf099a0aac109865107be0ccc28f82c78b4e048e453893a81cf0064073812305f6024409882bb858e07647e289bb1d1a344c6b98eb10576376a091c0e7012202340ec80190b56452c098872503aa048c00289448b57194418381a3202a0e4c7f68fdf0d560f7c10d915081cf039c17d85a181220da2073c2e701220da40d1914b01920344328808d22a2039c4f889bd084a20e2234c1a5200a0aaa15fc2bf2105048623481208b2b234451e8a7d0bd22a2a235ca3b119e29ec2f48a8885bf0b4c16f407d85aa01f407740c188d60302125c0050495097e1c5825e89af135c14b422984aa08a2125c019129625bc4b5824b12d9075e00c917a80e7075c5068ec91caa3b4473d80731db5160600c8005070e1d6c4b64547800a151a2bbc671231d0aae06882aa83cb07944a7411b9d0e1eac08d456b8ff2270a280c50104fd08b678a8d8f1e2e3c44751822d1a690e9e1d382168acf18048a881bf056a46122abc3690c010f0e4f8894312820f0c44e4547926225e22a2c59b0d8114d64bd895b12ea17a445045318b6e4002294ce0d1e4634dc3818f1a8a4f22c449d89d70b9627b228dcba71835141e31a854a89df136c48f42eb8262250c50e893880fb01f419582eb04050ba6174845489db243407d44d7930a0d02268c4f90ded130e4548deb09d637a224bc4a306d1012e1bc804a815f05ec07380ae849309244128ce903b633f20feceb503fa3b521fdc01507f615320e3c1c721d9117e1a490a885df0bbc68a430b9bc6346476b81f9070502de03a80b683fb10746bb41ef861607bc2df41f783ee07f42d541f79dae378c0fb8e98800f1384003442f8cf610ba199c175066509c62ac8270828b03140a2442f89e62cfa1c1cde311ce3ad2179ce9905e63ad2162c42f1bc50afe16280fa81c30b0415f80e1206d09c61388e868213138c305810885d31aac17441399bea04e47784323919a117c464425f8646097c1c1448f822a346215dc01b0ba508a615d8362839307241144487841a00ea23bc48f14650f360078cc0865b0cb41e68e2109da3872239c4ef0fdd11b66ac88e71ae9119e20b8eb488cb07641dd444f8df641c42a6444b815e1d0a224ce3116ee3cf21d8c21306190cbe19785ec84eb468c139d02b04e502c64ec80b1016a0ec2139c2731252136c13a443f9bda39540ef8d20885f3b6c75a81391da507960f281db19dd10b60f8884e88570dd417d82ab8556084a1f4c3e913d91026430892513d90fa64f88a4113790f7e17d8556877728341dd43cb803e008c66743c593de275c1518860865f00ac80f8b8b01ae0cba1ddcded109e3afa139d02b1252241c4c88272877306d40e743b384260bfc155439b9672378c76b81f91a310dce5068ee2815f02bc3de43158d360c547cf436d8836103c657433f84b6327420a8c8a83af110c0eb432d879a13ec2788f4685db1aac35986bb05d90c5606087c51f250ba635986bb0d7e0bb216fc2e9058109ee8878f6d04f508161028566858b156c1968b9905890a1646683d9118909fe32f8692842b01ec1ef417f801e165209dc2bd21b900464d180090766004409d413184fe1122036c5a300da150414282150d7901b616f8215041e01b419f8131062a085437487ed047a00640bf8620862b083c18a82df042a01b419fc813133a11e218ac1310dd20be42d287ed0372403c74b8dd902c2213a16fc4990261088682b85a4842b0e54098c2210142085447b402d826200b2110c2df0dc600642a082211492181c306817b1f2205fc16f82210c0e1b8c30685410d7a0c52110c2df0a820884142c2df0a820a1218ac0191f2a3a64283832485e735dc7488b851db50b8e68c8de31dae10b475a42df841e0b0c16f40898bf6022216fc20f050b141c47b426b84d628e2102cfb9073501b603685a283f70b7c482406d83f60e5435e8315067e01b20bfc285106d01b60fd8395062a14d429d86e9003209a47c788ff0b8a16940bf816b22a60b8c2bb905700da170410280f50a621b4c1798836862b0c540fd83950c990d0e2c08e96862b07ec3748f950b8a126424583150dea251c329431583f6415432541d7862a100a0bfc17f1d3634bc72e803103ad07ee1a181fb067f14ec19f86e304d217142d2903902120f2c32341d79df63c340eb8f0286870b0c0fd90590bae1bd20fdc2f911ed07be0f781fb19dd0b3654e82cc867715f487742f39d2e34ac0f28e5883d721f453383d914a904b609681eb01422382096c2f3025a152c1ca81eb11ba1f3435186bd1a210bce0968019072a07ac35181b905e634420f5c12d072a0cec42686bd130e07aa08cd02702321a0219dc33b025a0e5424e849f06d10cee09690170c9a07aa192c4d7123502ce1ea80b3210d0c2e6f18d1903ea3a62182c08d1691) (ReplayFast.packedGroup 6 0x1eda0d6c0050859060e30386d882fb13d41024163840e00ea0afc4ff0c6a10c414d814f8d161a1415982f4828f084401d40a183b200ec05041458c72439209bcd251a4619ec693413583ca3fa2073ca81033628ea056c03b01910206214917c809307ec32640178122039a003c03b04160184024808f026e2544037862f0c6a053c46f853f229614e40038163002e20140be818304ae18040dc838705e1005e03780c50076016402d80190be61b44056801701020514048909a810308a41b4400780760124047813712a201bc06380c5229614e402c815f0bce001c0a38c2f06c602043368134828f031401d80490a7e082c09b85e304f2179c206914b03b200642fb82570c0224dc0a34137829e237c01d804900c2083404180c7018a00ec308805900b6076400c85f50a5e06b425b81cb01aa037409b80050b360bca0d6c6050b9904de09b840d08ea1e1a09bc449035a04dc34e41ad89f606b439b87f10bb645dc2d78eec8397096c01a833f2131053e01d80490a7e452c105805900b643b405580c7029e18d431281cb002a14bc2a6831b011e02ac32e85e1002a024488981b90262155c1b48632839716a401d418381221a441b4414f829e115c01d80492296018404780910a4d053e01d820d0092166434c40518592142a024c083018a018400c803b00b6016400b818308f63dc4105820d133a11f4048838500a2237c10d80c70d561aec35f87f509461c2c0778049046e20f40a7405180c200ec02d818308f63dc4105847d094a02448769113018e0144300824d01de20f48354051807608340308091030611f4252820b21da115c34c84a30d5a01443fa82ea8307072c1578091003200ec02d8059002e0e14105820d018a031c029852f05ba060c11b82dd003215a445381cd053a25245179078839b0abc12283e2839700ec02d8059002e018432c813d049e0efc1fd41bf803212da0c1c0190ad21c2c13c86ad0fea1d4a030c08300c104ae23788dc80c300ec2fa812b007608341ca8091093a0184553860080c30244095806111ba19ac31a849f0076031402c81a50a5e1274105882b041a0e5400c848b030603d44dd859a80c300ec0628059034a14bc048849d041a082c16e812b10560e5400c8949093e12642458061030603d420c41838a8e14d20a7c0190c02252449b89bb1d29018627f80608257069401d820b029e031400a8059003204ac1bd870b11d203740c786bb0d5a1ad42ac852d0e360a042e783f71ee904ae01d814f002a024400c910d0256257c4138385074623720a7c0790be9048e24d88d081af22e475e408985b613b2042c9ed13e62db44f44073810a452c039802b0122020c04780f101ea1c9c5c580d7092e128c0988123041214fc04481bf0c0224ea091c0190ad627ba044c0a90e160ff413c4085810a023c039802b0ca2034404882090a460b9c07a8b8b0246060c0df8601029e0bec24c8088829f00ac0478b8b0412060c0df860101ea128c2068307065e0b9434d86ab029e225c23d84c68247021432880d1012201cc04780f50396068c22e8fed1fbe126480f8019070a14647438fe3049e196409141cb811e125a0c1c0a90e160d147d5414792b217ac36f408580e600ac0488083011e060c0d1814701e203d40ba817b0152126417d81a30172084c1ef842b036a147c042824b043609da0c1c073060e023c07a802b171603440488fc50306125c0e64183811e03d40488019092e128c098856b1289022e2ad823680e7022c10480730306452c29c853f0c7a023c048827f039507360df86008307022c03981830122082429182e700320e140e6822d03460bec1c986ad0e164434300808993e2250c0448934845b08b409e8199127508b604784a303950736047808d0106024423e847b09463dc406881cb03460e4c7ef845d0d56454428c821a839702e409881b91d5e3a8c7238d1307d6376a0c1c08d0122069480a80c91fd6034418385671275039e05590ed023501ce0e5807306ae022c1ae849d2296024419c8019070a124c30c84a308fa04f4073407383960e2c048808b0412452c0d181d9003202e41c280d10ca23f7c7f6853108ba3a1c231851900e624ec002889b030501ce29880b9039a11f4245893b000a060c039859a839b14c405c840d030624ea0e5c0910116072c14f8641094606e408e41cb8396073424e84a3027907360e5849d011e024417384ab0946124c0e6889b0d81073619c80050785072e04785a08307135c13e40e7914e0f0a045c08f0116060c17f914b01ce024400c8213211e12740e591a313761c4425b830a83971b6c0e585008307039c048808b0032084c06890131ec60c1c821833d0575039e045809101ce452c1af86650db60bfc1098183039a0a0c11686130c860b0484191ba845b039c17f81cd0506084c21e808b0122452c1af86650db6060c23486510c5a09d422a8cfe839b039c17f808b0122452c1af86650db6084c0c1846901a20b9c4fb80790f92090c07d86130c0a128c249840308b216042a2411b80f2444a073c21301a2024404580e705f60b4c16d81dd00f21f2415440e781a2084c045830703460e2c7f683dc8117039c08d80910116068c17d83931fda3f7c10980d10d5246f419983348117024408d80e7011604c405c82130ca210f47b187a111ba10e486b84590ab9)))) (q (q (q (ReplayFast.packedGroup 6 0x636029803a801b003400a816f839243ba078c00509221492007c00f056a0b8206cc1d900762112059c2570c0224f2053c57b221e02ca031cd8f00c6364c6ca8d5d1ae6022e0f9876480c7029c045806319a902f60f088e6814f35ac6ca84f51ae6029c6c981e70b22357411287a70e65029e0458cd5090e35ac6ae8d951ae6360c0f187648117022c6ae40a5848e47a2045c1ad1ae50226002859712d901ee49d89d7068e22c2037c035042900e601a8019007208f403782910152031433e807b003208f40378291007219f40bd8333041202241a88384811302a411e806f052202941998233014e022203dc20f00f60e12044c08d046100e611e806f052213840548005018a02940b681750072378c6f58de90b1e13ac04487b3011608b405e8332811703146708de9014e029405c8db303da023400d80d91ab1022605280a9014e08f40c68219000a02ac00c83390112094c109874d11e2196c4914039800a022c05280a9018a029c11e806f031a0a442a7823304322c840558019017200e455d8d1f1a3a346468b82510b1e344c18f80891a1e084c67c88f1124614244a9857307921f7c3f287e30eaa1f543d68fb70b7216d41f285630d961a9a045c4f709e23b9201cc035047a01bc14884e1000a031405480a502da05d40b78039011600cc0188ec71ca608b4044821704b6075c7b187b2811703c40b74039847a001406280b904a200e475380890fb6393201cc251003a08f414884e1000a02a4052816d02ea02e42c781ed0072022c3d98ea51c8e08b41bf82168117029405480a7047a063400c808904262472044c0350522138405480a5011602ac0b68175003208b419982170436096c044416f806a029405480c5014e08f4037818d052213840458233000a02ac0b680191dca0944756831f02de00cc0188ec51ca20edc11683331f520f8410d808981121a34460418d83b20dac422416f81721d9a078c0b903f21d9a037c005018a02a405c851d04fa0634037860301e2266c1a0803302de00740fc803900ae163c38086f106263b3a0b7c18d015203c44cd83410a3a01bc3018005017237ac6e2858f03563782078c0c504fa01bc30180050172211411a803101e237ac211829681e302e427887da80df00d4062827d031a02a40b6817502f208d40188601000a029c05580b9052e007c046808f00de03c453788a71bd63714320903d20160d043c591510a1e1cf406586ef043a2bcc0e240f1806a007c054816d02ea05e400280a7015602e408a81dd01ea099c07880db081a0e6447b878b0f62077c6eb83f51bca05bc5ba4235800a08d20eecd5914de35a2037c00505f240f43ab806e831b0764062827d0c02001411e80a902ea02e4047818d03ba0d04019806f052d077610b81dd04250636062827d014e02ac05c818d052d07760eb837f03b906360ec800500de00cc81e834080df108c2d684fd1bd500d601a806e8213415c2be81090929059e22191ea828b1b5c0c640cd8862051204fc42109f20a92035c0330bb900be27985b1003609e47d287630cee19d43c5878d051606243af8bf3024e307c2d880cd0842008c08a809f063a15543ea802f04fe141454c402f805e01ac377409f8bf60dc407f80cd00461dcc3ba87710ed620240b387dd15e237dc04f85050b1a1544132857484ff18744078df684f313445544277916203b44f3427587ae2c9a138c3c70c0a0ffa029c03500a508b6116885484df13d47df425f801e0fea0a8c6e91f29052e015809902a200d40a5425d800e144a12dc3b3042d00462718010847f0d642de4155812e05520ebc3df042d06760ce8ff2827700d409d412583ae0494430423793da279425b83d9047d085610a8236849f23dc4c7828710c103060608ffc849b17b423f424ba1323ad2122c9ed143a275a0f8c0a904f105de6c08177048a359a0bbcd671b0207c40f98176848b00144278d9e82ef336c0bb8dae83b70e8c0c0812c839f076401d41779ace00ec6cf820d1b021cac6c640f7879a03da0b7c43b22fd04fe75a80f9a132378a030c4350abe03d425089ca80933dc41744035806a05dc358816f1f1e0dd40248379060e05dc238916c809305dc253825b01f2464c0e781b506f20dd4015813f0102076c4e380490c8a11c4107806119b9076e1bd8375175e146c2198476827f096c8c9825d0e721e4c157889506da04fa0bbc24b055e076c0bb80350aca096c8c9824d17a2091420d8b76849736e40bb41db83b62cc415741db806a073c0ed800504b6464c44a836d16ed05de44a81cf0496096c01a82250e721e4c0128245000a05648c986b90d6205dc127825f19961a4c244850d073d097e20a8b76849f073c125825b006a089439c8793048a05642539193195e093c12f82af1342106c5bd8ad9090e329212fd19302b21ae4358817708661a4c3ce424f984a2f9c0e786a1181d092e12d919304962f4420d8415055e2f040ac802b1ee5092e01a825b213209160ec803b0c3503e636186b10b4903ce01580f3079a001c06380c501f20ee40a341a1879a1a5423e8f5b007e00f40d0814a84871c5c27f85c120ad08b605480ac80f701ec138808b030108a61e7827107a108463708210843701cc10b413982723bda108c1a30721081632c81c083f70bb422641e5806202e421141cd89fe47820e5c005017e) (ReplayFast.packedGroup 6 0x17e2019c00d03b200642c580331dc2379c0ab8aad0aa63b2a004c17302d605ec3908008806715042eb4011803a1d42006c541008608cc3758125001a1504021877d008e02d43a1400d8a82010c11986eb000a00442188531084a10cc206803f0a7a07642c58087024a0964006839716ee1e543ae82a7006638bc2fe8e248067001405f8cf50bfa33b2006c2330dd60764298812504b2162c019800d1e7a3ccc0e58d48806733a46af8e171c3202fc00d8033054e15e402b400d84661ba437581d9024a1df400280190b1600340248d411e7606bc2a98f3480930494002853103b224f4135809502de032c0e58cd71a86028c01089550b5e10bc3988a090f6211841f9400d83b200642c58f311e5e34fc49e81af012a00342a780491ee9021e11986eb221e0492021c0110a7a15040218499003227440ec84310866103409f84a3084a115c24684a51102021c375826b015e14ac50e40af950a17a4466408783b204fc4e880e30b8a14c400c87ed0b4a15b4043900f127a0a5c1a0839d0f163dd452788a30de210ec07e8f070469021e0438095009211ea021c011094614dc008803f0a7a150405984a5008501d675b90991bc9010e21280430af63e543758433081a1d0c03a8095154e076409880cc80eb02d403a817500323e5437581a90af62e2422580af013208f407984e709760954115824c81e70ae408740b38a6e0044021840d03b208dc09f404382a2294a008c53d0a6e006402186e902a2132c2d285c51712415c245849f093a040c059903d075e110c00480111632173c4c4832104ad02ce2a0804302a21ba4119849d02060eac02185410dd208cc0ec84cb0fda169424e8103093e006405983bb02e608f4807813b052e239c23684211bd902ce374823302a2132c3f6849d093e0064059823d163205fc0f18f751eb611142cd40b38dd208cc23240438a8211f201fc5c50a82006434a803f0086228c00c853d1f4e0834105802704ba02cc11e854103b20e54374823301e6271c0f840f3803210cc0d040b3841608342a081d900323e9c1e680f30b3a009c34a8099067600fc01e849f08fa11ec206831102aa0b3c059813e81e7006407941f19ae2376474b88d906863a8408886d28147351c0518b7683db1ba411941db886605f60bf8f5a82af08f40ab90e1114d050630f8141109e050e6a28f4316de154c79b414199e2386c71a801f02fa154c713411188620442079c0271f4e2a343fb80f2822318d408884ef051d04460a1849d020715042f740e19da635dc08b846712ad03366ed8ea300c60904754407d842a17ba037c63505020e142b4815e80971a44809806f09fe17941838f63061a01f416b82d500b2016c02980c7009501be342868b003201bc066863703b501be063806e819b033403781a50d22404c254801905ce170c03e81030bce07b42c1902f024a050411b81fc80fb3d8c1d8406f8b861a4403786e504060b5433280ef065601f4117803a80fb0324037c0910b8605d4348806f206e044407082d300fa127411288b280df05ec2e181f100de0824146407d8b861a4411e860100fa0a4410488b280fb01f437241f183e202a416f42258952179c31c8f7f062a06e422d8d7a805f0a144184001800200ba109c0010c3907760008a988333000437e418580021f620b3c68d0d0e03ea0abc1570331045e00290c2821f0c1c10d40f3830a1a52071c0e3021e3772071c025004235d203fc03f21f9014e06282128007109c8f54001963a045c25880010006094c27f85150c6a150c2c58b2115ee00141238aec80032c740008afb0e3a2c6a000cb1d00a62b5408b82530002000c2588ae50c72109c22184788007000c55c400180062ae408b8253008612c457d844100c2081c0008b21162a096c3da822480a72c1c56a8267004e2c6c58e800304a62ae457d804300a6000455e87310f62096c57284270886059c45680df01c6077402f40538076094c21a90fd01e601fc02942678962045e08b826f04fa0454558411784fa09fc1378267022e2b12133c267050609bc13f8ae10a2a094c27f827d163a107431b8abf0a92001413c428384de09f458e841d022a2ac43828abe84df2bec141827d163a10741378b1a8507009c00390b504cf000c13f8acd04fa2c7420e8b45022e3004243826718d509fe08a827d8002464c129427983b22dda137c7051641099e3828bb880072c7457b8aed096a12cc27a8adf00061e5c1d2878b18f90996213877884c309441a7425b882e0fc2129cad104a6096c5728b1d08422254000425b882a2c72129cb1d15a22bdc2798afb004a0e743c5879715be2bb2123cadf1ef209ba0e5c033039508ce3be85a4846300e4064407380e6083a10ac6dd042900d601a8e04834300d40d0422d806a102a0a7c035029d057e01a815e83f700d40fd4073806a01ca03ec03500f9019601a8064843700d41d34011806a004210ac035090505e601a8178840700d410140dd806a03720cec0350339082601a868882a700d40a941f9806a0aa20f6c0350531079e01a83ec801300d400441e3806a0ea20f0c0350745077601a8b3c83b700d41d041d7806a0af20c7c035031d061601a8184830300d40c040d5806a035207dc03501f503be01a80ee839304a420241c5806a1b743318260835b198414d409382f6024a0d5c03503b5)) (q (ReplayFast.packedGroup 6 0x860d182310076121c0b180530346023c0f382350c060014001882b05f6076400c89bd131e27bc45881bb0b1e37ac6bf8e7900423c3c10e80eb234d011e0638083016500a608885068007000c023802903fa03c2023c0291aee000c2478ed48053011c75a8de3005242640ec803b0735011e0018ed51d6a103c44a8ed28053000c76a88951da600a42078eb48053378c02380291d69011e6f180f900a23a9c0ad88951da6011c76d85af090e34646f180031daa3ad484c82c504c622ac09a8673047a08041b484cd159101466f180471db6225476985af090e346402888211db101460018ed510021e4c4d08eb4808f121c21b86370aee17bc47c807d095204d42be8f5903a500a684c81d9007607ba001c06b1aee378c00181d91d6a02c430b87390f2602fc001801b801201ba001c05f00d21034058800300363b6c75a84211aee00ac0348eb500be1034058800300363b6c21080811aed006e31a8047035a201c0e2854a8007017c001844500d2103405880cd0196004c06d80e5080235dc00d80951d6a108476d824302bd000e02f8069081a414400180cb0026037c06d8479003700a468c8d7700363a4405886350c820d4476d8e9913fe378c0f780511c99000e034840d00be414474880b10006101c27284df0b9219840b881e10c76190418c8109135e3a645c68e4c819b14542219181075e004c20384df0b92198424081e0816300a4185406b805602c2034c06b00d102c6040805e80d701ac75a8029016101ae0358d7700be10a42f886411db603d42548a0c80d700a468c81131d3201a4320805f1bc63ad484c813500d63b6c0148de3213204d4131805f1a323b6408b8001087a3a42035c517084e170416884ff055a0882034c02905c5017e014805f081a0b8c02f80691db610d40358d7680d3174402f840d005210cc6bb806905c5017e02f8ed31db63ad420a89e68163378c0f7909880bf017c74c8ed30052378c0f780dd0c6a13fc75a90e51d22185c398875f088e0b240588e4c80bf017c769806108ce35da02fc029027e04d4058839a8053073c6f1824b1d6a017c0148d77081a108476d863908f2017c0e78de3005235dc01084871dae3ad478787310de2105c76981631c9a10ec2218f071d81017e0148d771d6a033407040298052017c00380f31db63ad4078841501023b4a07cceb503b24262079c06101b9017e014805f238e1034078ceb50076076407c40e183ee239c6f140dd83ee0e0a067c515076901ae06680690c6a13fc75a80f31da501a675a8ed3082e033c0668d1908ae148c01180e91db613e42d780dd1bc603c426e80fd1d82255c84c88ab01c201ac11e816503be0ac4753806904720c7c74840fd9db6378c2d78eb5082e033468c84570a4603f40ec81df026a3fdc45582b11d2103f675a8417027d03c676980cd1a323ad407880f39bc6105c84c81d920b204d206ec0dd1a3103c632080dd82263a62066c0cd00763ad4769841703b204fa066c265039e378c75a84131db502fe7d28eda809303d413b8048816b04c424240b38bea031406e408b8bde280c0bb40579d3637fc7868efb00ae022c78540579d3602cc69786f5016a070c105805711d502d6002829c81673a6c02780f08163145c02340af804a0f2a051c0230042258204ac4e109ba0172043c58f13dd0196032820280ff004c203405d8a9200242a1405780ae002401d87ed0dd609a432680f11d35015e004803b00da017413487ed0d561ba428b80571eda02c409682270821017613480090fda1aac374803b00da145c1398057859a1962024cd851ae2362c0248cd31ab6073c3b240499ae2356c002842d1b09011e0e68009051d010e02b86e7008e3f940b680490086076401d83d513360be202bc0470092010c0ec902b0dce0e3c3418a110529011e02186e703b20bf47ca8683008d012602185870af6011e352804303b200ec0558fde8087010c2d18047072a076401d823703dd011e02186e703b20bf402384950b49011e32081d90076133411b8134808727bc0ec803b051200fc7f6898e807f27bc1508860807b108475d40338012168a013c56108bd00362bd82368013009c004800d0a8200ac0198499093e1714227865280670024013800d0a8200cc00283c7012e04f432c85c504be407a013c009007e006401380970012439c013800d03b200f45e48008804f002400c800d03b2009c01f803d02b205f201ec58b081a010a013cfa700fe43f401e814a801300242a082330dd6171401381ed0efa001400681d9008e19641e3825f012a05bc0924047881a162c0028049008e015c79c85931e6d015e0238e1a809338d45bb8f42804f00242a082330dd607b409e80050a7a003400c858b03b205047d384870416009c12e89c705390026024853d0a6e00342a0800900ae04f432981510dd217147c787ed0b4a15b4085816912ce1ee202bc541001a14dc29e8049093219642e284a3091a0174252805680bb042c228817b0e41015e32c83e707f2139c2b686eb00ba165417b8120801315040068537009207642e28009027a194c0a886e91f1e042c2d2816b0486114c44d8c2105de045423640098a82003429b853d00922e2424c8659097613941fc8609001207ea024c00d03b20702023cb771c4e38d44cb8d62808700142998b77028500fe006801902ae) (ReplayFast.packedGroup 6 0x6e04080770032152c4f180770032152c0488007025a115c0dc8073014a00c400d81ab0c9e00942ff85850326009c07340258122001c03b80190a96006c0d580310ce601c4096863b00ea1c4426d8133019e00d41b28327066e09ec0e882f902c2238200dc0310ce6009400d87e0804b00c4339807100ee006433e8091000e16240548024806301cc00a80710122001c09680770032152c314803103f20ce40488007025a115c039858701b900c60488007025a115c0dc807300a5006e03b8091000e04b400c807509d201c42a5801b08ae06e41118e971a2212bc17c8bab006101c6038807b00ee00642a581bd0122023c098407180f601dc00c854b037a0244003812d08ae06e40398ef513de01c42b0805280f701dc00c854b037a0244003812d02e2006c339810d0cca01ec03f808509520cf2042c1391ddd01fe212807e80f70244003812d00ee006c00c854b021a199484781bd08ae06e403980a50e2212a433785ff0b0a01ec2628381143a1e145158723186101ee19c81bd01220cf203bc0730142246c0508019123a023c44c8091000e04b422b86d500f601dc8998915091a246203dc0a101222384047889906720d3447e8211124101de36a814880eb00640b889bf0d8d012635e804880e700fc0d28091000e1274047848b072a08c41c6406981aa2ff2031c49d0dba3e5411b80a480b300fc6884057812e14aa025cebd0cf63afa018c0b90062079406b91dc807b3bf40448e96804b19441b04015837e0292003c091011e00fc02b803b03b2001c00b83690199001e01f8003000e12740df40079626127402b84a9000e005c00a86270bce01ec13b80db00c5005602b8007009600ec0ec8017040e00fc183869b08f60812003c06900ae00fc00384c3000600ec0ec820701c6016406380c5002a020c0d880250e622a843af85f5061e063c2cd8075213201cc747402581c6130c0d880250c0600f44144025804a3af406b9098804b1cd47db87390f26163c80580251cd901666f48db31bd637742c7879e80af015c01d8059007e001c06380c50106000c2fa81bf020a038402c803f016a000a02cc057034a19ac4e0849f093a0e540988fe301a1015e02b849d072a21fc01f808480af00ec02c8057007e000c05a81bf018e01dc072405980b228bc43f405980b200ea05ac7e1037d016605281bf00b21fd4356869880b3016405281bf10fe015c055803f033a02d2072c00701c3051c1e991a281a700fc75640d184ee0da4031405f80be2912000c421000102ee0c58197117d029601f800280d3020c0c6403f820201a401f8033049d01a601f8a05007e00cc5cf403f878a01a401f88f680d300cc052806901a2038405d40a580d2200c17d83950149034600280d1202a0d4c49d40d1800a029440e896a817701a44f68069017600144f2893b10c227bc4e689f101a626f404e835b032215bc36788b113e6049c32b81dc80d306e403480bb112620740ca80d106e203fc4f2886113de27344f8809d04ea15bc36a85fb0f961f1c3b5818503320c5c4d840d1900626f2034c00512760c045039139030e275405d84bf22ca224c2b8835313ca21844e688b1100627cc04e8127137a01a457440bb800a24ec06880bb01c33fbc4f640bb81a2224c815821921da06d486a81c701a627b44de89cd13e222c41ad913113e602ec3b440d393b627b2068c8932056086487681b521aa071c25f840907d21abc2b8836e81771dc409740a5950202ec44140958b0e0fba02bc65900ad021604780b481031bfc161407d8102354a039c0d30b7501760688feb0435016e003809500e5010e37180b31f4100b650380e101d214c400b848705fa0c0432080850c2201bc02d80eb08723f4c021802d00be186418780a501ca03bc02e807d00c503be69e825119ed039667182511a45029666c8d551a4a01765f98f8301c9010e17e8641010a038407584391fa6010a02dc05b0ffe24ec12880a500b903ae07481b90c820214070811c81d30bf4320808501c203a47e987870872279a074c23d0087005c24383010c820214070861100de03a420680eb008623da075ccd11a42343c5058ce081d30c0447b8043023903968bb813703d103860148a06810b281c32084cd05ce03a4373906501ea407c251810701090256014820e80fb0944667405d99d209446a340298c6e025427f805d0a2201f4383401b803600a2051c0a31abd037e0fa88e681bb049412240db948e059a066c13103a9032e4ac89710f3225a2045c6730115032609e837280d704a4035407f888601fc8c0404784ae02c2004c0091336011a010c021101502fe00480bf202a0c3205fc009015a032405f8236819300641278002817f24ac7ca40b38c5612f2058c93b014f180411e80a7221a02b613480090b65029e300805f01290296667842119ed00f6773803d1af902063fd81ff03e633d2023c009014d009627b80a4802b011c01d4011804a0042007c015001d01f627f814e80df285447b406b95ea0d2c8638a9480d3084c3e9405f8ab2156c0c0405788f6015a02dc2cb0f86367420f8f4880a72a140cd8a3e80a3421c0e9859e8073065c15186cd066219fa010c6ad1185005e048893b0346005c01c80ac802f00140018301004208f40d1803900f203240b1805900b6005c55084ad037e03bc26684cf1ee9))) (q (q (ReplayFast.packedGroup 5 0x27405d809b005e030a01bc03f006e18cc01f88bd009500de6f58ddb0cf637b2016c00d0b46010c01b802d00a900de0218a05099a003437580a507123e54019803700c601c400685a3005200fc21f84d30672092420d815d007a00140c480470e4e016c034404788720f9c246802702521eec86c4043808600342d1806302ba0da41b1825500660c34181853b11f602ca021c05f014a00342d180630066016401f8047008600dc058805709b1011e02c86e30ada011a02fc00d0066017c1864047801a168c02387ed236d017e3748f8f02d200342d1803304d202c402385a50e96017c11d83290f710166019830d00190126019830c801b016437185a50092003405240498066016401f86e3009204b43f6806d00a2004c24c8bb10231012602c8471072a127c019804880b3016401982c280b300cc03780588047064c32a86cd069603b4149400180460002021c57b008501d6206808a8047008c04f4055817e168a017c92100aa0052008c0af0022028a002c005005d01ce00283da80e3001426a406f800a01ba033c00503b5017600280f680b7001405b4053800a09aa020c005081100f600281ea806f00141924035800a2c62018c0050e59009e0028880804b0014033401b800a026200cc00510c1005e002887c802b0014444400f800a20ba003c867000b00644f7800505ce005c01f800f002a127c0038a3f11a605143c287230932122c5368a7f02521322003c00f0916001c048803f000a005c01388bf1196227c0c98024800f024400d800f034a001c22b89c104623f5a013c091000a005c00a813100361b24007803f05ce009c0c48031025600d451b8a33147a195409485d4806b062437c86b6806304c40c480310d6e28ca018c1890df2032c51a81b7146d009e048801b000a005c173856107822562012c56106921e6200dc499001d005624e800f802a02ac0038bf7001e001400b89d6801f0014173803f13da006c0cd8083011a024422b83c707fe0e1c1388107001d006e0028091010602ac00b801b006e124c2ab401b800a0b9c01f89ed1fba1e143e780251e56231c0cd8083011a115c091801b064500960e489ea8037181412f800f8d2e0eb41824005804e006c0488007000a068c51787f5011e085c02d805d00821aac182800f06cd0016002887f000a006c8a59179004a006c260914b004e024404783510c0e0da41af86db01b60adc19b81830afe0fda013c21f000a45e4012801b012a02ac048893b02361802012c0730029001604880a5003200f40128005003607644738dd8804b0064048896d003607640528025109e380c2cb88f4804b024405280190079) (ReplayFast.packedGroup 4 0x6e002804080270014043400d800a021c6f4400b80160174006400b80c2002c24387bf1dce395405e8ebe801701844548d21001600740d987390f263fe475f400d801a345400e800909e605640338eb3047a154c0d987351f6e0ef46dc8ea2801b0564033823d117900266f5800d1a3e002401d400d9bd63af4006804f00fa239a006c00d1d3e3af406f8dea801b3af400f80291bd63ba458b87950e7646b40ec806e80170564015823d00620094300400983b2239c75e4005806600ec004800d0b46001432080548013003401985a3000a1904184800d0b460014320803300120c3400685a31f16029401986eb140a0e240288f9502f2075c0058013008a053400d823f091608da004c5c51712003401985a3000a190433080a500921bac25c8f95046e0e247ba848b0d3603040498064800b00bc0068021005a168c0148063006600fc84390390026011416983770012001417e838917fa198411680c8801300b401985a3210e004c006803f005212645fe811c800b008401680330b46421c0068f8b008a054c01a825520720b4c004803f014a018c0388053000a17a41aa802680430084017c00d015a168a010c00d0b46029c016800d0066168c81c82d3001200fc0da80a500520b9c03180b1004200dc0388a61002a28fc4da86e911fe)) (q (ReplayFast.packedGroup 3 0x6c24e8001002a127c4eb84990916003c00b80070046165c03540098032006c308849d13e6122c4f5800913ae133424f84991fc609dc03a89e6801312744f9837d093e14ac36280388007127c151849d116227cc24c848b13ce01ac4f54001834e1bb47f284cd060200ec01f82e70c820004001811f000900060048003001a002400180130016004400e80091a3a3aec80587950e760984069800b1afa002445e88e7047a180c0ec80d900f228447fb804d0a42266c7b687c91d26067c7c4826d05b2000407d81531dce1a341b4401d8012000c002858f1d7637a445e823d0c0608a400e4005800a27ba00ec00500e5) (ReplayFast.packedGroup 0 0x14052801b000e00244f880010006275a003c00913e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26738 : (runProg 6 (evenMask 217) (s26738,get4 s26738 0) p26738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h70 h76 h82 h88 h90 h100 h102 h110
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u101 := (R u110 (R u102 (R u70 Z1959 70) 102) 110)
  have u104 := (R u110 (R u102 (R u70 Z1965 70) 102) 110)
  have u98 := (R u110 (R u102 (R u70 Z1968 70) 102) 110)
  have u118 := (R u110 (R u102 (R u70 Z1970 70) 102) 110)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have good : Claims4 f s26738 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3848,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z990,(R (R Z5567 u26 26) u90 90),Z990,Z990⟩,⟨Z2125,Z6459,Z2125,Z2125⟩,⟨(R u127 Z3045 127),(R Z7235 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u70 Z276 70),(R (R Z4863 u36 36) u100 100),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1185,(R (R Z5783 u36 36) u100 100),Z1185,Z1185⟩,⟨Z2313,(R Z6620 u101 101),Z2313,Z2313⟩,⟨(R Z3201 u46 46),Z7441,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5234 u26 26) u90 90),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1438,(R Z6130 u98 98),Z1438,Z1438⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),Z6774,(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3351,(R Z7662 u101 101),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z754 79),Z5413,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1627,Z6260,Z1627,Z1627⟩,⟨(R u127 Z2847 127),(R Z7094 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1045 u17 17),(R (R Z5610 u36 36) u100 100),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2156,Z6500,Z2156,Z2156⟩,⟨Z3096,(R (R Z7256 u82 82) u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z318 15),Z5081,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1201,Z5874,Z1201,Z1201⟩,⟨(R u110 Z2390 110),Z6654,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u63 Z3239 63),(R Z7511 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z618,(R (R Z5276 u36 36) u100 100),Z618,Z618⟩,⟨Z1479,Z6168,Z1479,Z1479⟩,⟨(R u113 Z2636 113),(R Z6805 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3452,(R (R Z7710 u101 101) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z788 79),Z5439,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1782,(R Z6318 u101 101),Z1782,Z1782⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7155 u104 104),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4781,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1078,Z5729,Z1078,Z1078⟩,⟨Z2212,(R Z6546 u98 98),Z2212,Z2212⟩,⟨Z3117,Z7295,Z3117,Z3117⟩⟩,⟨⟨Z373,Z5144,Z373,Z373⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5976 u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2475 u46 46),(R Z6702 u118 118),(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u127 Z3260 127),(R (R Z7532 u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z5335 u26 26) u90 90),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1508,(R (R Z6196 u82 82) u98 98),Z1508,Z1508⟩,⟨Z2691,(R (R Z6841 u98 98) u104 104),Z2691,Z2691⟩,⟨Z3505,(R Z7758 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R Z940 u17 17),(R (R Z5516 u26 26) u90 90),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6378 u88 88),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2946 113),(R (R Z7186 u82 82) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3739⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1141,(R (R Z5767 u36 36) u100 100),Z1141,Z1141⟩,⟨(R u12 Z2252 12),(R Z6575 u104 104),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u127 Z3152 127),(R Z7341 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5198 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,Z6019,Z1390,Z1390⟩,⟨(R u113 Z2530 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3294 127),(R (R Z7559 u88 88) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z731 15),Z5372,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1548 u90 90),(R Z6222 u82 82),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2768,(R (R Z7046 u82 82) u104 104),Z2768,Z2768⟩,Z3555⟩,⟨⟨Z974,(R (R Z5540 u26 26) u90 90),Z974,Z974⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6420 u101 101),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2992,(R (R (R Z7207 u82 82) u88 88) u101 101),Z2992,Z2992⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3860,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1005,(R (R Z5574 u26 26) u90 90),Z1005,Z1005⟩,⟨(R Z2134 u97 97),(R Z6466 u104 104),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u127 Z3056 127),(R Z7239 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u70 Z284 70),(R (R Z4867 u36 36) u100 100),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1189,(R (R Z5787 u36 36) u100 100),Z1189,Z1189⟩,⟨(R Z2347 u101 101),(R Z6628 u101 101),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨(R u110 Z3213 110),Z7482,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5258 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6136,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2598 49),Z6781,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,Z7677,Z3392,Z3392⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5418 u26 26) u90 90),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1644,Z6276,Z1644,Z1644⟩,⟨Z2855,Z7113,Z2855,Z2855⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4751,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1052,(R (R Z5653 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2166,Z6514,Z2166,Z2166⟩,⟨Z3105,(R (R (R Z7270 u82 82) u101 101) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z334 79),Z5099,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1207,Z5942,Z1207,Z1207⟩,⟨(R u110 (R u102 Z2394 102) 110),(R Z6666 u118 118),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u127 Z3248 127),(R Z7516 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5311,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1483,(R Z6176 u82 82),Z1483,Z1483⟩,⟨(R Z2668 u36 36),Z6818,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3462,Z7724,Z3462,Z3462⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5465 u36 36) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6342 u118 118),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z7165 u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4787,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1085,Z5738,Z1085,Z1085⟩,⟨Z2224,(R Z6552 u98 98),Z2224,Z2224⟩,⟨Z3121,(R (R Z7310 u88 88) u98 98),Z3121,Z3121⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5151 u36 36) u100 100),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1343,(R Z5990 u98 98),Z1343,Z1343⟩,⟨Z2479,Z6708,Z2479,Z2479⟩,⟨(R u63 Z3266 63),(R Z7538 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z697 u6 6) u46 46),Z5341,(R (R Z697 u6 6) u46 46),(R (R Z697 u6 6) u46 46)⟩,⟨Z1515,(R (R Z6202 u82 82) u101 101),Z1515,Z1515⟩,⟨(R Z2697 u100 100),(R Z6847 u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3512,(R (R Z7768 u98 98) u118 118),Z3512,Z3512⟩⟩,⟨⟨Z949,(R (R Z5520 u26 26) u90 90),Z949,Z949⟩,⟨Z1980,(R Z6390 u88 88),Z1980,Z1980⟩,⟨(R u113 Z2955 113),(R Z7191 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3759⟩⟩,⟨⟨⟨Z194,(R (R Z4822 u26 26) u90 90),Z194,Z194⟩,⟨Z1154,(R (R Z5771 u36 36) u100 100),Z1154,Z1154⟩,⟨(R u12 Z2261 12),Z6584,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u127 Z3163 127),(R Z7399 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z459,(R (R Z5208 u26 26) u90 90),Z459,Z459⟩,⟨Z1399,Z6026,Z1399,Z1399⟩,⟨Z2541,(R (R Z6754 u82 82) u98 98),Z2541,Z2541⟩,⟨(R u127 Z3298 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5377 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1552 u90 90),(R (R Z6227 u82 82) u118 118),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R Z2778 u38 38),(R Z7054 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3574⟩,⟨⟨Z978,(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),Z978,Z978⟩,⟨Z2084,Z6428,Z2084,Z2084⟩,⟨Z3005,(R (R Z7212 u82 82) u88 88),Z3005,Z3005⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5581 u26 26) u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2139,Z6472,Z2139,Z2139⟩,⟨Z3071,(R Z7245 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z4881,(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨Z1193,Z5848,Z1193,Z1193⟩,⟨(R u110 Z2381 110),(R Z6634 u104 104),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u110 Z3222 110),(R (R Z7494 u88 88) u104 104),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u12 Z569 12),Z5267,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1452,(R Z6144 u104 104),Z1452,Z1452⟩,⟨(R u113 Z2621 113),(R Z6794 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,(R Z7688 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5423 u26 26) u90 90),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1655,Z6292,Z1655,Z1655⟩,⟨Z2872,Z7123,Z2872,Z2872⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4758 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1069,(R (R Z5709 u36 36) u100 100),Z1069,Z1069⟩,⟨(R u110 Z2174 110),(R Z6534 u98 98),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨Z3109,(R (R Z7277 u82 82) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z5963 u82 82),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6672,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7521 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5320,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1495,(R Z6182 u82 82),Z1495,Z1495⟩,⟨(R Z2672 u36 36),Z6826,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3488,(R (R Z7739 u98 98) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R (R Z5470 u36 36) u100 100),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6358 u88 88),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u49 Z2921 49),(R Z7172 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4798,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1094,Z5750,Z1094,Z1094⟩,⟨Z2238,(R (R Z6562 u98 98) u118 118),Z2238,Z2238⟩,⟨(R u63 Z3125 63),(R Z7317 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5155 u36 36) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1366,(R Z5999 u101 101),Z1366,Z1366⟩,⟨(R u49 Z2511 49),(R Z6734 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R (R Z7545 u88 88) u101 101),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u70 Z708 70),Z5351,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1525 u26 26),(R (R Z6207 u82 82) u104 104),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2701 49),(R Z6876 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3538,(R Z7846 u118 118),Z3538,Z3538⟩⟩,⟨⟨(R Z965 u81 81),(R (R Z5528 u26 26) u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R Z2025 u101 101) u104 104),(R Z6398 u88 88),(R (R Z2025 u101 101) u104 104),(R (R Z2025 u101 101) u104 104)⟩,⟨Z2965,(R Z7197 u82 82),Z2965,Z2965⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4828 u36 36) u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1171,(R (R Z5775 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2280,(R Z6596 u118 118),Z2280,Z2280⟩,⟨Z3175,(R (R Z7403 u88 88) u101 101),Z3175,Z3175⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5219,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u12 Z1404 12),Z6108,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u49 Z2545 49),(R Z6759 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,Z7637,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5381 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6232 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2815 63),(R Z7083 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3591⟩,⟨⟨Z982,(R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100),Z982,Z982⟩,⟨(R Z2105 u33 33),Z6440,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z3015 u90 90),(R (R Z7220 u82 82) u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨Z1023,(R (R Z5598 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2146,(R Z6488 u118 118),Z2146,Z2146⟩,⟨Z3091,(R (R (R Z7250 u82 82) u98 98) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u70 Z294 70),(R (R Z5063 u36 36) u100 100),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1197,Z5857,Z1197,Z1197⟩,⟨(R u110 (R u102 Z2385 102) 110),(R Z6644 u104 104),(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u63 Z3234 63),(R (R Z7505 u88 88) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z5272 u36 36) u100 100),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1468,(R Z6162 u118 118),Z1468,Z1468⟩,⟨(R u113 Z2632 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3433,(R Z7696 u98 98),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5428 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6302,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨Z2878,(R Z7131 u98 98),Z2878,Z2878⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4773,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1074 u81 81),(R (R Z5713 u36 36) u100 100),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2186 u98 98),(R (R Z6540 u98 98) u101 101),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3113,(R (R Z7290 u82 82) u118 118),Z3113,Z3113⟩⟩,⟨⟨Z353,(R (R Z5112 u26 26) u90 90),Z353,Z353⟩,⟨Z1277,Z5970,Z1277,Z1277⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6683 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z7526 u88 88) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5329 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1500,(R Z6189 u82 82),Z1500,Z1500⟩,⟨Z2682,Z6834,Z2682,Z2682⟩,⟨Z3495,(R (R Z7749 u98 98) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z926,(R (R Z5509 u26 26) u90 90),Z926,Z926⟩,⟨Z1885,(R Z6367 u88 88),Z1885,Z1885⟩,⟨(R u49 Z2930 49),(R (R Z7178 u82 82) u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3719⟩⟩,⟨⟨⟨Z173,Z4810,Z173,Z173⟩,⟨Z1129,(R (R Z5763 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2243,(R Z6567 u98 98),Z2243,Z2243⟩,⟨(R u63 Z3137 63),(R Z7333 u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z440 65),Z5193,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1375,Z6006,Z1375,Z1375⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6746 u118 118),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u63 Z3274 63),(R (R (R Z7550 u88 88) u104 104) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u110 (R u70 Z715 70) 110),(R (R Z5363 u36 36) u100 100),(R u110 (R u70 Z715 70) 110),(R u110 (R u70 Z715 70) 110)⟩,⟨Z1540,(R Z6212 u82 82),Z1540,Z1540⟩,⟨(R u113 Z2739 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3547⟩,⟨⟨Z970,(R (R Z5535 u26 26) u90 90),Z970,Z970⟩,⟨Z2039,Z6408,Z2039,Z2039⟩,⟨(R Z2988 u26 26),(R (R Z7203 u82 82) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3771⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4856,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1180 u88 88),(R (R Z5779 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6610 u101 101),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3190,(R (R Z7409 u88 88) u118 118),Z3190,Z3190⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5228 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u12 Z1414 12),(R Z6116 u88 88),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u49 Z2549 49),(R Z6765 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z7646 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),Z5400,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6246,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2837 127),(R Z7089 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3602⟩,⟨⟨Z986,(R (R Z5561 u26 26) u90 90),Z986,Z986⟩,⟨Z2112,Z6448,Z2112,Z2112⟩,⟨(R u63 Z3024 63),(R Z7229 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z992,(R (R Z5569 u26 26) u90 90),Z992,Z992⟩,⟨(R Z2130 u97 97),Z6460,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u127 Z3049 127),(R (R Z7236 u82 82) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),(R (R Z4864 u36 36) u100 100),(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1186,(R (R Z5784 u36 36) u100 100),Z1186,Z1186⟩,⟨(R Z2318 u46 46),(R (R Z6622 u101 101) u118 118),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3203 u46 46),(R Z7442 u118 118),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z531 15),Z5236,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6132 u98 98),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2594,Z6776,Z2594,Z2594⟩,⟨Z3352,(R Z7668 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z755 79),Z5414,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1629,(R Z6264 u101 101),Z1629,Z1629⟩,⟨(R u127 Z2849 127),Z7107,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1046 u17 17),(R (R Z5612 u36 36) u100 100),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2159 u46 46),(R Z6502 u101 101),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3097,(R (R Z7263 u82 82) u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z320 15),Z5085,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1202,(R Z5886 u82 82),Z1202,Z1202⟩,⟨(R u110 (R u102 Z2391 102) 110),Z6656,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u63 Z3242 63),(R (R Z7512 u88 88) u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z619 15),Z5289,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1480,(R Z6170 u82 82),Z1480,Z1480⟩,⟨Z2647,Z6807,Z2647,Z2647⟩,⟨Z3456,(R Z7715 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z792 79),Z5442,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6328,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R Z7156 u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4783,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1080,Z5730,Z1080,Z1080⟩,⟨Z2217,(R Z6548 u98 98),Z2217,Z2217⟩,⟨Z3118,(R Z7305 u118 118),Z3118,Z3118⟩⟩,⟨⟨(R Z374 u6 6),Z5147,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5982,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2476 u46 46),(R Z6703 u118 118),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u127 Z3261 127),(R Z7534 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z693 u6 6) u46 46),(R (R Z5336 u26 26) u90 90),(R (R Z693 u6 6) u46 46),(R (R Z693 u6 6) u46 46)⟩,⟨Z1509,(R Z6198 u82 82),Z1509,Z1509⟩,⟨(R Z2694 u100 100),(R Z6842 u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3506,(R (R Z7761 u98 98) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R Z941 u17 17),(R (R Z5517 u26 26) u90 90),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z1897 u33 33),(R Z6380 u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2947 113),(R Z7187 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4818 u26 26) u90 90),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1142,(R (R Z5768 u36 36) u100 100),Z1142,Z1142⟩,⟨Z2254,(R Z6576 u104 104),Z2254,Z2254⟩,⟨(R u127 Z3153 127),(R Z7351 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z450 65),Z5204,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,(R Z6022 u118 118),Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R Z6751 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),(R Z7560 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5374 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1549 u90 90),(R Z6223 u82 82),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2774 u38 38),(R Z7048 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3560⟩,⟨⟨Z975,(R (R Z5541 u26 26) u90 90),Z975,Z975⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6422 u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2994,(R (R (R Z7208 u82 82) u88 88) u104 104),Z2994,Z2994⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1006,(R (R Z5577 u26 26) u90 90),Z1006,Z1006⟩,⟨(R Z2135 u97 97),(R Z6467 u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3057 127),(R (R Z7240 u82 82) u101 101),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u70 Z285 70),Z4877,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1190,(R (R Z5788 u36 36) u100 100),Z1190,Z1190⟩,⟨(R u110 (R u102 Z2376 102) 110),(R Z6630 u104 104),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u110 Z3215 110),(R Z7486 u118 118),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u79 Z556 79),Z5260,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1445 u76 76),(R Z6138 u101 101),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2607 49),Z6782,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3393,Z7679,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5419 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1645,Z6282,Z1645,Z1645⟩,⟨Z2859,(R Z7116 u118 118),Z2859,Z2859⟩,Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4752,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1058,(R (R Z5668 u36 36) u100 100),Z1058,Z1058⟩,⟨(R u110 Z2168 110),Z6524,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3106,(R (R Z7273 u82 82) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5102 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1235,Z5950,Z1235,Z1235⟩,⟨(R u110 Z2397 110),(R Z6667 u118 118),(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R u127 Z3249 127),(R Z7517 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5313 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,(R (R Z6178 u82 82) u88 88),Z1490,Z1490⟩,⟨Z2669,(R Z6819 u98 98),Z2669,Z2669⟩,⟨Z3463,Z7726,Z3463,Z3463⟩⟩,⟨⟨(R (R Z885 u17 17) u26 26),(R (R Z5466 u36 36) u100 100),(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨Z1808,Z6346,Z1808,Z1808⟩,⟨Z2912,Z7166,Z2912,Z2912⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4788,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1087,Z5743,Z1087,Z1087⟩,⟨Z2229,(R Z6558 u98 98),Z2229,Z2229⟩,⟨Z3122,(R Z7311 u88 88),Z3122,Z3122⟩⟩,⟨⟨Z406,(R (R Z5152 u36 36) u100 100),Z406,Z406⟩,⟨Z1355,(R Z5992 u98 98),Z1355,Z1355⟩,⟨(R u110 Z2493 110),(R Z6710 u118 118),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R u63 Z3267 63),(R (R Z7541 u88 88) u101 101),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z5342 u36 36) u100 100),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1516,(R (R Z6203 u82 82) u101 101),Z1516,Z1516⟩,⟨(R Z2698 u100 100),(R Z6866 u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3517,(R Z7824 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z950,(R (R Z5521 u26 26) u90 90),Z950,Z950⟩,⟨Z2002,(R (R Z6394 u88 88) u118 118),Z2002,Z2002⟩,⟨(R u113 Z2956 113),(R (R Z7192 u82 82) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4823 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1155,(R (R Z5772 u36 36) u100 100),Z1155,Z1155⟩,⟨Z2269,Z6591,Z2269,Z2269⟩,⟨(R u127 Z3164 127),(R Z7400 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u12 Z460 12),Z5211,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u12 Z1400 12),(R Z6102 u82 82),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u49 Z2542 49),(R Z6755 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3299 127),(R Z7586 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5378 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1553,(R (R Z6228 u82 82) u118 118),Z1553,Z1553⟩,⟨Z2806,Z7057,Z2806,Z2806⟩,Z3575⟩,⟨⟨Z979,(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),Z979,Z979⟩,⟨Z2086,Z6430,Z2086,Z2086⟩,⟨Z3012,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3012,Z3012⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5583 u26 26) u90 90),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2140,Z6474,Z2140,Z2140⟩,⟨Z3085,(R (R Z7246 u82 82) u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u70 Z290 70),Z5058,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1194,Z5853,Z1194,Z1194⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z6635 u104 104),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R Z3225 u118 118),(R Z7498 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5269 u36 36) u100 100),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1464,Z6146,Z1464,Z1464⟩,⟨(R u113 Z2622 113),(R Z6795 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,(R Z7692 u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5424 u26 26) u90 90),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z1656 u88 88),(R Z6294 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2873,Z7125,Z2873,Z2873⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4768,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1070 u81 81),(R (R Z5710 u36 36) u100 100),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u110 Z2175 110),(R Z6536 u98 98),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3110,(R Z7284 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5107 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z5964 u82 82),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6679,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),(R (R (R Z7523 u88 88) u98 98) u101 101),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5324,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1496,(R Z6184 u82 82),Z1496,Z1496⟩,⟨(R Z2673 u36 36),(R Z6827 u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3489,(R Z7740 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R (R Z889 u17 17) u26 26),(R (R Z5471 u36 36) u100 100),(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z6362 u88 88) u98 98),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u49 Z2926 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4799 u26 26) u90 90),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1097 u6 6),Z5751,(R Z1097 u6 6),(R Z1097 u6 6)⟩,⟨Z2240,(R (R Z6563 u98 98) u118 118),Z2240,Z2240⟩,⟨(R u63 Z3126 63),(R (R Z7318 u88 88) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5156 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,(R Z6000 u101 101),Z1369,Z1369⟩,⟨(R u49 Z2514 49),Z6736,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),(R (R Z7546 u88 88) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u70 Z711 70),Z5352,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1528,(R (R Z6208 u82 82) u104 104),Z1528,Z1528⟩,⟨(R u49 Z2706 49),(R Z6881 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,(R Z7848 u118 118),Z3542,Z3542⟩⟩,⟨⟨(R Z966 u81 81),(R (R Z5529 u26 26) u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R Z2027 u101 101) u104 104),(R Z6399 u88 88),(R (R Z2027 u101 101) u104 104),(R (R Z2027 u101 101) u104 104)⟩,⟨Z2976,(R (R Z7200 u82 82) u118 118),Z2976,Z2976⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4835,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),(R (R Z5776 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2289 u100 100),Z6600,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3177,(R (R Z7404 u88 88) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5222 u26 26) u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1411 12),Z6110,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u49 Z2546 49),(R Z6761 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,Z7638,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),Z5397,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6238 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2826 63),(R Z7084 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3593⟩,⟨⟨Z983,(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),Z983,Z983⟩,⟨(R Z2107 u33 33),(R Z6442 u118 118),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z3016 u90 90),(R (R Z7225 u82 82) u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,Z5600,Z1025,Z1025⟩,⟨Z2150,Z6490,Z2150,Z2150⟩,⟨Z3093,(R (R Z7252 u82 82) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z308 15),Z5070,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1198,Z5858,Z1198,Z1198⟩,⟨(R u110 Z2387 110),(R (R Z6647 u104 104) u118 118),(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨(R u63 Z3235 63),(R Z7507 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u12 Z588 12),(R (R Z5273 u36 36) u100 100),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1470,(R Z6163 u118 118),Z1470,Z1470⟩,⟨(R u113 Z2633 113),(R Z6801 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3434,(R Z7698 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5430 u26 26) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6306,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2880,(R Z7132 u98 98),Z2880,Z2880⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4774 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1075 u81 81),(R (R Z5714 u36 36) u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2189,(R (R Z6542 u98 98) u104 104),Z2189,Z2189⟩,⟨Z3114,(R Z7291 u82 82),Z3114,Z3114⟩⟩,⟨⟨Z359,(R (R Z5114 u26 26) u90 90),Z359,Z359⟩,⟨Z1280,(R Z5973 u88 88),Z1280,Z1280⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6684 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z7528 u88 88) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z669,(R (R (R (R Z5330 u26 26) u36 36) u90 90) u100 100),Z669,Z669⟩,⟨Z1502,(R Z6190 u82 82),Z1502,Z1502⟩,⟨Z2684,(R Z6837 u118 118),Z2684,Z2684⟩,⟨Z3496,(R (R (R Z7752 u98 98) u104 104) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z934,(R (R Z5510 u26 26) u90 90),Z934,Z934⟩,⟨Z1887,(R Z6368 u88 88),Z1887,Z1887⟩,⟨(R u49 Z2932 49),(R (R Z7181 u82 82) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3733⟩⟩,⟨⟨⟨Z179,(R (R Z4813 u26 26) u90 90),Z179,Z179⟩,⟨Z1130,(R (R Z5764 u36 36) u100 100),Z1130,Z1130⟩,⟨(R u12 Z2246 12),(R Z6568 u98 98),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u63 Z3139 63),(R Z7336 u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5194 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,Z6008,Z1376,Z1376⟩,⟨(R u113 Z2525 113),Z6747,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),(R (R Z7551 u88 88) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u110 Z716 110),Z5366,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1541,(R Z6214 u82 82),Z1541,Z1541⟩,⟨(R u113 Z2744 113),(R Z7041 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3550⟩,⟨⟨Z971,(R (R Z5537 u26 26) u90 90),Z971,Z971⟩,⟨Z2040,(R Z6410 u98 98),Z2040,Z2040⟩,⟨(R Z2989 u26 26),(R (R Z7204 u82 82) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4860 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,(R (R Z5780 u36 36) u100 100),Z1181,Z1181⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6612 u101 101),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3195,(R Z7410 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5229 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1425,Z6118,Z1425,Z1425⟩,⟨(R u49 Z2550 49),Z6767,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,(R Z7647 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z751 79),Z5402,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6248,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2840 127),(R Z7090 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3613⟩,⟨⟨Z987,(R (R Z5562 u26 26) u90 90),Z987,Z987⟩,⟨Z2113,Z6452,Z2113,Z2113⟩,⟨(R u63 Z3025 63),(R (R Z7231 u82 82) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z995,(R (R Z5571 u26 26) u90 90),Z995,Z995⟩,⟨(R Z2131 u97 97),(R Z6462 u101 101),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u127 Z3050 127),(R Z7237 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u70 Z281 70),(R (R Z4865 u36 36) u100 100),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1187,(R (R Z5785 u36 36) u100 100),Z1187,Z1187⟩,⟨(R u110 Z2327 110),(R (R Z6623 u101 101) u118 118),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u110 Z3209 110),(R (R Z7472 u104 104) u118 118),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5237 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1442 u90 90),Z6134,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2595 49),(R Z6777 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3357,(R Z7670 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z757 79),Z5416,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1630,(R Z6267 u104 104),Z1630,Z1630⟩,⟨(R u127 Z2850 127),(R Z7108 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1048 u17 17),(R (R Z5613 u36 36) u100 100),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u110 Z2163 110),Z6510,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3099,(R (R (R Z7265 u82 82) u101 101) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5088 u26 26) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1204,(R Z5898 u88 88),Z1204,Z1204⟩,⟨(R u110 (R u102 Z2392 102) 110),Z6662,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R u63 Z3244 63),(R Z7513 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z620 15),Z5295,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1481,(R Z6172 u82 82),Z1481,Z1481⟩,⟨Z2656,(R Z6816 u118 118),Z2656,Z2656⟩,⟨Z3458,(R (R Z7716 u104 104) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5454 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6330,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z7158,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4784,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1081,Z5734,Z1081,Z1081⟩,⟨Z2219,(R Z6550 u98 98),Z2219,Z2219⟩,⟨Z3119,(R Z7308 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z5149 u36 36) u100 100),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1287 u81 81),Z5983,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2477 u46 46),(R Z6704 u118 118),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3263 127),(R Z7536 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z5337 u26 26) u90 90),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1510,(R Z6199 u82 82),Z1510,Z1510⟩,⟨Z2695,(R Z6843 u98 98),Z2695,Z2695⟩,⟨Z3508,(R Z7762 u98 98),Z3508,Z3508⟩⟩,⟨⟨(R Z943 u17 17),(R (R Z5518 u26 26) u90 90),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z1977,(R Z6382 u88 88),Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4819 u26 26) u90 90),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1148,(R (R Z5769 u36 36) u100 100),Z1148,Z1148⟩,⟨(R u12 Z2255 12),Z6579,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u127 Z3154 127),(R Z7380 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z452 65),Z5205,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R Z6023 u118 118),Z1393,Z1393⟩,⟨(R u113 Z2534 113),(R Z6752 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),(R (R Z7564 u88 88) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5375 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1550,(R Z6224 u82 82),Z1550,Z1550⟩,⟨Z2775,(R (R Z7051 u82 82) u118 118),Z2775,Z2775⟩,Z3561⟩,⟨⟨Z976,(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),Z976,Z976⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6424 u104 104),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3002,(R (R Z7209 u82 82) u88 88),Z3002,Z3002⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1016,(R (R Z5578 u26 26) u90 90),Z1016,Z1016⟩,⟨Z2136,(R Z6468 u104 104),Z2136,Z2136⟩,⟨(R u127 Z3061 127),(R (R Z7241 u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z4879,(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨Z1191,Z5840,Z1191,Z1191⟩,⟨(R u110 (R u102 Z2379 102) 110),(R Z6631 u104 104),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨Z3216,(R Z7490 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z557 79),Z5265,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6140 u101 101),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2609 49),(R Z6791 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3394,(R Z7680 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5420 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1653 u88 88),Z6284,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2860,Z7117,Z2860,Z2860⟩,Z3633⟩⟩,⟨⟨⟨Z88,Z4753,Z88,Z88⟩,⟨Z1063,(R (R Z5671 u36 36) u100 100),Z1063,Z1063⟩,⟨(R u110 Z2169 110),(R Z6526 u118 118),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3107,(R (R Z7275 u82 82) u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5103 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1248,Z5958,Z1248,Z1248⟩,⟨Z2401,(R Z6668 u118 118),Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R Z7519 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5316,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1491,(R (R Z6179 u82 82) u88 88),Z1491,Z1491⟩,⟨(R Z2670 u36 36),(R Z6822 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3465,(R Z7730 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R (R Z886 u17 17) u26 26),(R (R Z5467 u36 36) u100 100),(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨Z1809,(R Z6352 u88 88),Z1809,Z1809⟩,⟨(R u49 Z2914 49),(R Z7170 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4789 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1089,Z5748,Z1089,Z1089⟩,⟨Z2236,(R Z6559 u98 98),Z2236,Z2236⟩,⟨Z3123,(R (R Z7313 u88 88) u104 104),Z3123,Z3123⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5153 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,Z5995,Z1356,Z1356⟩,⟨(R Z2505 u104 104),(R Z6712 u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3268 63),(R (R Z7543 u88 88) u101 101),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u70 Z705 70),Z5345,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1520,(R (R Z6204 u82 82) u101 101),Z1520,Z1520⟩,⟨(R Z2699 u100 100),(R Z6872 u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3527,(R (R Z7825 u104 104) u118 118),Z3527,Z3527⟩⟩,⟨⟨Z951,(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),Z951,Z951⟩,⟨Z2022,(R (R Z6395 u88 88) u118 118),Z2022,Z2022⟩,⟨(R u113 Z2958 113),(R Z7193 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4825 u26 26) u90 90),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1167,(R (R Z5773 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2271,Z6592,Z2271,Z2271⟩,⟨(R u127 Z3165 127),(R (R Z7401 u88 88) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5212 u36 36) u100 100),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1401,(R Z6103 u82 82),Z1401,Z1401⟩,⟨(R u49 Z2543 49),(R (R Z6756 u82 82) u101 101),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3300 127),(R Z7612 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5379 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6230 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2811 63),(R Z7080 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3578⟩,⟨⟨Z980,(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),Z980,Z980⟩,⟨Z2095,Z6432,Z2095,Z2095⟩,⟨(R Z3013 u90 90),(R (R Z7214 u82 82) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1021 u88 88),(R (R Z5585 u26 26) u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2144,Z6476,Z2144,Z2144⟩,⟨Z3086,(R Z7247 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),(R (R Z5059 u26 26) u90 90),(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1195,Z5855,Z1195,Z1195⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z6636 u104 104),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u63 Z3232 63),(R Z7501 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5270 u36 36) u100 100),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1465,Z6150,Z1465,Z1465⟩,⟨(R u113 Z2623 113),(R (R Z6796 u88 88) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,(R Z7694 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5425 u26 26) u90 90),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z1657 u88 88),Z6298,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2874,(R Z7126 u118 118),Z2874,Z2874⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4769,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1071 u81 81),(R (R Z5711 u36 36) u100 100),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2178,(R (R Z6538 u98 98) u101 101),Z2178,Z2178⟩,⟨Z3111,(R (R Z7285 u82 82) u118 118),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5108 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1273,Z5966,Z1273,Z1273⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6680,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),(R (R (R Z7524 u88 88) u98 98) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5327 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1497,(R Z6186 u82 82),Z1497,Z1497⟩,⟨Z2678,(R Z6829 u98 98),Z2678,Z2678⟩,⟨Z3491,(R (R (R Z7741 u98 98) u101 101) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z917,(R (R Z5472 u36 36) u100 100),Z917,Z917⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z6363 u88 88) u98 98),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u49 Z2927 49),(R Z7176 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4802,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u70 Z1110 70),(R (R Z5761 u36 36) u100 100),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2241,(R (R Z6564 u98 98) u118 118),Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R Z7319 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),Z5171,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,(R Z6003 u104 104),Z1370,Z1370⟩,⟨(R u49 Z2515 49),Z6737,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R (R Z7547 u88 88) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u110 (R u70 Z712 70) 110),Z5360,(R u110 (R u70 Z712 70) 110),(R u110 (R u70 Z712 70) 110)⟩,⟨Z1529,(R Z6210 u82 82),Z1529,Z1529⟩,⟨(R u49 Z2707 49),(R Z6883 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3543⟩,⟨⟨(R Z967 u81 81),(R (R Z5531 u26 26) u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2028 u104 104),(R Z6400 u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2977,(R Z7201 u82 82),Z2977,Z2977⟩,Z3765⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4849 u36 36) u100 100),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1177 u88 88),(R (R Z5777 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z6603 u101 101) u104 104),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3182,(R Z7406 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5224 u26 26) u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1412,(R Z6114 u88 88),Z1412,Z1412⟩,⟨(R u49 Z2547 49),(R (R Z6762 u82 82) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3322,(R Z7641 u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z748 79),Z5398,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6240 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2829,(R (R Z7085 u88 88) u98 98),Z2829,Z2829⟩,Z3595⟩,⟨⟨Z984,(R (R Z5559 u26 26) u90 90),Z984,Z984⟩,⟨(R Z2108 u33 33),(R Z6444 u118 118),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R Z3017 u90 90),(R Z7227 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1026,Z5606,Z1026,Z1026⟩,⟨Z2151,Z6492,Z2151,Z2151⟩,⟨Z3094,(R (R Z7254 u82 82) u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5074 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1199,Z5861,Z1199,Z1199⟩,⟨(R u110 (R u102 Z2388 102) 110),(R Z6650 u104 104),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u63 Z3237 63),(R Z7509 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u12 Z590 12),(R (R Z5274 u36 36) u100 100),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1471,(R Z6164 u118 118),Z1471,Z1471⟩,⟨(R u113 Z2634 113),(R Z6803 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,Z7700,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5433 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6310 u98 98),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨Z2881,(R (R Z7135 u98 98) u118 118),Z2881,Z2881⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4776,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,(R (R Z5715 u36 36) u100 100),Z1076,Z1076⟩,⟨Z2191,(R (R Z6543 u98 98) u104 104),Z2191,Z2191⟩,⟨Z3115,(R (R Z7292 u82 82) u118 118),Z3115,Z3115⟩⟩,⟨⟨Z363,(R (R Z5128 u36 36) u100 100),Z363,Z363⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5974 u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6686,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3258 127),(R (R (R Z7529 u88 88) u98 98) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z671,(R (R Z5332 u26 26) u90 90),Z671,Z671⟩,⟨Z1503,(R Z6191 u82 82),Z1503,Z1503⟩,⟨Z2686,Z6838,Z2686,Z2686⟩,⟨Z3498,(R (R Z7753 u98 98) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z935,(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),Z935,Z935⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R Z6372 u88 88) u101 101),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u113 Z2940 113),(R Z7183 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3735⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4814 u26 26) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1135,(R (R Z5765 u36 36) u100 100),Z1135,Z1135⟩,⟨Z2248,(R Z6571 u101 101),Z2248,Z2248⟩,⟨(R u63 Z3140 63),Z7338,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z446 65),Z5196,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z6012,Z1388,Z1388⟩,⟨(R u113 Z2526 113),(R Z6748 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R Z7556 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u110 (R u70 Z717 70) 110),Z5370,(R u110 (R u70 Z717 70) 110),(R u110 (R u70 Z717 70) 110)⟩,⟨Z1542,(R Z6215 u82 82),Z1542,Z1542⟩,⟨(R (R Z2750 u101 101) u118 118),(R Z7042 u82 82),(R (R Z2750 u101 101) u118 118),(R (R Z2750 u101 101) u118 118)⟩,Z3551⟩,⟨⟨Z972,(R (R Z5538 u26 26) u90 90),Z972,Z972⟩,⟨Z2050,(R Z6412 u98 98),Z2050,Z2050⟩,⟨(R Z2990 u26 26),(R (R (R Z7205 u82 82) u88 88) u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4861 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1183,(R (R Z5781 u36 36) u100 100),Z1183,Z1183⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6618 u101 101),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R Z3198 u46 46),(R Z7432 u118 118),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z512,(R (R Z5231 u26 26) u90 90),Z512,Z512⟩,⟨Z1427,Z6124,Z1427,Z1427⟩,⟨(R u49 Z2551 49),(R Z6769 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,(R (R Z7650 u98 98) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z752 79),Z5404,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1606,(R Z6254 u98 98),Z1606,Z1606⟩,⟨(R u127 Z2841 127),(R Z7092 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3614⟩,⟨⟨Z988,(R (R Z5563 u26 26) u90 90),Z988,Z988⟩,⟨Z2119,(R Z6454 u98 98),Z2119,Z2119⟩,⟨(R u63 Z3036 63),(R Z7232 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3859,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1004,(R (R Z5573 u26 26) u90 90),Z1004,Z1004⟩,⟨(R Z2133 u97 97),(R Z6464 u101 101),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u127 Z3051 127),(R (R Z7238 u82 82) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),(R (R Z4866 u36 36) u100 100),(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1188,(R (R Z5786 u36 36) u100 100),Z1188,Z1188⟩,⟨(R u110 Z2328 110),(R Z6626 u101 101),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3210,(R Z7481 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z551 79),Z5245,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6135,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2597 49),(R Z6779 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3359,Z7673,Z3359,Z3359⟩⟩,⟨⟨Z758,Z5417,Z758,Z758⟩,⟨Z1631,Z6272,Z1631,Z1631⟩,⟨(R u127 Z2852 127),Z7112,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3886,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1051,(R (R Z5614 u36 36) u100 100),Z1051,Z1051⟩,⟨Z2165,Z6512,Z2165,Z2165⟩,⟨Z3101,(R (R Z7267 u82 82) u101 101),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5092 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1205,(R Z5915 u98 98),Z1205,Z1205⟩,⟨(R u110 Z2393 110),Z6664,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u63 Z3247 63),(R (R Z7515 u88 88) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),Z5310,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,(R Z6174 u82 82),Z1482,Z1482⟩,⟨Z2665,Z6817,Z2665,Z2665⟩,⟨Z3460,(R Z7721 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z794 79),Z5461,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6338,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7162,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4785 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1083,Z5737,Z1083,Z1083⟩,⟨Z2223,(R Z6551 u98 98),Z2223,Z2223⟩,⟨Z3120,(R Z7309 u88 88),Z3120,Z3120⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z5150 u36 36) u100 100),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1341,Z5984,Z1341,Z1341⟩,⟨(R Z2478 u46 46),Z6706,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u63 Z3265 63),(R (R Z7537 u88 88) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z695 u6 6) u46 46),(R (R Z5339 u26 26) u90 90),(R (R Z695 u6 6) u46 46),(R (R Z695 u6 6) u46 46)⟩,⟨Z1514,(R Z6200 u82 82),Z1514,Z1514⟩,⟨(R Z2696 u100 100),(R (R Z6846 u98 98) u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3510,(R Z7767 u98 98),Z3510,Z3510⟩⟩,⟨⟨Z948,(R (R Z5519 u26 26) u90 90),Z948,Z948⟩,⟨Z1978,(R Z6384 u88 88),Z1978,Z1978⟩,⟨(R u113 Z2953 113),(R Z7190 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4821 u26 26) u90 90),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1153,(R (R Z5770 u36 36) u100 100),Z1153,Z1153⟩,⟨(R u12 Z2258 12),Z6580,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u127 Z3162 127),Z7389,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z455,Z5207,Z455,Z455⟩,⟨Z1394,(R Z6024 u118 118),Z1394,Z1394⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z6753 u82 82),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u127 Z3297 127),(R Z7565 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5376 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1551 u90 90),(R (R Z6226 u82 82) u118 118),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R Z2776 u38 38),(R Z7052 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3572⟩,⟨⟨Z977,(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100),Z977,Z977⟩,⟨Z2083,Z6426,Z2083,Z2083⟩,⟨Z3003,(R (R Z7210 u82 82) u88 88),Z3003,Z3003⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5580 u26 26) u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2138,Z6470,Z2138,Z2138⟩,⟨(R u127 Z3063 127),(R Z7243 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z4880,(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1192,Z5843,Z1192,Z1192⟩,⟨(R u110 Z2380 110),(R Z6632 u104 104),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u110 Z3219 110),(R (R Z7491 u88 88) u98 98),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R Z562 u76 76),Z5266,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1447,(R Z6143 u104 104),Z1447,Z1447⟩,⟨(R u49 Z2610 49),(R Z6793 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,Z7681,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1654 u88 88),(R Z6288 u118 118),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2871,(R Z7118 u98 98),Z2871,Z2871⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4754 u26 26) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1064,Z5693,Z1064,Z1064⟩,⟨Z2172,Z6530,Z2172,Z2172⟩,⟨Z3108,(R (R (R Z7276 u82 82) u104 104) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5104 u26 26) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z5962 u82 82),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6670,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z7520 u88 88) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5317 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1494,(R (R Z6180 u82 82) u88 88),Z1494,Z1494⟩,⟨(R Z2671 u36 36),Z6824,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3467,(R (R Z7734 u98 98) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z887 u17 17),(R (R Z5469 u36 36) u100 100),(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6354 u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u49 Z2920 49),Z7171,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3696⟩⟩,⟨⟨⟨Z141,Z4796,Z141,Z141⟩,⟨Z1091,Z5749,Z1091,Z1091⟩,⟨Z2237,(R Z6560 u98 98),Z2237,Z2237⟩,⟨Z3124,(R Z7315 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5154 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,Z5996,Z1364,Z1364⟩,⟨(R u49 Z2509 49),(R Z6731 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),(R (R (R Z7544 u88 88) u101 101) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u110 (R u70 Z706 70) 110),Z5350,(R u110 (R u70 Z706 70) 110),(R u110 (R u70 Z706 70) 110)⟩,⟨(R Z1522 u26 26),(R (R Z6206 u82 82) u104 104),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2700,Z6875,Z2700,Z2700⟩,⟨Z3536,Z7836,Z3536,Z3536⟩⟩,⟨⟨(R Z964 u81 81),(R (R Z5525 u26 26) u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R Z2024 u101 101) u104 104),(R (R Z6396 u88 88) u118 118),(R (R Z2024 u101 101) u104 104),(R (R Z2024 u101 101) u104 104)⟩,⟨Z2961,(R (R Z7195 u82 82) u104 104),Z2961,Z2961⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4827,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1168,(R (R Z5774 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2274,(R Z6595 u118 118),Z2274,Z2274⟩,⟨(R u127 Z3166 127),(R Z7402 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z484 u26 26),Z5214,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u12 Z1402 12),(R Z6104 u82 82),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u49 Z2544 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,(R Z7633 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5380 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6231 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2814 63),Z7081,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3589⟩,⟨⟨Z981,(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),Z981,Z981⟩,⟨(R Z2104 u33 33),Z6438,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3014 u90 90),(R Z7215 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3875,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5591,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2145,(R Z6486 u118 118),Z2145,Z2145⟩,⟨Z3087,(R (R Z7248 u82 82) u98 98),Z3087,Z3087⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z5062,(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1196,Z5856,Z1196,Z1196⟩,⟨(R u110 Z2384 110),(R Z6643 u104 104),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u63 Z3233 63),(R (R Z7502 u88 88) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z5271 u36 36) u100 100),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1466,Z6160,Z1466,Z1466⟩,⟨(R u113 Z2624 113),(R (R Z6798 u88 88) u101 101),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3432,(R (R Z7695 u98 98) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5427 u26 26) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6300,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨Z2875,Z7127,Z2875,Z2875⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4770 u26 26) u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1072 u81 81),(R (R Z5712 u36 36) u100 100),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u110 Z2181 110),(R (R Z6539 u98 98) u101 101),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z3112,(R Z7286 u82 82),Z3112,Z3112⟩⟩,⟨⟨Z349,(R (R Z5111 u26 26) u90 90),Z349,Z349⟩,⟨Z1274,Z5968,Z1274,Z1274⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6682 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z7525 u88 88) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5328 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,(R Z6188 u82 82),Z1499,Z1499⟩,⟨Z2680,(R Z6832 u104 104),Z2680,Z2680⟩,⟨Z3493,(R (R Z7743 u98 98) u101 101),Z3493,Z3493⟩⟩,⟨⟨Z922,Z5504,Z922,Z922⟩,⟨(R Z1817 u97 97),(R (R Z6364 u88 88) u98 98),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2929 49),(R Z7177 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3710⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4803 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R Z5762 u36 36) u100 100),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2242,(R Z6566 u98 98),Z2242,Z2242⟩,⟨(R u63 Z3128 63),Z7332,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),Z5178,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1371,(R Z6004 u104 104),Z1371,Z1371⟩,⟨(R u49 Z2518 49),(R Z6738 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),(R (R Z7549 u88 88) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u70 Z714 70),Z5361,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1530,(R Z6211 u82 82),Z1530,Z1530⟩,⟨(R u49 Z2719 49),(R Z7038 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3545⟩,⟨⟨(R Z969 u81 81),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2038,Z6402,Z2038,Z2038⟩,⟨Z2986,(R (R Z7202 u82 82) u88 88),Z2986,Z2986⟩,Z3767⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4851,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1179 u88 88),(R (R Z5778 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2291 u76 76),(R Z6608 u101 101),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3188,(R Z7408 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u12 Z1413 12),(R Z6115 u88 88),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u49 Z2548 49),(R Z6763 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,Z7642,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z749 79),Z5399,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6244,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2834 127),(R (R Z7088 u88 88) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3596⟩,⟨⟨Z985,(R (R Z5560 u26 26) u90 90),Z985,Z985⟩,⟨Z2110,Z6446,Z2110,Z2110⟩,⟨Z3018,(R (R Z7228 u82 82) u98 98),Z3018,Z3018⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,(R (R Z5609 u36 36) u100 100),Z1038,Z1038⟩,⟨Z2152,(R Z6494 u98 98),Z2152,Z2152⟩,⟨Z3095,(R (R (R Z7255 u82 82) u98 98) u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z5078 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1200,Z5864,Z1200,Z1200⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z6651 u104 104),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u63 Z3238 63),(R (R Z7510 u88 88) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u12 Z591 12),(R (R Z5275 u36 36) u100 100),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨Z1478,Z6166,Z1478,Z1478⟩,⟨(R u113 Z2635 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3451,(R Z7703 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z787 79),Z5436,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6316,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7136 u98 98),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4780,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1077,(R (R Z5716 u36 36) u100 100),Z1077,Z1077⟩,⟨Z2204,(R (R Z6544 u98 98) u104 104),Z2204,Z2204⟩,⟨Z3116,(R Z7293 u88 88),Z3116,Z3116⟩⟩,⟨⟨Z372,(R (R Z5138 u36 36) u100 100),Z372,Z372⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5975 u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2454,Z6688,Z2454,Z2454⟩,⟨(R u127 Z3259 127),(R (R Z7530 u88 88) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z683,(R (R Z5333 u26 26) u90 90),Z683,Z683⟩,⟨Z1504,(R (R Z6194 u82 82) u98 98),Z1504,Z1504⟩,⟨Z2688,(R Z6839 u98 98),Z2688,Z2688⟩,⟨Z3500,(R Z7754 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R Z939 u17 17),(R (R Z5514 u26 26) u90 90),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R Z6375 u88 88) u104 104),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u113 Z2943 113),(R Z7185 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3737⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4815 u26 26) u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1136,(R (R Z5766 u36 36) u100 100),Z1136,Z1136⟩,⟨(R u12 Z2249 12),(R Z6572 u101 101),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u127 Z3151 127),Z7340,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z447 65),Z5197,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,Z6018,Z1389,Z1389⟩,⟨(R u113 Z2527 113),(R Z6749 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),(R Z7558 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z730 15),Z5371,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1547 u90 90),(R Z6216 u82 82),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2762,(R (R Z7043 u82 82) u98 98),Z2762,Z2762⟩,Z3553⟩,⟨⟨Z973,(R (R Z5539 u26 26) u90 90),Z973,Z973⟩,⟨(R (R Z2051 u36 36) u38 38),Z6416,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2991 u26 26),(R (R Z7206 u82 82) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3793⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z4862 u36 36) u100 100),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1184,(R (R Z5782 u36 36) u100 100),Z1184,Z1184⟩,⟨Z2295,(R Z6619 u101 101),Z2295,Z2295⟩,⟨(R Z3200 u46 46),(R Z7437 u104 104),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5232 u26 26) u90 90),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1429,Z6126,Z1429,Z1429⟩,⟨(R u113 Z2569 113),(R Z6772 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3328,(R Z7651 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z753 79),Z5406,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1617,(R Z6256 u98 98),Z1617,Z1617⟩,⟨(R u127 Z2846 127),(R (R Z7093 u88 88) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3615⟩,⟨⟨Z989,(R (R Z5565 u26 26) u90 90),Z989,Z989⟩,⟨Z2121,(R Z6456 u98 98),Z2121,Z2121⟩,⟨(R u63 Z3037 63),(R Z7233 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26738 ok26738)
