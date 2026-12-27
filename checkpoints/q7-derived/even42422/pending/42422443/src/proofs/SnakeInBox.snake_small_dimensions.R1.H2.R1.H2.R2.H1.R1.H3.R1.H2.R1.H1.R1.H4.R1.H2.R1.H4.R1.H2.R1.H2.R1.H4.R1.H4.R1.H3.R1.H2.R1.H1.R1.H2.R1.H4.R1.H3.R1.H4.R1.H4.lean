import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s25364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878297594512916496) (lf 57349) (lf 57349)) (node (lf 3825524745) (lf 9298023804341949300790) (lf 3825524745) (lf 3825524745)) (node (lf 6107619411) (lf 1099000918718709842) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 7453331373773036159014) (lf 2023543) (lf 2023543))) (node (node (lf 9597722763) (lf 963877534855512118) (lf 9597722763) (lf 9597722763)) (node (lf 12550856883) (lf 8855401038958056620110) (lf 12550856883) (lf 12550856883)) (node (lf 120410684874907) (lf 9002812823478508863496) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527037) (lf 8560280139982768406578) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1220755) (lf 1080983768276009050) (lf 1220755) (lf 1220755)) (node (lf 1548349) (lf 860280997248581652) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 7453367388276404027404) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 9003056064037875679324) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939732) (lf 8264925057125391384604) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14430036103) (lf 122608163455024) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930637) (lf 828753594659684388) (lf 68727060930637) (lf 68727060930637)) (lf 3490125))) (node (node (node (lf 1597575) (lf 1116999919636250640) (lf 1597575) (lf 1597575)) (node (lf 10994736881380318601250) (lf 9298276008120105762874) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 679957) (lf 7231754255613330292744) (lf 679957) (lf 679957)) (node (lf 8121131113) (lf 8117414162626811232298) (lf 8121131113) (lf 8121131113))) (node (node (lf 10537246859) (lf 1135014320964337722) (lf 10537246859) (lf 10537246859)) (node (lf 103366442500244) (lf 666607518017028104) (lf 103366442500244) (lf 103366442500244)) (node (lf 68725718605853) (lf 8560172030501967134728) (lf 68725718605853) (lf 68725718605853)) (node (lf 909407) (lf 8707908139066776682552) (lf 909407) (lf 909407))) (node (node (lf 14429905047) (lf 7084252365015470014480) (lf 14429905047) (lf 14429905047)) (node (lf 12953559197) (lf 990873288258060308) (lf 12953559197) (lf 12953559197)) (node (lf 16443613413) (lf 8707854071681992327180) (lf 16443613413) (lf 16443613413)) (lf 3522847)) (node (node (lf 1564827) (lf 963856087936237596) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385855918146) (lf 882803389875388466) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194347) (lf 129749620228132) (lf 16175194347) (lf 16175194347)) (lf 3490139))) (node (node (node (lf 4630814725) (lf 1008895937198424092) (lf 4630814725) (lf 4630814725)) (node (lf 15839084684) (lf 8855401031261475225664) (lf 15839084684) (lf 15839084684)) (node (lf 7852302357) (lf 747672307484622856) (lf 7852302357) (lf 7852302357)) (node (lf 1153058410180968632) (lf 945863679390810160) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13892706439) (lf 1116999922857476160) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418983) (lf 1004423672310235144) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520860) (lf 8707529812508821061644) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445859000902036996286) (lf 9003002003250161090620) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107144219) (lf 8855274904083629555728) (lf 6107144219) (lf 6107144219)) (node (lf 35738222010417) (lf 97862910623780) (lf 35738222010417) (lf 35738222010417)) (node (lf 9076870068535266164902) (lf 828743699055116308) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522863)) (node (node (lf 12953329821) (lf 9150593952646429409308) (lf 12953329821) (lf 12953329821)) (node (lf 51132458688525) (lf 990899676537126980) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577380161132188991536) (lf 945863679390810148) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3285391))) (node (node (node (lf 13355835527) (lf 963877534318641198) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 1135020364117164108) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 991329) (lf 7453232278088559411208) (lf 991329) (lf 991329)) (node (lf 68727329366077) (lf 1062977062656868400) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570453523) (lf 963883583041880142) (lf 5570453523) (lf 5570453523)) (node (lf 2039993) (lf 891789698409218060) (lf 2039993) (lf 2039993)) (node (lf 1153045214564941984) (lf 945832893065068556) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018097) (lf 9003002007648207601732) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127537679366701088780) (lf 8043708236831480463376) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 129749620613156) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 8117450179329202356244) (lf 7315742795) (lf 7315742795)) (lf 3178821)) (node (node (lf 3691372583) (lf 1080959575597350958) (lf 3691372583) (lf 3691372583)) (node (lf 13893197967) (lf 990902975072010314) (lf 13893197967) (lf 13893197967)) (node (lf 16577880243) (lf 6936741474914936373286) (lf 16577880243) (lf 16577880243)) (lf 3391869)))) (node (node (node (node (lf 548869) (lf 878307490117713936) (lf 548869) (lf 548869)) (node (lf 3288637449) (lf 864793388137316410) (lf 3288637449) (lf 3288637449)) (node (lf 133605361377491) (lf 1098999263142862940) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 8560172046994641551398) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476787339) (lf 1080963977066709046) (lf 11476787339) (lf 11476787339)) (node (lf 16308986035) (lf 9298140911126400680014) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029609626) (lf 7748461248061741924360) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131196) (lf 7748515317645549535288) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1220741) (lf 1135026965952036954) (lf 1220741) (lf 1220741)) (node (lf 68723839311901) (lf 860285395295158292) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 8707745985290935238668) (lf 7315726437) (lf 7315726437)) (lf 3408145)) (node (node (lf 270351) (lf 819740899189112860) (lf 270351) (lf 270351)) (node (lf 1908935) (lf 108858027065392) (lf 1908935) (lf 1908935)) (node (lf 16175177963) (lf 1044926379994693668) (lf 16175177963) (lf 16175177963)) (lf 3490127))) (node (node (node (lf 1335443) (lf 819744752848519196) (lf 1335443) (lf 1335443)) (node (lf 11745452171) (lf 1008911876090331200) (lf 11745452171) (lf 11745452171)) (node (lf 7852417093) (lf 8559919828922833928200) (lf 7852417093) (lf 7852417093)) (node (lf 136905775554793) (lf 882803388063301680) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 702640716170477700) (lf 927848738507571264) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134153036562580) (lf 860278797419986952) (lf 134153036562580) (lf 134153036562580)) (node (lf 68725987057741) (lf 8117477194329896861704) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105583) (lf 7748515319844572790844) (lf 2105583) (lf 2105583))) (node (node (lf 10805747849) (lf 9150287701274697891856) (lf 10805747849) (lf 10805747849)) (node (lf 2072765) (lf 1044957719029415956) (lf 2072765) (lf 2072765)) (node (lf 7047274535) (lf 81367081975828) (lf 7047274535) (lf 7047274535)) (lf 3260709)) (node (node (lf 1826967) (lf 1116978477548535836) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 945857083193573432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 945853783786012708) (lf 16040943791) (lf 16040943791)) (lf 3408225))) (node (node (node (lf 10000375941) (lf 1116999920441557020) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 9150566950839874437184) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 882780298319003656) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332443) (lf 1098986069003108400) (lf 8255332443) (lf 8255332443))) (node (node (lf 26939175837705) (lf 117660831105100) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651826838) (lf 1098953083654496264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 882782497342259212) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 9002902928456405270596) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361547) (lf 7896071233846752313360) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288176160) (lf 107758515421220) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8121098345) (lf 1044916484390125588) (lf 8121098345) (lf 8121098345)) (lf 3424567)) (node (node (lf 1843361) (lf 9150404811357684154414) (lf 1843361) (lf 1843361)) (node (lf 59928551661581) (lf 1062957271447494724) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419347177) (lf 1098986069003108388) (lf 141303419347177) (lf 141303419347177)) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 1008913530592428078) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288719377) (lf 1117010363385823308) (lf 3288719377) (lf 3288719377)) (node (lf 67626206978123) (lf 846751500763267080) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 7748479285549995622450) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161191059) (lf 1080977171206242382) (lf 14161191059) (lf 14161191059)) (node (lf 67624059232307) (lf 945832893937762316) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892581) (lf 1098955282677366796) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 8707773038774536716358) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914386186381) (lf 8265105194513416765456) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 134155384815652) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 7748542319452104507412) (lf 16846266603) (lf 16846266603)) (lf 3211591)) (node (node (lf 819750800901554310) (lf 8855401021365870575662) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1843407) (lf 1044957722653294666) (lf 1843407) (lf 1843407)) (node (lf 9224480056519836713138) (lf 828753594659766310) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 927848735286345744) (lf 1106053) (lf 1106053)) (node (lf 7046733833) (lf 9298023806540972556346) (lf 7046733833) (lf 7046733833)) (node (lf 1089990970954113218) (lf 1099005860212703327) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130743) (lf 8560199068592405823526) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624500363) (lf 102265520750650) (lf 13624500363) (lf 13624500363)) (node (lf 16443187379) (lf 9298140915524447191126) (lf 16443187379) (lf 16443187379)) (node (lf 53332555817037) (lf 9002839845076273135624) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445872510601273245884) (lf 9002893914660080746552) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1237139) (lf 1135030262339436640) (lf 1237139) (lf 1237139)) (node (lf 12685107357) (lf 882786897200971796) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 7748542315054057996300) (lf 7315693637) (lf 7315693637)) (lf 3277077)) (node (node (lf 86441664369572614215221262) (lf 864776895462899740) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613961) (lf 120952655151152) (lf 1613961) (lf 1613961)) (node (lf 16980484325) (lf 97859890708516) (lf 16980484325) (lf 16980484325)) (lf 3178841))) (node (node (node (lf 1409359877) (lf 878307490923020316) (lf 1409359877) (lf 1409359877)) (node (lf 15771984011) (lf 7896134310629814681664) (lf 15771984011) (lf 15771984011)) (node (lf 958557) (lf 6124985639985762959368) (lf 958557) (lf 958557)) (node (lf 141303956283577) (lf 909828284765110320) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5301739535) (lf 1008911880586788928) (lf 5301739535) (lf 5301739535)) (node (lf 65424633258023) (lf 882780300131205128) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369885) (lf 8560235080896750436360) (lf 8389369885) (lf 8389369885)) (node (lf 2056431) (lf 7453376421863937851452) (lf 2056431) (lf 2056431))) (node (node (lf 828750302433935496) (lf 783705505100316688) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 516155) (lf 1098983322371915796) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 882786895388770324) (lf 16577798375) (lf 16577798375)) (lf 3162411)) (node (node (lf 2214830097) (lf 8265069172313467502620) (lf 2214830097) (lf 2214830097)) (node (lf 981897982089117834) (lf 909830485197799484) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8855513644349823500462) (lf 909828284765110308) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539297))) (node (node (node (lf 1105927) (lf 837765199141748782) (lf 1105927) (lf 1105927)) (node (lf 61026049810471) (lf 9298167925027583557696) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553951430) (lf 990866690986508296) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599003) (lf 1062960569982206000) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035244966473436872712) (lf 123158389325900) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 8120639543) (lf 76972189581324) (lf 8120639543) (lf 8120639543)) (node (lf 1843423) (lf 1044912086343516172) (lf 1843423) (lf 1843423)) (node (lf 8658034753) (lf 8707773037675025088580) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111123) (lf 9150449830861283524624) (lf 14698111123) (lf 14698111123)) (node (lf 9445602264933595545760) (lf 111057050353700) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712016103) (lf 7748434233061047418900) (lf 16712016103) (lf 16712016103)) (lf 3350935)) (node (node (lf 303139) (lf 7896071250339426730030) (lf 303139) (lf 303139)) (node (lf 12249124504285601153036) (lf 1099000917779185732) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1153054011731837160) (lf 1044950569250865188) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3252619))) (node (node (node (lf 1122439) (lf 1116999921649516590) (lf 1122439) (lf 1122439)) (node (lf 62125695688721) (lf 1080987063388209228) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584825608357357895706) (lf 990866690986606600) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 9002893911361545863218) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161240211) (lf 1135020368882270286) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 1044957718492545036) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 8117396131735627300876) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 9002956974950468698186) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682637) (lf 8855446040869469945872) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 909818390569893926) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 8117513229723985657876) (lf 16040943787) (lf 16040943787)) (lf 3162443)) (node (node (lf 8486322024707295297670) (lf 9298167915131978907694) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101190289) (lf 1098989367538212938) (lf 15101190289) (lf 15101190289)) (node (lf 139104933028083) (lf 990883183661023270) (lf 139104933028083) (lf 139104933028083)) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 1008895936393117712) (lf 1597573) (lf 1597573)) (node (lf 7046897673) (lf 1116994970222952506) (lf 7046897673) (lf 7046897673)) (node (lf 8929206034056095482002) (lf 630578717038575624) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 909820588183650346) (lf 16577781943) (lf 16577781943))) (node (node (lf 81000833945388945089052676) (lf 1008908582051905594) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12685090965) (lf 9150593986731289870426) (lf 12685090965) (lf 12685090965)) (node (lf 8389369947) (lf 9002857859474782650376) (lf 8389369947) (lf 8389369947)) (node (lf 1007735) (lf 9002920936257845018680) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 1135039058432458864) (lf 12282159251) (lf 12282159251)) (node (lf 139100906021021) (lf 909808494965243924) (lf 139100906021021) (lf 139100906021021)) (node (lf 6778560549) (lf 9002920912068589207564) (lf 6778560549) (lf 6778560549)) (lf 3490077)) (node (node (lf 1564833) (lf 8855301932278463594524) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 127558314950704) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 111055640854564) (lf 7584210991) (lf 7584210991)) (lf 3359067))) (node (node (node (lf 2483134469) (lf 927848736091652124) (lf 2483134469) (lf 2483134469)) (node (lf 15906201741) (lf 9150512907644345892928) (lf 15906201741) (lf 15906201741)) (node (lf 958485) (lf 6936642379230459625480) (lf 958485) (lf 958485)) (node (lf 9445854497302812360888) (lf 882808885621522480) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11745239183) (lf 1080969471201927232) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 909801897895477256) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 9003056017858387312648) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 8117513251714218213436) (lf 2023647) (lf 2023647))) (node (node (lf 101165808402568) (lf 9150368766067990708240) (lf 101165808402568) (lf 101165808402568)) (node (lf 1564859) (lf 122606686879780) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 747678905225494548) (lf 16040911015) (lf 16040911015)) (lf 3326251)) (node (node (lf 6509830161) (lf 9298122869240100470812) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688581) (lf 909834883244310596) (lf 51132458688581) (lf 51132458688581)) (node (lf 111225898279995991999184944) (lf 1098979471933243428) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3178861))) (node (node (node (lf 10134560903) (lf 878307492130979886) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 963883575726948428) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 747672308155727880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 1098993765584617520) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805715085) (lf 136347495530563) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 828739303625916428) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 8560036924712169029644) (lf 1843297) (lf 1843297)) (node (lf 17249050873) (lf 8707809066472044118084) (lf 17249050873) (lf 17249050873))) (node (node (lf 1286173) (lf 1080943082922934288) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 122609640030244) (lf 565315) (lf 565315)) (node (lf 16712081641) (lf 7748479269057321205780) (lf 16712081641) (lf 16712081641)) (lf 3473729)) (node (node (lf 1400995) (lf 9298023799943902789678) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339945998) (lf 1044943972181205062) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846332147) (lf 1062977062656868388) (lf 16846332147) (lf 16846332147)) (lf 3539321))) (node (node (node (lf 2885787659) (lf 878307492667850806) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446929) (lf 1135039055815114828) (lf 62126769446929) (lf 62126769446929)) (node (lf 138003542139083) (lf 7231925392399170682888) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719069) (lf 9002920932959310135346) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946329107) (lf 1117010368419266646) (lf 1946329107) (lf 1946329107)) (node (lf 9224227824150620029098) (lf 1098955282677751820) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 8117414146134136815628) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 9003074068540780544074) (lf 3482023) (lf 3482023))) (node (node (lf 121508719730837) (lf 9298239956233342550032) (lf 121508719730837) (lf 121508719730837)) (node (lf 14430101703) (lf 846770194809847850) (lf 14430101703) (lf 14430101703)) (node (lf 9224444023324234301610) (lf 9003001981259928535060) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342667)) (node (node (lf 7046750245) (lf 864791189114060854) (lf 7046750245) (lf 7046750245)) (node (lf 1974417) (lf 1044957723190165586) (lf 1974417) (lf 1974417)) (node (lf 16980582645) (lf 7453286337776762372134) (lf 16980582645) (lf 16980582645)) (lf 105564055560256))))) (node (node (node (node (node (lf 90117) (lf 819744752043212816) (lf 90117) (lf 90117)) (node (lf 7046897703) (lf 1008906378532192310) (lf 7046897703) (lf 7046897703)) (node (lf 7718264915) (lf 1044956066809110620) (lf 7718264915) (lf 7718264915)) (node (lf 8121147479) (lf 8117414160427787976742) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403029131) (lf 981884785264377910) (lf 10403029131) (lf 10403029131)) (node (lf 12282388627) (lf 9298122896727891165262) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675210) (lf 6936804508817045258248) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664395965) (lf 9003001997752602951730) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537312403) (lf 1080983770423492698) (lf 10537312403) (lf 10537312403)) (node (lf 35738222026781) (lf 105013292957716) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 7748515293456293724172) (lf 1990819) (lf 1990819)) (lf 3293453)) (node (node (lf 8117414157133615939724) (lf 8855220867485170778140) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466157489704943750) (lf 107764957872176) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016824881924623630630988) (lf 846767993437601828) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3359055))) (node (node (node (lf 1204363) (lf 1134996725959720976) (lf 1204363) (lf 1204363)) (node (lf 10994736874783047434250) (lf 927847081589702720) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241804357) (lf 7453115184498247565320) (lf 6241804357) (lf 6241804357)) (node (lf 8121131065) (lf 9002857878166480322602) (lf 8121131065) (lf 8121131065))) (node (node (lf 9731940485) (lf 105564055633984) (lf 9731940485) (lf 9731940485)) (node (lf 134153036562610) (lf 105012487553032) (lf 134153036562610) (lf 134153036562610)) (node (lf 6510321741) (lf 8707745983091911983112) (lf 6510321741) (lf 6510321741)) (node (lf 115457138689183988937637950) (lf 9003074058645175894072) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10134659209) (lf 702640711807500304) (lf 10134659209) (lf 10134659209)) (node (lf 16980123837) (lf 1004423673115541524) (lf 16980123837) (lf 16980123837)) (node (lf 15906676933) (lf 8707908114877520871436) (lf 15906676933) (lf 15906676933)) (lf 3178789)) (node (node (lf 1826971) (lf 981870486714155036) (lf 1826971) (lf 1826971)) (node (lf 99739700883462732043010058) (lf 882810542673657912) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 134148203610148) (lf 16175194343) (lf 16175194343)) (lf 3539291))) (node (node (node (lf 9463472261) (lf 1008913529384468508) (lf 9463472261) (lf 9463472261)) (node (lf 129754989936780) (lf 9150548936441364922432) (lf 129754989936780) (lf 129754989936780)) (node (lf 1761367) (lf 74770012209160) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 990899676335603760) (lf 2056315) (lf 2056315))) (node (node (lf 13892968591) (lf 1135012670153392192) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 1044909887320743944) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232520860) (lf 747674506507878412) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105473) (lf 8707908141265799938108) (lf 2105473) (lf 2105473))) (node (node (lf 3959644179) (lf 9150422809263519252496) (lf 3959644179) (lf 3959644179)) (node (lf 96716463925156082222497824) (lf 105015708942372) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1908841) (lf 846758097833033748) (lf 1908841) (lf 1908841)) (lf 3162419)) (node (node (lf 15100813469) (lf 9298167905236374257692) (lf 15100813469) (lf 15100813469)) (node (lf 59928551710733) (lf 1004423676336767044) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507192107241) (lf 990899676335603748) (lf 132507192107241) (lf 132507192107241)) (lf 3375473))) (node (node (node (lf 11208417415) (lf 981880387217866798) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 981902372551442508) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 189124053827670) (lf 8560036922513145774088) (lf 189124053827670) (lf 189124053827670)) (node (lf 68726792364093) (lf 1099005860212703280) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10134659219) (lf 981897981551394894) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 909832137485139980) (lf 16711688377) (lf 16711688377)) (node (lf 942181) (lf 990868890009862156) (lf 942181) (lf 942181)) (node (lf 17249018081) (lf 8707908145663846449220) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280084) (lf 8855364976076177129488) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 129757338239012) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 8560172037099036901396) (lf 7315742763) (lf 7315742763)) (lf 3227973)) (node (node (lf 100617059360903) (lf 1116988373153185838) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040714439) (lf 1004423676739420234) (lf 16040714439) (lf 16040714439)) (node (lf 16846315731) (lf 7453250308979743342630) (lf 16846315731) (lf 16846315731)) (lf 3416479)))) (node (node (node (node (lf 90119) (lf 89619861962768) (lf 90119) (lf 90119)) (node (lf 7046832165) (lf 8265006138411358617658) (lf 7046832165) (lf 7046832165)) (node (lf 120410953375891) (lf 1099000919389798492) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 8707745999584586399782) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624270987) (lf 1135007172595253302) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 8265123247394833252438) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 8117396129536604045320) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345000124) (lf 8117450199120411656248) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537312389) (lf 1080987066810892384) (lf 10537312389) (lf 10537312389)) (node (lf 12953559227) (lf 860288693830090772) (lf 12953559227) (lf 12953559227)) (node (lf 7047258181) (lf 9002893890470824935436) (lf 7047258181) (lf 7047258181)) (lf 3457297)) (node (node (lf 778273) (lf 8264979100320919928860) (lf 778273) (lf 778273)) (node (lf 1630345) (lf 122608834625584) (lf 1630345) (lf 1630345)) (node (lf 16980484331) (lf 1062940778772611108) (lf 16980484331) (lf 16980484331)) (lf 3539279))) (node (node (node (lf 1597587) (lf 837759151358033948) (lf 1597587) (lf 1597587)) (node (lf 15772016811) (lf 1080969471202000960) (lf 15772016811) (lf 15772016811)) (node (lf 5570600981) (lf 8707493781512778776584) (lf 5570600981) (lf 5570600981)) (node (lf 136905775554745) (lf 1044932977064558640) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1140973579) (lf 963877535526600768) (lf 1140973579) (lf 1140973579)) (node (lf 1499191) (lf 1004393985495842824) (lf 1499191) (lf 1499191)) (node (lf 53332555702301) (lf 8560199052099731406856) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105567) (lf 8117450201319434911804) (lf 2105567) (lf 2105567))) (node (node (lf 12416458901) (lf 9297861653864642740240) (lf 12416458901) (lf 12416458901)) (node (lf 16980091037) (lf 1062954525352886292) (lf 16980091037) (lf 16980091037)) (node (lf 7449927751) (lf 801722100888141844) (lf 7449927751) (lf 7449927751)) (lf 3309861)) (node (node (lf 1564815) (lf 1134992876326453276) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 990893079467360312) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 990889780730806308) (lf 16040911055) (lf 16040911055)) (lf 3473761))) (node (node (node (lf 13221601413) (lf 1134996726765027356) (lf 13221601413) (lf 13221601413)) (node (lf 26941189349415) (lf 9298140903429819285568) (lf 26941189349415) (lf 26941189349415)) (node (lf 118211661586583) (lf 891787497707962376) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 945866977925742640) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035172900632860393480) (lf 119857706909772) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653868811560468630) (lf 1099000913752653832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 909804095509135372) (lf 778331) (lf 778331)) (node (lf 8658067521) (lf 7748542345840383574084) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550643867) (lf 8043645186436697161744) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268019740704) (lf 122608700391460) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13282196226605860044900) (lf 1062930883168043028) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359035)) (node (node (lf 12953329809) (lf 7084387489496965791790) (lf 12953329809) (lf 12953329809)) (node (lf 59929625468941) (lf 1062972120760156228) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175177961) (lf 990902974870536228) (lf 16175177961) (lf 16175177961)) (lf 3482023))) (node (node (node (lf 1122313) (lf 1080959579020197934) (lf 1122313) (lf 1122313)) (node (lf 7583703087) (lf 1008926169741606988) (lf 7583703087) (lf 7583703087)) (node (lf 51133398212635) (lf 882780298319101960) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 7305793456577180106802) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013723795) (lf 1080977173353726030) (lf 12013723795) (lf 12013723795)) (node (lf 67624059232299) (lf 1004418175020449804) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925349) (lf 7748434228663000907788) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 8117513257211776352326) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506572230797) (lf 8855401004873196158992) (lf 121506572230797) (lf 121506572230797)) (node (lf 6778626117) (lf 105014500917286) (lf 6778626117) (lf 6778626117)) (node (lf 15906726091) (lf 8117477200926966628372) (lf 15906726091) (lf 15906726091)) (lf 3227975)) (node (node (lf 1035927981531652258) (lf 9298122879135705120814) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1974479) (lf 1062960575552520266) (lf 1974479) (lf 1974479)) (node (lf 2007157) (lf 846767993437683750) (lf 2007157) (lf 2007157)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 963877532305375248) (lf 1138821) (lf 1138821)) (node (lf 3825606665) (lf 927843783054819386) (lf 3825606665) (lf 3825606665)) (node (lf 981902380672499858) (lf 1099005867393450088) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 8707773021182350671910) (lf 16577880279) (lf 16577880279))) (node (node (lf 7453250302387237781643) (lf 107214866579514) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685041813) (lf 8855446079352376918102) (lf 12685041813) (lf 12685041813)) (node (lf 68725987057755) (lf 7231970428395444469768) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 8117477220718175928376) (lf 1056891) (lf 1056891))) (node (node (lf 1237127) (lf 1135030264486920288) (lf 1237127) (lf 1237127)) (node (lf 16980091067) (lf 1004410478975811604) (lf 16980091067) (lf 16980091067)) (node (lf 7315693605) (lf 8117477196528920117260) (lf 7315693605) (lf 7315693605)) (lf 3326229)) (node (node (lf 1319067) (lf 7600923335263932383260) (lf 1319067) (lf 1319067)) (node (lf 15637979273) (lf 122610311200816) (lf 15637979273) (lf 15637979273)) (node (lf 1135039063399416036) (lf 101158828245028) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227993))) (node (node (node (lf 2483101701) (lf 89620667269148) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 8043708263219759530048) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 761877) (lf 666607514862911496) (lf 761877) (lf 761877)) (node (lf 136905641238713) (lf 1044936275599491120) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5301985295) (lf 1008913531800387648) (lf 5301985295) (lf 5301985295)) (node (lf 65424633159703) (lf 1004410478170505224) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718491165) (lf 8560280116893024223240) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056415) (lf 7748542341442337062972) (lf 2056415) (lf 2056415))) (node (node (lf 87970997764232) (lf 7895990169053459496976) (lf 87970997764232) (lf 87970997764232)) (node (lf 516151) (lf 1099000914557960212) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 945837291111481364) (lf 15638257863) (lf 15638257863)) (lf 3244331)) (node (node (lf 4362346525) (lf 8855364982673246896156) (lf 4362346525) (lf 4362346525)) (node (lf 1053955576127045770) (lf 1044957721713770556) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 990893079265738788) (lf 1974385) (lf 1974385)) (lf 3162467))) (node (node (node (lf 4764803079) (lf 864786790262095907) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 9150666030031676768320) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 999917328870719638) (lf 1044909887320260616) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980598971) (lf 990907372917112880) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035244966473436856328) (lf 131952334995532) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 8120705081) (lf 122604942032908) (lf 8120705081) (lf 8120705081)) (node (lf 1827035) (lf 1062926485121433612) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 9002920942854914785348) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 9298023783451228373008) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231151776) (lf 122609103093796) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136905372803301) (lf 8560090972305744085012) (lf 136905372803301) (lf 136905372803301)) (lf 3375425)) (node (node (lf 352291) (lf 8265006131814288850990) (lf 352291) (lf 352291)) (node (lf 12249124504285601103884) (lf 909835982755938374) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7852679219) (lf 1098993765584617508) (lf 7852679219) (lf 7852679219)) (lf 3424633))) (node (node (node (lf 1122437) (lf 1135002774548742190) (lf 1122437) (lf 1122437)) (node (lf 4362477585) (lf 1117015860944044108) (lf 4362477585) (lf 4362477585)) (node (lf 121510733439179) (lf 1044909887320358920) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 9002902918560800620594) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161436819) (lf 981902379597906006) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 1062954524816015372) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 8707691942095406694412) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 8560280153176907939914) (lf 3285391) (lf 3285391))) (node (node (lf 121508719763613) (lf 9150593946049359642640) (lf 121508719763613) (lf 121508719763613)) (node (lf 12027736550504854511682) (lf 945847187588923430) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250187) (lf 8707809040083765051412) (lf 16846250187) (lf 16846250187)) (lf 3195211)) (node (node (lf 3288653861) (lf 9150666020136072118318) (lf 3288653861) (lf 3288653861)) (node (lf 16174932113) (lf 990907373118521426) (lf 16174932113) (lf 16174932113)) (node (lf 16712114419) (lf 1044926379994775590) (lf 16712114419) (lf 16712114419)) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 1008913528579162128) (lf 1138823) (lf 1138823)) (node (lf 10920940896786848202760) (lf 7896134307331279798330) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 761939) (lf 6124949611188743929864) (lf 761939) (lf 761939)) (node (lf 16577650871) (lf 1044928579018031146) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887797112474035109892) (lf 1008913531397734458) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16443220153) (lf 9298167939321234718810) (lf 16443220153) (lf 16443220153)) (node (lf 6241869853) (lf 7453367386077380771848) (lf 6241869853) (lf 6241869853)) (node (lf 1007727) (lf 8117513249515194957880) (lf 1007727) (lf 1007727))) (node (node (lf 14429642899) (lf 1135043458626453624) (lf 14429642899) (lf 14429642899)) (node (lf 1581245) (lf 1004413777510744084) (lf 1581245) (lf 1581245)) (node (lf 15906709733) (lf 8707809035685718540300) (lf 15906709733) (lf 15906709733)) (lf 3522845)) (node (node (lf 1826977) (lf 9150449837458353291292) (lf 1826977) (lf 1826977)) (node (lf 50033081294923) (lf 129757338239024) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960527) (lf 115454224236580) (lf 7449960527) (lf 7449960527)) (lf 3391835))) (node (node (node (lf 4630618117) (lf 963877533110681628) (lf 4630618117) (lf 4630618117)) (node (lf 15906349197) (lf 9298086860234290741312) (lf 15906349197) (lf 15906349197)) (node (lf 7852499013) (lf 7231790284410349322248) (lf 7852499013) (lf 7852499013)) (node (lf 1153058410315284664) (lf 990895278289027120) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745222795) (lf 1080971125838446656) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 945830694914506760) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218653) (lf 666609713080860684) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023615) (lf 8560235109484052758588) (lf 2023615) (lf 2023615))) (node (node (lf 101165808386184) (lf 9297942718657935556624) (lf 101165808386184) (lf 101165808386184)) (node (lf 1564855) (lf 93464864047140) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 8560036929110215540756) (lf 16577781959) (lf 16577781959)) (lf 3359023)) (node (node (lf 6510092321) (lf 8265123215508996046876) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710789) (lf 1004413780731969604) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577312605488510992432) (lf 882808885621522468) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3195245))) (node (node (node (lf 11208302727) (lf 95668450983982) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 981897974504865868) (lf 131403384971407) (lf 131403384971407)) (node (lf 794711) (lf 6789149491433807593480) (lf 794711) (lf 794711)) (node (lf 16846250171) (lf 1044956066809086000) (lf 16846250171) (lf 16846250171))) (node (node (lf 720655664502898824) (lf 136352529055820) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711622839) (lf 882810539720867852) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695200) (lf 828739301008605196) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050865) (lf 9002956971651933814852) (lf 17249050865) (lf 17249050865))) (node (node (lf 33537050976269) (lf 1116971880478769168) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 120952655151140) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 8560136008302017871892) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506497)) (node (node (lf 1466531) (lf 927837185985052718) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339913230) (lf 1044957722384859206) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443662547) (lf 1099005860212703268) (lf 16443662547) (lf 16443662547)) (lf 3187075))) (node (node (node (lf 5033271307) (lf 100066497495094) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 1135043453861691468) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 7453286321284087955464) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 8117513246216660074546) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1946329093) (lf 1135024766928781398) (lf 1946329093) (lf 1946329093)) (node (lf 9224227824150620029082) (lf 105013292859412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 8560136003903971360780) (lf 1990891) (lf 1990891)) (node (lf 3383707) (lf 9003002015344788996178) (lf 3383707) (lf 3383707))) (node (node (lf 121508719730829) (lf 9298275985030361579536) (lf 121508719730829) (lf 121508719730829)) (node (lf 15503843527) (lf 882798991828877354) (lf 15503843527) (lf 15503843527)) (node (lf 1941613) (lf 9003056024455457079316) (lf 1941613) (lf 1941613)) (lf 3375437)) (node (node (lf 3825606695) (lf 8265006136212335362102) (lf 3825606695) (lf 3825606695)) (node (lf 16175079569) (lf 1062964968028889170) (lf 16175079569) (lf 16175079569)) (node (lf 16712114405) (lf 8707664934791293583398) (lf 16712114405) (lf 16712114405)) (lf 734172510832263184))))) (node (node (node (node (node (lf 155653) (lf 837759150552727568) (lf 155653) (lf 155653)) (node (lf 7046750217) (lf 1116992771199696950) (lf 7046750217) (lf 7046750217)) (node (lf 63227757748243) (lf 1044957723861254236) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147447) (lf 8560136018197622521894) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476770955) (lf 1008906383028650038) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 8265123242996786741326) (lf 16308953267) (lf 16308953267)) (node (lf 8191345281055680184474) (lf 7231952413996934955016) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104127525053) (lf 9003056040948131495986) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10537312389) (lf 1117012567442522202) (lf 10537312389) (lf 10537312389)) (node (lf 68723839311931) (lf 81370236190740) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 8117450174931155845132) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326221)) (node (node (lf 8117414155484147122316) (lf 9150368772665060474908) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630405) (lf 107758515421232) (lf 1630405) (lf 1630405)) (node (lf 13429734148749317144652) (lf 882796790993436708) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408207))) (node (node (node (lf 1335435) (lf 1135014318145765392) (lf 1335435) (lf 1335435)) (node (lf 10994736881380117200906) (lf 963875879145537600) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852499027) (lf 7748263089678137262088) (lf 7852499027) (lf 7852499027)) (node (lf 8121032761) (lf 828760191729549360) (lf 8121032761) (lf 8121032761))) (node (node (lf 10537279629) (lf 107215269232704) (lf 10537279629) (lf 10537279629)) (node (lf 134152768077972) (lf 74773166325768) (lf 134152768077972) (lf 134152768077972)) (node (lf 8389402717) (lf 9002893888271801679880) (lf 8389402717) (lf 8389402717)) (node (lf 2105595) (lf 7305793462074738245692) (lf 2105595) (lf 2105595))) (node (node (lf 12416376981) (lf 8264843985735028801552) (lf 12416376981) (lf 12416376981)) (node (lf 139101174472861) (lf 1044940126843371540) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547845) (lf 9003074034455920082956) (lf 16443547845) (lf 16443547845)) (lf 3195173)) (node (node (lf 1237135) (lf 1008892084881031196) (lf 1237135) (lf 1237135)) (node (lf 99740291179273090748661770) (lf 882806688410271800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194287) (lf 882803388063301668) (lf 16175194287) (lf 16175194287)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 1080953531236483100) (lf 10000343173) (lf 10000343173)) (node (lf 129754989936780) (lf 9298122889031309770816) (lf 129754989936780) (lf 129754989936780)) (node (lf 5839151175) (lf 828737101985251336) (lf 5839151175) (lf 5839151175)) (node (lf 8389615707) (lf 1044942872669356080) (lf 8389615707) (lf 8389615707))) (node (node (lf 7600842263877932630150) (lf 1135014321366990912) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 1062924286098661384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297944732) (lf 76969035464716) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067577) (lf 7453376426261984362564) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 864770298393133072) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241712) (lf 103360468844580) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7584161895) (lf 882786895388868628) (lf 7584161895) (lf 7584161895)) (lf 3227955)) (node (node (lf 1319057) (lf 9298239962830412316700) (lf 1319057) (lf 1319057)) (node (lf 59929625468997) (lf 1044942872669577284) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194349) (lf 1044942872669356068) (lf 16175194349) (lf 16175194349)) (lf 3408241))) (node (node (node (lf 13355901063) (lf 981891932828155950) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 1008923970718318668) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1794139) (lf 801715503818473480) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 1099008059235991600) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10403094675) (lf 1008919577168183374) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 909804096918732812) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 1044912086343614476) (lf 942187) (lf 942187)) (node (lf 17249018049) (lf 9003056050843736145988) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280076) (lf 9298086833846011674640) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 134153237332004) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 8707745989688981749780) (lf 7181262891) (lf 7181262891)) (lf 3342661)) (node (node (lf 127005875364007) (lf 1135002771931103278) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714383) (lf 1044946177043005514) (lf 16040714383) (lf 16040714383)) (node (lf 16846315699) (lf 8707628905994274553894) (lf 16846315699) (lf 16846315699)) (lf 3473789)))) (node (node (node (node (lf 155659) (lf 107212048007184) (lf 155659) (lf 155659)) (node (lf 3825508361) (lf 8855301948771138011194) (lf 3825508361) (lf 3825508361)) (node (lf 133605092909203) (lf 1062977062656868447) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 7748542329347709157414) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476885643) (lf 864793393975787578) (lf 11476885643) (lf 11476885643)) (node (lf 12685090995) (lf 8855419057754612645974) (lf 12685090995) (lf 12685090995)) (node (lf 1810525) (lf 8560117987306438590472) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 8560172056890246201400) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1237015) (lf 1080987068958376032) (lf 1237015) (lf 1237015)) (node (lf 139101174472891) (lf 828743701672427540) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258149) (lf 7453376395475658784780) (lf 7047258149) (lf 7047258149)) (lf 3490065)) (node (node (lf 221199) (lf 8855274910680699322396) (lf 221199) (lf 221199)) (node (lf 15637995657) (lf 122609103093808) (lf 15637995657) (lf 15637995657)) (node (lf 16175177957) (lf 93461709930532) (lf 16175177957) (lf 16175177957)) (lf 3195219))) (node (node (node (lf 7158066364012550996100) (lf 878304192388087836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 1116998268757835840) (lf 12550758539) (lf 12550758539)) (node (lf 7852417045) (lf 9002641686692668473352) (lf 7852417045) (lf 7852417045)) (node (lf 136905775456441) (lf 846777889042399280) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1140973575) (lf 981890282822516800) (lf 1140973575) (lf 1140973575)) (node (lf 65424767508519) (lf 105012487651336) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725987057693) (lf 8707773004689676255240) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 8560172059089269456956) (lf 2105535) (lf 2105535))) (node (node (lf 12416360585) (lf 6862972500923845558288) (lf 12416360585) (lf 12416360585)) (node (lf 16980091037) (lf 1062930883168428052) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 828743699055018004) (lf 6912794663) (lf 6912794663)) (lf 3326245)) (node (node (lf 1826959) (lf 7896134290838605381660) (lf 1826959) (lf 1826959)) (node (lf 129207314768011) (lf 1044957721445335096) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911023) (lf 1098976173398310948) (lf 16040911023) (lf 16040911023)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 1135014318951071772) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060971) (lf 8855446067257749012544) (lf 61026184060971) (lf 61026184060971)) (node (lf 135804116164759) (lf 909801896485879816) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599027) (lf 990902974870536240) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035244958226898321416) (lf 119859854393420) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1515577) (lf 860268902083624972) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 945832893064970252) (lf 778327) (lf 778327)) (node (lf 8658034801) (lf 8117477227315245695044) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698127515) (lf 8265006115321614434320) (lf 14698127515) (lf 14698127515)) (node (lf 869299194305118368) (lf 108858027065380) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136905372803303) (lf 1098959680723877908) (lf 136905372803303) (lf 136905372803303)) (lf 3391803)) (node (node (lf 15101075617) (lf 9150422825756193669166) (lf 15101075617) (lf 15101075617)) (node (lf 12249124504285601153092) (lf 1098986074036666436) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17248952557) (lf 1044946171204288548) (lf 17248952557) (lf 17248952557)) (lf 3506545))) (node (node (node (lf 1188959098322862084) (lf 1080971124630487086) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 35737416622097) (lf 1117012562409111628) (lf 35737416622097) (lf 35737416622097)) (node (lf 104576584825608357357961290) (lf 909801896485978120) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067245805) (lf 7748515314347014651954) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161207443) (lf 1117005970372755534) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 990868890211549196) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 7231952416195958210572) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 8560235117180634153034) (lf 3162371) (lf 3162371))) (node (node (lf 121508719730843) (lf 9150548910053085855760) (lf 121508719730843) (lf 121508719730843)) (node (lf 11953940561512599404548) (lf 882796792805621798) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906726059) (lf 8560199058696801173524) (lf 15906726059) (lf 15906726059)) (lf 3260743)) (node (node (lf 1035923583015338118) (lf 8855446057362144362542) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695889) (lf 1062960569982378058) (lf 1695889) (lf 1695889)) (node (lf 8389566579) (lf 882796790993518630) (lf 8389566579) (lf 8389566579)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 981874338628845584) (lf 1204357) (lf 1204357)) (node (lf 7046897713) (lf 1008908577555447866) (lf 7046897713) (lf 7046897713)) (node (lf 1089988771729391762) (lf 1099008059235991647) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 828755793683021866) (lf 16577880247) (lf 16577880247))) (node (node (lf 1155085) (lf 963877535123947578) (lf 1155085) (lf 1155085)) (node (lf 16443220147) (lf 9298167937122211463254) (lf 16443220147) (lf 16443220147)) (node (lf 53332555816989) (lf 8117414143935113560072) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 8560199078488010473528) (lf 1056879) (lf 1056879))) (node (node (lf 1499287) (lf 1117024659922944112) (lf 1499287) (lf 1499287)) (node (lf 12685107357) (lf 891794096455729172) (lf 12685107357) (lf 12685107357)) (node (lf 7852564549) (lf 8560199054298754662412) (lf 7852564549) (lf 7852564549)) (lf 3375389)) (node (node (lf 1319063) (lf 8043645193033766928412) (lf 1319063) (lf 1319063)) (node (lf 1908873) (lf 127556167467056) (lf 1908873) (lf 1908873)) (node (lf 7584211051) (lf 103358119936036) (lf 7584211051) (lf 7584211051)) (lf 3277145))) (node (node (node (lf 4630585349) (lf 107212853313564) (lf 4630585349) (lf 4630585349)) (node (lf 12684976269) (lf 8265069192104676802624) (lf 12684976269) (lf 12684976269)) (node (lf 958533) (lf 6567707497755597504520) (lf 958533) (lf 958533)) (node (lf 141303956185273) (lf 1062950674377408560) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731956875) (lf 1080969471201902627) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 891787499385962504) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218715) (lf 8707854069482969071624) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056383) (lf 8560199080687033729084) (lf 2056383) (lf 2056383))) (node (node (lf 101165808402580) (lf 8264925050528321617936) (lf 101165808402580) (lf 101165808402580)) (node (lf 516143) (lf 105014500835364) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 1044916484390027284) (lf 15638257831) (lf 15638257831)) (lf 3260715)) (node (node (lf 6509830173) (lf 9298086840443081441308) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173196812426) (lf 891820484734795844) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722695729) (lf 1044936275599491108) (lf 62129722695729) (lf 62129722695729)) (lf 3178857))) (node (node (node (lf 4765048839) (lf 864786796906020910) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122137102) (lf 9298239982621621616704) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1108007568553951382) (lf 1062924286098178056) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315739) (lf 1044950569250865200) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956877) (lf 131954482479180) (lf 9731956877) (lf 9731956877)) (node (lf 12953526455) (lf 765688908842614796) (lf 12953526455) (lf 12953526455)) (node (lf 1827031) (lf 1098955282677268492) (lf 1827031) (lf 1827031)) (node (lf 8657969217) (lf 8117513256112264724548) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111115) (lf 963849490866470928) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231119008) (lf 115461539381284) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175145189) (lf 8560117993903508357140) (lf 16175145189) (lf 16175145189)) (lf 3408193)) (node (node (lf 417827) (lf 8855301942174068244526) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 945864779774967878) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 1044956066809085988) (lf 7718199347) (lf 7718199347)) (lf 3449251))) (node (node (node (lf 1187977) (lf 837769597188259894) (lf 1187977) (lf 1187977)) (node (lf 7583834161) (lf 1135030259721961548) (lf 7583834161) (lf 7583834161)) (node (lf 138003542139091) (lf 1062924286098276360) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180221) (lf 7748542335944778924082) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7748434236364146507923) (lf 1008923977362178134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 1062926485121916940) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 7305757406889440149516) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 8707854105766852788298) (lf 3318163) (lf 3318163))) (node (node (lf 103914386137229) (lf 9298167898639304491024) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027664488512300269574) (lf 990883183862710310) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250155) (lf 9002956945263654748180) (lf 16846250155) (lf 16846250155)) (lf 3244363)) (node (node (lf 3825524773) (lf 9298239972726016966702) (lf 3825524773) (lf 3825524773)) (node (lf 1974497) (lf 1004423677276291154) (lf 1974497) (lf 1974497)) (node (lf 16980549875) (lf 1098969576328527910) (lf 16980549875) (lf 16980549875)) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 1080953530431176720) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 9298167921729048674362) (lf 1400875) (lf 1400875)) (node (lf 680005) (lf 630578717843881992) (lf 680005) (lf 680005)) (node (lf 9150697582724241866934) (lf 6936777505910978658346) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9887797112474236461060) (lf 1080966176089964602) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16443187349) (lf 9298276029010826690656) (lf 16443187349) (lf 16443187349)) (node (lf 68725718605901) (lf 7748515291257270468616) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007711) (lf 9002956965054864048184) (lf 1007711) (lf 1007711))) (node (node (lf 12282159239) (lf 6420169578360718196752) (lf 12282159239) (lf 12282159239)) (node (lf 12953559197) (lf 945837291984273428) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 9002956940865608237068) (lf 16443580645) (lf 16443580645)) (lf 3473695)) (node (node (lf 1269911) (lf 9298023790048298139676) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 134153237332016) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927727) (lf 120952453464100) (lf 7449927727) (lf 7449927727)) (lf 3440987))) (node (node (node (lf 2483200005) (lf 981874339434151964) (lf 2483200005) (lf 2483200005)) (node (lf 12617859212) (lf 8043744292016778559552) (lf 12617859212) (lf 12617859212)) (node (lf 6241689621) (lf 8559955857719852957704) (lf 6241689621) (lf 6241689621)) (node (lf 1121531563521933496) (lf 1044938474622779440) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 13892706443) (lf 1116998268757737507) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 1004418174752014344) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499295962) (lf 7231790286609372577804) (lf 138553499295962) (lf 138553499295962)) (node (lf 1958111) (lf 9002956967253887303740) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 7084369458605781860368) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 12818186276) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 8707610881700160389140) (lf 16577781927) (lf 16577781927)) (lf 3457327)) (node (node (lf 1319069) (lf 9298140883638609985564) (lf 1319069) (lf 1319069)) (node (lf 42336231399437) (lf 945863680263340100) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242032) (lf 1044938474622779428) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3244397))) (node (node (node (lf 13355786375) (lf 107214061273134) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 1008919572671742028) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 991319) (lf 6936723444023752441864) (lf 991319) (lf 991319)) (node (lf 16846119099) (lf 1062970465587003440) (lf 16846119099) (lf 16846119099))) (node (node (lf 1204243) (lf 138549404860492) (lf 1204243) (lf 1204243)) (node (lf 1581241) (lf 882782499154460684) (lf 1581241) (lf 1581241)) (node (lf 17248821469) (lf 882782497342357516) (lf 17248821469) (lf 17248821469)) (node (lf 17249050849) (lf 8560280149878373056580) (lf 17249050849) (lf 17249050849))) (node (node (lf 51129237020685) (lf 1134986279256686608) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 122610311200804) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 7453367392674450538516) (lf 1925227) (lf 1925227)) (lf 3522881)) (node (node (lf 1315106069256880132) (lf 963865983540887598) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893198023) (lf 945866978798223434) (lf 13893198023) (lf 13893198023)) (node (lf 16443662515) (lf 1099008059235991588) (lf 16443662515) (lf 16443662515)) (lf 3219847))) (node (node (node (lf 2885902347) (lf 107214598144054) (lf 2885902347) (lf 2885902347)) (node (lf 11289920813158002606098) (lf 8043744299713359953998) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139035) (lf 7748434226463977652232) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224653501) (lf 8560235103986494619698) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1243008891726479364) (lf 1008926174237950042) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9224227824150619963546) (lf 81370236092436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 9002857861673805905932) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 9003074072938827055186) (lf 3211529) (lf 3211529))) (node (node (lf 6936696433977169445004) (lf 7084333436405832597532) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13893165191) (lf 105015708942384) (lf 13893165191) (lf 13893165191)) (node (lf 68727060930667) (lf 9003074038853966594068) (lf 68727060930667) (lf 68727060930667)) (lf 3391821)) (node (node (lf 3288653833) (lf 8855301946572114755638) (lf 3288653833) (lf 3288653833)) (node (lf 131956429406352) (lf 1098993770618060882) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980549861) (lf 8560118003799113007142) (lf 16980549861) (lf 16980549861)) (lf 878287698908119056))))) (node (node (node (node (node (lf 286725) (lf 864780748316999696) (lf 286725) (lf 286725)) (node (lf 3825606693) (lf 9150593966940080570422) (lf 3825606693) (lf 3825606693)) (node (lf 102158438020456222074355730) (lf 1062970465587028060) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798647) (lf 8707709970787567370278) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624254603) (lf 1008913531129298998) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 8855419053356566134862) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675162) (lf 7453313342881852227592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345131228) (lf 7453367412465659838520) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1286293) (lf 1135026963804553306) (lf 1286293) (lf 1286293)) (node (lf 68723570860061) (lf 122605479002132) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 8560172032700990390284) (lf 1876069) (lf 1876069)) (lf 3375377)) (node (node (lf 8117414157133615890572) (lf 9297942725255005323292) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13356277897) (lf 122608700391472) (lf 13356277897) (lf 13356277897)) (node (lf 13429788191944845590604) (lf 909818389160312868) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3457359))) (node (node (node (lf 1597579) (lf 783715955829489692) (lf 1597579) (lf 1597579)) (node (lf 12550791339) (lf 981890277923455040) (lf 12550791339) (lf 12550791339)) (node (lf 6241804309) (lf 8117197971152999383048) (lf 6241804309) (lf 6241804309)) (node (lf 113643749955258445950943288) (lf 846774590507466800) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537246853) (lf 927847087293972544) (lf 10537246853) (lf 10537246853)) (node (lf 134153036513428) (lf 122604673597448) (lf 134153036513428) (lf 134153036513428)) (node (lf 6510321693) (lf 7748542312855034740744) (lf 6510321693) (lf 6510321693)) (node (lf 2105591) (lf 7453367414664683094076) (lf 2105591) (lf 2105591))) (node (node (lf 12416376969) (lf 8855139796094808195088) (lf 12416376969) (lf 12416376969)) (node (lf 1548445) (lf 1044916484390510612) (lf 1548445) (lf 1548445)) (node (lf 7047274567) (lf 747678904554389524) (lf 7047274567) (lf 7047274567)) (lf 3227941)) (node (node (lf 1564823) (lf 1080949679992700956) (lf 1564823) (lf 1564823)) (node (lf 99740291233316286277107722) (lf 909828286174543928) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 909824986230177828) (lf 16040943823) (lf 16040943823)) (lf 3375457))) (node (node (node (lf 13221568645) (lf 1080971123422527516) (lf 13221568645) (lf 13221568645)) (node (lf 15839232140) (lf 8855419045659984740416) (lf 15839232140) (lf 15839232140)) (node (lf 7986667591) (lf 846751500763168776) (lf 7986667591) (lf 7986667591)) (node (lf 8389615675) (lf 1062957271447273520) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187857) (lf 113262784528460) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 1062972116733624328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553499295900) (lf 828739301008506892) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658067569) (lf 8707755023276515573828) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 7600923328666862616592) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 107764957872164) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584161893) (lf 990873288056373268) (lf 7584161893) (lf 7584161893)) (lf 3277107)) (node (node (lf 1581217) (lf 9298275991627431346204) (lf 1581217) (lf 1581217)) (node (lf 51132458639373) (lf 1044957722250641476) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194345) (lf 1062957271447273508) (lf 16175194345) (lf 16175194345)) (lf 3441009))) (node (node (node (lf 13356032135) (lf 1008901984982138926) (lf 13356032135) (lf 13356032135)) (node (lf 4362477615) (lf 1080981565829988428) (lf 4362477615) (lf 4362477615)) (node (lf 51133398278219) (lf 828737101985349640) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 7231970451485188653106) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12013707411) (lf 1008919579315667022) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 1004413776973873164) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 1062926485121531916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 9003074065242245660740) (lf 17248952545) (lf 17248952545))) (node (node (lf 86322065875085) (lf 8043744265628499492880) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 134148203995172) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 9002893894868871446548) (lf 16040960235) (lf 16040960235)) (lf 3162439)) (node (node (lf 127005338427527) (lf 9298086850338686091310) (lf 127005338427527) (lf 127005338427527)) (node (lf 8781650092016033906830) (lf 1044946171204460618) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 801731996492890150) (lf 16309182643) (lf 16309182643)) (lf 3506557)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927831143100301328) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897701) (lf 9150449853951027707962) (lf 7046897701) (lf 7046897701)) (node (lf 133605361344659) (lf 1062977070374420584) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130775) (lf 8117477210822571278374) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624369291) (lf 878307492936286266) (lf 13624369291) (lf 13624369291)) (node (lf 12416606357) (lf 9150566962934502342742) (lf 12416606357) (lf 12416606357)) (node (lf 6510321755) (lf 8707691939896383438856) (lf 6510321755) (lf 6510321755)) (node (lf 9335178535360133824700) (lf 8707746009480191049784) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5838921751) (lf 1117015865977405536) (lf 5838921751) (lf 5838921751)) (node (lf 1548475) (lf 882810540257738772) (lf 1548475) (lf 1548475)) (node (lf 7852630117) (lf 8707754992490189996044) (lf 7852630117) (lf 7852630117)) (lf 3522833)) (node (node (lf 778267) (lf 9150422815860589019164) (lf 778267) (lf 778267)) (node (lf 1908933) (lf 115461539381296) (lf 1908933) (lf 1908933)) (node (lf 16980517101) (lf 846770192460890148) (lf 16980517101) (lf 16980517101)) (lf 3227987))) (node (node (node (lf 872488965) (lf 864780749122306076) (lf 872488965) (lf 872488965)) (node (lf 15772115115) (lf 1135012667535753280) (lf 15772115115) (lf 15772115115)) (node (lf 761925) (lf 666607514057605128) (lf 761925) (lf 761925)) (node (lf 141303956283625) (lf 882806686598234160) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3154255887) (lf 981891934036115520) (lf 3154255887) (lf 3154255887)) (node (lf 30239992635415) (lf 74773166424072) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241755165) (lf 9002920909869565952008) (lf 6241755165) (lf 6241755165)) (node (lf 2056439) (lf 9002893916859104002108) (lf 2056439) (lf 2056439))) (node (node (lf 12416458889) (lf 7084333429808762830864) (lf 12416458889) (lf 12416458889)) (node (lf 532543) (lf 1062972117538930708) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 846758097832935444) (lf 16040927463) (lf 16040927463)) (lf 3424553)) (node (node (lf 8191210140627507527822) (lf 8043708243428550230044) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 882808887433527356) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 882806686598234148) (lf 16040714415) (lf 16040714415)) (lf 3514795))) (node (node (node (lf 882786900221427845) (lf 819750800632234030) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 25841409253391) (lf 9150593972437638709312) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804116066455) (lf 945830694041714696) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599019) (lf 1044946171204288560) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035244966473436872716) (lf 123156241842252) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 4362543159) (lf 666609717040283660) (lf 4362543159) (lf 4362543159)) (node (lf 778319) (lf 990868890009763852) (lf 778319) (lf 778319)) (node (lf 8658034785) (lf 8560199085085080240196) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627475) (lf 8855301925681393827856) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231151800) (lf 122608834625572) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175145191) (lf 7231925398996240449556) (lf 16175145191) (lf 16175145191)) (lf 3506491)) (node (node (lf 1335331) (lf 864786791067549742) (lf 1335331) (lf 1335331)) (node (lf 12249052438445024641036) (lf 1098986069003329604) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 17248952553) (lf 1062960569982205988) (lf 17248952553) (lf 17248952553)) (lf 3539313))) (node (node (node (lf 9731907719) (lf 1116988376039227438) (lf 9731907719) (lf 9731907719)) (node (lf 62126769446959) (lf 1135026961187029068) (lf 62126769446959) (lf 62126769446959)) (node (lf 104576584825608357357961242) (lf 945830694041813000) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 8560172053591711318066) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013756563) (lf 1135020366734786638) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949035) (lf 1044912086343999500) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 7453313345080875483148) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 8707809069770579001418) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 8265123208911926280208) (lf 88521223348365) (lf 88521223348365)) (node (lf 125357547602052) (lf 1004410480183771174) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943819) (lf 8707773011286746021908) (lf 16040943819) (lf 16040943819)) (lf 3342663)) (node (node (lf 1035927981061849222) (lf 9150593962542034059310) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16175079631) (lf 1062972121162809418) (lf 16175079631) (lf 16175079631)) (node (lf 8389599349) (lf 909818389160394790) (lf 8389599349) (lf 8389599349)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 981891930814890000) (lf 1335429) (lf 1335429)) (node (lf 7046832137) (lf 1080966172667117626) (lf 7046832137) (lf 7046832137)) (node (lf 1089990970752647314) (lf 5460866824533992112136) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 846770192460939306) (lf 16577781975) (lf 16577781975))) (node (node (lf 42333143965709) (lf 981886984287633466) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443138197) (lf 9150666042126304673878) (lf 16443138197) (lf 16443138197)) (node (lf 6241869901) (lf 8560136001704948105224) (lf 6241869901) (lf 6241869901)) (node (lf 1056863) (lf 8707773031077955321912) (lf 1056863) (lf 1056863))) (node (node (lf 1761431) (lf 1117024662070427760) (lf 1761431) (lf 1761431)) (node (lf 16980091067) (lf 909832138022010900) (lf 16980091067) (lf 16980091067)) (node (lf 7852564517) (lf 8707773006888699510796) (lf 7852564517) (lf 7852564517)) (lf 3391773)) (node (node (lf 1319055) (lf 8265006121918684200988) (lf 1319055) (lf 1319055)) (node (lf 127556637982856) (lf 127550328922160) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584211023) (lf 107756703318052) (lf 7584211023) (lf 7584211023)) (lf 3293529))) (node (node (node (lf 1409392645) (lf 927831143905607708) (lf 1409392645) (lf 1409392645)) (node (lf 15906349227) (lf 8855365002464456196160) (lf 15906349227) (lf 15906349227)) (node (lf 565269) (lf 6789068426640514777096) (lf 565269) (lf 565269)) (node (lf 1153058410315284712) (lf 1098979471933243440) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731956871) (lf 1080969474624847936) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 1004411577682149384) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890977949) (lf 8707908112678497615880) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 9002920938456868274236) (lf 2023663) (lf 2023663))) (node (node (lf 101165137297544) (lf 8855220860888101011472) (lf 101165137297544) (lf 101165137297544)) (node (lf 1581247) (lf 91265840758820) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 1098959680723779604) (lf 16040911047) (lf 16040911047)) (lf 3309867)) (node (node (lf 4362346513) (lf 8265105201110486532124) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 1004411581708681284) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 1062950674377408548) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3211625))) (node (node (node (lf 9597689991) (lf 864786790463569966) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 9298276011418640646208) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553853078) (lf 1098953083654012936) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315707) (lf 1062964968028782640) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731940489) (lf 136347495530531) (lf 9731940489) (lf 9731940489)) (node (lf 1515703) (lf 122604942131212) (lf 1515703) (lf 1515703)) (node (lf 1827023) (lf 7231871351402665394188) (lf 1827023) (lf 1827023)) (node (lf 8657838145) (lf 8560235113882099269700) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698373275) (lf 1008885487811264528) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 115455096930340) (lf 1597507) (lf 1597507)) (node (lf 16712016101) (lf 7231970434992514236436) (lf 16712016101) (lf 16712016101)) (lf 3440961)) (node (node (lf 1368227) (lf 9150449847353957941294) (lf 1368227) (lf 1368227)) (node (lf 12322848423038629232654) (lf 990900776048754758) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577896691) (lf 1062970465587003428) (lf 16577896691) (lf 16577896691)) (lf 3506553))) (node (node (node (lf 1138699) (lf 864791194952532022) (lf 1138699) (lf 1138699)) (node (lf 7583703057) (lf 1117024657037197388) (lf 7583703057) (lf 7583703057)) (node (lf 121510733439131) (lf 1098953083654111240) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719085) (lf 8560199075189475590194) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1220629) (lf 1080981571400237142) (lf 1220629) (lf 1220629)) (node (lf 7010609527555859234970) (lf 1062972117002059788) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 7748479264659274694668) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 8707908148962381332554) (lf 3326211) (lf 3326211))) (node (node (lf 121506572181645) (lf 9150666003643397701648) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504384708614) (lf 1044940128051331110) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 8707854076080038838292) (lf 15772246187) (lf 15772246187)) (lf 3293515)) (node (node (lf 2617548809) (lf 9298276001523035996206) (lf 2617548809) (lf 2617548809)) (node (lf 1843345) (lf 1044950569250971730) (lf 1843345) (lf 1843345)) (node (lf 139104933028069) (lf 6936777503711955402790) (lf 139104933028069) (lf 139104933028069)) (lf 107215269134371)))) (node (node (node (node (lf 1335431) (lf 1080971122617221136) (lf 1335431) (lf 1335431)) (node (lf 10994520702000933650442) (lf 9298239979323086733370) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 958547) (lf 6789032397843495747592) (lf 958547) (lf 958547)) (node (lf 2039929) (lf 7231970447087142141994) (lf 2039929) (lf 2039929))) (node (node (lf 9731940491) (lf 1135009371618508858) (lf 9731940491) (lf 9731940491)) (node (lf 16443220117) (lf 630578720997998600) (lf 16443220117) (lf 16443220117)) (node (lf 51133398229021) (lf 8117450172732132589576) (lf 51133398229021) (lf 51133398229021)) (node (lf 974959) (lf 8707854095871248138296) (lf 974959) (lf 974959))) (node (node (lf 14429642887) (lf 6862891436130552741904) (lf 14429642887) (lf 14429642887)) (node (lf 16980123837) (lf 1004418175557320724) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 8560280119092047478796) (lf 15638241477) (lf 15638241477)) (lf 3490079)) (node (node (lf 1269903) (lf 927827290380402716) (lf 1269903) (lf 1269903)) (node (lf 50033081278475) (lf 134148203995184) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449731119) (lf 127550328537124) (lf 7449731119) (lf 7449731119)) (lf 3473755))) (node (node (node (lf 4630683653) (lf 981891931620196380) (lf 4630683653) (lf 4630683653)) (node (lf 15839232170) (lf 8265105220901695832128) (lf 15839232170) (lf 15839232170)) (node (lf 7852498965) (lf 9002677715489687502856) (lf 7852498965) (lf 7852498965)) (node (lf 1153058410315186360) (lf 909834881834975280) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11745222791) (lf 1116998268757762112) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 990866691188293640) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160135155868) (lf 7453151215494289850380) (lf 123160135155868) (lf 123160135155868)) (node (lf 1958079) (lf 8560280145480326545468) (lf 1958079) (lf 1958079))) (node (node (lf 3959660571) (lf 7084387473004291375120) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 14965669924) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 8707628896098669903892) (lf 15503777959) (lf 15503777959)) (lf 3506479)) (node (node (lf 10805813393) (lf 8855446047466539712540) (lf 10805813393) (lf 10805813393)) (node (lf 59929625469003) (lf 1004418178778546244) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323209264) (lf 909834881834975268) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3342701))) (node (node (node (lf 11208351879) (lf 927848737299611694) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 1117005965339246668) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8120967255) (lf 7231871349203642138632) (lf 8120967255) (lf 8120967255)) (node (lf 2072701) (lf 1098999263142838320) (lf 2072701) (lf 2072701))) (node (node (lf 3422724115) (lf 138551552344140) (lf 3422724115) (lf 3422724115)) (node (lf 16711688377) (lf 1004410478438940684) (lf 16711688377) (lf 16711688377)) (node (lf 15101304993) (lf 909804095509233676) (lf 15101304993) (lf 15101304993)) (node (lf 17249050817) (lf 8707854102468317904964) (lf 17249050817) (lf 17249050817))) (node (node (lf 85835946946058649289785356) (lf 7896134284241535614992) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 680003) (lf 127550328922148) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 7748515297854340235284) (lf 8255283307) (lf 8255283307)) (lf 3547567)) (node (node (lf 1368103) (lf 1008901980485681198) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 1004418179181199434) (lf 16040714443) (lf 16040714443)) (node (lf 16577880275) (lf 765703199339659302) (lf 16577880275) (lf 16577880275)) (lf 3375485))) (node (node (node (lf 5033517067) (lf 963870386754863158) (lf 5033517067) (lf 5033517067)) (node (lf 11289920815357025861650) (lf 8265105228598277226574) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407855819) (lf 8117369107938839773192) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527069) (lf 9002956961756329164850) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537312403) (lf 1008926176385433690) (lf 10537312403) (lf 10537312403)) (node (lf 9224227823600260169882) (lf 122605478903828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 7305793435686459179020) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 8707908158857985982556) (lf 3326217) (lf 3326217))) (node (node (lf 8117288054694580748428) (lf 783712102170083356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503909063) (lf 105015977410608) (lf 15503909063) (lf 15503909063)) (node (lf 62129722712141) (lf 91262686642212) (lf 62129722712141) (lf 62129722712141)) (lf 3457357)) (node (node (lf 7046832167) (lf 9150449851752004452406) (lf 7046832167) (lf 7046832167)) (node (lf 1728595) (lf 1098993765584724050) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863588) (lf 7231970444888118886438) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 783715955024183312))))))
set_option maxRecDepth 524288 in
private def p25364 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb2a208c36708210bfe19c82fe85f30ce417c42f786720bda0f7c1d703dd07ae0eb81ea83e3075c0f8441986ce1062209c367082507a60eb81e888b3135422c445789aa115a22ac4d508a90b0e19d82c2858f0cec163428b83b60a2a119c1d904650e0e1b1838287670d941d943b586ca0ed220bc367082d114626a845088a71354229434f866e0d3a1a8c33706a10d3619b834c89c31344270448b89a6122a243c4d3090d121626984848913134c2444f0d86ca3c327fdc3631ff53fde16d8ff69f6f0d9c7db432583820c92394c4d50e513ce619d8f38857b075c15e500b809a1d12130c1e903de14e413050098df607bc29a83968fab11dc0d7472f8faa1cba7e8c1171fa204ca3a4c7d50e91401e2d285d0a00b071c1a9500380be3fe40f650018a460dba7ffc1c902713ff602d8067072d3fee033853f07053fe605f80bb00593fde19d8611022a0b1a784c1531e113fd620f8439086a357a20ac36708293f4e08b8fd29fe706cc181813f02c53fc605a81ae9fdf06d43d881630e371d7c38d4fed828a192c200846e9fd707140984fe98ca60be27f3c46108ba28fa7f2c5a30b4214127f1c33b022a0b0a3e9c7d50fa53f8605281849fbf14d42ad4fdd87760f2468c4fdb9ace108476d4fd98d4e1abc34344158bce10527ebc149014205f27eac6db0b1e1a227e9c4d50c2e0dfc22b4fd189aa1bec7dc861708ad3f3e7248d4d085639627e6c1c90269105607984149f971b6c3ee8fb50a093f261b285770a093f1e26881c90dba138217dc33905f53f160c9819d02613f0e20b84110236115a7e0c1c909c11ce63a887389f7f06f40ce81809f7b03a420b4fbb9f6a3ee602d81ee9f6f134c26a84109f6b14f429c86c084fb075413e4fb3837a04c27d8c27113ad3ebe1b380e908293eb632982fa8fbb1b6c3ee4fab86ce10527d4c1d70a6a07aa7d3c337038e0c7c1a84f1f815e0ccc2cc86d31e9a16fc39dcf1f0e753e96057825485fb0ce417e4fa38672194c17e4263867a098a690c25f1a2f16b42d485049a270e5c1f1838286ab1bac1aa4d059a26345c68283bb1a41345e6898d170772342268bc3bf1a27345c68983c51a013e8635786a50c7d3e7e36386689f3b045c22a46f586ba159437a8f989dbf0f041de8ede9f37064c0ce81329f33074c03f82249f2f064c0ce81388e271d443894f95878a0f1c61546fb8a7e1bea7c9c3370dd607341a84f918dd607341a94f8f8b320cd413880af04a53e3636386450b02127433585bd1f171f843f187c4864b0c947c4c6df06a53e1e36583469f0b132436984da9f07072c1a94691814a0284348805f00593e060198f3e9eff143c33085869efb3d6436c86c09ef718b431a86c09ef301fc11147438fb61d0a7bbc26b04ea24ba7bacf750a2e144c7734f759b8e143c6e44f73841207f46c24f719b2e07dc6f6413b8a0a17c42c94137826e065409d4f6f81e6106215ac33305693d061978f40806b00d41b64f6d810e0ec27b5c14d02920ec27a1c32f0da63d0c7a68f698ea63d9e3f6873a9ecb34a40fb8d389ec7132426d81611ec31ea438bc7e30e2d3d7e08b81389ebb1b4c264859707b616fc7adcf1f0f053d66327864d0a0907b60eb81ec9eaf021c1d946fb83ae1bea7aac33706a93d4e0c680ce9ea305042384f4f8b3209ac2df4f4d8b32078412a4f4b810e0ed27a4c32d0d1d3d1e26481bb1e82136c7a2c75b0f5b1ebc3d64f4386660b3c7a0c1bb06951f762d086c0830f154431b4185830a064c0c3452d89ce3d042c340558a5a01541bb4725838a04e237ec7250fba1bf2320c0d7015118f632086a70c793d063dc87db0f6507760e8803903b93cfe0e881dc9e7b06f409a4f3b8ec61ef63e887bc9e73186c09082c68ee31dc43ed87609e6f04a409181ae9e6b1404276836e9e6717242e186c09e63145c0ee47298c36048422a47118e521f043884f2f81361c063b887db0e013cb6314862f0d813cae2d282629e53194424340e586ca039215ec535057a018c0f74f278ac20efc2c340e58aee02441d940e381ca038c0d74f25867a0982782c4d70b5e0f9a348c16702de02840d780e31e091a3e34786a50d213c160eb80a9005a059c0b78f049e47045416b81309e431a8c2df87eb1e3f1fb43e147678fb61dc2377c6ef0ecd1d1e00380050e8d1dfe3e5877e8e8b0d843a247318fb61cc23b9c7690ee51cde2b187368f6f045c0d746f18de21eda3a3c2e70ba609fa379c6f30e8d1da637887688f1f1dd43e8878e8e6f1ee42c346f5874a1bd439b4f1d8b0e1dc43ed87b88eef1b1c2df47458a4a0dba12ec33d04b91bd637a87768e671d143e887329e37034c78cc7ab0e171f2c3854f178236047c0164f15823a04640164f13822604440164353866e0d4a788c651029a121a787c0af04da034237dc06703dd0d2619783488df3166436984cb015e06e426d87a70f561bec37c87990e161f2423880cf078616f2786c149029a0ed2743cf0d1d2e0f247434f0d87860ef47474f0b832e067c0c14f098d5a1a9411682fc9e0f200445d880904e22162400c80110da09b440f480184de09e44004f0580c606ba6b8c26f04f224e254cca9908c211745454a999532116c5474cbb80960dba60bc41d085e35c2018c031182e00bc0198cba982f00c46178039182d00c60188037007a3062781c1bb068d) (q (ReplayFast.packedGroup 6 0x1212875c0c304c543a60a58180856b182415a50e7821e18247d250e580d60342871d05702c9416609f864720b20592870c2291e49437e08b8f72a1bb0504237507f861641fa80bc0c3202d436e3828764a1b31ad434650d780964002852c3392149435602280590059434e0a684b7030540ce0dd9032a1a3055c17d508b86e63c6484550cfa07a3d02866c34902ca1c643ad50918162033a842c581212141fe842822706a6064c0cb907ea1971ba47c150398dba40e2864c21d05e704fc17950c7828e052401650c5822e115a179c30705e53e260e58f88a1871c2c38e50c18f361e1285fc7c30b7942f60a58fa2a1770dc41ed50b98d4e1abc34650b78136161c85ac7050f7d42ce36e86530d1942c6365830520bd42be6718cdd0772337a856c3bd1c8d42ae30986c0a1530e6c853c59f07b1429632b82fb2147178436050a18382427e3748352a13b167c129509b8076026a84cd099078e0f0471f50999c860ef4726465b8cb60bf284bc1bd027142563578454a127194425a868ca12302bc2cc8f86a0b7089c82d819f1f45423e09f830302c9423618486cb069101e60d89089060e01e2845c0af04da033a844c4ad210f1b241b95085844e1a9435482fd033e416a841c7ab0f921c2c3d38f6704ee02bc2cc90819e9e1f2c10280d0a0ff416c35882fc85e7191c17947b789aa1eda83ec6cb069219ac83dc7c10ea941e608280ff005941de0c6905ea0eb1cb43b250739ece1c1a838c4b509c141be325839b08e141b61158578a0d73c541644f478cba122a303c58d0a091676051809f00590bc6263848880f3191c09f8331095a1b240da84c90f4e1ea43a587170f820bcc178816302ca19ac3348f4700f2158c2e980df012e16143dc87310e86139c111827d0c0e167438f5069838a036a833c2792065419608a82c6a05f165c817506384da02bc82f5061809202a282fc349207a033a820c59904de410282ec0b920b7089c7925041a08240a42de47e78b021b1c25981410c8a0e6c33587e708e1416633590578e361fa282acf130265414e1198240a0a3065c0d28132a09f0454164504d80b607b27f6cfed06e53d4e7a98164a09714d40f65049829a1222823c59707b1411632284708fcf1d443f350438f9a16fa2e0c1570cba12222ddc5c10d2a16ea820c1b3207f1b541a4503d8e1a1d6a81dc0b91e4940e625d9026a06f1b5c1a4503582ba3522819c6d706923d167a28372a063045409a502f81620f62816c7c90b7d40ae3288488a0531d743e7502783861382812c1410c8a408e200846ea043165c2df501f86e640763d687cca0371e0c38350198b4a3c9280bc5af1e4940562cf82549f9f3fd47e7501398d610d463b501181a23de42df50098f821eca801c1a502713fb633587c10f513f6e8068f1901a13f461028d9e86ab0cdc1aa4fcb83823d5202cc05700b206ba7e1c51b0ab53eee0e38f549e373c6c8064fa583221c827c3c0cf0b7a3de638787ce9eef146c7ef4f7386f2115a7b8c6450f413d8e05880d09ea302ec12e4f4d8b4a097a7a3c6690a1e19aa7a1c1d71f951a4602486909e630d9c7e1413b8a4204ea37cc4910df109860eb82609e3f075c8044f0f83ae3f42690c33d1a413c0e0eb8fba9dbf06d47b147f583ae400a3f9cff51fb51fc613b8f1e8fdf3dcc7b847ed84ea3d0a3f1c26b1e991f861978f468fbb132c7f647db87863b7a3e8c64f0fb91bd603f86f48f970cd47d247af84ee3dda1acc32f1f0d00d61ac80348f4b15947bc47a189963d4228bc03d1e61136e28b8f3e830f18340c3434b865e0d2a129c33504a508860e98220844b074c112422383a6088a1d4c35d07510e960db8f0e86e7132426d435b86b60dca1bbc35b06ed0ade19982b684ab0cd412a427f86ba0e9210fc1d3043d07560ea827e8ebf0cbc7814347865e0d1a1a2c32f06890d0e197834286db0d641b6437586b60dd2203c35f080d11c6265847087b3133c1ec446d899611b237bc75f0ded1d763af875c8e831d7c3a0470f8ebe1c3a0c8c7af03211c663d787188f031ebc3c047898f5e1e223a8c7af0f411c363d7870c801f1d44007472d8ea21cb2382c7510e091bfe3a886fe8f2f1e943cb47038f4a1c0a3e4c7cb0f911e1e3e587868e7b1f2c39e47c18fc61f823cdc7e30f351df63f1877c8e9b1f8c3a6471f8fda1c7a3ccc7ed0f311e0e3f687828e971fb43a547958f821e523bac7d10ee9139e3ed84e68ddb1f6c37646a38fe21a8a3f5c7f50d451ece3f786a28e431fcc351471f8fd61a8a273c7b309cd064638f81908e3b1c740c846f78e420642007c6f7001d1bb6376800ea01f01341b742f186620bc2179c33105e511be265846e87af133c1eb43db899e0f6a1d1c35d07450e9e1ae83a687430d741d04c17886e305a800c36120013fa619c8fe89e53134c7944355839a0d527e0c4d11f813ee60eb8fb899770d8465d4f9d89aa3e727e4c1d91f913eb619c8fac9f7b0d9c7de4fa785ba3e9a806c1b91f093d0636b8f409f3315947cc4f6b86ca3daa7b6c3651ed93dbe2f38f6e9e970d947a541dd8a2607727abc3651ead01561ad80549e6b012c79a4f2b867a3caa788c4b91e21097e19e825e84cb0cf413243e789ae0f9a241c4d309050dbe1b0836e876f0d941db43b186ca0ec21d7c365075d0b1619d82c485930cec16442cb8676) (ReplayFast.packedGroup 6 0x2fa24aac4d7035213540cd84d312aa257c4b3839b17d23db41d7916b15e213ac60783c9178e0e448b04a6789a2135c1fe8a6700ea06a40cd813315322f1c8c8841d17f1465626a84d309a2128c5454a9989aa134c26886ab0d72402c31b8a9894cf06a426884d50336134c26b8a6714fe29941cd919517d1299e0d4819b00ea299c0994a8d888210ac6098a81a31e2fe2533ca670da62a0424784d709a63db45f491970736025407b84d5180a05dc54689a0a32f025407b84d509ae29642488c0502ee26b4546c1411dbd2a0603a81ad0336036a533c1a909a213540cd84d309ae2a045338a8d07362fa41fe91959eda0ebc8b5807515e213ac60783c922c22f1a8c9c6d50b2e06dc816d02d06954076369900d203a16fa816d02d0eb141ee83d866895d710748c88aea95a72b4c578519189aa134c7b7518f8bb63eda8c6c17d097d3dbe074841295af0d9c7b74ad395a6082c56b518b82f213028b5c4d309ae15ac1d750cd89a2134c34284bca0ef12cc04b81b10d8e0c2413c9077219942be32e815705f9426684c90ae9eab071c1718f54a20f0c4c7d650b58dc218fa78ec6510905145e2b583b283a3074428b4bfd89e607b25e6c57707692e0e196824696ff085c6d14b65841235225aac4bd029a131a598c4bd098e2cae0a6848a84ff01ec2b0827e964b0844662427f878609fa58bc3c906d92c3e35786a7161717f43444b098c36441a580c07b0ac20f0c78e827e83ab03840ea8b091e7d138e01e82e701be089439a87310de61c8c0ea84e31e7d2bee2398fbc959b2e0c57d421f843e2b345804b098e861c8a580cb0f034e066421c8bcd15e70a6c09a4acd843e2b3457d4adb87762bca566c437159a10d45984acd8e660a6c0fa8b0a8abb06cc86644e58a3208860208f3e843f2bec10f873303e62dfa10fc21f15b610dc566421f95f62d545c182a1054e087c21b8b08843f010428c8f3f0e4e1ef439187430e6210dc10f8b0122d642d48c58b171656157427584fb16060eec2c3914b0cbe2c9431985fe843f0b9c5b28221043e139400681d496cb1ccc1258b02968f1d743ec4afb968e2ff45a1843715f60a7421a8b64a29f15ec11f50b189d613ec2ff4ba383f62cf25c7c1b721612d568a78b8f168e2d548c68b65052e2e8a8c6cb8f229e2d1c2148b5497fb2cf40fd8732974710ac57d4b9d802a008c0544b8f8e6607d45d1873303e62c0c39981f3171e2e741488b7c971f1ccc0f9914f085a2e3a5c1c73303e62e0a5d1c733051e2ff40fa8ba297fb0a5c8a78bfca3170ce419e916e97fb10d420e8bfca30b16047c350b586720cf42b6916e800b0b9c0024f27813642d4793515d8bb63eaa399c733230a45728c4c4fb0465461e0bb80a8a30b0cec19e8fa8a307091c11e856d046546060d38199027145f62798592a2c70aa48be82a2a2bb1ccc8b1915ca2ff14842ff84fb0b2545f619c833b22f7039c145517984e243d439d87caa2bb457489f8396a2ef15ac7ab51758a4219fc2ff51738bb63eba8b8c33906760cf40f4801d051613d40f5516f810a08ca8b6c17b047d45ae19c833d22d315dc0488232a2c71ccc19d833d22c613a40f551638e660cec19e81e90e66016c8b15167802a0dba8b2c4671345458e0d3819922c3403c09946f9828a192c37c515f899e02cc0c8515d86760cf429f806703e1456e2ac86369e9715ac7a55159803602a28abc51f201d45561ee80e486b7149c1ad515388e63d2a8a1c07f0aca0e9a5bbc07b01352cd62928cba8e671ccc5bb9143166945462ed85fea29f0ce419d914d81e6179c1454b6b8ad6164a554c51f19751cce1ca8aa8800b000c00282250e660752554caa916d51fae3a087ea95532cd41048aa8a29716d42c251458a4645128a4c52700a60dda8a3c6ad0d7618ea8a2c04706dd450e1058b6aa283176c7de513f86760cf489ec05b03d143d62cc90f4a2770cc4323871ea0bf1b540db827920bd44e60ec81d704bd44de2068458a147179485151358c8e19aa870c02d1ff2438237cc2710df144ce04b81b102c944c60e4811709c244be3538456a1cb150c2da90e5072d44b62b68592a14f02cc853512b822e04ca894c6a70d6e17421a6c1c70699449e0ab865d090d4496371863aa24702d405b802ca2431b8c813503da07a0d2a88fc3171f454476364849306e5446e1908352a23306e484842b78c12043c15b5117896641620e5c2dd039544267308cb7041237620e5c1cb221144561068d9ea0b30c1c82c5113a22608541038dd8a22736841078e60991b32348898db5041238ca889c2170422364a646cc67191a082c622511181da00b2887cf15005a0a0c163510d850e0bea885cf1708ad442618d834ca043152481051078242116277ac14702f93b3668287db1d9a0f2477a40ed81e203b40d749bd895212ac24889bca20b419408a82930269440e18f8f88a203052c188817ca1ff0ce40a581aea17b052c17e42b5821e0ad23a6c74d0ea90c6618c90bca06f06ec81b508583621b1c04b9084a17f1c7c85f4f5383621c3438c8f52a11302c40d8908921fb3c6406750fb817e078c13150c3a186033a875c5af21d51bae37584e0a1f306d484450f78c8a19aa87ac2710b79270687a89c1096629ca87ac4ad095226a2879c7870f5543c609084569fdb1b247f650ef9ff2098a876c36706ca))) (q (q (ReplayFast.packedGroup 6 0x11ec1da44c18db218da21fc6e51ea910f62cb901c885b0b8409a4427884210e421b8bd1231e2efa1dbc1b9223909f60d9908e835b174c13e4007800e0e448059160800f150c1db809b000e100c5758543076e026c8c8840309a2134c0d6841d085e2fd2201cbdb16950ede1db8403086e10e45e8440388420edc8c78437177d0ede1db84ed1f6e14942018391084d0ede1c884d509a60edc21391670825109e2138abd085a10f45654427842210845ac44038806302c2168bf4880710fc2138c00876f0edc8c784330872302a1dbc43308422fd20cdc19b09aa135c3b1419b83360e2c5c5838b04162d3a1c3c03d1e7d0dde02180850c8107765a7820b1715066e108819a835b05dc25f419b89aa135c55b8ffb155502762228a8e81372bfc5788350801306e478d4007800e45ac00383b7012a0902003c351000e082c5368007001200e41a8850d171a2e6c0ee83c30ac201ec2604009812a06b4268819b09ae1bc40048bb28133163c25e40078132026c01d8705000d002626884d700ea0ff2003c3510d7a1aac2e8919116c62d6404e850900760024001800717762e1c29485610786452c3dc876709ce100c1d3409d8a1200bc00084d109aa2d4c59f8aa70ac20f0c2da838722962d3c293844506ee2a4a04dc09b16c629b404c90b70e062d2c393809d16a51c9e1de8b528e0b42dc5a5470394da1bc62c78b98813b0d4428586f10eca1c1404e409b813229b404d857b012a2da43dd8246813729b404c8b5306a2142426884d30ac20f0c04d87050f7e161c7bf914b0cbe462c5c0409b878601ec26884d30136056425f44c189a2134c39587270e061ef404d858702b2197c260409d89a2134c26b84bf07fa0564063809c8f7705e426884d317591d8e59c8ffb169d1bc61de836c8b07436c1b6409994da2c6c3788b1300760d4428583bd06da1d8c3de87650e0a01ec04a84d109a6135c25f84bd2002056432f8b2f013215845e185828de306a40cd8a8c887b1344269843d12cd0dde3dc87bb0dde1bc41bb845f0a9529b604a819b03462c7c5948b23163605fc1e08b3306a21aac26886b90c6e188453689a9092a29ca594cb1f1652464420d8431180129b62698a6c8a53135426b85290a4e2dbc7fd8bb697b7082c5c34bc79ff60e5a594cb1f16512f0e06385b307f92ca68c88bf5083e302a58fcb1f20162ca45e1918f083a2fd25d9c0db07f92ca6594842f17652c1e26884d309362c1a5d9c3c1231e0254268819b0346134c5df846714d612942538a6f13460cb40c14b29a31e2f7c5f1842317752c7e8c78b2308362c7a583c4a714d52bc61058b0695030b9c7cc4a3196a6082c5c64967966a13440cd81a309a6402c8c6443d8d0612f220cc77504fd0d461a88bc7083230148cb8419180a0d445e39191087a2ca2359cf2f074d10661a88bc709a2134c25f841915e205dc4b3441989a6134425f84bd17660d445e3851108322fa42b0857b00f600ec359435189a2134c1a884bd097e28c45ed435195022fe41a88c13084a30125edcc0f1503134c26a84131f6e13b48b3435195020d440d4819b088a2f6c1c3900b0265303e84e8bf89767303c8668bf92322463c5d950cda2ca2bc460791931826435c8665193981e465420d8c04a2cb303c8c99195180a45945e3918f232f108c5fc5165a32a148420c8be9180a0f0404a84d50336068c269836f20160054594817f082605748b28bf8a32b19fc5cc5193981e304c5d9919117f242dc866c429178d42de291900e9767304c5d98b28a13b0d440d4819b213a04ca800c4d10336068c26984bf219a05f25d9c4d509a611042168bc717f2400400a8412951b0e440994419951a2fe426a84d309ae0ec41d7802309f61062546c4d309ae2a347b68af0951b0edc8b58095151a0912359c65f181e056435990b69733134426984bc951b2e64594810715190ede26984d7012215dc1db4a8d86a22ecc5468bc6a13b11141c38bda976713442698423085230146098bad8d0613025ccc0f706a206a40cd8133088a0e2c5ed4a8d888a0e145ed46b389a2134c25e84bf181e1acc3558a8d178e2a645f483c315e205ec59a86889533134c26b83b1075e004c275836e951b2a641dd8be894cf1a541b94a6384f2464a51ec4d509a62b5a4aac0b321390d4626884d509a60d4460289551516125c5324955980a135426984a3091e298a1a8c95506a128c635986ab201e05e480585230d110d465188bc712ce134c26884bf097a2eb435584d5033605dc8c8817915e22fe45d983510852304c33f8c0f079228941a08b98946306a40cd83910271259e5468b2892ab299c1fc84d109aa134c26b895514fe2a2c532839b17d20ebc1d88a9909d6004c1b78bc692ab255426b81a90d5613540cd896714b228f40998391178e2a645f483bb077a303c578823b17320d4c1398a30947b46445fc841f083a4654609496794ce259c51e91610d56135435c8461232229a45fc8637083a46568058bc6a2c306a40cd8132947b04b41c88b29086e2f1a4b3c9550d5613540cd84d312ce0e445e38a9917d20eec1cd83bd181e2bc411d8b9906a609cc51e49678352066c0998967180a12448ca496789a2134c4b38bc715322fa41dd83bd181e2bc40bb858f09852a6626984d71eda45ac57883c9181d259e26984d71532403c1cd84eb075e) (ReplayFast.packedGroup 6 0x143428985191dc5484629c81eca39b16448e6520f9c9210e46a2520b9fa231cc9058c429fa3483c7e88d7ea41f08440fb8df2a41b31cc1078c42a41708440fc8c58a4130a740995207949a09ac4e9486d90da22ec135885890db09d4133886c96171ac43548689161617d47f2472986061ca2260c5f90981444678b9110a40b158470c4efd9dfa3b9c20f8ed89dfb107421a8efc81d7076c07551d38bce474a901c5111ee9459e35886a90d122c2c2fa85a68fab0fb48b34729827e1572090c6bf0d7a1ca409087d4a4031afc35e91ff81da104a8cac6b10d6e46528fec6d5069547ee36a85bc943b0d8c1b083969317287418283091315287650e8303138547e6113814b05fb0c5417e51f78652089c1448fe8a3eb19140a084a108dd47ce14582a6a33f089c187823e94431df43d4498f94420c14184898e9443271c1818a209da3467c8f04ecd896e3f02049c19d034a024c7894d058ade0f7c1d7474f85e61d3c3d690f88fb7341476687db07960f1c76851f183b208f28f7d169048143263a590c8923f247c4908307127d47b62c09134a3d714dc2d851e98bea0a9a8f3c4b7209146e636891b8a3cb010c0544a27944e28ba48fc3050612247a8f1c4b312ad47862b38592a3bf0c3c17e51dd8ace476e2c88504a3b31f0433240eb81d600b278ccf1906e5475e7898138a3ab0de455651d381e6105a8e8d1c3047d473e1938107055147361948b0aa3971b244b351c98032009c05451c7903a09bc40351c5939e16044ec4fb1a38a3ec449951c5a38a09c41368a40a38b274413c89e89f632524137896a9ae347146b88a5304da27ca6b8cd711f6147164bb8d7112a1470e04280a8a383005c01280a8a37f0df40345159802245628dec327020605f2869c6b10d6e434a8ddc329048d46e63628a5081df14842c940eb8d7e1af407580eea36f0c5412151ab864e091a7f8c6bf0d7a46ac7f8808d2355053e35f86b10d7a08fc0a791aa9417265c505830714a146d629b8382a3670ef46b251b18d9e1b4452651af816e01a28d6c581145946ae2b88232a35306fc05280da98170654605519f89d2467a8d3ca5513320c1c50651a5865217d47ea510ba296442a8d1c1d90481344e6898537072d468612182fb0465467e27585b0a33b12cc2508a6aa2231afc35e86b700d211641b39110a2cf13dc8b3519b8ade0eca8ccc083010206ba8cbc45b1485464e78991930059289e2508a26863f0c7c7c851958bea17a21aac2dd06a9464e0808130a22b0b5c88a50d1851243428c6c2c7058a04740f650578962415a8c5c107026d45e62fc863aa2cf13f42d843e387c6115a59cc1d703b60b123d9d13b0c8e0c1c3ef86688b57133459c86450f361eca297c52f0ab5169e2d585a6a2cb0a2417d4d739ae610746b2515f8296441a8a5c36706c6114289fc2d720c944de170863aa237045416d8724a22b0a14832510585b218e269dcd3b03e634d287bc1d903ae2fd2578caf104263232879c5ef0cd143c606281aea1c343cc5a750db828a43045a750d38916067422c50cd8c8a050482bc66920ae058a631c20b03e6318a854cc51041632ca6c4c21703fa08246c450a18972412200ec023003a031284ec2091a693fbe18e90a09f770b747dd4c139fde0dca0a7c14f18260bea847cdc5211b0824650506f833a0b2a7a2c489090605447d5475f8dae3d143af4e87896a1222077c0ef035d33b67438cf319da0eec67750678a3a147c6524cb7996e32ac1e18c28a0c7055c0a78416a08304841644f199e32032a812cef71a460ef4771501d8366400618483589f6f03b420b4fa78282438c87b4f7f8f320512585c6b10d522c2a000c00106d907ee10a81fb1b113d5e03181ee9883084c0fd8c409b9f371c66983bd1b9d3d5603381ec9ea331040ff8c529e630f146644c0f8176303a797c6a90d6e18fa78dc38b08ad0af615e81ae9e230fb42d84f039ffa07ba77cc3bb006934961e183d8856f1d2415b46238c46376a609c0eb035d303e042825c97b70f7c0728bda9817069406d4c058d521adc31b4bf982ae122a5fac0b904b92fa65f48dbf078633225f4c3c90776332a5f1c193033e036a5efcee71df20ef46924bdb8b623d441d94bc3837e05f25dbc3df1ead06b60df80da81bf037c0d6469183ae1a420eac5d503a92ece89c90e0975b3edc7984ab78c262ada1a1c1b706852e662cc917897170b5c8824b818daa41025b7c1b720c52da689f8f028f7b14bc3de470383721c0a5b1c33522bd2d3e05990a8828b05148374b3f8372419a59cc49b20491f8e19a87e295ff146457f4b07895e2c1a597c613226d2ca60d9908c9647070c86947a583923d7a0e9c1d30f491d7e36b875e963f1b7c7d34b1b89a63c4257fc04106d9227e57f8b1b113e0c0c4254b1b860a0c244154aff911a230c183882e95e33234103821518a52bae23983b4956f140c2808f17005a0e0422b4aad8c3643c2555c52f0a621b02553c1c122352a3e18a8a8d844e42ba536c08501023c924b3c37321e60f6a3f0c023002a03640b880a88f7f06740ca817e8f7b159c28d85048f7701840d74763991a1c9e109821922290f5e05883d6868709b41a18f690f951c1639981f703e62ab22d3c5a70a091c0e13880af21fa4032378c6d70fc11bae058859707b507360e686ea8ba717742ff4529811e)) (q (ReplayFast.packedGroup 6 0x62670a8e2505ce38b2069c30f15190336066818901a52a8e3998aa303fa2cf295bc199034e04ca2aec6cb028212842ae52b58162417a959c6e9069d459632b9164a3db1b1c8f652b1833a05f27dbc0c324a63eda6f4c1f503ee319a0a7c14f1bd14abe308863ea4232294451802c8437152410d42c98d6e48441644b5d84ce2d7290bd217139e09ac515521784ea485a940d28105454ab68e9914105454aae95091a29a3b107421a8d1ca553146c953859284872f3412152a789e613ac2ad52a589ee13bc2ad52a389f213c42ad52a189fe13c42c9529f89fa13bc2c9522b83b248aa689caad176e344a94ec33d0dce1694360529b9fca17426b9cd73086e108476c5299a3b61a225aec2cf03c237a2560cac116b92e4e26884d701ae0ff2560d29917260e545604b9384122e4a94cc35104162e4a94bc04b01514a5637485d0a52705340e184b70301437624d90dca523183c2284af3853e2bca947c09714b549ee25a8f2882ab055493d525f8086497a946c08b07654a2e08b9289837a04ca871d0e30cd14a160ab8f47082a4a12943c157250b197417d42e385c60d3a941cbfb08562f227b9c60f1ee52d1e5a38626a50313c428185fea4ff14742ff527d88722c9a93dc151005949e61708136a46f48dc2824459834a116293bc65109153d1e0ab8f468cb3195432c8504a4eb023c1da52738b022f22938c5310c261412937c04b010e02a21d1c4cf09960e8a936c35b156949ae1088b5aa4d308445ab526788722a82932c03b0e4a1dc41b6526384222d22930c4cf099601fc2b283a8a47b1b8491e43a38ed61bbc3ba87610746000c1b64725899e132c392525f810e00b292ec6ef06e93e7626784cb0ac20e821adc4cf099a0d6a392c07b074508963078f9c8287014c1ba407d8e6201f411281430dd9104e23b84170826184c862406f80de1c921d3c561074d496e2568309167d49663718fc08ebf06ec3af52578676184436046078b12181a5e6c0911799495634284e09e57185c22b42bd857a3caa6bbcd771aca0ee46b740bf817e07ba927c0e5249e0eca929c5e30bbe1b02928c6130d82178c22c524f81763c92926c53503dd492e2ec85d70d814926081810b1ff140560599014a48f18343058504a3b7162c8ed4fcb8dca0b7c7e552458b2e16f281ec1b72079490e08a81c90c223fdc16d8135052e4492920c61b218a2edc16b8d12a47f0b6c827523d8c1e18da91dc559216940f681e80d09e9f09e48fe47e38aa2155c7ac46878db21a1a39dc5490d9a02bc7a7873b0fc548e61c587a4a46f00941da52358c1e115a207c40f091548ce72f842f1c9138ce7198d9f9b3e083c1018d7ea46314ec360522f9f3605fa916c6e309c137f60f982071bf948ae0eb8264a45306dc89b521d836e0d223f5c4cf066a167c3f582548e231c4407e4e339c6648746c94d479c86394c2158d469787065c0cf80a5178646f40859122a44f15cc1d752258d621a942e852238a9e15547ac5221a2de08fa90fc0950485484e35286af0c6d154e2fc83290d1d15362a9854d1eb1480e4aa90a70f121cfa003c00706a116de1cd85970d8e160424e86450b6e1f343a8878908e240d60c683d8941740d467249c5860a27124c5c98b141546e636986c914a94216138908482a708b40a951b18a32484a8d2c57b2405445636791b8a1a31b348d84e878ca23a1a326c64d2349428632e90d0a083185488a4f558ca24282689c61b20812ede29f8f548adf15bc5db4b2f82362cba502ca1d1a250b4650282d11459281616782d314090b4616889f89b3f37cc0fa8d9ea43b07e46f44e379c6e10d4717520fa41e10d421b8d4ca4372cd41234a179456285c18189a6a43323dc2008902a3ef47dc68b4d75824e06ba05bc075016d1fce3f98ff5086e10746ba521784ce2782908c05b2421054e0a991de99af335c66481f91a0d482e71e92079b2a07e46f5511186523f5205bc3f9016d281e88882cf05a6281a80fc0b901b53fc61818a149fd7089c8ef4c63a40e099c13a89ec8fab1b4c80f85bc8243318c90540b79fe20ca409081c5181647c406d8feb016a02dc05c81090faa464a814d02923f948561408fe8a2cf0b847e14ff18652048411e8ff1051e459a7f8c12118162f8c88381c501b602e47f851eba212477663a82111b41459e0e28c0b026544de814903ea223293c16889faa05340a48fd5075884210cc77d505599a207dc66c4c1b983607e46144f5199a208146614c639b12318c7a84c5986521a2237ecf970915061e135827510a904861fc8120829f083462c412182421bf48e681870bf214bc2fa8a1d029d2fe6272907515fd053e194823f0ae2076435486b10d1a028c052809f1a2e459c2828233233614dc06a80d907ee053c88884bf1f562fe2090c6a906521ac437e868d239a061c2fc852f01460dbc05281208dfb47340c385f90a5e028c1b7856704721bf45fa91368dfb17e429785f503ae14e450e91dc830f0ca48e686b10d521a242b382390dfa2fd482a81871e21415635886a906521a2411c8bf50faa159c04f80a30a5e44dc85b82a703b6071482a5137872e0fb48f546fd8d621aa4194868921ae1aa435b91370d621aa4194868b014a47342978120806700cc03686fd1e7d048629c83f7143a3ff468980d501b207bc09084bea42714442858dd88a1b) (ReplayFast.packedGroup 6 0x22a41cd87830f320f640a2869b111e1e8411391b7106106a63a7880903722294004833d004e0064054817702e205ac7bf9007072a04cc09b81a9034a0af23a7c8090372495c45488a50012009c00c83650e9e02a48fd88af09220e6c72692e31efe47e680385591182117c96c88aa9eff124492b88a90d861a941b991f90f4e3dfc44752e38b964b8a3a7d25711520d841b287db0b9642643a788af09220e6c971cef30416372a3a7c36506ce3d1c8fd90ed0906223c418819f0ca24064462821d0e9d4b868fd88aea5b7089c11e52a588a622aa89ac4b723f5340605883bd0792411c7ad92448d474b6c455400991761a8c46286c70012202413b92571152165c1b0836306ca0d9c6808397114a150c95285810b6e16fc3719259115e1f14766848d1e8e1f04418888f20370c1c89a4d01a4ae0ff2351d25706ca0d9c35188af0ca2120c25a83fc8d47002445d880904ee495c454836106c61a8c45983970a86123c21e46a39012009c1b0801906ca0d9c7e384bb114a02a441883b78736025c688841d1a01002645d880904ee495c45480b100d60edc4628009115e1a8c4599039106222940d8839b01a2406c82346a384ee002445781b901a21c2c3d5848f201900261b283671eaa19444188483091a12d445288b3012e00221dbc8bb04ee495c4548597099e0d8c1b283670d8e4b844578f47111e0cc432392e3076e1a8c46092e78c02180c86288aaa5c71b1c97152e58b024842970c8bb04ee495c45486c70b2e191497083b725c71f2445285810b794b8645d802b0042009c00c88c10a9216dc90843b78d8e01ac92b88a90b2e133c1b392e3044a0edc45582db10f20ccc30486a2a4af16bc97043b78d8e0d9c11288ab099a01ac1b28597076e22cc2688395114a3cbc7d0863f0b02495c300924510f21f0c3e4833322761a8c87cc88f0c8a3d1c45743b7816206e4068870b0f5640341db90f9091a22bc8fd8830a5c70d941b386a50d521b8c36c92e11166231445481b90162034438587ab201a0edc2468483115d4b861b1836501860f9a96fc50100560aa415382d905154b76096863ca5b7183c8a552d986c60d9c96bc11708a547ee0a690eca23309e48fd507384de40ca4aad11920e62552782c0c31e094b560de810703014b4e0a38103030148f62ac923ca44f0b6c81850ff8b021f5216ac31b05aa4aca6e7c1bd21fd2fa65f48dce9f77255c1398a288e9b0bcc3a6901c885b045c2164eb5877a3ad2741c67b0ce61b024e7d227139e09a44a24e118dd23eea373c6e7204d37f60da8495182536d6182913497d70f241de8bea99b312b40da8fec83f737f40fd8db49987361470883bd198607cc7414cc399b2082c66150f18ace15a43604e85a33243c21a9ce8506a545f6274917ca5a325e41398a54a59f09cc52652cd9a2e14142b68f24a34f0c9c0c24a1f8db218fa4e2c5670ada40ea4c6d1a7138a26341848a1e938b0c0c4e2519ba1d6466c966495984ea09cc4ac523fa47e2512966c0e504bd46c62ed84169b8f022404585788a1b14348d88dc70a1237122f8c5f10bee1412965c101026925de4bb827704ea25424bbc97704e6294a964c19702694b1e87580e481770cf405d808f035d3a26744841f1d21359e6b384311ac135f621b84351af94b1620e8d1a9cfb358c21c8ee49c130b7473e4d859c1236140ff8dc49c13082c0f98e089c234b1410581f31c214b166e681ff1b0d1bb627d86ec9d0707fc6684e818f5e3a0c740523f84ee28aa913c27304ce24c27c5c46114513a160cb82629d0709a4133894e9d0324dc13989d49cfb0c6c1a64e7b85063ce273cc1071e7910361b1837f0236115420685049b6b37f46c081ff1b6937f61058dfc9cef36d43108db89ce30c6c9594e6f848e39ae042823e9c53163c11f4dad8cfe2daa6d5c67f01dd36a6371860f0c7d369e05c82629b4b06d424a83729a4312ac3ea4c798db6401a2dcc6651f1616e261ac1151ead1bb61158d20880b30d41e48c791cde36941058e2886bf014c1af86ef0dda10148a44c79986a0f247148c3507920e5463c82091b49354e072824097fb0ed45fe8bcd202e0ec2695c08b07c20ec2640c4451cd531fe23c922698fb107c7384c7b83de3ea402f8f24986b0f0c1c78391186a39dc6d38c7a986b0e441c78da918fa354c61a82111a5531f61c8838f07860f2c805804d18fa3a0c63f8e81083e39ec074836f09da36aa63ed00b071e403c2768afb18fa39e420f8e8498fb0e4463e841f1b5a08446404c7da58a31f273cc38f1cf936a61e183cb258e0054011836f09d614946d484391cf22bac7414da9a47e10846d44dab9b4e4b041088daa9b4f08446d352c7a58e48fc1e183cb084236a496492c11b4e0e3c1088e76a59336ac1c782111d0136a66d4838f042239f2963d23f07860f2c27d84ed06de004c21c842125920e3c1da92c71d0211cc73e52c99cea176c73c52c789f60ed496285db08e63a0a962c2111b5148fe1e183cb072231fc63d923f0e8a00542108c7d2587176c960c473082d48fe21c8c80a193184491f47158966416495f857b0e2a432411f52bf827e0c1c0b24fa789423e9a171c6e505c54af613a827712a54aee28d85cb0b254ae62399140a3ef13ec20b50ab89aa42aa8e6d0a30515461636391849c5b13b42c94e2584f244da70ad1cd23ed)))) (q (q (ReplayFast.packedGroup 6 0xf5c4598553004e0064273d03901510f5e05c88c509ce0dac4578553012a00241eb88bb10b220240158021004e006438184912421139e2a9809507ae22ec404800910b2123427387031165154e40480b9118a154c45985ed0cca12ec2cd466580120f5c783836106ca19922f6c0b9118a154c45981a9115e00241eb8f0706ca0d9c2f68cdf08ce3382332d099114917b62a988b309ce00241eb8f0719c5139e05c88c5035222bc265800907ae3c1c45d8859101202bc19a848d097620c40d88141019e430c383870909ce3d9c3cc871711563e3c0b287dd021e0874180888f242a21e22a9c3d71176202400488590aa612343818809017223141b385ed115e2c6c2cd45ed88ca002442c83d711762024246900d0f4e3d9c7c7821d09b202e446288a5097e1be418c888e8b37229404b88308aa70f5c45d80b9118a0dac2cd88af0af6123c3a743d780560084013801924220f5c3f344fd86ca0d9c93b43d790120fd445981b90aa612341eb80b9118a1b6c00488590b1e13f44578b4f21b61e0c44787a70ca60c5c1b986890d9e17e446044fd817223142c78009004e13f41b283671e8e414a2a9c3d7017223142c7859a87af2024013801901520d9405c88c51eaa22bc2c7832d07ae125c05c88c50db6002442c868d0ca6223c1f590db11510f5e1eb88c10172231425d846111650f5e05c88c50b1e002442c836106ce154c2fc817704d23f3a05cc36506ce02e441886a311660f5c59586af0bd90f5e1eb8a670cca22a41f987f68ccb0f5c0158021004e00643bd88af0012216433288a494cf22bc53386a311661b240048859005600840138019101206e41b987a70f062c244548b4f24212c261f58a670d4622cc364880903720dcc0048859210622ea533c6a3116602e4418848d09264b823fbc02b0042009c00c877ba5ca22ea332d0e10cc917b622d85ec87af22943bd88bb017220c4004885907ae47ec45786650f4e1e0c5a787e787d622a21ebc65f0d460f5c23284bc8ccb1a8c45984a90d921f9c1b943d78d4622cc45284a90d9202e441883d706ca0d9c4578f470fee0dcc7f687a906021f0433285eb0bde2304533817725bd299e004802723051fde35188b30ef622ec3f3c1b907f220223dac10702f91dee32f85b3253e1dec05c91ab10611dee35188b30ef612343a780b9014a20c23bdc5b30d4622cc05c88310cbe47ec45784930e9e4a7c052859a8e9f002442c85990b66202478381b90fa91a8e1fa88a50cbe22ec94f8581017220c41b0836709ef041c6b944e7821a139a1ebc36506ce191c87c40b98cbe02e494f83f50cbe02e494f83eb0d4502e605c83d70d4613dc1f988ba8d4722cc0da86c9114a12cc004885906ca0d9c45483730f4e1ea43c187170f822d3c85388af1e8e223c95f83c320350f5e05c88b3036a1b2445284b302b2197c013836100320d941b3880901521f6c1b984c30f523d1c38b83d7111d13de452800910b242141f688088173229405c83f5117502e60048859210a0fdc404400980121d3c05c81cb1062231435188bb0f6a13dc4478647114a160466c877a89ef1ed405c80090e9e072c46286a31176495c454883100560084013801906ca0d9c7a384f7115d1ed635180090e9e02e40e588c5106213bc183888f20ba47848cf44f78fce484205cc009039600241fb80b8835312d41b540b99166002405c802109ee0d8c1b380b704c607bc58481a88ef70fdc459474f801206fc0528075203d1a8e1fc80088bdb452c455459b86c20d943ed88a48a571b34295454b8e161eac1b9452b8162165c13b854920210afe15f81ee8013382400444e786c60d9c22943d59ea2084482a42df85be3e4a1b5c36506ce3c721abc647060e336215ec323048d026625884a51085002604c85a50011051682390c10f41026604c88b307ea002204cc80924ae22a4452850109de0d841b1836506ce06e43a7848d013222bc7a3888f028a0af446286c90c8e0dcc3d487c106ae0f541b588c10bfe17bc33283bb1d910f5e04b92be86d7116c35143578e9e12344049257115206e415e88c50d920dcc3d487c10f4e0d9c1b28099115e3d1c4478009099e44ec300835711820dac455860910f2156437083d70af6401a1ebc6470cca17ac882436b8c02452a1abc36325cd0af61b38365013222bc7a3888f09a61d3c24688090372495c45488a5001202c419e86db1636194441886c10916025c09f8193033a0af446086cf1e323b7c03580f702650af630781a988b622aa0a2c099115e1d3c24688090372495c45488a50162009c00c836506ce06a40a283cf057a1b241ab42bd9012495c45488a50e9e123405881b9035205141e8857b079e02644578009004e00641b2836706e61ea438b82bd06af231458d80a9083a344215ec36706ca3d1c447848d257e20c459586a523f1051692b88a9101202c445281b90e9e12340d48099115e00243fb836106ca0d9c04b88311eaa2cac46286430d4a1b241b987a70f521e0c3e083d707b214ac2cd81450af60f248038e3f072a032464d41458b660d5c1b28367079a19941b584290bde17b42738eef0f6a172c2a58eec81331d3c26c800908ca02640a241a98ef61dfc3c187ab14ce0f620a2d257115222943a7848d101206e400480b103520af41b981450f4d0af636186cf200e15644604145a4ae) (q (ReplayFast.packedGroup 6 0x1bdc38587c90f461f7486e88930d262284010830d05c522861b08363223209e487285be911f20fc1b28367080210d4778484d888a33fa423c8f10b0223aa41fc36106c60d941b3888e90730f241dd885e904b0d841b183671db21114763481f88021e14681867f07764b12351c32f066a1a8a372c81f107223ac37288f0903f20fc40b881f104a0e6c2c083b6907f20fc1cd83b710be025c42385811099217e1b1836506ce34342228d10907f20fc484885f1205219646d891b253e245c2c083e9076e0e6c4764341a5b20d0242fd08520ee002443246e59022421483b800910bd0d0637288f5068220ec27bc3f5207223ec464836106ce23dc94f84f686831b941a088f48e9f23dc1b08367053e1a0c47d929f0b0235ca1a0c3f511ee0fdc40988c906820fa44704341868206c404b874e868309e413883408e9f165c0589185019e23ec38381a90f0623cc1cd90468dcb0b7c13d848d08c223e47fb88810e9e20ec3bd86e5059e1d7a3feca1d0ab223dc13a90328ef70c041718021061223ec2fc82e105451d3e23088f905be09ec08382e1064e0a821f8c3bd1d6d0b7e3a792d905be1ff441d88a111f60fc44008fcb00420c143bd8894900323ec28084ef06c20d9c47c85ff08c223d41fa87b591ee4a7c46485811df90fc645088fb0a0213bc1b0836707e223e42ff85ef1d7a107475743f185c6008446488a5114223ec24687b5226a23cc322839b11c2495c1f883ef1026200447b81b70b0241f2452c36106ca0d9c45247b5837a22845aa87b4914b3acc20e8ea69143041c81c88f508c223e41b083670bf21fca3fec2df25b21d3c38487fd1093116c468483188ba243a416c45b12251dee0de877a8ffb1d3c96c82df0e120d941b384050ffa116c22e84bd121e244c7a382e311360c1401047fd88ba0d943a782df25b21c243fe8f5506c20d9c22d890f11fe10041718021105a2434418839b11ce495c1f68f07103621241e183bb1a0521260db83651eaa23fc1cd88e724ae21a405785990daa0d841b38f8720520ef41668ed90cfe473a418c36106ca0d9c73a8ecb1a2210dc21a8d69052e22ea416c36506ce0fe41f5881b11ce0e6c1398e4a8ffb116c421470986c20d941b38709207206a441a883f08ba100442483f707ea0fa417187fd108e20e4010839b0daa09e47658d011a211c261b0836506ce1c2442691351212237c20083f5253e0fa4478839b1d9634441e483b68e13117438488db106a20860e482e1020e4ac47e647a186c20d9c0838ff48e131404277836106ce1c2442485ff020e1fca384c40506ca0d9c38484c505c63d1c010830510591dee08391008e1344d41b0836707ea0fa494f87090ef6240c27bc58109ed1dee1b08367073623ac20085811a360ef476c470986c20d941b383b70b02486468883c91d950ede1b1836506ce3bbc2228ee885bf0b7c22e83b6880b1e8441883bd10f10ede16f92d9076e118447a43b786c20d941b3840511f606a446488f307ee0fa440983b711c11016464840507ea23dc84290770683002443042dfa5b21d3c454834111f21dec38482de8ef70d841b388a5115e3aa47338d57083e0a5c7574709861223ec2fc88c90f0a025c202c3f710250d06454874f11663e440108309080a00843bd8309060605641b2836706821c244504341a4861b8c2fc83d70c7a1abc2a186890b961e14410834110fa23541fb83e9101a231c1678a6286830d841b388bb086a3a241a08e4091770d841b283671de20ef476d482186c20d8c20e841f088a3b223c2c36106ce3474681841f1a151dee010830906ca0d9c48d81a911b624141f4840107ee23b4410839b012e3442202c405053a0a3c3c284350ef510161b0836705c2246c0d487f311b6241433f8291080235cc2028cea91671d3c45942df85be0082459c879115f0d9c45748a9a5b21d3c1b388a9115621e4457c8a5083a10d47348d59052e3af2455c15906ca0d9c22d890f05c6008418188ab113522a60ac848d06ca0d9c47c88f505c600844548303112a22ae7a384be91530b8c01086d7114a22a447981411bf922a60da836506ce3d1c44a813f182522961b08367084210dc754488f9d961114762487986c20d8c1b38ea9088a3a92436c59904de1f5242ed25710c2217440983f320e623da42ed25710c22166136903290630d8c1b38cf5088a33da404c0970e051fde47b90cb10251f9e17180208f430d8c1b283671d621114759479b87363dc20b1c1b30282058a3c2c36306ce39fc2228e728ef70d841b18367190239b23a7c3670e9e107421b877b053e0a546a8477b8e9e10d420e836106ce1fcc1498e7e8e9f0d841b3874f0fe60a4c1b0836718fa39b23a7c36106ce0a7c14a8d4f084239b238bc14b05ed19060bd8640880f13342658406801f003c3bc83a88e133d1c26246e5887e00821a7c0270032461a1a0c30106820084372834e8df3144477c46a380122172332c5990b2e17b642e9257118d166e28885851e7600d22a9c6af0d4a18ea1ebc6d922f10c663578688817307ec719402187ae00ac010802700320fb49088319115e02e446284fd033a154c459836306ce116c95243198aa622a445983d701722314004885909220e6c5a790db0f0a1e0c447879b0f4e166c4188319043a480c1fc886c8b371e843498da48aa70fdc1ebc0b9118a) (ReplayFast.packedGroup 6 0x8f2384c1d71bd51bf60ec910321961bde950823e8dcb12cc42d46d1836a12b43d89086876f055c1db466583b607641898fe88c831b4481e45ed8dae09cc81e45ab865a3f82280c0091c2913f619382a889ef05dc277c08720c1139e2e285cd2495120e2108d9a88871b2c83d8344883702a483080432255101621a841f1da91006218842f08363b6a1dbc1db03b2197417f436b836606c44034367a38247c21b2c48b090a1944263436399be38fc1e48e5086c3256491f434f8daa40b2198c6e1200d0cbe25186f086231b848ad42df820e12fa0a7cde9029d09ee357868a839b2f7c7ee8ed30786342a0d4c329055102660d283e6805706fc052901e804f1e243a8839b206a4112010c31121d100668ec87a880134b64004802b24b207340d4834f1226026400c890d0bda0cc43638193065e43b447f4019803206a40e68009005649641a78913013209ec42186f70042009c2ac83f905be0a7c46880a908090d3e0e68009005649640d4884300420d841b3836b11fe100424d8ed5086a17e477d4331801200ac92c81cd0bda06a4421802106ca0d9c04c86f70d8e0b8419788ff21da120c0ce855315e621e420e8eb8865f0734004802b24b20cbc0d4884300420d8c1b384010b56111c775402b804206a4004802700320d941b38331039213847e383f707ea0fa435280a9253e120c372802a866307344188020839b116c010c1a91076002428084ef06ca0d9c19888f5039a07242708021245a1b0c35286dd036623e424188fb0bfe23cc18484b10bde41d48664331835220ec004836106ce0cc4253827b069e3b5421a8efb053e0a5c3bd8eb8869f06a441d84a704f60cc40048361083a107c770829f052e1dec755427b80120d841b382e8835300241b0836723f606a4890827b11e623d4247810705d3305c6b084211da909ee0838009224247ec1b0836708b6305c47f84011abe10cc76a41a98352041c13d42b58b2e389213dc45b00121404277836106ce11743f9890f1f8e17fa0d4c0090a0213bc1b08367066223d47e383f511f617fc3da417b8836357a004c4e709ee06a41db92d900122434418802700320ba440d80a90c3e110c2f6832f099a0d941b3817b02d60d3c17188870042182436a81b7059e0d2c3ab87530e921c7c15a864304f62cac17d88ff0c96226a174c5ed065e133403a8a1d2236150c443843f0c12008436a8275059e16fc79087c70f9e190c3a4875d056a47f41a2827b05d206cc180889b108605ac17d44f7a5b2116c00443b789ce06a404a848d004e0d8400c836307f213f427b8559072e01ac32082e311a220341db802103761b5c78c44f789ee13f61fc81a9004e0064054817b02e2427c010816b02ee139c96c800906c20d8c22d845d1036243c2ac834f072e221c03583eb059e09cc4738665016223fc81e84fd0d9620b2273c3f509ce4b6400481a9004e00641fb80a902ee44d481c83e9253e0d841b38d73108e19944848581120519961b2836708020e6c41f84371ad1139e96c8009099a06a404a84f711aa1994273817b02ee44d481c88cd11be1914363834f05c621f401083f724f20ccc304880d00d61c840db83b70e1a032a27bd2d9001200ae22e88da801300ac01084f7064600ac01084f70dbe00240d4802700323e0c05444f7801213dc01580210352025437e8709018e1fdc47a88fb0d9220ec0da848d06ca0d9c46484c30b023d1c82c88948e1300248e481a88dfb00ac18d802089ef139c004c4f7035205dc015800910c2008404a848d11ea2a9c16e86e9026e23dc03a87031025139e0d4802700320fdc054434f82ee05c4913402b8e1206a4013801900560fdc273880080571c240d482e100560d3c27b88fb0d96232404a836506ce20ec26281b31e8e0fd444a874f0e290d3e0d4836106ca0d9c3f9855302ee0d3c26280d70df900ae92182e10dc614040158027003240e41eb85f901521abc19480d705461a247cb828b0472447a384c1a906c20d9c47a833105c21c741eb85f90c221c2416788808e3b0b8447a8095091a1404015836506ce23ec38e883b02f605dc0b882a1244e0a2c7a384bc8e3b0c2442e87fd11c201d4409827321111c267448435083a3a721a0c1bd02fa067409a433188c223e2186c4351c8106a61b08367068206a4198830d0e121174487871d0cfe1a143f984051156041c421471d86ca0d9c94f84c7097a156459582e11f411c2622d83408def0c0418487e6865f0cbc19a800910d11a8e36a826f0b7d17b62cb859911ce495c434444384f209c40048021087e21c2198c1a910920d0216fc36106c64b741cb41a986820fd40d4929f061a1a8c0d4834107ea4a7c18688df05be09ec1fb880d11aa19943638331119a1914266848d08ba131443287a11fee208443e83010c1240247cf4331876e13341b283671e8e44d44498835066204fc323845d0362236c7fb90e710f90ede05880af0bd90c361b0836306ce0c3441c883f07862134681430d86c60d9c41283b7077a346c2228d0e83530d041fb83f505be09ec246903903520fa418686f70886205c408839b107e223c1e4867f076d1bde1a0836106ce217c37b881f11c5110e221809706521c2237bc34110be0e6c22e87850bf22412186c4cd11aa20344668835118e19940d881410802117405888db1fee21f4199810f0e3a))) (q (q (ReplayFast.packedGroup 6 0x7648f8823f08e2052c1a2815f104602bc13381d70b963f446cf83f50bda24421a2c667113e057c133830511220d142218107252511c60eb8deb1b2a482c0fb839518d1110e0ed8305112e127408382a1059a1bc41fa8898868b02540af86cb08e20d1422184a916de202a238c15f113220640578b8e868b0d148194443891a199c44f8443092212a4483814d25a9110e46e830511210d1636b81bb02be02541a28305211620121a2c15f104602bc1a243f383720d1687e837285cb099c0af41d58dca21d20a5c1d90ded01fe3ad8789214d0016333815f03b607641db82f905ee1c5c321813d02960014461888b120e212c13382cf0366078403f81d508e2127c46e41d582be1e7c3d1873d0eba40547a091fd11de24441f7891880ff001438b888b05ca057c0f086671186099c0ed81d703b22d7403f8dea800b076c0ec82f702961c5c172866702be075c1a2844303c20754417826723e200145ae807f9afe377c6f38f990aca01fc27187350e6234e43798723053a0fcc6fa40058012057c13383b703c2140c27884ff03ae13e42709237076e0b9428181db0052075c0ec8e131b0e378c6fc85130ac6001420b8e0c89c33d2c6f743f38e8e136a0eac15f0cce076c0ec82f702960d1438b844303c20edc18488ad09421c8411e83b7115a057c0eb81d51e9613847078df104d209ac40388b707e6228c1cd88a689c313c427f859307ea130a0eac3b705ca076c27881d703b2362c6fd8de503aa384c2b2807f1f32138c3988d3d0e46403c2728e0a83ab002428184f109fe13e491b40058baa00140ea444390ee0c2441443458cce057c22181e10689110e0ed81d905ee052c17c86430e2e0edc0af8877110620a413381b309421574373907c868b199c17283b703b6076417c864305ee052c0eb8de1032604f4352815f09e21e14417883d04ce1b2c16783450eb61d4c3aa87511ece1f0480a84e1088619ac82285eb0dea0eec153900f1bfd1386246849309c221023c2c00903ae07640ed82f702960be432183b70cce057c28184f109fe13e43908e070f0a380c3d888ad1146164c26192371c020e6c1f788a68f63099c0d9907c8f0b0edc25984a111951c860ec914e8e2f076c0eb81d905f20bdc357906e8dcf15ec90f466785c61b9a0b1c0950ccd057e0af81d703b22fd40b14715804a13fc1d988d3092212ac2548901108a3d5448c46e783b60b7458f92808dcb0b5c0ed81d71fc509f608b923482c7057c13e81630dca0ff2177c3270ff50ac622b887e855f0bbc15782b11f491b960eb81d91e991b4619592d48d0b02c481e44bb90820c0c44c43fb895a40ca1eac2d30a920d3a1acc3d5183630621a3d1e7096e1a9481342b5868e20dc425882f0b0206dc15a4347812e06c41a3859701624ad48c288c2868f23bc83b88a684fb030c2d7922a82c7057c87b81d703b23d3489c86a904ba065c0b184e1238209f425a92aa84fb057c87b81d703b23d3489c86a904ba065c0b184e1238213148d181d90d0a08f20a2c39b0289058e354902709764a8495581d922d9057e704885503b2058c41381b304fa057c43986cb061208f41a3809510c6216c1db871510a1057e0af827d0e910d1e0ec823f047a15ec04a8fa684fb216c0af835904fa0fec433427d84fa0ca4439427d868e0c040b188271c12215418788510c8e1b9404a827d0e361b42372c163104e468c2bd8cd886b30d1c704885502c6209c0d987ff2382025c1ac88730d960c3c42890590ccf15ec8d1435982be163c8d1434782c6209c0af84ab0966219c43983fb062b163c8e091a282c7057c18a886702c61234373431582c612340af831510b612a4248887310c61b6c2c786510d190c560b1832d0e2e21ca0b1c327062a21440af8e0910aa07643a787ff036e0fd443386d706e61ea43e0823f0af6163c6da887282bf057c333882682bf058c332885106b2382442a886b0daa076c0d9813f06060ca415382a301ee0b341a3875b0e32057a0b1c8731c1221543338827061206cc1ac81db0e4240043ad87190dca0a9c07b878510a20edc43184a102c51e167048855061206cc09f815f82be02548f846e590e6382442a8667104e06cc39090010eae1f4c1ac886b0daa0c3c42886e505ae0b84427886f0a9218142f786268dcb382442a81b320021d6c38c81db054a03dc3728ff28e430b34704885503b6075c7f182cf109d199e1ac81db064e16ae08382a686b3382442a85ab10e60d641848305104e0c54428435990d616ac43985eb1c12215436a81d90f0a209c18a832710a21c8432386670fd21d743d88359036e1ffc052823c8f63076c166810705411e1643585ab10e617ac70488550daa06cc3d888630282128432287848f63382442a81b310d616ac43985eb0daa0edc428813f0c8e1b943c2d0e3012a4aaa38bc4a910b50c560ed81d9062a1c5a2d5c3290b551dee04a91a28b571dec413886b0b56382442a8785030e216c3d083f710cd1e8625590328ef721ac2d5832d0ef61e16704885510d61ffc13c86d5243a1d643e481d703b208fc903857b0b751dee196874e8b5717ac70488550daa076c0ec83011fd2214418188270bf221bc08382a1059a0b5c4278605030e152431387d90eba47f47a081b710ce1ffc25d85aa8e9f02948f8474983b238a2390c58110b51c760ec86fd2382) (ReplayFast.packedGroup 6 0x93c0fb838f0b962fa44674191831200140c8884506060c840da4303800a0c0c18e88b68607242c00283010e2906460c4890b000a0c0418181911232128445b87158e2a40ca250c323000906460028301095a40cc0c84303860600120c4c00502960fd4474880103120c0e18d81b4831324644228005060624041db889d0c8e04fc0c48191863622da0c4c81d108a06c40af859f099e0014180833503b6075c36581890eb61d4c5b1871f021a18040c882cb11110c0e40e88450362001418086450942203445b830302c641f2406c31b0009200619480048fff001419692aa8ffb138409947bb80ca1eea3fbc5570aa212ea3fac0971ea50bee0ab865d224e105417d47f189523e123f6c73d02fd1fa60de8fc502f91f9e060802c8fc70b5c81847d98656053425c92d48f9f06f4083813286270c4c3cd822f161e12ea3e5c1b91fb51ef627c85350a6601a401647b58ca21a22013c49d0b2e009a3d0c4a921fd18be29a81d70a3a18bc796924b0aea12ea29bc5372461002600492cc8be300242f8479b8012476a3c2c00921dd1bb600486ec8ec7002492f474f80124a6232cc0090cb11d2600492708e8f002494d41558012055239ec009218d1cd60048bc28e4300243f1454d8012153238ec009248d1c5e00492488e13002483547058012488a303c0090c0d1bf600491d681d7002407546f780122c2a049c00901251bd600491928b4f00242d346f380121ef2373c00917651b9600491228d9f002488746a3801241e2348c0091a2d19ae00490d48b3b00242ce466780121fd22f6c0091fc916ae0048f428acb0024348455d80123df209dc009027514160048f5889c7002478a44e180123c4a26dc0091e2d00b6004802c897700242824491800a1994196882a88e3167c1a14443800a0c6c403440f8ab2183c85a4405886210121b3c49d0f350d162cc86a2864b0c5c82d430386121572176c1f31bd10bae1de926485cf01ac3b142e58e0a2a8a01cc03909b501be089806e85c706dc7a742ad89a24a720a8c151081d09ae36b91b884a30024124815f1ff1093e6c48fd08407051c8de41d5818246fa0c3c14f1afe364c1008c4282970c9c002c47103aa052c0028325030e06d60af81b504da09c445b41b5a38e057a0c3c1d9047e15ec11e818702be075c70b8deb04a206d440e8807226e052c00281bb207220620dac14b000a080c0dc81b70369080e0eb81871bd6076470b809502960014101824f0da61b540da424f8296001445b86d72072242a101c15f049e09440c38f8716de22da0c3c18703ab1d3c0a54187800a1d240a58005064a061a0dad0391161061e0af82491d0207540c38005036a076c0ec8fe902be075c101888d0886078405c82d710ed080e0a580052072076c0ec8fe904d61b94101426b83b607640028fe902be09ac44c8805015e1fb2135c15f03c2110a101c15f03ae221443a8803088602bc1018fd10bd9075600281db03b23fa40af889d088607843728888830f052c0029039036a052c0ed81d9000a3fa40af8249020e0a8474082d71c56386c1738186836b052c0ed8005254617e42d5418782be2264402889d0fe221d20a5c36707ee052a0b2c6dd2125052e38e847102960754458414b83b607640028fe9029612ec0b28303068905960ed81d9000a3fa40a584bb0dae06d4264847102ca061c0af833503ae20ac42282e705d61664137823f1bce15ec85f82ad205105960ec800502ca38a4135416582ca199c458426b82ca1c740eac1d9047e15ec135416582ca1b94414416583b607640028fe902960c0c0ea414b83b2001437284e1029620a438e8e2910ee057c444826f0f4221ea0a5c4e103b607640028fe9029620ac0b2871d111905960ed81d9000a3fa40af8471113a09bc3d088908297076c0eb814b1bee061c17684e103b20b8c11f81b5000a163c1b391f10dfa02544178491116e05947b08f8485c7052c1728708855f40dc7b482548297061c27081b50296057c12782510992001419a81d905da0abc71482e2836b06ec0dc81b5105e1bf43fd42e38dae1b3c36988b705c62452270c1d902be21041b3823f0dfa11c42bd88b11702242a248c82f0956228a135c15f105e22dc45181b50b3209ac69044718e9200120c3c005030e3e241b34187800a057c12481d9047e15ec2c78471105e22c445b88a3036a061c2cc8d2088e300140ec823f0b1e15ec238815f03ae138424881bb0606211417285991b1a377c0fa902889c311c40af824903b2210463183031c2d1246002815f09e2076400b8e1704de211446984ab1c4219fc711836f086a387a238c1db03b200147f4882b1132076c0ec80051fd222341a2c1b503b607640028fe902be08fc2bd858f11222274255886c84970d14256824a868b20f424988408497128447e41918ea63d9c3ad8335015e06dc3e582b303210626365921d16521fea0a5c15f03b6075c0ec8e1d1c4e092c6fb40058cce057c0ed81d9000a052c44691f1068a227c052880704d2110c0f0887708e20b9c0c48d8c88e3076c0ec8d91031307d416b81888887076c0eb81d91bbe0b9c6f3434583ae0d142218d830412082c62e83951c09110e0af81d9049607cc6c7434583b208fc27f81d70689052e002866702be13fc0eb81d904ce052c8f8823f014a227c1a2d2bb2415052e002815f04ce)) (q (ReplayFast.packedGroup 6 0x2c4c8c88bbe813712340d1814b0da2026c26884d3033629ac24c8a74833712942478a6e832306244d584931345062624a84ad14dd052e04d84d30296058e253848f1345026e0b1809b031210bc5dd409b81360e541dc818915662e1c1048b4a83130e3c04dc16303360ee404d809d88060d4204dc09b06a20e140ee409b82c6066c0c48391000e0d4435586b9159618dc310809d157a464421c809a813b1354269809c831306240c890b701350276233809c832303dc03591608313058c0cd83bf06a206440c48b93158e085c5cd4163a2d6058a0cdcb8d039e0d420c8c19b032206d41a884d709a60ebc51841cf84162d4a0dac19b09ae134c0c883af071e06d42e58bee8337066c1dc83bf0d7a1aac5e5838f0ba1066e2e583c115a6172c1a883b903360e44201419b8b960d440e7819b03be04820e7c5cb06a2163c11d824f039e07da127d18f232228f415341f7957a08445ac419189e613ec27f86070321073e26884d509a6119c2228a9109522a2a0c8c6ab02c606440da8bef07722f2a0dac3c5077e2eea0c8c4eb09fe13ec1c787468313062457b83c117dd06261e583bf15cd058e26984d71eda2a640b18bcb07962b7a0b1c3c5078e2bda0a5c4d109a62c1c4d28497137504362d784d7067a3eda03ec20f041a32da03dc0250c750156046812f1ae900a6254875e804b17ec2f984ba803f001400f80250652208a012c01f000a0c9c194802910960154012891880ab01f446e4029800a0c6c19488c2803f007c002831b036a00961f58054803f197c02a83eb07d2052c00f802500f6242a012c15f0d9206e425483730f561f2403f810c803f0014014801f004a005c46988cf064e0c6c419925b2421052e002830102be202c0a5881d0b321b1c2c08f8d0b7a20543e283b70f8220148f684b305dd052e4058055000a0c041f78819095240cc221410d800a0c04193831b108a0fec45b40d18796391a03fc6c70b0243d203ec6d5000a0c040af809716dd01ee0af8599000a0c044888581210a48a415a88b080ab0014180815f0312166403f814b04e202bc03d816300a901ee0dc80af04e21b4c2cc878b0f061d0438787c3210101560c48191029601ec03f81b902be09c436984c90b3240bc3758055169e01f43ea846908d6043203ec15f01a20e741cf835d015e09c40e7848f201a1f2c381843d0f4e00bc02985090a4e1e642c3852d0f72192403e835f08dd03461cf81b9015e09c436985991f1e255439f8f670f5a1c343e183731b4a034487a85bf005e1424793410d86e2057c1388599066a076c0eb8b990b7a42fc3e68601088e2d8c08682b305960ac202ac14b0312064403d902f00fe057c13886d30b32015439f87cd1f1e43d42df850903ee0efc1e18702849712ac404407b80f6001202ac15f000a015403dc8ef0646229a02ac1b9015e09c438680cf01a21b4c3d68373205e1bac03d83c108b602bc138859904961f0c7b38f8f04aa450c3b98054849709c42cc90f50b7e0e9c3b9914883ef450c3b387368323062403f815f000a0c040c8844304de12948194191831201fc0af859904e206e40c881f7094a1f520fbc1f70af6057c256877b0e0507de0af82710b3206e43d080af0da607dc125904302be09c4057859903721e84125873f04aa08140af8271015e12943e5424b8afa06e43d6870d0f12447406880cf005e40bc03d86b283ef001441b8321114d058e81b82af0eb61d6438687c9074a08141a2407f82be06242cc80050602052c13880af04da01fc0b188b080ff09b40af814b015e062413881f70b320014180807f02c620ba03fc26d049606240a5824f02be02bc1388599000a0c0447788c311ba1b54914905f243a0f0c03f424f89fe062401283b3000a09b40af814b04e216641808029003e005c12792111f1a0d1c45642b5800a0c84420426d84960624002831d0b664704955424b800a0c8c0fb800504960cb441b424b82be052c057818904e207dc2cc800506020c0c41786d52452417c90e875b0f1240bc1e18832829707dc0a587fa83ef057c0c485b30b3207dc125880f100a200441186c7067e06d409f815f0166133c002830103b6075c1b5880706921d6c3a98b631ece44ec08682550c020acc165880284970014194824a849f057c05782710b3200141808162849720340af818904e2056400283010052007c0128017056a48440c8c00503120c040af8271015e16640b1d22902c6417a0c4c0050312052c0c8824f04960c3c44c424b800a092c136831b000a0c3c446426d800a0c040af826d206612b4255849511220edc332890684970014180815f105612441db830b109620bc1258858849f064440281f7861e00120c8c14b0312001418084a103221fec40c833f100e129c8194191800a0c6c0fb81b902be02bc250814b0322001418081d7062a1c5481b86d70eb61c3406885cb049d1c560e7882f0ff21c5218ac14b062a064236bc15f000a0c0436b877b16dd07de0c4800503ee0ca448841f783120644250880d03ed12860a5818902be0014250826d1026204418d88b09027001418d882e9023001418d815f094209b40a58191039e1fe418a871580f2230a250c15f067e099c403433f867e110a181c32d000907de002830102be075c45888e50d962dbc90e80950eb61d4c38687891ece0e9485390150732) (ReplayFast.packedGroup 6 0x1b0436883c307923572434caeb09f64b02068c86919ba0344721486990d20f141e38ce690d339741e48ce286c721a41b148719c5e10dc6a0486f808e1d12338c671242509be1378675000921b636c868a8f971f2c387477386761dca0d1c6d9034521ae8cd886290d321a48568ce690d30eec1e18cdc90cf462414546cf8c221b3a432c6192099218613b886090c72f3494391688237115c228811b2585066e27a819a90bf217c919486184ea2532116c22d0059217e21a84311c85120e2418d2890a32144722485d8d22098a42dc9c5207602dc2c94859a1f61b9a42ac9a70a9226a2428cded03f2365a427c0ef0ada08f241fc4fb1c591b261fc801f0d91209e14d82468773209c1dc8dc3078233221dcc3b9077a333a413cccb1b7e0f1c6e54195832a05f2004c3b50011062625581888a0319942804785a2721e12376c4eb0dd9195e32b88388cab20fc413446b822a11aa0a8c65502a10ed687b801e86bb11cc27583b5004613b420b42b383be0aca007c35d001d16e636385b88f630c243d8484d8d9a4082209c279245103c60788412909706f491746cf96721b3a37bc0050ded212651685ef145d20864108d928ff310bc3fc46318c62359a423c1bd1fae135a02ac08900a91fe621a87f8901b125440045ab901a16ac62382171b7921164e8845f13ad210e51784ad132121061638b3909c51c261e68a2106e517c659c87088b0f161c2f891468fd71fac0d7483f8e6607d45d14827904e1cca31cc6e10c7120f664283c9191d20ee1e18e92868b045c86286bb068920e614482f88f6b1a3c3da84be901313ec2ba880b049d15362a68808906f20dc61183bb185520de1e483bd195920d604682329063128c41846c98dc21b22418c4a5094e26aa417c2091ba91cde25484ab13391cd68d483270e691b2639b85d080331b2400c8372905b183c50f470f8e1e093a415c2d703d120a60a78d93188a07f46c042ed8db61a320a7c14f05da08241038c5a904f2df40f98b42811f023c1d848259a5207e469c48238aaa12ea410cbf91c5d207e358868c8217042c01647498d5e1d2240ec109020200b239bc5a10b461cda40dc1df03d60ace39982b28bef17dc2f6473f9ed61cfa20ac4150fe5145e016851702a11fae0aa92748167180c05987ea90330a9c880828a83c3078480a4817850244fa40ac16314d6126c4d241638946058a0fbc1f71919185e18e85fe868b0d1479584ba86ff185c1bf42838fde31aa08cc2830231019603281170705204e27484f50bfd2046080813280d3076409280e3009a06bc034808d0059203e25586f0901b365471e821118d1202e298861c90131b6c34448078bca0a8a402c5f1180900fe01f8d28900718548324801834a4b223fdc043026d1466224824e881b2adc2068b2e8a2b145428c91a51bb91fe63188d788fa31adc354863a8f971aec0d384568e9315e43a447c58db61742188c71d06211eee003838283570c847d54199833206ac06d47b9880607a23d0c1bf02fd0ebe1d787da8ef7036406a81ae8ee71854127475f867a097c792805f0e291d4e02f81ee8e8343ac1fe473f82da1f6a39bc02518091c9e37d83968e2b0acc0f7470fa156185c25d437f86fe1502381c39707d63fea36fccf319de0efc67846d781da3eaa368d1b31add1b0665e8cc1077632fa318c437087210cc77046158c32185425d462b8c5618c4127467d8ada12ea33ac6750cfa093a03dc6b70d5201ea098c197034a1254098407b8b5201ea35ec08901891ae60de817c8a7b001436d87050d110afe29e82be8d67001436d86f70ba11aae0ef873306060b041b584ba8cd717e436c86888cbf067c0cb81808c6f05c40b581ae8c5f0c7418182a68bf71ba480245bd837a1eda2d5c20b0412325a2c3c71d04dd0d4e36f83528afb0a24151456587ce0ff22aec12f024e0cfa29bc12f024e06ba293d0b50c7a148438e4509850e00b227fc73d035d139e073802c89b70ce4143833f0059135e2708f3c89ab055424344d3926a099c4a644d189b6114a258c08f01160c52233c049024604a419f84670152059c02c4119823203d2250c33b022a06ba24cd0af23a51256080810904a112463a4910a88d70b5c84b4469876e08241058cb888cf007c19f80490d4602a2223c6dd20e1110e904813883bb12c40ee44278392045c09a440380c6017c0d743ef811a06ba1dbcda31cc6084463b43af87660ec42b98486800f001c3dd43a7800e18ba1d2c0070a6d01560038054873f001c27340bb800e02ea1cec0071d090dae00390f086bf001c6e74351800e3a0a1a4c00723990d1e00391fe868b001c928433f800e4662190c00724a50c76003924a862b001c79b430b800e2aaa181c007214503b600380ec85df001c33542df800e429202cc00700b10b2e00387d0856b001c2d542b3800e3ed2158c00716d10abe003856484e3001c7bd426f800e1572136c0071e5909560038f3281c7001c071424f800e1b020d7c007035d07de166872715e248320eec6c521e5073e13382691291068e38e863a832326f40c8414ba20e17fa04dc58f0ba1001e0d1809b06d2001c0a541b580b6412a04ec3090ebd026e04e83910135027604d83950139068e1ca809b81362b0426884d305be45820cdc4ed0ab5052e213814b17a22ccc20e91911801052e2138435083e))))) (q (q (q (ReplayFast.packedGroup 6 0x162c2c8812d025e239c1a28447241e09bc44a87f284df007c19e86b50f96238a0eac02b00ea007c1fe81d5025a049c097807300e209bc3f58271959a10dc581426f805601d400f815107fa0754038812f00e6049c45683e7033e02f43f3802b025e04b403a832904de2e740c0867f241d09be8c18653221907560a8802b00ea007c093812f163e01cc03888ad1d0106ae00f8b9d0ec505461c5802a816f07140028c0b0266040408486e4805702dc170802b119a3f0c28d852f1f8e14c41728350805700ac05bd17d22ce233205ac25f1d01013e53a849f153500ae2c588cd0a36013c05b832d005602948d4800503322f8c05a8f0b230619cc33d81d4816f02dc0d5823b000a013c46682710c661c8443640b78356013c466826f016e19ec339823b000a162c28d87731f5208ec00286730cf6146c2c580a3013e0fb41c49177092209c40a887f684e3035406c823b000a028c04f8fc309c220443de426f8472146c42d41ab809e162c466851b0332302c5f181ab0cca0c5c329911f1f5a089c0ea86a70c6a19ec33b8fc30a660fb4072845720562b5c20041d586163c4416f41ab809e0664466851b035618b42a880b704dd06ae0cc851b1eee3f0c29792a30a62369c33a81d4834f0e248d74151897e054428b91af033a069c0d541d5a306004c01186e4809f162c466801f009e0cb40ea8653217a457c11c827105121fda138d15f0672146c7e1852f0a620d44147818483ab013c466832d05c2007c28d8f771f8614bc29983fd04e2028405381d484e343ac11e918311ee23c20eac84309c20752027c8bb119a013c00f858b0fee09c43298317047220e2138c8bb0ca60ce4466804f04e20ff42d78389003e162c46087f6809f22ec466851b0a5e0c5c19c86531f860c2c784853106a214cc1fe804f047241847cd8fa2809f0c5c11e8325009e0f9c7e982fb1799230618b916521420a24460819d23d2465435b84571edd230618b823d009e428447a48bb85ae233447c82e107120ff45ce8329003e146c297819b0516230495b82a70cee22ea460c01f021213bc46048f9919a0ff41c482e1065208f428d8f770a5e23dc875804f07cd23de963916891eb2f341f348f38eba0b8a478c08907cd23be2348ddb16fe315a12ec25104b922a646488a911db085c1058c50915320bc45448eb811a08f2085c00504be08e408548e98142029c3fe48e78cfe3f1a472c1c90dba49521f8c3f10c4233ec75a8eac91c735c422e8fb0880b0c842024819842e082c6244425851e4a1a1f8c3f11d5d080e7208e49084a390a085c23d1032080c114810a91c3188462b45018a020c9246fd155072d23766cb8e45042231aa46dc397176e0482027c1d9033e02248c19107050e0a3c02787e691ab0284053884291a719b433b85f5114115e60ef87330af1210e0de86a30ff9125e0b184968e6f1cdc42145e9931a4af413b891e8a0b1e6c28285e891a3067c0cb817c919b0b5c393c7270241232e1288f249193367472d88c7842231c2372c6e520d123161b886ea91870fa45e348c18fce0f9a40cc20310311f9e05e87e684f71a9c13d48bb8cda17d43cd830b06f52286159879a8a3314a445043f187e233f2202cfbd08ea146420248a99152314a45bc435083a3af2459c30b1f850be645982f8880b0c847d7440188021012439c8b7116621cc21784311dc922de17c88731e0210d476e48b3885e10c47574455822e1154458c6a711610bde85791d305ed10162028ee1083a3bea17ccec1086a3aaa17bc2f905ee178c83145bb8a9216ea40acedd1a3e0ef47794497902a125c25789ba890b0534242437b86f60e5a458c6af0d6e1c3a457cffd03d10dee1bd83fc819b025c06646bb8d5e1adc35d870e915b0cf41fe87eb1e09126624c914c8fd715ac1f087ea91570e9425d48a997f23282452c3bd07923bda447c281102e1abc17c44719452277c4ab847114b916165148ff1134905b60b684c686db0db42c247e99f2a328c1e58c208cb722943f446598cb2122a16fc2df111e196a453c615209d229605380a109c23eca1f7c08907dd099609882648cb70b7c32d48a387f2273a450c3e1035d201e403888c90d70f2464f4091812221aa44fc17720c1227641e8c1e86db3cec1b6450982a6142417c489b8e063ff45db86fb0b4a39ec3738109026d226619f80a8912f0fe400f850522212256190841091270c7493f436586ca25a422e897290b3169442c4231846202a2448c98b08c21fe2447c22f09752236151917b055115e608182ae8463021c118857886cb118422d896c835712fc0d583648ff3263c3fc444d889a1b5a445c61503ca413a253c4a7167d019603283969113045c5568f2b03dd20a60ec887d004915961c48564888b065c801418798961114627414f830e20a40a78c40910f0c2c25d451f8a3e3f7a32dc65b0975221629a8c7a910746347d448818a3a156a43fc7f710fb15c42ba826c87af19ac35783d690f749147ad86ea823f344c0f48bb703d6047c7954873931a21ec2a487f990e6283c1838a5685d3073421c86c082f7305c174843302f518c63fc8630892729542498a4690f726342a4898e860b28a450a830514e921e620f84391a6521de0aa808e90eb372420f8dc090e7263c4cd41958b5e46d20b9c19d032905b60b9816d035d1b4637192ae8d83) (q (ReplayFast.packedGroup 6 0x1c0c42c8d1284ab185400f825506720b5c17a82390cae181c2a7831f077304ac0248125020e226218fc01f20a211548ac826102410bd612a8615003e08f496d82f5051e041c9438863098e42dc24b85cb07710bd611e82a70512181c2a78121054e0a242c685ed0b9a0ce4153862f05ea0acc30342558c2a0b5c18f825502560124092810705ca226212ac239003e0a9c95b905104aa11560de88e884ab2e748ac828b04c217942f0825502410c7e16b8615063e42dc2e58726863f18542fd85890b1a068c00f82a71f364adc8a686b9063e11542638365112216c2243c8c92152032610482170192334218fc2a7229a123424b84870fe6179418f836e86ff047c1bf467384e609a439b89d28773232445483b904162052280c2a3029e45c428083488ccb27044e384ab153918e63bf87e48b6316c471d402989561cdc22f8029137118d60dc87088b6316c464a46158346054a214ce530852397a2d8c0c919f1068e00f81a3062316342c48310860b082c10b8c2e834702fc00f83050b1616440d14305855216c492c83048acb18448c688410046232a182c63d0fa2007c30a82a301ce20fc2a8851b003e148c18283fd0aca08f402487e68b63007c30a85b08c5b095c35e46158b1a16242ac871d0c7117a61ca81368b6316c42a986e3003e18f428d91250c22002440d85e3872a053a2d8c2a9098e45f441f81770c7a146c291823c8b0f25444a1897b127224a432387b088e3117c52c43058ad6161c5b541ab860a11c20c4d1590355013e0c4804e8acf075c469453985b21b3a273c3b510b902d602f80b483b7076c273452383b219f2034c12d00d11036276840c8a2f1adc3a445058ae220220b4c1690e7d136e0ed84da8a03076c35543138cca0c4a248c0050e9d0e0e95b83828913007c3798564889f113c0d743839f360e5c89587ba82a702fc8e7815284a309441bec6911e490d1e0de8346855f077c39982ae86f73f5c05384d6868f196c7eb807309ad0cee03982f780e200b2142c6a70d750996044823c82a7382405f8153055106562f7897682a7099405f82a302a60a04142833b003e42dc17b858b0b221e6c0ca8615114e14e4740835110bd0bde95484c710e506562c5859111161e6a0a9c153017e42dc0ca8e811c6d065685b815304ca02fc0ca883f098e22341138a8d05ee125c74d841d1d15065613280bf0329054e13280bf0546039c00f8109216e0d1c740885f098e12fc33d867310360df419c90a102a622cc3cd802d00e20dea1bec88d0336367a1a3d0b704ca02fc0ca883f098e2234200822705ed06562c8858b092a0cf485b81090546039c00f850107ca22348a6819b0bc21154200839706a20ff41be8194864b0e5c1f483828593347c6678211184d099605f82a9003e09948be883f255202fc16486ad064a01cc03886a5020242dc016834702aa0c5404584dd09110d1e7de84c508010c9609b90b703920fa403242c99f820fa413292a9039202fc41f917d003e0aa48b190b702120404262806500e2119c0aa831504a21af411e406580ca04e2132c6dd017e3f1c33984b50b16164419280bf003e0aa4151810902024ab41328347072a048c1f882c90ee50fc689e80b8868f072409c91810f4a1bf408a81131166054c502834884cb040408481c9003e0cf424a845511660f9437e88c3068e08a413243e5803e01c4233831511d600b21a3c13902262812075c0eb1b450c961c8900f026d013e8ce804e863f005402691f285f7289c4c842b185f60ac44ce430d90f2374c2108d3682a3118422e8a64817f0b840a840098b2645f441f86ed017e00220a8c02b072200ac1c781210056147c0a842fb893e12cc52542b1893a26520a8c2d702a109be0e4813282a300ac291836f008e00440a8917d03de048212fc1c922550546015852306de011c008815104be20ac090425f8a460ca4280836f00220054153828b09ea07bc023812084bb4af4968425b870a2ab20a8d0b7005502d612b81e880ab31dc3108c72805700ac1ca8e09016a159c35f86b10d521adc0158075003e054402a917d107e096c12e8ed1209a04b4093812f00e201cc8628fc11d022f6c1f28f45035e1cf4137425d84b602d4354802b00ea007c0a88127025e01c40398fc11159096e02a80b50ace45f40158075003e049c097807100e6097c2d8825d04b62f6a12fc6bf07d20f940d7873d098d0976015805500ea02d441f856701de04b4093812f00e201cc0a886b7003e22b412d86a904ba303c0548ecd175a1fca12ec02b00aa01d405a856701de04b412d920f19860d8212dc6b10d520b5c158410b8bc6114205ac2e100aa45f40158075025a01c408582371c120b5c14d81ef016a483a085c05522fe00ac038805522fa0b5c0f78e09025e04b441f8075003e483c4bb8e8106c243ac12f86ed044e042c92782390bd20fc20eac22904b903ae20f830c80ab0b8401582fb207201d40ea86bf024e04bc039889905f60c7c015807511ce04b402a8e81241d015617d8fc7005601d447281d5025e111c0a886b7218a01c4039823d0b5a007c35f805504b61adc2c8867f09be4804075850485f700ac03a801f03aa1afc35b815107fa0f942d7812d024e04bc58f807300e243140d78e8102aa1cf40ea86bf04df12fc1a384971a8d07560158075003e075418f86dd02a2) (ReplayFast.packedGroup 6 0x1aca17dc0ed25850be61fc8028818b0a64212402b8b1e00aa02bc05701890b0e7158c6504223642158c2b105f5071669481ad9a92069e1088c3282f3331460e821119c905860d8809702c1054e0df8be30305049667483c91c9103fe20f8d9a81c7158c90240db889214ec2ef861c816f00cc0528075016e01d401980db006605e407140db81b6212a075c6a90d621a2206dc0ff020a036a071d0510359036e01983f9014a1ffc37240a382224b2a04fc6990c4d01be161886520c900ce03a82e500ea00ca034c65300cb1b743444033806601bc0e28139022a0194926814e80cb0fb401984451f2e027c09b810900de071409c811100ca13e42ce86e4806700cc1c7803307220b7405180331f36403c27684e9216e0e141fb8299038a0674221819f05ae0b8411f806903d6089c06d90c5161e22442d540db838a1b5c06d83b7083e366c63782111ca9036e1fc80db01c60824234841f1961038e6e8841f1bb5036e105821702a6315447085b5152d028e019809f20a20a6404f905101aa42dc123409f838a06bc83481110226028c2ce84f106dd014689880f125ad00ce1fc802b038a01d41fb83ed05c20b7406d809501aa027c051836b0532038c092829d000a16740d7803307023f4c86292d7156e0e5c078855b161e418c44882f8806701441f683f90056071403a82e106d60a6411f80e5053a0d14002812501ee0b7416b83f7018e069c8cf822b06fe066c3de8faf097610041a19013006603aa1a1c3f9033604f424684c7068e1244361839f0686161450b8edf04ea26421cfc3f900563bf41cf8435083a0eec778439f90ea0824833841f19390d0e45b834286ff01d439341a780ea069c46d436b8ffa13e4951838281b701d41fc802b01b5069e7d481a681b7071406d82470532414212ac83704a9099613288dc868f11f425f43458a2a3dd21a1cc931c7208246dd431f8d5a4362188d1131c6a3a841058db6811f11ec04742f5914a0f0c767429580560902145c28b1a0e348c1e28d1e85170a2c77183c71dfd0a2e1e583c91db901564768054845f08bc11f42898e0a4892143cf6518650a0e097812700862262140c2830fde31240f98c5e84cb20648474261878a0eec6b542559946326c1e18c2084770de4229423786d622aa0d1c43b084639620c3c107098d042e142810b0f95024e26484cd099e29fa014c0090652061c1ca81870b96146c0148009047608dc00f8b6b034604dc7ff81090125068e0c385cb0a3600a441f8b6b088a12220c3c009065200a400480b90346061c11b8255039245f47dc904d1716203435b8f2484ab00240d18071005202e40c3823722fa0ff480b81ec835709a44eb4187805200240c382950b12163400f8803053e08dc09b8391050222bc05c4187830e00a42c4858d003e002414988030202042411b85c511960fc40d1c02903ed061e014801f0b1216342e685c5026e0e441c58345082a0a92014c00900520a6c05f40298b9600240c383270051061e2c781868053002414d8028816701c43fe4029817e002414d801f062200a202ac82f196500a61fa8009053200a41c882868053002416b8299061e09941f585c50b9a0fd42c4858d059a08ec11b83010af6007c828901905120e141a2828b0242077c40d864304c2068c33980290356199488a805504aa26dc4c080b31361095604b8b25141500a639b82550686167c014847114bd00a601486648347011c0d181ab096625d20d1ccd903450986464848704c2161c22f84d285170fd4263428987ea0a1e263863084cb0c6c004425584aa278c22f89dc84ab1994254845f13d508b625681a3895625720c3c681017d054e1058217030d011e4928923095224aa004c1530012163c02388e70ace1d02023c01f02a6002402381a30cee19b42c585211006229c2ee88a08347002402381530cee19b400f85f50f36068c32a830a834700240a986770cda206c05c804785c200240a9858f0056402c29082910bea435c1b78013008e460c7cd814a81eb17cc3fb400982a6148407a883f22fa148c12a822d047a012414b917f23c2068c00f8565001207ac0a7865508cd095686b823c845b03d40a9852123c2164c2b4917f107e45f4291823d012a087c13681a3045a08f4150801f24f20d1c0388073209a2e7428490c9051508b641f917d0a46007c00490170da20ff20d1c0f50056054c86b884e81eb054c07a81a30ab217242e186551125068e07a858902a6148400f85270bfe204c2e9822d034601c482081ef017108b685b82a08347053c0ef873302f60e7c303417b8a9e14fc1cb40f582a60a740a982910a42007c0d182e100e601c4097812702f61cf47eb802d22a203d20bdc1a307ea054c170852107224544263817a8323204c8a88658809f013c0c889a5138612744dd41a382a614842e685c505c20b9430b4153834608b42c78152845b09540398071045a0a8c15480e703b61954039846704ca0f92116c25500e201cc00f812f025a049c153828909b60a1c116823c8513095416b812d054e45341c887f28503203480c42558c2a0fd412a4261839e24ca12ac25505520a8c30a858d003e0bd419c82810512181c2f6831f047211148e7915904c2053a18fc54f047a089c1bf90b70e06053a17ac2a90546039c2c68109216e0bd42a785c90b86140217ac14f0e4e))) (q (q (ReplayFast.packedGroup 6 0xfc44ad827704e629dc516843b07ea41fc7f7857b14e628641ab89a887e30ed40e5c3f914ee09d40e58a2c876b02dc24b83470dc216941f8409b876a127c36d809a893f0edc24ec0b7092f10fc1b043b5868e16941da83b794ee09d413b8a2d2206256a1dac3470b5216b41da8804868f38244519216867b427461e4337866e037419e4337866e39141c88347076e10cc46443b782f2108472a4347866e39141c88d4920160edc1a38e5b02f2107c72a4347866e39140148e6103f60f2c0b8857924dd0cde19b833d8052398219bc1fb07920f146728e5b09f2021c27b8bfd1a9211cc2158e5483f704841c883370173048405c812d03f620946a44339816e007c42341ff886a10dc28041fb83f6048419c852f03fe04b421b8d3a83ff07ec0ff8339872204820ffc12103fe082c0968d27066f10dc29742e59a5e350c172820b1ab50b96172839518710b9669782091a85051624f814484e302540258898843f39bc8f2824683330fdc1fa8e80812b025405b81990d7e1ab419e8337092d06663998b3d03f22e5404ac09507260b9209dc0b70275025624e827106720cf410f809503320cdc4e74339893a087c04a819900522b3419c833d23de0d1a138c49d04e1066603a819886db158c1b6449b8a6a220a234c30b0c7d0d764ec826912a5051e0a3848123ee3c3204fc693013d0bd627a904103dd06560ca825c82f30d741b78013002a21a206ec2f507760f0c06e8d0702e30e440bc40dd85ea0eec23480590086099202cc2f50776126c234853f1dca140c2ad851300b2035c06e817108ce358a0b8c57b0a26016406b823f0d062e740b88acd006610848ae8ed682e3137c26340dd8af645b202cc0d7003e2b340428377113e05640b581711ac6016401e802d1e7e0374388455b89360bd41dd8469211a391229fc2f5077611a429f84391ac514fe17a83bb08d214fc24d454d81ae119a29fcacd016e119c1dc8ca1041a3a32234cb35093614fc1c884688a7f10e429f854d072230f22a6c53f16ca126a29fc49d072202dc1dc81f68a77012c074836f09d213b47d78aad055e45640f7450389360bd41df83bb1dba0e4465982091cb5126e17a83bf1baa0bd41dd8dc509360e44629449b85ea0f0c6688b350af601ac24d849d02ee3cd41c28ddb016e0ee428187a5218a131c19481528a073ebc20f8dd089370bd469a83c319a22cd421c8dda85eb15ec2818d1509360bd2019c117067e00ca299c4dd0cf2131a281c49b1d9e140c21b8d6c8a0702dc2338cab0a06373224dcdcd09360e44655450397ca08341dc8e9489370824727440d89f6103220ac49b0829106e02f862c86fb07bc27a81d709d20df40f442df800a0b7a206c503081900ce019841a84a30ed4128452f9b0a2142293c3f70051148e0ab865d23bd146e19481648a2b01240ba889882f330a40bc820919a1142628486d50d9629e2284ca2b0d8e28ba20bd15308e613ec69584170fc203b2280cd371a9a08241058c3f072a35ea22cd0d316560f9c357845889f3077c399915900be018c31b42c7834a0b1c3a944f182ee1a3a081c5a90205136e8ac904a88cf127423344bf816e3a0224ec2e5025a195224bc3f11d01124605b801f11a904d61708134891306f405b801f0d723bd419d8f9a85ef06f405b801f030206147cd8083028e010c17b4135826e02dc0de8135003e01cc2708487864e3f5a177c0b7003e0bbc37e444f889e093a162c293058911f67ad884c88f721844b84471800a17e42a6445587d2267a228c8b108a10db6288836c86a32034131431f816e00a218cc47317990ad603a802884c3100c92641bf87ba0e5a081c64f20d9029608190b7020600a4052832d11a245148d4410382062e0c29282b482070cb40818246834303ac3e241839e0a31e41fe4103865a1a3c0b881770142029c00283910ff9024612b823e80130cb4002800900ea1cd2004c32d001100ae196802b014a0024196802b0306098405280a7034240e40bb83450bf2040c28e855b0a663f7c14b83fd000a1f9c1f38091047d060e0d085f9065a09841c7802b034206fc28e8005254e14bc1608fbf030506fe04a831f02ee087a0d0c32d0056029c3478177000a02842708183872a4a220a9c6a7063100ae196802b0a36091a09dc029048d00ae196824704c204ec2ad85310a5e066c953838f065a00ac00481531b56458c1a8415380ea054a09dcb8300520cb40028b830b161c741c7802b0db209840df863b0db2001433f866d0276060c0d0830a87af00241eb444d8cf219bc2fc830b0ab510a600287210cd50b0633c866f063a221a15ac0a706dd098619680050b1e1c147ea921b08521b6c19680050e0a15542a7845509f616841ca82610542053c8b882b505823ea4115875e84c30e542ac832d000a1c142a7855508aa168427d84290db6098416b844d049d115619680050c9a12ea226d28b101510a636d858f065a0014382868d02ee091a208cdb1077636da08cc61d08220462130c1a1043e025435c42039aee09846b083bf1ab9068e10181a3085110ee3749006884b11340d744239cee189431144158282408a200c39b205d0fc601485d087cb1b1c2c09244873f40a43ad870d0f123494067437f84aa0dae1b1820917d10d4e01d858321350d1e5f58adb15c50d16354881e86470c8c1a943438652) (ReplayFast.packedGroup 6 0x24c1e683eb0b022a4a16cc02f0996133426482d90d063d5481c817308a62a2a16cc02f099e132c26682d90bfe42c42ec845116622cac29d42d9899e132c266929105b214ec25e42d9a52212dc0a68b2b0cb2024c35786b11f42150478282d903d106460178745002e00541c28525236245740bc84770972064491a832702e5096e5ad8391157e08245c840c98e4a1c045bb4031871e0e440188507071e0e142d5825b019208445ec40c982861dbc37f805300da03241088b9684b700bc3a2801500220e3c5af842108662d5c5ad91b122ba14cc23a825b040a12b459b45ab871e0e445618aa504162aba283caa10a0e2c9a29dc3e914f9145e1c28b1488c70e141c585b10893498c55844198a420be46d64393a0162ed211bc393046d101e0a185c4872702242e28089170a08245a4423781122f145c2820b16910226805802e808b00bc1c98acf008a402c56e4045808a10bc5764045808a2b8405b801f01121e443b38237083a2ba211bc393159e00bc8b985db2282112457d847515ca16249308af515aa148433f82370b9a44b2044c08915de00bc1c98acf099a13242318625080d0226022838915c1011620c8a9f008a1e44377835b0b6901161c98acf08322a7c0968ad9025201141b8802f016e007c26684c908c6107430f862515d22bbc8b985db01d203c428e90c508762bec8ba82ef0112145a20cc393159e00bc568820d080f0a7456c40e18baa03842034393886e2b741c8838f153e2bbc1088ad0805f16ac017839315a210641c88a9e883300bc1c985ab071e084457743938b560e4c1c784190722499c93e84390a0f084457e4419816e106420f8392883316ac1c8838f08321bbc1c2850724da2b0a283c5ab08321bbc025836f0a0e0e141c7839302862f6426684c906b62d343108f810e561e5c23144198b560e441c784190f221c8c2d58391071e012c1c9836f0a0e16f47c085ab070a0e3c5af82050a762cda2dec4cd09922b0c31084628b570e4c2d585bd08722c422d4c087010a16a22dec5ab0b7a02dc23383b90b932ac45a4820d174917161ca8ab08b872a845968b1902860eec1d145bd805e16ac56e45b5872a2bba287c4cd0992299213fc3c307922ee2017c31f005e09fc2d58bc884ff0c7c1c78391181a2b141088b60805f0e4c0178385071e0e4420f827f08332aec9348bf684ff133c21884190b6a143c13f87750f2510662678ab515862afc1ad81790ed6106455c450f8862143c26784cd099216d458085ef08c516d62da926b180516d60bc8be704222d42017c3930a1e133c26685b5072a0e242d58ab1176a014c1ba876f0e5a00bc79f8b488b6b16d42d58bc48b6b0e4c21a8393099a13249318ab107162ed41ad86210eda1e5423145b1870a0e245e245ab886a0e4a2d4cb7b24c22ee22cec09b1709164e23384268b0f09cc13489d287270e4c60a8587056a2b222c3c5870b2630422c3cb67072a161c564459384222d9a1c9c39316cd16362888b168287133c26681428b130eec7ce43938726161e1048b9e87272b242c48af907262f3c1e4858687270e4c608820b173d16262c48391179d162606b83a117e2021c2c383c51812227c20b850108562ffa2c3c09b173d0e8626784cb0ac20eec1d087670ec22bfa2b6c3ed005111be3c1879907b61a6c23745059b5e0f246db432389d613ec2b685050e8d044e19381128167004400d80b285ef06f405b801f1fae1ff2089c1bd020e121c0898073016e007c24484e105ee156c3f18323016a12461ca81fa864702dc19141d38776074c69f41498d720524244417d820e044e94481131f3606f4193849102f9161608b8f1b1ebd0e0e1f4838907160e0a2c1c81b03f50c4e1949041111e0c4c40b4569805a102c26a45678fb6026a2b2c6c7222d025620184ac80670254019455d812a1572234c09508d1105e04a84168a6f025429b4515812a1452227c095089d0bbe04a82ee896302542584425812a10921f7c09507dd0b0604a82c0889b02542264451812a1142130c09504c10bee04a82fa877302541dc4237812a08da2b1c0951131101604a840482db02540b64519812a14622adc0950c6d14fe04a88288a5f025443e4513812a1b5a282c0950a09140e04a870e89ff025431744f9812a1dea256c0950e29127e04a862a893b02543dc4497812a16f2201c0950805001e04a8006874b02541d2439d812a0e721a4c09506910cfe04a833e86430254190431d812a0c7221dc0950f6d0c5604a8314861702541854303812a0c0a076c09501d90b2e04a82ca84db0254136424f812a093a0d7c095035d0e9e04a81670d4605bc0034259812a09641d343b7816e41821cfc39f010a02dc83083b687e302540ec887e876f0e7c3fd80b723850e7e04281d9014e041c26b4233812a0fbc1194279836e09e42cb80b1073e0b8a1dac10706810d8619d81f68507025414141cb8026072a0d9c1b103660d5e05b8944868f17d42fe84ba864700a411f42bd8af246aa0eac095037a13fa0e5c02303a9026e04d80b71c120d8204dce1107f20fd47dd846101350276256809c8137072c04d8559093a072e04d8347039600ac1db83f90b4a163c4ad8273145a0c8c16a924d22b20af20e5c1cb068e256c13b827314ee28b41fa907f1fde29cc4d48a1914f6236446b807881370d1c04d83b514f6)) (q (ReplayFast.packedGroup 6 0xbc01b80450016137c049808f006210dc58e409388e634ac17d4045811e00c401dc437085e2c8201bc08f0062011401b83bd013610dc5824037811e02f4018400b89961324005803b1376133c542804507da00dc535403b8076133c264809314ba0fb41f5895714e2029423984c9099a29942678a5d06f23c144ef91d5140609f439d8a72814b13342648a65099e297404cc37925ad024e0228031079200ec0478369016e024c0148473029900ee05b80990016132401480a50076269204cc00b008a00c426483c90136269404c815d1721026604d808f160900ee0478045165a0574603400b811e469c064856d011e00c402284cb0992002c53583c9086e2cb2005c0c907d60fb424681590062011401785eb0d421a7426684c90972002c0498a65013629c453a837900762fb42dc850b05d500ee02280310076133c26685110b1a0bac3b0835301322f4a005c0c902b2023c02280310076133c26683dd08e6056c28883c90b1a1d84377835300160dd458a842b17a90326047803106d2011426784cb09922a140648a5d0792041423984b901de05369418b2c81df03bc0174105899e132452e84cb150a053404780a50f420be41fe40c98992133c0478031008a29741de80bd886e2c62047c031008a023c05e83bd07920c7c5f640bd805e05fc2ed8faf02ca032404784cf0992297408280bd205606740b485db1f5e1adc1f14169833e133c2648a5d06f20f9a05ec0c90992059404781050b82285407b802f0bd61a740c7818b0d2e29d40b481050192132446784cf14ba059404790490d62061405e83e6830b00bc0bf85db1f5e032426784c906f22972082c02f02fe176c7d780e90192133c2648a5d119e059423b8185020a131a05ec0c1017a1a8a082c497020a1f9a0c2c02f0cfe1a0c123417f82ca032404780f7005e143c0bf81850cde122c0ce84c9099e08ec52e418581ee023c0648165099205fc2678a5d0a1e131c1bc845882ff3d1c2648a15005e17ac34e818f03161a5c78e848514ea05a60b489a482cb132c26480c9099e2a1404783ed012629aa0a3c78f01c1032602284cf099602dc08983e90192258494789ae81930fa408981c9016e023c07b802f0bd61a74267818f03161a5c0498447133e298482b83070602284c14b9286812700c402283bd079200a45f6408f81920fa40648093028e03dc017829d053e090c0b28b23250e05fc91c808e82ff00bc2f5869d099e063c0c58697099a26b454181691435023e0478093014a032426784cd22622962064c08f0126029426784c90192297208dc42f175503261ee83e1011e024c052803106d200bc064914109020eac26488cf0a1e00bc8628315050a14740df40c987ba023c04980a525ae143a049c02f0ada039414f823c811f023c1f4808f005e4ae4018804509961334264809314ca2a2c1e483ab07d636ac0644093811e0f7401792b925ad023e07b8147005e4ae4047809301ca046c94885d722ea0a7c122408f812631fc047818509be13740bf8d2b1a0a113a0c2c02f0062011426784c914ba0f2420c815a81df15ac17c80ee82ff00bc04780e518fe0bfc01880450bd61a74267818f03161a5c25b84b50a4e056c1e4899f142629840b4c30720ad056e06480308127011426784cb099a29f404984b702fd051e14b802e819310745fd40a5806201141e483c7180d0266005925c806f025c4b74031806206141f68029179201140188237162205a4052815b032200dc13f8045006208dc5888169014a056c0c283ed032200dc00f8379005e026421084bd177a1a0c0a386b8806f056401b84cb099229ac2108bbd019211cc5dc4191806208dc5888433178106160ad8045046e00c458884cf099202dc52e84c9099e132c54283fd05f22f241e5827f178211cc2108bbc82b7011411b803102d2029426784cb07d20fd481c8527179207045438a5b0b022a22052cb11005e133c0c283e907ee0fd40c8899f02b602945d74191899e132c0c889af136600a45e483cb0b022f0425a89b4832300bc267815d02b6025c5e08baf12c61a0c014927312c9061601784cf099206140c889b0830b00bc2648185134a06460ae815b17822ebc34184c6830b0fb400f83eb005e132c2648185137626fc2b68bc9079609fc2c08bc107be0eac23c89c30cf21a0c1278b0f0a0506161f583ed005e13240ae815b012e2f045d789710d0615b4939897482d3011426684c902d205fc4db809307da299404b896882ff133c26683f707d226b452c809712bd05a601884cf099613340b4817f07d212dc53e417f899613342648a8b012612e41f683eb14ca2a540149273152505a60188237178206440c284cf099a0fdc1f481c3005229640b4817e838312dc0a681c302fd029614d8426813300bc2108bbd0bb611cc13f8bc90a4245d42d38099246900c611b8031014a12340e080310f7e133c26584cd038605fc0a6838507d2409c8978a7c83830e1424687bf030a00bc292819108a648d41959150832312340c28301008a1a8426584cd09922a2c5328093029a0f2c1f583ed02fe2a4c4b481c1082628fa052c237006200bc292825b071e1d141c280110026005c0c882d90732029422883cd07d212dc1d843cd846e00bc2f5869d0d2e13342648489152a0c04334863907991146228929121610f3626684c914ca) (ReplayFast.packedGroup 6 0x32605b8923134e183c13e837101ae0724064897f07d21664057899f01aa0f6a06bc117016e248c13e8371134a035c7b9899e81af06dc36a809b0162165c375887b1eba259c3c585430eba0b8c90e82cd0cc620b44d540c984fa0dc430780b71246269c0e480c9133e1bac06ac5850f160b3447940c9a4b21b8c0e4822504fa16bc202842c818f06dc04d80b10d0a3d8c32086950e0e26a43c190bb04f903061fa89a4817f161c26940bd82a229a422d8a72814b0df40fd40938a261fca047c55905f21b22044c1e30a7101b6308881a80c30e140308389071604840bd82d71e0501861c5813707d60e2c1fc801f00c2053c03683a720c101b67fd8081010a406408f406187f20ee202fc4111b5d017627d810a808f011c11691e312e9016e0e484a080a717a417c86f700b6054c029405b85f211c437b80050a3a17d402990b9058214c414b8fe30c3a0be4002814f0d5e0e34038812925ae20740788dc70849014e36d80050e0a093a028c2730355011610481fd1a4d01061e083cb195900fe15981ec807b09240af869080770a241764037820e0522000c0011f4900d600087b280570004861402180021c7a006c00d007e365a006c041007a3512004c009065a091c004832d047e02dc00f832d037a041c7eb80a709c2002401a802b001a40e401084f309f615d42b8822b0aee1f147aa80370cf205ac2ad824f007600b408c861b03e207ea01dc0c107f900de19684f3005602dc00f81bd020e3f5c270865f03aa07ec02d8f2303d5008605b801f065a06f40838fd7014e1384004800d0bea17f425d8037068a197c0c092d30042075441a81e70f0900de05b801f001a17d42fe84bb00121f645e6802b065a06f40838fd7014e138481c86790cde0e9401b829122be060c1194037816e007c19681bd020e0dea01ac5f9001900c60ed8840805f100c0f7400d865600341da832b005e00c429e81a08063163c017c0bf0656091c006c0a7016e0034014832b00560682006c32b005e003401880b7017e08fc01580a1003e13842ad80b503f500c60068f490b1e02fa006c03100120032018c32b067100be19580b7003e00bc01882d70552020419581770d4609ec02f85f08063010c235402f816e007c00480a1014e3d24271855a801b05d4278400ba12a1352003c2b91035000e28e831d0975000600184370002002c0178463166a2ed2001c0010006001c28b8b10800f000c0038129025602242e440078006003400580b7003e00c401a8167000e1a8a01ac003016e002c8308031801600bc040808308760a5c8b98b350b522ef40a38ba0801b00041c9802e8007002c017800d0bb6000c7d78031039200d40058049005e07242ed8faf016e007c074802d053a3d7c177805d00a100d60408083087500c6005802f016e007c0749141009200d414b8031032605bc0e3829f250e00dc0168087010a00ec3bc87390e5a13945a08b4516a22a0459d403b80160214043802f099200ec4c5902b0cfe08fa01dcbb124c22de201bd159001500d600580b7003e03a40248001010200b4030842f017a2f5a018c00b016e0124018808302ce02a2018c02f0bb610ec7d74003801a0004005802f162a000c06c80d501da00ec8ae91b108ee112c27c4003801a00c45508029165a00ec24680030df21dc42c4403180020e2c58a400d801a107458e400d801a002c20e842f17e602dc27b802917ba0e845fd400d801a2d7c000838916990036006803100020e2c5a64031801a00041c5820b17110036006841d1575003620e92688003000401b8371072e0004005800d0062035c2338b26801b002c06b8031001a00d40228b0d042a2c12022c467001500d6017829d15f90036006835b0ede1cb42858220806310dc006c001006e00c40058bbd178a0d6c3b7876b0e5a1dd42d4800d017a105c5888bb924c22dec11c8b490a1a0e1a006c03700022f145e08449006e00c45de8001178a0d6c005876b0eea16a40068b6d03f22d22006c00b01ae023c2198b108003000401b8395063e2b145e481430ede1cb42728b6080030e54000400380162c6420b8b20800315ec017851d006e00c400584cf099600045de8ab10bb6014c0a1876f0ed61c4c37f87750b5200d45e084171772158493083a916f6000c00681d907e245443378679061612ec05e8b1101fa01b40ac80c722b20114081904a806b00dc00581430ed61dd42d48031177a15ec246859d08660efc5888bb90ade00bc2ed851d06e2002c0248faf228211fc1369151053e001485c910a800300c40008035085e024a01ac0010a2215ec018800b02861bbc3b08035078a02945ee8bf3086e021c58e80bd816e227a052c0a50a6a075c017851d0016176c25d8437017a105c2e1829d174e08345a840bd805e176c0eb800b17c22c84043857300923ebc8a0808f0ad2120406c8402814b002c01780bd086e032420b80a4819310dc01785c316e20a741008ba6817b00c40178b73086e080458e829d175102965908b75053a080408d409380162aec55f84171571023e07482af20c101165b68ab103fa2e12000c4cf099a14441dd858907461d9c1ba8761000100de01785251976002a018c41d005e1084018804501c200da022c78d0ed21074017900b06b6101c5e24037852e402c5d04031801600bc59a8b108017002c20e80308017)))) (q (q (q (ReplayFast.packedGroup 6 0x6d4029401783fe000c0048016840307fc1fc801f0e0a444201fc31f244a00fa0ffc31f0685066e18f8329068a1f1418f832907f2007c0cd41fd800601720edc31f2251050e0ed8c2a810f0c7c761808703fa0e4464b8dbd041238f2043c0b719f6050c043839102e649ba043c08719f5050e18f8ec301ba050a0fec1fd1d59021e0438eac83fb0f240a14087816e38f404d81fd078a3afc06e8087113e0b9420b842b1d7507f618f8ec2811b020c046824083e706e48678f6283e3025c84841dd8c8e07720e3c1f1038e07cc104920e83e707fc6528439187507c60e3839503e2082c90741f183fe39f20f6cea31d220eec74c41eb8012266a0f3d1ad14ad078e6eb8ccf0792370a0edccd30422348a0eccd99042231b20ebc1872211074e06e9024820b18a42f98259058e04120e3c1ff1a6210e46e441c381360c7c123824105361fcc318831905d107062828cc683371c14176414b853a0704319851d0522000c7ef831f072a3e6c14d819b254e091c273814b244107061ca9050837f09a449041bd863e051c1c78c85107a307c64783c519160eec6438417083a322200bc3f922b2005a0ddd04b035702dc8ac41a58c223ea2019c1c90065068618b90b2833f045c7b941978d261a6c2df41919a5208446a4405580aa232206fc0df0585063e1088d9883170b34002417d8c36115a0adc48d1fb2437a0a8c39702570b840b14129816e0b840bd4123820e4a2a048c2b500e204a4091881d067e04aa01dc30f0af9000e16b838f072a0fac1fa85c705f205f4022803b00060a6c19484c70122056c11a888480070be402283951f3605f416b83890b8e173c2ac85550a9e0fe400f8002808b0a640bb824680770e540be82d7071e0e242e385cf0ab215542a782f907f2007c7cd80450007091c737823f000600ec16f8b9d22de219c19182a722a24b5a022c29b241d00ee2e785cb0b4a0fe400f82471cde08fc115815109fe041c830400387f2007c2c786db0a9e14f411f803b0b4a08ac001403b8076163c1fc800909b6091a01dc0090b1e091c73783f920c2087c29e80a900760a0421b804480770fe400f831f00761b6c337830b001206241fc801f053a0d1c1ca82cb22b20afc1408437050d062618f882680df01bc89e4001827e191c00040cd8a9603320a6c1b1012e0532053c2d30a920f541a5869f168d016e7cb844500b50286083865a812307fc1404057816e007c270807100ae0752014c03707d602dc014801f0142029c27081bd02fa01c41ca873d03f60c9c0484037864e00da0c3d1dd042e082c62a41858fd2309c4358cb4816702dc00f80b282e7041c0de813305ee029c0b94175847e05d41204183837606e44a8416b82d6205a09ac107026901d603a828283031834234417f8c2610320bdc32907ad01be08a806e82ef02dc1dc417183ae13d40f784fb0bba200a0b7c171051505ae30c831282d302dc4bb4005837a0c9c08384870009059e072928482cb0c7c8dd4163871e057e1c881f6829b16042b2410b80ea062202cc39100ea4794014808101060c54042828303122e7402c810b17f213940a68d730e4645743988593086e35bc10181d3098e09243418d1309320a820aec43701b1042e03a828300b200a474782071c8d016603a828323ca01640408083062a042a02cc39500b2081c5fc820f1c8901661ca804300ea06241078058821701d40c4804310e2026c1ca820b00b1005e085814e8027005c00980111039056e12080e50acd05462a78822829b35f46b284391dcd0526258881c828f026c6334143813638f2095c3ef0489036e35b80db07cd001609b80050682010c26b4121840e0834634411b986a3ffa08cc061072d042e02e904a820b00f4792403f807e07ea081c5790e2e098a048c1af01220e7207ec30b074a0e5a060c13104c502a602580a9005239aa02ec5cf072a17a407e82f9018216941fc801f071215542a7838f07d60fd40a78103045208ac25d8003064201747cb88031e3e098400881bd0152225c0c383af0179040e1fc9019048208fc0cb81a50a2903f61ca85a506060fe400f85550a9e12ec1158445203103be17c900681db0c241fd40e18986489417840d981b230dc69682091a81036669683951aaa082c6a040d78c02008206ac1eb03f501160228c2f03e630c2064c305067903061fc80290ab20cc205cc0d501722684064845f0181035606a80b91342032430f89a710aa117c4d280b712460d544c88a6308a9035606a899101722684064835508be269206ac2d3019102e605c80e1038e0b747af40c9935203544d380c909b203644c880d708b6268206cc43f1351035670880b91342116c064c9a9134a03241aa8990819311541fa80c91342269c36a80b7124606dc04d85972486262416791fd069e1a143ab8205056d031e2cb8776817326440638fd3132203544d4860f019248f42ac923b01b2402c16d80f71e0602e206ac0d513210386038849107162222063c0c7059a0b4c4d4840f0191031e05b892300d6045c063899f07d23dcc4d28461135103661fa89a5022e20cc04d813702663e6c16681c713221bc4246883102c610c421984610ca23ca42048501135217dc24f40d581aa11844d240d587ea0b4c06a87a500d602dc49180c708a903561f480b71246269c16682e30eb21f2404d884d133d) (ReplayFast.packedGroup 6 0x32bc8ab900f070a32dc27484ed189a107c0fc8ca718c203a47d780f10cce10ea010c5290a324a340d74001800228b4010845d1449000604f8a2f011e490c4fc833306ae0fa451180b1004228940878113017206cc1fa8a2b0b2e18242848001141249642628523061e059a04fc02102e22892010c021011e0d5c04d83e9155a288c1b8809f145a0fd4515847d0dd5027e0109243011d019618f851a804306441708191063e0b3408b808f039227e4199809b145a18141fa83e902fa28ac0b48a2300d61524426859704be110c3e387c300420a643e98643013e01944244191811e1e9403583951b5228b40bec08f022602e40d9835707ea0fa4515852b1445023e0c8808f02fa06467c58a2c82fb07f4514819f02f90606045853682fb116c51241718252117451641699456142436681291459054e18f81050d0e0b6c338414584fa0e2c12f41398162051208fc011003607241634105820a17e4260831f02a5015e0398056823b06c40f84105863e10a2073c10705d500ce089803281c3052c0de40d5863e31e2060c02302d102fe18f922481130c7c3da408189da05c2033c0230329018628e844c80a30e64236404b9dbe06341f9403d86a2007e2d6801e800f001c16b804b00a222bc02880c1007a0c7c03385a3048e44a4030854080cf0354028c0c10006001a025c391063e00f400bc247009639bc15987cf0151001e0038269000e099c01180170406014423080be80c702dc12340518332005e01e834c800f005c00381fa802f005c2f18007807a030400b92b30046001c11e811f0112090a00bc00701820c7c01e8051244a07ec1fa8bb704f6026c16b881b03d244f436d8063050612a418f81fb07d608fc12380550616005c2ad808080a3000c0604007818200f400381fb00a2000c959405180ce008c2308050800f019c0608023176e001c7d4904b023a0b54139817d1089001e060831f007a489407086e91fde427c9599295007e064c00385a1003606ac8d040e181820c7c8948bb700ce09cc01190c51089037e65b839103a5019e03380c11c2202fa060ce09097d019e01e8f91033100f618d84bf05960c9c1878329007a0304139897d063a272c033885710a601e2060c03d06520c3c193830100460a1413f8283055e08f4169901d0eaa1f040ee403d86520c3c19383010046099c134831d037e0a1c10186c5007a073c30180c0807b099c011826904060ca418e86c5061e0a1c19381bf060207743ef803d0c0a490411d40c1807a1f7c0ee408988be019e1fa80be807b191c19a874b004209341794023811e008c21f84be804b0c7c6a9402385c2008c80b90eb011200f411581e5004900f601190eb07d210fc04786fb00cd008e044803d1e5e3e8401186e30da206043af822b0049008e406808f007a3cbc21f82630046019e13e80de80470e2c7fd86fb00ce04dc3078022811318f401ec03d01120a4c073829700260c7c09d80e1057a02da044c39524f100f6044803d05490226044803d8a3a17cc082803d06a1022604482a3046a0c9c15a80130fa2232a044c31f072a091c14f8089018103863e8878481831f440604089848208a4009843f011e14d404486fb1eae09f409c81c901bf020c22d80c98192088413a825a819309cc13b8a40806301ec11f402380261b9c0118030814b2cd40a582d70e4e002403a408386320be4967407b864e01ec1c7807b02960a640e3407b80ea01ec14c80c9053610e44774081863e0fac1fa83970656020c16f80e103f901ee03d80810536368a040c29900f610e4694407b80ea0a6411a81ab00f6071419580a5010230cc5548190814b2aa44774081810207443918743155207ec05282ab0572037a0e2c29900ea483c03dc14b166a099421b81c4803f007c03d432d803e0cea05bc0b723a106fe05b81be865702dc94b4091803e02420c1c0b7030503d600f80f48293007c0a4401d816e0072054c0b70151040e00f8102817f02dc05f400b803e002a050c01f0141087e05b821e864702dc19b41d5803e0752190c01f06c109c605b8270863b02dc1ae4195816e065212ec0b704b90c6605b847a8627007c40e417b816e05ea023c0b7008d0c2e05b841a860f02dc2b14305816e4792181c0b709dd08c605b823085ff007c43b42fb803e134217cc0b710c10bde00f850285db007c3f642eb803e135a0e7c0b7039d009600f802485d3007c3fb42e5816e13da171c0b725790b7e05b926e82ab007c0aa42db803e1c8216cc01f0e390b2e05b87ae858f007c37e42c3803e1bd2160c0b71ae10ade00f85a6856b02dc5ce42b3803e1382157c0b7125900b600f802c851302dc4a04287816e24fa142c0b712390a0e05b893a850302dc498427f816e24ba13dc0b7126909b605b894684c302dc1b2425b816e25aa127c0b7129d091605b8956848702dc499423d816e24e211dc0b7127908e605b8920846f02dc4934233816e25e2116c0b7126d088605b8948840b02dc4a64203816e2542100c0b712a507fe05b894a83fb02dc1fe401f816e007a0dace2f1b2e083463541a59b46083463b419ba38a2752090c6df079620ea043c121010e311c1058c68824304841c78c93029610d464c4121988e0484641410580da14d4082406d834a126a029c6e1063e42d47d0900700d9005e10081ff03361a0c00181fd002e)) (q (ReplayFast.packedGroup 6 0x4912007c1eb01fe0194527808f0406092c4eb80d3141e03040328a4f0946080c04b80ff03063e143d4813f0da63b7c07d80f90f561c2c3be8465117a033c08e80ab015a02bc2bf800f086e0f3a057cf850f521df43ea8595001e0f42032c113133628b40578a0f01fe080c0a6806514ad02be0ab865d015e3fac0ae40af81fe039452b8a2d02ae197410180d313ae1664057908500fe266c3e18f6704a6087417e40e582ae197493d86dd096a3a1c0d09107223e0c5c2c585910bce03cc072868b056e0bdc8ae4087810e057c9074087810e108c70480c0810f081c02b405f86d2070402f83c505ca36ca02bc06b010e0c7c02b8435025636e4038806b010e0da40a481ed17f104ae0358057023f0a7c048401f859a047c70481f70a6a3ea40b78023003e04ac0da88850a7e063a0b7c2cd03ee14d4503816f02f2118406081b5031f10d40d2411f826e04247cb84450392047c161818f09390646166814e831f072c114837c830f0c7c0c0c581001903260e4860f0b09000e00180c882fb000c0cd4179800622020b9c0030529019e001806682e3000c12e40838006020a030c00300c105be001851e82d3000c24940c1800603020b3c00304d5058e00190d082bb000c160415380063f7a0a3c0030511050e00189d48263000c51b412f800627a2090c003049d046600182368217000c4cc4107800627f207fc00314a503c60018a4c81df000c50640ed8006291a06ac00313e503460018232817f000c11640bd800627b203ec0031305017600188b480ab000c45c405380062902027c00313c101260018a54807f000c4fa4015802a00a618f800c802b0e3c023801500a63314023804e802b014c01482110786012400a8055072205e46364015802a0e3c20f803e80ab0e44637402987860054024802901fe368a014c1791b310056437900b00a600540d38d28802b01243a2801510de0e3c0238053084201541e1805d005205e41088c6e80bb366c9618d9880ab2c9460e4053871e0c8a024c38f008e15ec0248cc502de013e1c88211183901261e58d9d1cb60e44463404782be0e4403d80c4807f0e444774039800607f2012c003004a26641398236804b09dc13a8238801b00940068c75025a005a006c00d1b420844730400d80720e3c0064039804a00fc71a8049071e391c01f8e351b422bfc3b2872d0296399401c8ce6807f08346d04025807e0094730804f0296399472384411a9500966d08025008d013e0128da1071e3984023c21118e900fe09b80258722352c21b8e46802f0e54188400d9c8e00346a58da100d611048f5820d1cca052c71a400d9b420034723836301a210d420e8e652572395a006c049041a38d2001c003072a000c0298391025a0094006831f002e070c1b14017800601c400b80ef007d005e0018e110002026c1fa807100e6014c09783eb025a01ac166800d0dc21b6c00b80470de21234176402986460f0c0ec400380a6000c0298029001a0c7c12383f5017e00940b282991f360bc4261804f00a9014e738807d07ea01740b1809b01da0094078805301aa156455680bc80a703b402e814f05a2156402940f1863e16cc0208e311c5e38d42b0859a81ab058c076839700fb03b40a781630712226a02ec02500ba01f4006831f19da0e3c07681db017e050c00380d5055a462c263407d863e003407881211d3d017603e821900fa009418f805d071e03741098e6080bb003418f81d300ba0d8a03ec00d004a03b418f8255071e01f4006831f028e3152076c025001a0c7c0358391072a03b467680df042a0d8a076c39503b648ec0388e1107d600141fa806b0002005c02386db01aa00fa00bca5d048a29cc05882d3002d011e05c809b01da011c1698a7a808f02e4378809d008e07cc530402587d60034012401d80e601c417f8537003a060419640cd8956033202bc15d010d005e04d8a730c820912006c01700ae001418f85b30722041c085805906ee200480c80071b2e00346d08d991b1a0eec1b641078a9a005a02bc3eb002e1574083830500e2015c00b80430aba0c1415981d5063e00c412b81fa820f0e5400bc1070006041c18f811900f6005a083c137020e04c40fb81bb029d04c62d2839f02623c92081c10309f901260838049053202da0a3cc19078631320a1ce3519b60f0c71840f1891a048436f83c11d2d03a62fc815281b3044c4cb40c582e602a2043c041072a021a02ec05d000d021e0438e2f1b5e082c746409f8492088a043c39100830104642838f03ed0106020831f191d0106020842f19150106020808705ca321c1dd814680830da4020408786d20364642808708823242043c0e103ed01062bd889d028d00be0bb831f00820dac020802f010e455c06e83c3042e063c06e408780820c7c8ab80871bb208247304087825a0c7c0c3402f805e021c1c7831f02ee04b40a1408782ee00bc18f8d09053a10d40e6402f82ee00bc18f812d06fd00be1c7838501ba402c0208177025a00bc16483bf08623462017d00b02ee403c27481c9005e084466a402f825a107c16b8211199a0d64078802e8083044c0bb812d063e072412a900b02560104616838f201e32dc276841f0c4230947de82dd0532111c06287f9010d01060e4831f02ee04b412a804122ae061c65b4041825a0c7c020817704aa013480583c31952) (ReplayFast.packedGroup 6 0x2413d8285101e0b34169817b0479004e37180050da23e842c14005872a0c7c09b8013000a005c3e89125002a13ec01d801b047e091c8b78103016d006e00b812900460e3c19384c710bd005609b80230aa2155c18f838f05d2006c1238241002a0a4c115882100da064200bc31f053e005a00dc1370aae0c7c009801b000a007411a8085016e0af42f8401d802608fc0ba829300d20ad4128806c80370ba418f801300360a7c1f8823e8037154c3e8801a800b15442ab838f0d5e1adc30586290c1e001416c401b84620c9c117888c802b09047e48014800b04a40098023063e001422282311f5e053c12381a3186a046c0b6401781ea14bc11f400f8232051c068874d0241002e72283c919c9000e169821a8003000c007800b0046005c00d800108ca06e40b3816908b6014c112827d033e0ffc1b8813106e602c43d387ab08de1c2c0a08f63021601ac091401b8006003c0dc801702ce002c011800100ba015402480ed094a116c029827d033e0dc409883730162472c3d5859f0e16050c7b1806b0246042c03c80d301dd00060008003001e06e400b800b00460c7c2518f850f561c2c00d8181133a047422d8a3b033e291200dc1350015003e00780178252002a007c00104020484051800a8007000c078800b00460c7c0948a5103020002005c003001e081400581b101b1002e001800f01b2000c0078a4f02c6002c2a4820501060c7c7f38017146a21343e387cd0fa61e243758371155a431450386010d4e1abc31385eb0bde316452840178006003c5278fe702b2058c0058549040a020c86f837923aa000430086a713f6281c39d89d31e0a0e6400b87cd0fae16ec31385810bd629441948088802f025c25787190e1a1e0406783cf031a10dc0b0400f8016118400782031492123c80687a70f06005c8cb820323aa2ab44628a38802f002c23080c103061b4c101800f1492123c806908313ae005c2a285470f561f243d387990f0622fc45e89ff0666116c5218117003628e42cb86eb08020dc422b924500b6035a00dc00f1492030c86f809900361a9c06d810d0c8a192c5e6819314ae447c50740178406003c524848f201a1eac3e487a70f3210f40cb8a390186005c8cb801ba1be026406d83ff00a1005e0078a49022a475452187dd082a283c1af899a802306e4066400b800603c423080fe80070004089800b0006006415883e9002e006c008801d14ae292410180911471007604a85810b761f3438c870d0ea21e0400e809700c206c406783d3146606348fa842b02c10076136836703fd006e060817104ee152413685b703fd005e15881210216012409880ed01fe025c0d886c501620d9c0a0839b0f3a1e7c3d187d30e161dfc3c3871b023a032c1e883d92266084c10b869f0cc2189a008c10b133a264c0138994801700640018113098a4962001c0030392045c0058011003601c4059838102fe00d48988afb05f5002e00180170066045c0e4831f003a097c01a800b08e6102c0109131009a0e2403f828b04220612010c1550876022c016401d800600a40078021002e00cc08b8113063e0e54096801d01ba1524090810b012e3c6c1c882bf011e1b02010c03303920c7c7af842700e601c40aa843b101a05240038014802f000c0e4831f0042005c7af4021800600a4007803303920fa400c831f00560074096800b08e61204898843b07120e14045828b030a0ecc310821121623772005c11703924b5c1c083130212002c1d68020803b045c7e981c907d2097c059801d00e602ec1d9802d09d6102c1b7838325ad00ae0018029001e00cc08b8113063e00d4035839501be1524090810b012e334c105800c8053089492c80c9028a11cc017400380320c7c01e8003018200a40c082008053000c03283e92486030401e8113003200a42c0899d148a28ec50081b1012e02c408e8333021e00ac383813f1ece28440f080d302f900a600180c1005100d6137802f1ffd000e01e811300320c7c1f48003004a06044ce40038d9a0294003827705c6019c001826d0966180c2cb80d3006a0a1a052c00d0b0202561008061147500f6029803d08ba003a01ec1210226042c04b81b10392008c371924307d2041c17081310666043c058811d00561c1c09e813f1ece03bc0f0865d0286025401e40a38046061a048c6450271009e01383e480d30a641624027804e1f32030c11d1ef2213202dc55f0c8a1924296405780ae010200ac01506c5006602d801902ee059202dc32900323f1c18f84df207202ac02d866f01460424030806905de006c0488f5f014901a6084819d060e46ea02dc019063e1b743448069100e024402d40ab863e006436e900b072201a4344805b100d0066055801906523f1c05680ab063e137c36e9039054e01a4075813b056a09c415d8348815b3f1c25a87f323a60ca415340ab83523f1c341867f207204dc03980b72375029636e80fd0649023e21b8cd680ff078c1e58f30803302940b2400f801e295c10180ff0032266c03f89d7210a000203fc00f14ae080c07f80650032266c047814d01a6283a00cc0ff00ca023c101800f14ae293c0c187f10f561f2403f89d70952079c36980ab147202b41cc8635151e283c3238435003102b65278f0506f2465a055c0ff00ca023c101800f14ae293c0c187f10f561f240f386d304ee))) (q (q (ReplayFast.packedGroup 5 0x365a006c0071b6d002e0038d288013368c003c31f001e00541c78007001200440a78013001a005c2728bf907760a8c1528723064e1cc4005823503560c0c1db904b1c32038c03b809e8017002c00640158032003e00a82cd000e00240228209001e006c07082a680370054022809b000e002410581d701ba003c123823f054e2cd446f400f802a01ec18d8241043a003a00ac0070012011400d8247054e052c00a8047086e099200dc0450536006c00ec38f038d006e00488ef0872005600481ac801710d40924007800e002c00a80090189002e00a813a800f0054003800b05220a3c0e3400b801207dc0a7853500360c7c7378247047e002c12c817880170edc154400780160a441478007241d002e005801500370024050400b802a002c18f813b1cde0eda00cc00903ed00561498014802f14740028152802300240084015851a002a009c009036a004610482070081002e09b800980220e44004806b063e015c1078207001a0e54005400f8002081c13982752356091c18791bb001d002e722800b17f10046008821d1c1200040048013000e09cc13a8227063e0b348dd8037001d004e004812d072206249074011872205cc004c00900d6015c038839503f60164093831f0086075401882d7016900260388395041e07d41038df3059a010c004913d03de16b453680e700b1002608a82cd1cf20162001ce090226004400480190002001c00989e501722ca43ab872f002a01ac1ca807103f6077c0f480032486278a00ac0070002002400c801313ca044c05c8b290eb21f243ad87890022005400b884d0dd6031c4f183710a860542009c0070012006418f800d0226004400a80010b02261c1f489e700c209e44fb82cd0025005e1f489da8023002400c8001002a001c01f8113009e01f45948309012e12cc7a9875a8013000400480bd0072004416980d5033e116c09740118012013c05e8001000e0cba004c007063e00340008015001216044ef925b0172062c25286f08013002400086d5000e00544f889e5002e261c04b880f002212ac02582cd00d603dc09b40178316279419789f08013000436a8007063e00540db8009002e277c05c80390036278c169845f014e1bc44ee85eb02b5006e0828301094d005e0038001002a06dc00b8105060240fc3ad87ad0036128c7c2401b820a0c040048007002a26043fa848d01d1005e00a800900021b54003801700360cbc4c0401b800200540db86d5000e002400b834b0eb61c3438c8097101e033c4f7818d014e10e42188160802f0b3c16989c913de26140b5809709561ca44e640158002001c05f8281063e00342c082830032) (ReplayFast.packedGroup 3 0x4c00b82cd063e000c08081f7062a023419640138026005c00082d30181004e00b831f059a04dc0388087001607ec04080191cde0a8419680f30025006619485ff0a4a10dc00740178226006418f80170036008405482d7043e1c9a010c01700f6006e18f813b2376062414c801b000200940b8809d0105006e00584390011005e00b801985ce015a00bc1c9063e011416b80b3002e01d403d80a91e3e07ea00bc1fb07d20c7c12081890392011405982d706163c3c17a80170722024a00bc1c91e1e04cc0888fab002d001e003805e802f001c1864015849201ba009c0070905000e24a80028023001c6d7400f800e)) (q (ReplayFast.packedGroup 2 0x7c1398f3904c1001e00580130012000c1c7831f001a0044003809a8013004c14f8003071e003c21a8008802704dc005c31f008a000c0a5801c8007382400180130c7a002c08f81f68017000c0118013026e002c21b8391001d004e17080038026000c00b82cd063e040419081f703f639bc14980148007) (ReplayFast.packedGroup 1 0x7048003072a002c00081370212028418f80628003001c0c880030a6a004c14980090016001400380010236))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25364 : (runProg 6 (evenMask 217) (s25364,get4 s25364 0) p25364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H4 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h42 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3992,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z978 20),Z5607,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u42 Z2084 42),Z6672,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3018,Z7345,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z221 65),Z4448,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1262 90),Z5825,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2339,Z6817,Z2339,Z2339⟩,⟨Z3221,Z7627,Z3221,Z3221⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4698,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1500,Z6110,Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z6993,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3372,Z7850,Z3372,Z3372⟩⟩,⟨⟨Z720,Z5098,Z720,Z720⟩,⟨(R u100 Z1800 100),(R Z6360 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2767,(R Z7176 u82 82),Z2767,Z2767⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4044,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1045 u22 22),Z5707,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6721,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u44 Z3085 44),Z7440,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u86 Z281 86),Z4512,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5959,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2358,Z6845,Z2358,Z2358⟩,⟨(R u63 Z3244 63),Z7685,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4757,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1540 86),Z6155,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2572 113),Z7032,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3467⟩,⟨⟨(R u79 Z749 79),(R Z5159 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1892,Z6411,Z1892,Z1892⟩,⟨(R u127 Z2834 127),(R (R Z7213 u82 82) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4174,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5740,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u42 Z2156 42),(R Z6748 u82 82),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3123 u108 108),(R Z7525 u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4548,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1382,Z6016,Z1382,Z1382⟩,⟨(R Z2397 u106 106),Z6899,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3263 127),Z7729,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4846,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1617,(R Z6183 u82 82),Z1617,Z1617⟩,⟨Z2645,(R Z7083 u88 88),Z2645,Z2645⟩,Z3543⟩,⟨⟨(R u79 Z787 79),Z5188,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1933,Z6555,Z1933,Z1933⟩,⟨(R Z2885 u40 40),(R Z7251 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4348,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),(R Z5795 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6771,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3195,(R Z7564 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z426 1),Z4628,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z6067,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2503 u108 108),(R Z6953 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3295 127),Z7765,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z693,Z4878,Z693,Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6227 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z7133,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3632⟩,⟨⟨(R u20 Z922 20),(R Z5478 u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 Z2007 104),Z6615,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2953 113),Z7296,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4008,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z982 20),(R Z5654 u102 102),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2121,Z6699,Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z7359,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4458,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1268 90),Z5831,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2345,Z6823,Z2345,Z2345⟩,⟨Z3225,Z7646,Z3225,Z3225⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4708,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1516,Z6118,Z1516,Z1516⟩,⟨(R u49 Z2542 49),Z6999,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3393⟩,⟨⟨(R u15 Z728 15),(R Z5118 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6367 u88 88),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u86 Z2783 86),(R Z7185 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1052 86),(R Z5721 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u42 Z2144 42),Z6728,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3099,(R Z7491 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R Z295 u102 102),Z4524,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5966,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2362,Z6859,Z2362,Z2362⟩,⟨(R u127 Z3250 127),Z7691,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4766,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6160,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2598 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3493⟩,⟨⟨(R u79 Z753 79),(R Z5163 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1897,Z6471,Z1897,Z1897⟩,⟨(R u127 Z2847 127),(R Z7221 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4184,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,Z5745,Z1129,Z1129⟩,⟨Z2229,(R Z6754 u82 82),Z2229,Z2229⟩,⟨(R u63 Z3136 63),(R Z7530 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z365,(R Z4600 u102 102),Z365,Z365⟩,⟨Z1392,Z6027,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6907 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),Z7740,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4853,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1630,(R Z6195 u82 82),Z1630,Z1630⟩,⟨(R u20 Z2665 20),(R Z7092 u88 88),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3575⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5441,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1943,Z6563,Z1943,Z1943⟩,⟨Z2896,(R Z7256 u82 82),Z2896,Z2896⟩,Z3829⟩⟩,⟨⟨⟨Z139,Z4356,Z139,Z139⟩,⟨(R u20 Z1188 20),(R Z5805 u102 102),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2303,(R Z6795 u88 88),Z2303,Z2303⟩,⟨Z3200,Z7582,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z441 65),Z4638,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1454,Z6079,Z1454,Z1454⟩,⟨(R u113 Z2525 113),(R Z6958 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3299 127),Z7774,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z705,Z4890,Z705,Z705⟩,⟨Z1712,(R Z6232 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2731 113),Z7146,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3644⟩,⟨⟨(R Z964 u84 84),Z5496,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6620,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2961,(R Z7308 u88 88),Z2961,Z2961⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4020,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z986 20),Z5662,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2130 u106 106),Z6707,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3051 127),Z7374,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4478 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1318 90),Z5856,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2350,Z6828,Z2350,Z2350⟩,⟨Z3229,Z7651,Z3229,Z3229⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4718,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u90 Z1532 90),Z6131,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2547 49),Z7010,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3417⟩,⟨⟨(R u15 Z741 15),(R Z5139 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6387 u88 88),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u86 Z2797 86),(R (R Z7202 u82 82) u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4148,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1059 86),Z5726,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 (R u42 Z2148 42) 44),Z6732,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨Z3110,(R Z7504 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z309 15),Z4538,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1356,Z5991,Z1356,Z1356⟩,⟨(R u42 Z2367 42),Z6871,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3254 127),Z7697,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4804 u102 102),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6166,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),(R Z7043 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3517⟩,⟨⟨(R u15 Z760 15),Z5168,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),Z6503,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,(R Z7230 u82 82),Z2855,Z2855⟩,Z3764⟩⟩,⟨⟨⟨Z88,Z4322,Z88,Z88⟩,⟨Z1142,Z5749,Z1142,Z1142⟩,⟨(R Z2236 u108 108),(R Z6760 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3153 127),(R Z7544 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4608 u102 102),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u20 Z1403 20),(R Z6035 u82 82),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6914 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3271 63),Z7746,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4857,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1655,(R Z6203 u82 82),Z1655,Z1655⟩,⟨(R u100 Z2681 100),Z7101,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5458,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1948 u40 40),Z6568,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2907 u88 88),(R Z7280 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3854⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4364,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1192,(R Z5811 u102 102),Z1192,Z1192⟩,⟨Z2319,(R Z6802 u88 88),Z2319,Z2319⟩,⟨Z3210,Z7596,Z3210,Z3210⟩⟩,⟨⟨(R u65 Z450 65),Z4648,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,Z6092,Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z6978,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,Z7807,Z3320,Z3320⟩⟩,⟨⟨Z712,Z4898,Z712,Z712⟩,⟨Z1765,Z6263,Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z7159,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3661⟩,⟨⟨Z969,Z5505,Z969,Z969⟩,⟨(R u104 Z2065 104),Z6627,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2992,(R Z7316 u88 88),Z2992,Z2992⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z990 20),(R Z5678 u102 102),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2135,(R Z6714 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R Z7403 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z269,Z4498,Z269,Z269⟩,⟨(R u90 Z1326 90),Z5864,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u42 Z2354 42),Z6838,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3237 63),Z7666,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4726,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1536,Z6139,Z1536,Z1536⟩,⟨(R u49 Z2551 49),Z7015,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3456⟩,⟨⟨(R u79 Z745 79),Z5145,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R Z6392 u88 88),Z1871,Z1871⟩,⟨(R u63 Z2815 63),(R (R Z7207 u82 82) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4160,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1112 86),Z5730,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 (R u42 Z2152 42) 44),Z6737,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨Z3119,(R Z7512 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z334 79),Z4543,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,Z5999,Z1369,Z1369⟩,⟨Z2384,Z6882,Z2384,Z2384⟩,⟨(R u127 Z3258 127),Z7719,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4811,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6172 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),(R Z7054 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3525⟩,⟨⟨(R u15 Z767 15),Z5182,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1929,Z6539,Z1929,Z1929⟩,⟨Z2881,(R Z7237 u82 82),Z2881,Z2881⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4328,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1168,(R Z5790 u102 102),Z1168,Z1168⟩,⟨Z2241,(R Z6765 u88 88),Z2241,Z2241⟩,⟨(R u127 Z3164 127),(R Z7556 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4615 u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1424 90),Z6055,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2454,Z6929,Z2454,Z2454⟩,⟨(R u127 Z3291 127),Z7757,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z671,(R Z4873 u102 102),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6212 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2690 100),Z7122,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5463,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2001 u40 40),Z6591,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2943 113),(R Z7290 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4428,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1202,(R Z5815 u102 102),Z1202,Z1202⟩,⟨Z2329,Z6808,Z2329,Z2329⟩,⟨Z3215,Z7611,Z3215,Z3215⟩⟩,⟨⟨(R u42 Z466 42),Z4688,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1495,Z6099,Z1495,Z1495⟩,⟨(R u113 Z2533 113),Z6988,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3335,Z7817,Z3335,Z3335⟩⟩,⟨⟨Z716,Z4902,Z716,Z716⟩,⟨(R u100 Z1796 100),Z6307,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2750,Z7169,Z2750,Z2750⟩,Z3670⟩,⟨⟨(R u20 Z974 20),(R Z5599 u102 102),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6664,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u90 Z3004 90),Z7324,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3998,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z979 20),(R Z5621 u102 102),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u42 Z2089 42),Z6691,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3024 63),Z7349,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4450,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1264 90),Z5827,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2342,Z6818,Z2342,Z2342⟩,⟨Z3222,Z7629,Z3222,Z3222⟩⟩,⟨⟨(R u90 Z491 90),Z4700,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1503,(R Z6114 u88 88),Z1503,Z1503⟩,⟨(R u113 Z2538 113),Z6995,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3378⟩,⟨⟨Z721,Z5099,Z721,Z721⟩,⟨Z1817,(R Z6362 u88 88),Z1817,Z1817⟩,⟨Z2774,(R Z7177 u82 82),Z2774,Z2774⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4046,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1046 u22 22),(R Z5717 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2141 42),Z6723,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u44 Z3087 44),Z7443,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4518 u102 102),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5962 u82 82),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u42 Z2359 42),Z6846,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u63 Z3247 63),Z7687,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4759 u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u86 Z1541 86),Z6156,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2573 113),Z7034,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3488⟩,⟨⟨(R u79 Z750 79),(R Z5160 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1893,Z6454,Z1893,Z1893⟩,⟨(R u127 Z2837 127),(R (R Z7214 u82 82) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4176,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5741,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2189,(R (R Z6750 u82 82) u88 88),Z2189,Z2189⟩,⟨Z3124,(R Z7527 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z346 79),Z4550,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,Z6019,Z1388,Z1388⟩,⟨(R Z2398 u102 102),(R Z6901 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3264,Z7730,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z630 15),Z4847,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1627,(R Z6186 u82 82),Z1627,Z1627⟩,⟨Z2647,(R Z7084 u88 88),Z2647,Z2647⟩,Z3553⟩,⟨⟨(R u79 Z788 79),Z5189,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1934,Z6556,Z1934,Z1934⟩,⟨Z2886,(R Z7253 u82 82),Z2886,Z2886⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4350,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R Z5802 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),Z6776,(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,⟨Z3197,(R Z7565 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z434 65),Z4632,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1439 76),Z6070,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2511 49),(R Z6955 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3296 127),Z7766,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z694,Z4880,Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6228 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z7134,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3635⟩,⟨⟨Z960,(R Z5479 u102 102),Z960,Z960⟩,⟨(R u104 Z2009 104),Z6616,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2955 113),Z7299,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4014 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z983 20),Z5659,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2122,Z6700,Z2122,Z2122⟩,⟨(R u127 Z3045 127),Z7360,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4466,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,Z5853,Z1287,Z1287⟩,⟨Z2347,Z6825,Z2347,Z2347⟩,⟨Z3226,Z7648,Z3226,Z3226⟩⟩,⟨⟨(R u90 Z502 90),Z4710,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u86 Z1528 86),Z6122,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2544 49),Z7000,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3395⟩,⟨⟨(R u15 Z730 15),Z5134,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6368 u88 88),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u86 Z2788 86),(R Z7186 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4142,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1053 86),(R Z5722 u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u42 Z2145 42),Z6729,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3101,(R Z7498 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z302 15),Z4532,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1341,Z5968,Z1341,Z1341⟩,⟨Z2363,Z6860,Z2363,Z2363⟩,⟨(R u127 Z3251 127),Z7693,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4767,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u90 Z1545 90),Z6162,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2606 49),(R Z7040 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3495⟩,⟨⟨(R u79 Z754 79),(R Z5164 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,Z6479,Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R Z7223 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4186,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1130,Z5746,Z1130,Z1130⟩,⟨Z2230,(R Z6755 u82 82),Z2230,Z2230⟩,⟨(R u63 Z3140 63),(R Z7540 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4602 u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1393,Z6028,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6909 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3268 63),Z7742,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4854,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1631,(R Z6196 u82 82),Z1631,Z1631⟩,⟨(R Z2668 u36 36),(R Z7093 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3589⟩,⟨⟨(R u79 Z792 79),Z5443,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1944,Z6564,Z1944,Z1944⟩,⟨(R u104 Z2897 104),(R Z7268 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3830⟩⟩,⟨⟨⟨Z141,Z4358,Z141,Z141⟩,⟨(R u20 Z1189 20),(R Z5807 u102 102),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2304,(R Z6796 u88 88),Z2304,Z2304⟩,⟨Z3201,Z7588,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z446 65),Z4640,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1456,Z6080,Z1456,Z1456⟩,⟨(R u113 Z2526 113),Z6965,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3300 127),Z7783,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z706,Z4891,Z706,Z706⟩,⟨(R u42 Z1729 42),(R Z6238 u88 88),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2732 113),Z7148,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3645⟩,⟨⟨(R Z965 u84 84),Z5498,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6622,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2965,(R Z7309 u88 88),Z2965,Z2965⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4028,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z987 20),(R Z5672 u102 102),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R Z2131 u106 106),Z6708,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),Z7375,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z244,(R Z4480 u102 102),Z244,Z244⟩,⟨(R u90 Z1320 90),Z5857,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2351,Z6829,Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z7663,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4720,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u90 Z1533 90),Z6132,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2548 49),Z7012,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3420⟩,⟨⟨(R u79 Z742 79),Z5140,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1860 100),(R Z6388 u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2800 u102 102),(R (R Z7203 u82 82) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4154 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1075,Z5727,Z1075,Z1075⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z6734 u88 88),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z3112,(R Z7509 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z320 15),Z4540,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1361,Z5992,Z1361,Z1361⟩,⟨Z2368,Z6878,Z2368,Z2368⟩,⟨(R u127 Z3255 127),Z7706,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4807,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6168,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),(R Z7047 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3521⟩,⟨⟨(R u15 Z761 15),Z5169,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1920 u102 102),Z6524,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,(R Z7234 u82 82),Z2859,Z2859⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4325,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1153,Z5750,Z1153,Z1153⟩,⟨(R Z2237 u108 108),(R Z6761 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3154 127),(R Z7553 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4610 u102 102),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u20 Z1412 20),(R Z6036 u82 82),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6915 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),Z7747,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4858,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1656 u88 88),(R Z6204 u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2684,Z7104,Z2684,Z2684⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5460,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1950 u40 40),Z6571,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2921 49),(R Z7282 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4366,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u20 Z1199 20),(R Z5812 u102 102),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2326,(R Z6803 u88 88),Z2326,Z2326⟩,⟨Z3211,Z7604,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z452 65),Z4676,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,Z6094,Z1471,Z1471⟩,⟨(R u113 Z2530 113),Z6980,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,Z7812,Z3324,Z3324⟩⟩,⟨⟨Z713,Z4899,Z713,Z713⟩,⟨(R Z1786 u36 36),Z6271,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2743 113),Z7161,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3663⟩,⟨⟨(R u20 Z971 20),Z5506,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 Z2066 104),Z6659,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u90 Z2995 90),(R Z7317 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4036,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z995 20),Z5681,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u44 (R u42 Z2137 42) 44),Z6715,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u127 Z3063 127),(R Z7408 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z272 u22 22),Z4500,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 Z1327 90),Z5865,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u42 Z2355 42),Z6840,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3238 63),Z7674,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4732,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z6140,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2568 113),Z7025,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3458⟩,⟨⟨(R u79 Z746 79),Z5146,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1873,(R Z6396 u88 88),Z1873,Z1873⟩,⟨(R u63 Z2820 63),(R (R Z7209 u82 82) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4168,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1122 86),Z5731,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u42 Z2153 42),Z6738,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R Z3120 u108 108),(R Z7518 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z340 79),Z4544,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,Z6007,Z1370,Z1370⟩,⟨Z2390,(R Z6884 u82 82),Z2390,Z2390⟩,⟨(R u127 Z3259 127),Z7720,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4812,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6175 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z7065,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3536⟩,⟨⟨(R u15 Z768 15),Z5183,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1930,Z6540,Z1930,Z1930⟩,⟨(R Z2882 u40 40),(R Z7238 u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4334 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1171,(R Z5791 u102 102),Z1171,Z1171⟩,⟨(R u44 (R u42 Z2243 42) 44),Z6767,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3165 127),(R Z7561 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4616 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u76 Z1430 76),Z6062,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2478 u40 40),(R Z6947 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3292 127),Z7758,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z688,(R Z4874 u102 102),Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6219 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2695 u84 84),Z7125,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5473 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2002 u40 40),Z6592,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2946 113),(R Z7291 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4434 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,(R Z5816 u102 102),Z1235,Z1235⟩,⟨Z2330,Z6810,Z2330,Z2330⟩,⟨Z3217,Z7619,Z3217,Z3217⟩⟩,⟨⟨(R u42 Z477 42),Z4692,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1496,(R Z6102 u82 82),Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z6989,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3341,Z7839,Z3341,Z3341⟩⟩,⟨⟨Z717,Z4903,Z717,Z717⟩,⟨(R u100 Z1797 100),Z6311,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2753,Z7171,Z2753,Z2753⟩,Z3671⟩,⟨⟨(R u20 Z975 20),Z5604,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u104 Z2076 104),Z6667,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u90 Z3006 90),Z7330,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4002,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z980 20),(R Z5623 u102 102),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2099,Z6692,Z2099,Z2099⟩,⟨(R u63 Z3025 63),Z7350,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4454,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1265 90),Z5828,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2343,Z6819,Z2343,Z2343⟩,⟨Z3223,Z7631,Z3223,Z3223⟩⟩,⟨⟨(R u76 Z496 76),Z4704,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1504,(R Z6115 u88 88),Z1504,Z1504⟩,⟨(R u113 Z2540 113),Z6997,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3380⟩,⟨⟨Z722,Z5100,Z722,Z722⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6363 u88 88),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2776 u22 22),(R Z7178 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4048,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1048 u22 22),(R Z5719 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2142 42),Z6725,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u44 Z3091 44),(R Z7489 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4520 u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5963 u82 82),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u42 Z2360 42),Z6847,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3248 127),Z7688,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4764,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1542,Z6158,Z1542,Z1542⟩,⟨(R u113 Z2575 113),Z7036,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3489⟩,⟨⟨(R u79 Z751 79),(R Z5161 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1894,Z6455,Z1894,Z1894⟩,⟨(R u127 Z2841 127),(R Z7217 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4178,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5742,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u44 Z2191 44),(R Z6752 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3127 63),(R Z7528 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z349,Z4552,Z349,Z349⟩,⟨Z1389,Z6023,Z1389,Z1389⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6903 u82 82) u88 88),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3265 63),Z7733,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4850 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1628,(R Z6191 u82 82),Z1628,Z1628⟩,⟨(R u20 Z2654 20),(R Z7085 u88 88),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3557⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5191,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1941,Z6559,Z1941,Z1941⟩,⟨(R u104 Z2888 104),(R Z7254 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4352,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,(R Z5803 u102 102),Z1181,Z1181⟩,⟨Z2295,(R Z6793 u88 88),Z2295,Z2295⟩,⟨Z3198,(R Z7566 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z437 65),Z4634,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,Z6071,Z1447,Z1447⟩,⟨(R u49 Z2518 49),(R Z6956 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3297 127),Z7767,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z695,Z4882,Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6230 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z7135,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3641⟩,⟨⟨Z961,(R Z5480 u102 102),Z961,Z961⟩,⟨(R u104 Z2013 104),Z6618,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2956 113),Z7305,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4016 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z984 20),Z5660,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2125,Z6703,Z2125,Z2125⟩,⟨(R u127 Z3049 127),Z7371,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4470,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1315 90),Z5854,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2348,Z6826,Z2348,Z2348⟩,⟨Z3227,Z7649,Z3227,Z3227⟩⟩,⟨⟨Z512,Z4712,Z512,Z512⟩,⟨Z1530,Z6123,Z1530,Z1530⟩,⟨(R u49 Z2545 49),Z7001,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3397⟩,⟨⟨(R u15 Z732 15),Z5135,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1854 100),(R Z6372 u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u86 Z2792 86),(R (R Z7188 u82 82) u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4144,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1057 86),(R Z5723 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2146 42),Z6730,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3106,(R Z7501 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z305 15),Z4534,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1350,(R Z5974 u88 88),Z1350,Z1350⟩,⟨Z2364,Z6861,Z2364,Z2364⟩,⟨(R u127 Z3252 127),Z7694,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4801,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u86 Z1546 86),Z6163,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2610 49),(R Z7041 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3496⟩,⟨⟨(R u79 Z755 79),Z5166,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1917,Z6484,Z1917,Z1917⟩,⟨(R u127 Z2850 127),(R Z7226 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4188,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1133,Z5747,Z1133,Z1133⟩,⟨Z2231,(R Z6756 u82 82),Z2231,Z2231⟩,⟨(R u127 Z3151 127),(R Z7542 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4604 u102 102),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1394,Z6030,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6911 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3269 63),Z7744,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4855,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1653 u88 88),(R Z6199 u82 82),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2678,(R Z7094 u88 88),Z2678,Z2678⟩,Z3591⟩,⟨⟨(R u79 Z794 79),Z5452,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1945 u40 40),Z6566,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u104 Z2899 104),(R Z7269 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4360,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1190,(R Z5809 u102 102),Z1190,Z1190⟩,⟨Z2316,(R Z6798 u88 88),Z2316,Z2316⟩,⟨Z3208,Z7591,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z447 65),Z4644,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1464,Z6087,Z1464,Z1464⟩,⟨(R u113 Z2527 113),Z6972,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,Z7805,Z3317,Z3317⟩⟩,⟨⟨Z707,Z4892,Z707,Z707⟩,⟨(R Z1735 u36 36),Z6255,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2733 113),Z7149,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3647⟩,⟨⟨(R Z966 u84 84),Z5503,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6623,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u42 Z2971 42),(R Z7310 u88 88),(R u42 Z2971 42),(R u42 Z2971 42)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4030,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z988 20),(R Z5676 u102 102),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R Z2133 u106 106),Z6711,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),(R Z7399 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z247,Z4492,Z247,Z247⟩,⟨(R u90 Z1321 90),Z5859,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2352,Z6835,Z2352,Z2352⟩,⟨(R u63 Z3234 63),Z7664,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4722,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u86 Z1534 86),Z6135,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2549 49),Z7013,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3451⟩,⟨⟨(R u79 Z743 79),Z5143,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6390 u88 88),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u63 Z2808 63),(R (R Z7204 u82 82) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4156 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1110 86),Z5728,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u44 (R u42 Z2150 42) 44),Z6735,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨Z3115,(R Z7510 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z328 79),Z4541,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1364,Z5995,Z1364,Z1364⟩,⟨Z2377,Z6879,Z2377,Z2377⟩,⟨(R u127 Z3256 127),Z7709,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4809,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6170 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),(R Z7050 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3522⟩,⟨⟨(R u15 Z762 15),Z5171,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1922 u102 102),Z6535,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2872,(R Z7235 u82 82),Z2872,Z2872⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4326,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,Z5751,Z1154,Z1154⟩,⟨(R Z2238 u108 108),(R Z6762 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3162 127),(R Z7554 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4612 u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 Z1421 90),Z6043,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6916 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3273 63),Z7755,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4870 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1657 u88 88),(R Z6210 u82 82),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 Z2685 100),Z7115,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5461,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,Z6579,Z1989,Z1989⟩,⟨(R u49 Z2932 49),(R Z7287 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4422,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u20 Z1200 20),(R Z5813 u102 102),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2327,(R Z6804 u88 88),Z2327,Z2327⟩,⟨Z3212,Z7606,Z3212,Z3212⟩⟩,⟨⟨Z455,Z4680,Z455,Z455⟩,⟨Z1491,Z6095,Z1491,Z1491⟩,⟨(R u113 Z2531 113),Z6983,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,Z7813,Z3326,Z3326⟩⟩,⟨⟨Z714,Z4900,Z714,Z714⟩,⟨(R Z1787 u36 36),Z6279,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2744 113),Z7162,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3665⟩,⟨⟨(R u20 Z972 20),Z5507,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6660,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u90 Z2998 90),(R Z7319 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4038,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5704,Z1023,Z1023⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z6717 u88 88),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨Z3068,Z7412,Z3068,Z3068⟩⟩,⟨⟨(R Z273 u22 22),Z4502,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u90 Z1330 90),Z5871,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2356,Z6842,Z2356,Z2356⟩,⟨(R u63 Z3239 63),Z7677,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4753,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1538 90),Z6147,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2569 113),Z7026,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3464⟩,⟨⟨(R u79 Z747 79),Z5147,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,(R Z6398 u88 88),Z1885,Z1885⟩,⟨(R u63 Z2824 63),(R (R Z7211 u82 82) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4170,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5738,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u42 Z2154 42),Z6745,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3121 u108 108),(R Z7519 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4545,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,Z6008,Z1375,Z1375⟩,⟨(R (R Z2395 u102 102) u106 106),Z6891,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3260 127),Z7722,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,Z4827,Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6178 u82 82) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z7066,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3540⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5186,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1931,Z6547,Z1931,Z1931⟩,⟨(R Z2883 u40 40),(R Z7245 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4336 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),(R Z5792 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6768,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u127 Z3166 127),(R Z7562 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z406,(R Z4618 u102 102),Z406,Z406⟩,⟨(R u90 (R u76 Z1432 76) 90),Z6063,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u104 Z2494 104),(R Z6949 u88 88),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3293 127),Z7763,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z689,(R Z4875 u102 102),Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6220 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,Z7129,Z2700,Z2700⟩,Z3619⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5475 u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 Z2004 104),Z6607,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2947 113),(R Z7292 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4436 u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1259 u26 26),Z5823,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2331,Z6812,Z2331,Z2331⟩,⟨Z3218,Z7620,Z3218,Z3218⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4694,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1497,(R Z6103 u82 82),Z1497,Z1497⟩,⟨(R u113 Z2535 113),Z6991,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3352,Z7842,Z3352,Z3352⟩⟩,⟨⟨Z718,Z5091,Z718,Z718⟩,⟨(R u100 Z1798 100),(R Z6354 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2755,Z7172,Z2755,Z2755⟩,Z3672⟩,⟨⟨(R u20 Z976 20),Z5605,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6670,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u90 Z3009 90),Z7340,(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4006,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z981 20),Z5648,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2109,Z6695,Z2109,Z2109⟩,⟨(R u63 Z3036 63),Z7351,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4456,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1267 90),Z5829,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2344,Z6821,Z2344,Z2344⟩,⟨Z3224,Z7644,Z3224,Z3224⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4706,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1510,(R Z6116 u88 88),Z1510,Z1510⟩,⟨Z2541,Z6998,Z2541,Z2541⟩,Z3392⟩,⟨⟨Z723,Z5101,Z723,Z723⟩,⟨(R u100 Z1848 100),(R Z6364 u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2778 u22 22),(R Z7180 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4130,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1051 86),(R Z5720 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u42 Z2143 42),Z6727,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3093,(R Z7490 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u86 Z290 86),Z4522,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5964 u82 82),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u42 Z2361 42),Z6857,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3249 127),Z7689,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4765,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6159,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2597 49),(R Z7037 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3491⟩,⟨⟨(R u79 Z752 79),(R Z5162 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1896,Z6463,Z1896,Z1896⟩,⟨(R u127 Z2846 127),(R Z7219 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4180,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5744,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u44 Z2197 44),(R Z6753 u82 82),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3128 63),(R Z7529 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z353,(R Z4592 u102 102),Z353,Z353⟩,⟨Z1390,Z6024,Z1390,Z1390⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6905 u82 82),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3266 63),Z7739,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4851,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,(R Z6194 u82 82),Z1629,Z1629⟩,⟨(R u20 Z2660 20),(R Z7091 u88 88),(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3559⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5192,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1942,Z6560,Z1942,Z1942⟩,⟨(R u104 Z2891 104),(R Z7255 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4354,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1187 20),(R Z5804 u102 102),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2300,(R Z6794 u88 88),Z2300,Z2300⟩,⟨Z3199,Z7578,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z440 65),Z4636,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,Z6072,Z1452,Z1452⟩,⟨(R u49 Z2524 49),(R Z6957 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),Z7768,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z702,Z4889,Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6231 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z7136,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3642⟩,⟨⟨Z962,Z5487,Z962,Z962⟩,⟨Z2029,Z6619,Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R Z7307 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4018,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z985 20),Z5661,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2128,Z6704,Z2128,Z2128⟩,⟨(R u127 Z3050 127),Z7373,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4472,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1317 90),Z5855,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u42 Z2349 42),Z6827,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3228,Z7650,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z531 15),Z4716,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6130,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2546 49),Z7007,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3399⟩,⟨⟨(R u15 Z734 15),Z5136,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6378 u88 88),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u86 Z2794 86),(R Z7191 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4146,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1058 86),(R Z5724 u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 (R u42 Z2147 42) 44),(R Z6731 u82 82),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z3108,(R Z7502 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z308 15),Z4536,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1355,(R Z5975 u88 88),Z1355,Z1355⟩,⟨(R u42 Z2366 42),Z6862,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u127 Z3253 127),Z7696,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4802,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6164,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),(R Z7042 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3510⟩,⟨⟨(R u79 Z757 79),Z5167,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),Z6495,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),(R Z7228 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3763⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4318,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1141,Z5748,Z1141,Z1141⟩,⟨Z2235,(R Z6758 u82 82),Z2235,Z2235⟩,⟨(R u127 Z3152 127),(R Z7543 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4606 u102 102),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u20 Z1399 20),Z6031,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6913 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3270 63),Z7745,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4856,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1654 u88 88),(R Z6200 u82 82),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u100 Z2679 100),Z7097,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3595⟩,⟨⟨Z811,(R Z5455 u102 102),Z811,Z811⟩,⟨(R Z1946 u40 40),Z6567,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u104 Z2902 104),(R Z7270 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3832⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4362,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1191,(R Z5810 u102 102),Z1191,Z1191⟩,⟨Z2318,(R Z6800 u88 88),Z2318,Z2318⟩,⟨Z3209,Z7594,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z449 65),Z4646,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1465,Z6091,Z1465,Z1465⟩,⟨(R u113 Z2528 113),Z6974,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,Z7806,Z3318,Z3318⟩⟩,⟨⟨Z708,Z4894,Z708,Z708⟩,⟨(R (R Z1763 u102 102) u106 106),Z6256,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2738 113),Z7150,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3651⟩,⟨⟨(R Z967 u84 84),Z5504,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2064 104),Z6624,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u42 Z2977 42),(R Z7312 u88 88),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4032,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z989 20),(R Z5677 u102 102),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2134 u106 106),Z6713,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),(R Z7400 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z262,Z4494,Z262,Z262⟩,⟨(R u90 Z1324 90),Z5860,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u42 Z2353 42),Z6836,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3235 63),Z7665,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4724,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u86 Z1535 86),Z6138,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2550 49),Z7014,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3452⟩,⟨⟨(R u79 Z744 79),Z5144,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6391 u88 88),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u63 Z2814 63),(R (R Z7205 u82 82) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4158,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1111 86),Z5729,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6736,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R Z3118 u108 108),(R Z7511 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z331 79),Z4542,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1366,Z5996,Z1366,Z1366⟩,⟨Z2378,Z6881,Z2378,Z2378⟩,⟨(R u127 Z3257 127),Z7711,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4810,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6171 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),(R Z7052 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3524⟩,⟨⟨(R u15 Z766 15),Z5179,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,Z6536,Z1923,Z1923⟩,⟨(R Z2880 u40 40),(R Z7236 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4327,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,Z5752,Z1167,Z1167⟩,⟨(R Z2240 u108 108),(R Z6763 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3163 127),(R Z7555 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4613 u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z6048 u88 88),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6922,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3274 63),Z7756,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4872 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1659,(R Z6211 u82 82),Z1659,Z1659⟩,⟨(R u100 Z2687 100),Z7118,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5462,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1999 u40 40),Z6587,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2940 113),(R Z7288 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3863⟩⟩,⟨⟨⟨Z194,Z4426,Z194,Z194⟩,⟨(R u20 Z1201 20),(R Z5814 u102 102),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2328,(R Z6805 u88 88),Z2328,Z2328⟩,⟨Z3214,Z7609,Z3214,Z3214⟩⟩,⟨⟨Z459,Z4684,Z459,Z459⟩,⟨Z1494,Z6096,Z1494,Z1494⟩,⟨(R u113 Z2532 113),Z6986,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,Z7815,Z3327,Z3327⟩⟩,⟨⟨Z715,Z4901,Z715,Z715⟩,⟨(R Z1789 u36 36),Z6282,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),Z7168,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3668⟩,⟨⟨(R u20 Z973 20),Z5508,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6663,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z3002,Z7321,Z3002,Z3002⟩,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1044 u22 22),Z5706,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u44 (R u42 Z2139 42) 44),Z6719,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨Z3071,Z7434,Z3071,Z3071⟩⟩,⟨⟨(R u86 Z276 86),Z4510,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1333 90),Z5955,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2357,Z6844,Z2357,Z2357⟩,⟨(R u63 Z3241 63),Z7683,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4756,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1539 90),Z6148,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2570 113),Z7031,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3465⟩,⟨⟨(R u79 Z748 79),(R Z5157 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1886,(R Z6399 u88 88),Z1886,Z1886⟩,⟨(R u63 Z2826 63),(R (R Z7212 u82 82) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4172,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z5739,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u42 Z2155 42),Z6747,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3122 u108 108),(R Z7523 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4547,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1376,Z6015,Z1376,Z1376⟩,⟨(R (R Z2396 u102 102) u106 106),Z6893,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3261 127),Z7727,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4838,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,(R (R Z6180 u82 82) u88 88),Z1606,Z1606⟩,⟨(R u113 Z2636 113),Z7080,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3542⟩,⟨⟨(R u79 Z786 79),Z5187,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1932,Z6548,Z1932,Z1932⟩,⟨(R Z2884 u40 40),(R Z7249 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4340,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),(R Z5794 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2248 44),Z6769,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3177,(R Z7563 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z414 1),(R Z4620 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1433 90),Z6064,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u104 Z2495 104),(R Z6951 u88 88),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3294 127),Z7764,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z692,Z4877,Z692,Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6223 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2705 49),Z7131,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3620⟩,⟨⟨Z917,(R Z5477 u102 102),Z917,Z917⟩,⟨(R u104 Z2006 104),Z6608,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2952 113),(R Z7293 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4446,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1260 u26 26),Z5824,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2338,Z6814,Z2338,Z2338⟩,⟨Z3220,Z7622,Z3220,Z3220⟩⟩,⟨⟨(R u76 Z486 76),Z4696,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1499,(R Z6104 u82 82),Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z6992,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3359,Z7849,Z3359,Z3359⟩⟩,⟨⟨Z719,(R Z5093 u102 102),Z719,Z719⟩,⟨(R u100 Z1799 100),(R Z6358 u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2756,(R (R Z7174 u82 82) u88 88),Z2756,Z2756⟩,Z3675⟩,⟨⟨(R u20 Z977 20),Z5606,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2083,Z6671,Z2083,Z2083⟩,⟨(R Z3012 u106 106),Z7343,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3990⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25364 ok25364)
