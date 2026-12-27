import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s31348 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359035) (lf 6936777505910978658346) (lf 155653)) (node (lf 1351717) (lf 1116971880478572560) (lf 1351717) (lf 1351717)) (node (lf 4765294601) (lf 9150512907644345892928) (lf 4765294601) (lf 4765294601)) (node (lf 16040943787) (lf 6567707497755597504520) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 3285391) (lf 7305793459875714990136) (lf 1138699)) (node (lf 1433647) (lf 1080947480969248792) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 9150666042126304673878) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 6936642381429482881036) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 95668450983982) (lf 8707908148962381332554) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 95663149187118) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398212635) (lf 860288693830090772) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250171) (lf 8707754992490189996044) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805747853) (lf 138549404860492) (lf 10805747853) (lf 10805747853)) (node (lf 68723839311931) (lf 119852807913524) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 860290895269298232) (lf 1925283) (lf 1925283)) (node (lf 8657838145) (lf 9003056024455457079316) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 8707709972986590625834) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 8855301925681393827856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 9298239982621621616704) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554371817700) (lf 8707610875103090622472) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5167521805) (lf 3375485) (lf 8707908139066776682552) (lf 5167521805)) (node (lf 1974465) (lf 8264979098121896673304) (lf 1974465) (lf 1974465)) (node (lf 64327135158341) (lf 828737104602660872) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863588) (lf 8117306059743079727116) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 136347495333923) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 9150449847353957941294) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 860278799299035172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245757) (lf 6272631656766815633428) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270363) (lf 981902379597906006) (lf 270363) (lf 270363)) (node (lf 516143) (lf 837769591886659638) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 891820484734795844) (lf 16443580645) (lf 16443580645)) (node (lf 3227907) (lf 7231925407792333471780) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 7231952437086679138354) (lf 10000375941)) (node (lf 1908873) (lf 1116971880478834704) (lf 1908873) (lf 1908873)) (node (lf 59929625468941) (lf 1117010363385823308) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974385) (lf 7305739390291907379208) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 837759150552727568) (lf 9002920938456868274236) (lf 13892706443)) (node (lf 102816619585683) (lf 981868287690899480) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 666609717040283660) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 7231925394598193938444) (lf 16577650871) (lf 16577650871))) (node (node (lf 84626873552489231146975240) (lf 102265520816186) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106115288719513) (lf 9150548926545760272430) (lf 106115288719513) (lf 106115288719513)) (node (lf 139103322218715) (lf 1062954526426628132) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513899808129212) (lf 7231925398996240449556) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269903) (lf 1135043456478969976) (lf 1269903) (lf 1269903)) (node (lf 17248559289) (lf 1116992771199762486) (lf 17248559289) (lf 17248559289)) (node (lf 16040927463) (lf 1044943972181205062) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 7305757420083579682852) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3277149) (lf 8560199075189475590194) (lf 11208417415)) (node (lf 1053944578863022218) (lf 783709903146827800) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092016033906830) (lf 1008923970718318676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952557) (lf 9002893888271801679880) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187981) (lf 878307490654584856) (lf 8117513256112264724548) (lf 1187981)) (node (lf 64324987412501) (lf 8855401009271242670104) (lf 64324987412501) (lf 64324987412501)) (node (lf 991319) (lf 909804096918732812) (lf 991319) (lf 991319)) (node (lf 9445854497302812360888) (lf 7453331359479384997900) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107389979) (lf 1008911880586788928) (lf 6107389979) (lf 6107389979)) (node (lf 103916399648939) (lf 105558217064500) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101304993) (lf 860288695306485802) (lf 15101304993) (lf 15101304993)) (node (lf 2056431) (lf 9002857866071852417044) (lf 2056431) (lf 2056431))) (node (node (lf 1843361) (lf 783705503489703952) (lf 1843361) (lf 1843361)) (node (lf 125357547602052) (lf 981886979388637242) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175145191) (lf 1099005860212703327) (lf 16175145191) (lf 16175145191)) (node (lf 3359023) (lf 8117477209723059650596) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 6936804527508742930474) (lf 1106053)) (node (lf 1368103) (lf 8264961079325340647440) (lf 1368103) (lf 1368103)) (node (lf 860229) (lf 1008911876090396736) (lf 860229) (lf 860229)) (node (lf 9224444023324234301610) (lf 8707529810309797806088) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3457393) (lf 8560172056890246201400) (lf 9597722763)) (node (lf 11745452199) (lf 819738700165857304) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970954113218) (lf 9150666047623862812768) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867061) (lf 8117234002149041668108) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801155093) (lf 1008901984982138926) (lf 9003074072938827055186) (lf 46732801155093)) (node (lf 101717107957927) (lf 1135002771930906670) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 891794096455729172) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 8707773006888699510796) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832377997) (lf 1008919577168183374) (lf 14832377997) (lf 14832377997)) (node (lf 4362575925) (lf 138546787287092) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 945860937456959544) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 8707610890496253411364) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 8560172049193664806954) (lf 2483101701)) (node (lf 1515687) (lf 79170474967056) (lf 1515687) (lf 1515687)) (node (lf 981897982089117834) (lf 981897974504865868) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 7305676339897124077576) (lf 7584210991) (lf 7584210991))) (node (node (lf 79174300680324) (lf 3506557) (lf 7453367414664683094076) (lf 79174300680324)) (node (lf 32439284441139) (lf 864774696439644184) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852499029) (lf 891817738707189768) (lf 7852499029) (lf 7852499029)) (node (lf 138555110105316) (lf 6567806579146423091212) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 14429659287) (lf 837769597188259894) (lf 14429659287) (lf 14429659287)) (node (lf 35737953558581) (lf 1008901980485681198) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057755) (lf 860288694903832612) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 7231862348601457147924) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221207) (lf 1117010368419266646) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 864791189650931766) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 945863680263340100) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 8707664933691781955620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3227987) (lf 7231970451485188653106) (lf 13221666949)) (node (lf 3959808043) (lf 8265123208911926280208) (lf 3959808043) (lf 3959808043)) (node (lf 12249124504285601103884) (lf 1117015860944044108) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1657395039200723052) (lf 9002839845076273135624) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7600842263877932630150) (lf 89619862028304) (lf 8707908141265799938108) (lf 7600842263877932630150)) (node (lf 1089971177395601554) (lf 1134990677303197720) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108007568553951430) (lf 747674510333100044) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 9002812825677532119052) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88520954912905) (lf 1116994973108994106) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614297241) (lf 837769590141796404) (lf 136901614297241) (lf 136901614297241)) (node (lf 138553499295962) (lf 860280998456541222) (lf 138553499295962) (lf 138553499295962)) (node (lf 1056879) (lf 8560090972305744085012) (lf 1056879) (lf 1056879))) (node (node (lf 1564823) (lf 6715299469142098378768) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 9150666024534118629430) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1044946177043005514) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 8707709969688055742500) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3408225) (lf 8560280139982768406578) (lf 1122313)) (node (lf 7315218469) (lf 8264925054926368129048) (lf 7315218469) (lf 7315218469)) (node (lf 16107962574) (lf 1080983764853276756) (lf 16107962574) (lf 16107962574)) (node (lf 2105585) (lf 8707754990291166740488) (lf 2105585) (lf 2105585))) (node (node (lf 3422724115) (lf 963859940656201752) (lf 8707854102468317904964) (lf 3422724115)) (node (lf 31339638464533) (lf 8855419023669752184856) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120967253) (lf 990868890211549196) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410180968632) (lf 8707709956493916209164) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1794203) (lf 1116998271643877440) (lf 1794203) (lf 1794203)) (node (lf 138001394393259) (lf 1008911876090232884) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 909820589593149482) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 8707745989688981749780) (lf 1958111) (lf 1958111))) (node (node (lf 12953329809) (lf 8043564121643404345360) (lf 12953329809) (lf 12953329809)) (node (lf 5302181895) (lf 9298167921729048674362) (lf 5302181895) (lf 5302181895)) (node (lf 16712016101) (lf 6272523563778688778248) (lf 16712016101) (lf 16712016101)) (node (lf 3506479) (lf 9002956954059747770404) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 8117396148228301717546) (lf 1597573)) (node (lf 10847144907794593103878) (lf 8043618164838932889616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 8265105220901695832128) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 6789140484234552836104) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476787339) (lf 3178869) (lf 8707755016679445807160) (lf 11476787339)) (node (lf 16040452263) (lf 8264961083723387158552) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 860264503768612872) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389300) (lf 6125057699778824273932) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 83418980840614172431630340) (lf 100066497314868) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 9150404811357684154414) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 945837291984273428) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 8707809035685718540300) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832607381) (lf 119857706909780) (lf 14832607381) (lf 14832607381)) (node (lf 12953559227) (lf 1080983764853276724) (lf 12953559227) (lf 12953559227)) (node (lf 7047258149) (lf 882810542942093372) (lf 7047258149) (lf 7047258149)) (node (lf 17248952545) (lf 7231889378995314442276) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 8707773023381373927466) (lf 4630618117)) (node (lf 1515685) (lf 1134986279256686608) (lf 1515685) (lf 1515685)) (node (lf 59928551710789) (lf 117653516222540) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194343) (lf 7231925392399170682888) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154255887) (lf 3408255) (lf 8707746011679214305340) (lf 3154255887)) (node (lf 63225475784723) (lf 8043645190834743672856) (lf 63225475784723) (lf 63225475784723)) (node (lf 7852433429) (lf 945830694914506760) (lf 7852433429) (lf 7852433429)) (node (lf 16712130803) (lf 7305676342096147333132) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642887) (lf 1008906383028650038) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023607) (lf 8265069182209072152622) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555767885) (lf 891802892548751396) (lf 53332555767885) (lf 53332555767885)) (node (lf 141304224522429) (lf 8560027921910960783380) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 778263) (lf 1080983770423492698) (lf 778263) (lf 778263)) (node (lf 96718788228421268288241696) (lf 9298023804341949300790) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15369543845) (lf 1044942872669577284) (lf 15369543845) (lf 15369543845)) (node (lf 3375377) (lf 7305739405685070168100) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 7305793456577180106802) (lf 2617319431)) (node (lf 58827831894059) (lf 9150593946049359642640) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339913230) (lf 963883575726997582) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194349) (lf 8560136001704948105224) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784712) (lf 1008895936393117712) (lf 8560181070686570725444) (lf 1224996691971784712)) (node (lf 31339638579237) (lf 963853888913047576) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 860288693293219852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 7453313345080875483148) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 720660063086346376) (lf 927847087293972544) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711622809) (lf 981884780365135924) (lf 16711622809) (lf 16711622809)) (node (lf 778319) (lf 882810541465698342) (lf 778319) (lf 778319)) (node (lf 909407) (lf 7231952420594004721684) (lf 909407) (lf 909407))) (node (node (lf 4362346521) (lf 7600743184681767469072) (lf 4362346521) (lf 4362346521)) (node (lf 1663171) (lf 8043645209526441345082) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1044950569250971730) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 7748515306650433257508) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9739988966106397196292) (lf 3539297) (lf 9003074055346641010738) (lf 9739988966106397196292)) (node (lf 4093943821) (lf 819738698689445912) (lf 4093943821) (lf 4093943821)) (node (lf 131956429406352) (lf 1117015860944044116) (lf 131956429406352) (lf 131956429406352)) (node (lf 7718199347) (lf 8560280116893024223240) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 1116982327987077144) (lf 9003074065242245660740) (lf 10403094675)) (node (lf 64325524299813) (lf 9150593950447406153752) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120868889) (lf 1062926485121916940) (lf 8120868889) (lf 8120868889)) (node (lf 8255135803) (lf 7748515293456293724172) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 5637767203) (lf 14698111115) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 5637767220) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 882810542271004722) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 8117477200926966628372) (lf 8658067577) (lf 8658067577))) (node (node (lf 303139) (lf 819734300642934800) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 963875879145537600) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 7305541231908302716936) (lf 7315742795) (lf 7315742795)) (node (lf 3309875) (lf 8707908128071660404772) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 7231970447087142141994) (lf 1204363)) (node (lf 15503581351) (lf 864770298393133072) (lf 15503581351) (lf 15503581351)) (node (lf 99739700883462732043010058) (lf 8855446067257749012544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1135039063399416036) (lf 7453223270889304653832) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624500363) (lf 3375481) (lf 8707809059874974351416) (lf 13624500363)) (node (lf 1433745) (lf 7084387477402337886232) (lf 1433745) (lf 1433745)) (node (lf 5704933397) (lf 738665112055087112) (lf 5704933397) (lf 5704933397)) (node (lf 112434676557187076642734132) (lf 6936714439023520940044) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10268876933) (lf 13086916660) (lf 10268876933) (lf 10268876933)) (node (lf 135801968418967) (lf 7600923345159537033262) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029675210) (lf 1044916484390510612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852565098911132447113276) (lf 9003001976861882023948) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990895282853200020) (lf 131954482479188) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 138551351550138) (lf 1135030259721961524) (lf 138551351550138) (lf 138551351550138)) (node (lf 7852564549) (lf 990895278490615868) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 8707628904894762926116) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9003001993354556440618) (lf 9463472261)) (node (lf 15637880997) (lf 963849490866536464) (lf 15637880997) (lf 15637880997)) (node (lf 59928551710733) (lf 136347495596108) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911055) (lf 8707664918298619166728) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 3539327) (lf 7748542341442337062972) (lf 9731956871)) (node (lf 92484965266054652776169490) (lf 9298023787849274884120) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327135043605) (lf 1062954524547579912) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 8707628891700623392780) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 864793393975787578) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279119897) (lf 1008901980485746734) (lf 66524279119897) (lf 66524279119897)) (node (lf 105181121531399715726983244) (lf 990896932388569124) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 139104127525053) (lf 8707628896098669903892) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319063) (lf 1117015865977405536) (lf 1319063) (lf 1319063)) (node (lf 141300197728441) (lf 9150512902146787754038) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 1098986069003329604) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 8560118002699601379364) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 8560172053591711318066) (lf 10134560903)) (node (lf 129205167022219) (lf 783709901536215064) (lf 129205167022219) (lf 129205167022219)) (node (lf 16040714439) (lf 1135020364117213262) (lf 16040714439) (lf 16040714439)) (node (lf 1974511) (lf 7453367386077380771848) (lf 1974511) (lf 1974511))) (node (node (lf 1187983) (lf 783715955561054232) (lf 8117477227315245695044) (lf 1187983)) (node (lf 33538661834773) (lf 1116976278525345816) (lf 33538661834773) (lf 33538661834773)) (node (lf 5839167513) (lf 882782499154460684) (lf 5839167513) (lf 5839167513)) (node (lf 141303956283577) (lf 8707691942095406694412) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 828750302635262088) (lf 963875884313002048) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 32439015923739) (lf 864793387331960884) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 1044940128051331110) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 9002839851673342902292) (lf 2105583) (lf 2105583))) (node (node (lf 6510092321) (lf 8264825971336519286800) (lf 6510092321) (lf 6510092321)) (node (lf 97926681115943859833552900) (lf 102260219150394) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584161893) (lf 1062970465587028060) (lf 7584161893) (lf 7584161893)) (node (lf 3309863) (lf 9002893903664964468772) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9731907717) (lf 3309923) (lf 8117414170323392626744) (lf 9731907717)) (node (lf 1351112876378849292) (lf 83568521281560) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 63228026200147) (lf 8265123247394833252438) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662515) (lf 9003074032256896827400) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 819750800632234030) (lf 8707809069770579001418) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 9298275989428408090648) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 991257) (lf 738671709124853780) (lf 991257) (lf 991257)) (node (lf 16980598971) (lf 9002893890470824935436) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832328853) (lf 119857706909772) (lf 14832328853) (lf 14832328853)) (node (lf 9224227823600260169882) (lf 131948912148532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 909824987639660594) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 9002956945263654748180) (lf 8658034801) (lf 8658034801))) (node (node (lf 1351843) (lf 79170474770448) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 1116998268757835840) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846266603) (lf 8707493781512778776584) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 8560136018197622521894) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 8117369126630537445418) (lf 155655)) (node (lf 10773348927598900822020) (lf 1134986279256490000) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 860231) (lf 9298086860234290741312) (lf 860231) (lf 860231)) (node (lf 16846250187) (lf 6789068426640514777096) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885787659) (lf 3375473) (lf 7453367412465659838520) (lf 2885787659)) (node (lf 11142112669538808283150) (lf 1116976278525083672) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020456222074355730) (lf 8855446081551400173658) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 7231790286609372577804) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 95668451049518) (lf 9003074068540780544074) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 981880382318608430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 860290892853379092) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846119099) (lf 7748542315054057996300) (lf 16846119099) (lf 16846119099))) (node (node (lf 12684894357) (lf 113260637093966) (lf 12684894357) (lf 12684894357)) (node (lf 4094124085) (lf 123151745450036) (lf 4094124085) (lf 4094124085)) (node (lf 1990851) (lf 882810542673657912) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 9003074038853966594068) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3162439) (lf 9002857878166480322602) (lf 1089541)) (node (lf 1368229) (lf 9150449830861283524624) (lf 1368229) (lf 1368229)) (node (lf 120410416439435) (lf 9298276011418640646208) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573168868) (lf 6789167505832317108232) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9887797105876965343236) (lf 3391869) (lf 9003056044246666379320) (lf 9887797105876965343236)) (node (lf 1974417) (lf 8855274908481676066840) (lf 1974417) (lf 1974417)) (node (lf 46734814781461) (lf 860290892048072712) (lf 46734814781461) (lf 46734814781461)) (node (lf 138555110105330) (lf 8560027917512914272268) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10268893331) (lf 136347495456820) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 9298023799943902789678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 860280998322323492) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 6567779561946705330196) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270359) (lf 1008923975214694486) (lf 270359) (lf 270359)) (node (lf 1581247) (lf 9150422830154240180278) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 909834889686761540) (lf 15638241477) (lf 15638241477)) (node (lf 3260675) (lf 7305712384087305895972) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3539279) (lf 8560118010396182773810) (lf 11074117765)) (node (lf 15637880969) (lf 1134986279256752144) (lf 15637880969) (lf 15637880969)) (node (lf 12249052438445024641036) (lf 1008926169741606988) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129856946281) (lf 8117396129536604045320) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 864780748316999696) (lf 8560235109484052758588) (lf 11745222791)) (node (lf 133603213631667) (lf 1008889885857775640) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 860277698176778252) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 7453286323483111211020) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84122774184073) (lf 981886984287633466) (lf 84122774184073) (lf 84122774184073)) (node (lf 136902151184567) (lf 9298167915131978907694) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 1062939679261450276) (lf 15101305051) (lf 15101305051)) (node (lf 9335178535360133824700) (lf 7305712375291212873748) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1564827) (lf 1135043458626453624) (lf 1564827) (lf 1564827)) (node (lf 9445602264933595545760) (lf 9150548930943806783542) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577798375) (lf 1062958370959122502) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 7453331372673524531236) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3293533) (lf 9002920932959310135346) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 7600842268271616311320) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16175079631) (lf 1080981565829988436) (lf 16175079631) (lf 16175079631)) (node (lf 1974509) (lf 7453376393276635529224) (lf 1974509) (lf 1974509))) (node (node (lf 1187977) (lf 89620398833688) (lf 8707809066472044118084) (lf 1187977)) (node (lf 33538930286629) (lf 9150548914451132366872) (lf 33538930286629) (lf 33538930286629)) (node (lf 712729) (lf 945860934504169484) (lf 712729) (lf 712729)) (node (lf 1153058410315284664) (lf 7748479264659274694668) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269907) (lf 1008913531800387648) (lf 1269907) (lf 1269907)) (node (lf 103916399648923) (lf 105558753935412) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564941984) (lf 882810541734133802) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056383) (lf 7453367392674450538516) (lf 2056383) (lf 2056383))) (node (node (lf 10805780625) (lf 7084333429808762830864) (lf 10805780625) (lf 10805780625)) (node (lf 125357547602052) (lf 1008908577555513402) (lf 125357547602052) (lf 125357547602052)) (node (lf 16712016103) (lf 1099008059235991647) (lf 16712016103) (lf 16712016103)) (node (lf 3408175) (lf 8560199067492894195748) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 7231952432688632627242) (lf 1138821)) (node (lf 30239724199943) (lf 9150404794865009737744) (lf 30239724199943) (lf 30239724199943)) (node (lf 565257) (lf 1080969471202066496) (lf 565257) (lf 565257)) (node (lf 1941613) (lf 9002677715489687502856) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3482023) (lf 8707746009480191049784) (lf 10403029131)) (node (lf 11745452175) (lf 7600878297068635340824) (lf 11745452175) (lf 11745452175)) (node (lf 981902380672499858) (lf 9298240000213807661152) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528305913909) (lf 8559955859918876213260) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182836929063844724740) (lf 1080959579020197934) (lf 8707908158857985982556) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 6863008546213539004462) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 909832138022010900) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 9002920912068589207564) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14832607393) (lf 1080977171206242382) (lf 14832607393) (lf 14832607393)) (node (lf 68723839311925) (lf 1008923970718318644) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315726437) (lf 1044940129259290680) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 6567806592340562624548) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 8707746001783609655338) (lf 4630585349)) (node (lf 1368201) (lf 981863889644388368) (lf 1368201) (lf 1368201)) (node (lf 1053955576127045770) (lf 1008919572671742028) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960527) (lf 8560054936911655288840) (lf 7449960527) (lf 7449960527))) (node (node (lf 1171471) (lf 3539325) (lf 7748515319844572790844) (lf 1171471)) (node (lf 30240126951443) (lf 7600923333064909127704) (lf 30240126951443) (lf 30240126951443)) (node (lf 6241820693) (lf 891787499385962504) (lf 6241820693) (lf 6241820693)) (node (lf 2023543) (lf 6789167508031340363788) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 837769590745808950) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813337) (lf 1080959575597350958) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398294605) (lf 860290893927120932) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304224719037) (lf 7305649324896429572116) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 221199) (lf 1135024766928781398) (lf 221199) (lf 221199)) (node (lf 1581121) (lf 8265006136212335362102) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 990899682979577924) (lf 15906676901) (lf 15906676901)) (node (lf 3211529) (lf 9002812838871671652388) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3277139) (lf 7453331380370105925682) (lf 13221798021)) (node (lf 3154468875) (lf 8855419019271705673744) (lf 3154468875) (lf 3154468875)) (node (lf 1695823) (lf 1135030259721961548) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 7231970428395444469768) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1187857) (lf 107212048072720) (lf 9003056046445689634876) (lf 1187857)) (node (lf 1089973376418857106) (lf 8265069170114444247064) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 999917328870719638) (lf 860280996711710732) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131065) (lf 6936804511016068513804) (lf 8121131065) (lf 8121131065))) (node (node (lf 101715631349909) (lf 1135009371618508858) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526425) (lf 864791188308672564) (lf 12953526425) (lf 12953526425)) (node (lf 794719) (lf 860285396503117862) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 8707664924895688933396) (lf 1056863) (lf 1056863))) (node (node (lf 8191210140627507527822) (lf 6862873421732043227152) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 680003) (lf 9298276005921082507318) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 1044946171204460618) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 9002857874867945439268) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1140924423) (lf 3473761) (lf 9003001997752602951730) (lf 1140924423)) (node (lf 4093992973) (lf 8855220865286147522584) (lf 4093992973) (lf 4093992973)) (node (lf 15034073232) (lf 1117012562409111636) (lf 15034073232) (lf 15034073232)) (node (lf 1990771) (lf 8560199052099731406856) (lf 1990771) (lf 1990771))) (node (node (lf 5570207763) (lf 963877532842246168) (lf 9003002007648207601732) (lf 5570207763)) (node (lf 64325255864357) (lf 9150566928849641881624) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510256153) (lf 1044940126306500620) (lf 6510256153) (lf 6510256153)) (node (lf 2056315) (lf 9002857861673805905932) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 1135012670153392192) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 1080969471201902644) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 1044940128319766570) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 9002893894868871446548) (lf 1958079) (lf 1958079))) (node (node (lf 15100813457) (lf 8264925050528321617936) (lf 15100813457) (lf 15100813457)) (node (lf 5839052807) (lf 9150666026733141884986) (lf 5839052807) (lf 5839052807)) (node (lf 16712081641) (lf 6789032397843495747592) (lf 16712081641) (lf 16712081641)) (node (lf 3522863) (lf 8560280132286187012132) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 8560118005998136262698) (lf 1138823)) (node (lf 10847144912192639614982) (lf 8264979093723850162192) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50033081294923) (lf 9150548936441364922432) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389501005) (lf 6936714436824497684488) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 3277173) (lf 8117477220718175928376) (lf 13624270987)) (node (lf 96218744414351) (lf 8855256894083166552088) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820755) (lf 630578720997998600) (lf 6241820755) (lf 6241820755)) (node (lf 112434676557187077582258228) (lf 6272631652368769122316) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10182981059645083369476) (lf 102265520603188) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669463) (lf 9297978763947629002798) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003542139035) (lf 990896931314827284) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658419772) (lf 9002956940865608237068) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14832607373) (lf 119859854393428) (lf 14832607373) (lf 14832607373)) (node (lf 139101174472891) (lf 1117012562409111604) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852630117) (lf 882808887433527356) (lf 7852630117) (lf 7852630117)) (node (lf 17248952513) (lf 7305676355290286866468) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 8117513241818613563434) (lf 2483200005)) (node (lf 1351817) (lf 8043708236831480463376) (lf 1351817) (lf 1351817)) (node (lf 42336231399437) (lf 119852807913548) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 7453286321284087955464) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 3441023) (lf 9002893916859104002108) (lf 5301739535)) (node (lf 32439284424723) (lf 8265006119719660945432) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045637) (lf 990866691188293640) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 7453250294686092181516) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429905047) (lf 1080963977066709046) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136281) (lf 9150512897748741242926) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057749) (lf 909832139095752740) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527069) (lf 8707601874500905631764) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778255) (lf 1117012567442522202) (lf 778255) (lf 778255)) (node (lf 11806492703664705601568) (lf 100061195894838) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9003074085041038983332) (lf 1062957277017636932) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408145) (lf 7453313358275015016484) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3342681) (lf 7453367409167124955186) (lf 4764803079)) (node (lf 102816082649227) (lf 9298167898639304491024) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893198023) (lf 981897974504915022) (lf 13893198023) (lf 13893198023)) (node (lf 16175194349) (lf 8707709954294892953608) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971768328) (lf 1080953530431176720) (lf 8707755023276515573828) (lf 1224996691971768328)) (node (lf 31339638579221) (lf 981868287690965016) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510272597) (lf 828739303625916428) (lf 6510272597) (lf 6510272597)) (node (lf 136905775554745) (lf 7748461250260765179916) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 828750302635278484) (lf 927848738507571264) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1116998273120780440) (lf 1008906378532012084) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1843423) (lf 882796792805621798) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 7748461254658811691028) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6509830169) (lf 684626313834856464) (lf 6509830169) (lf 6509830169)) (node (lf 1728707) (lf 8265006138411358617658) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 1062964968028889170) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 8117450188125295378468) (lf 3162407) (lf 3162407)))) (node (node (node (lf 84122371432583) (lf 3162467) (lf 7231970454783723536440) (lf 84122371432583)) (node (lf 7315365925) (lf 837753097467363352) (lf 7315365925) (lf 7315365925)) (node (lf 16107962512) (lf 1135030259721961556) (lf 16107962512) (lf 16107962512)) (node (lf 16577896691) (lf 8707854069482969071624) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 1116999920173121560) (lf 8707773038774536716358) (lf 12013707411)) (node (lf 64325524299797) (lf 9298167903037351002136) (lf 64325524299797) (lf 64325524299797)) (node (lf 991329) (lf 1098983321835044876) (lf 991329) (lf 991329)) (node (lf 16980599027) (lf 8117450174931155845132) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 10939433036) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 117653516156980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 882803389875388466) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 8707773011286746021908) (lf 8658067569) (lf 8658067569))) (node (node (lf 319523) (lf 837748699420852240) (lf 319523) (lf 319523)) (node (lf 1035945575865442498) (lf 981890277923455040) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742763) (lf 7453115184498247565320) (lf 7315742763) (lf 7315742763)) (node (lf 3375413) (lf 9003056033251550101540) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335435) (lf 3227973) (lf 7453331375972059414570) (lf 1335435)) (node (lf 12282290311) (lf 7600923328666862616592) (lf 12282290311) (lf 12282290311)) (node (lf 99740291179273090748661770) (lf 9150593972437638709312) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135039063399416036) (lf 8560027915313891016712) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 9002956965054864048184) (lf 7453250302387237781643)) (node (lf 1974447) (lf 837753098675372056) (lf 1974447) (lf 1974447)) (node (lf 51132995625029) (lf 860278797419986952) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028083) (lf 7231862344203410636812) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83572884127876) (lf 119857706909748) (lf 83572884127876) (lf 83572884127876)) (node (lf 135801968320663) (lf 864786791604420654) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191345281055680184474) (lf 1062954525352886292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792886373586534460) (lf 8707908114877520871436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990895282853200012) (lf 136352529055828) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 532543) (lf 1117024657037197364) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 1044940129527726140) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 9002776810074652622884) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3539277) (lf 8707908131370195288106) (lf 10000343173)) (node (lf 15637717129) (lf 981863889644453904) (lf 15637717129) (lf 15637717129)) (node (lf 59929625468997) (lf 138546787287116) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911023) (lf 9002812823478508863496) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 783715955024183312) (lf 8117477222917199183932) (lf 11745239183)) (node (lf 92487031319406406334308386) (lf 927825091357147160) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1761367) (lf 1062924286098661384) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 9002776796880513089548) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677893641) (lf 878307492936286266) (lf 1677893641) (lf 1677893641)) (node (lf 66524816023577) (lf 1080959575597416494) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839366271999406669900) (lf 990882084351082532) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 9445872513900345131228) (lf 9002776801278559600660) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319055) (lf 1135030262339436640) (lf 1319055) (lf 1319055)) (node (lf 12953559201) (lf 981884780365381686) (lf 12953559201) (lf 12953559201)) (node (lf 7449927751) (lf 945864779774967878) (lf 7449927751) (lf 7449927751)) (node (lf 3522833) (lf 8707691955289546227748) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 8707746006181656166450) (lf 13355786375)) (node (lf 837765199679471754) (lf 6715398552731947221016) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893165199) (lf 9150593980134220103758) (lf 13893165199) (lf 13893165199)) (node (lf 16175177961) (lf 8117450172732132589576) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 89620398637080) (lf 8560199085085080240196) (lf 9731940489)) (node (lf 64325524299827) (lf 1134990677303263256) (lf 64325524299827) (lf 64325524299827)) (node (lf 794711) (lf 891817738975625228) (lf 794711) (lf 794711)) (node (lf 136905641238713) (lf 9002839847275296391180) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269787) (lf 963877535526600768) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 102260219002932) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843297) (lf 1062954526560845862) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 7231970434992514236436) (lf 2105567) (lf 2105567))) (node (node (lf 1319065) (lf 8855121781696298680336) (lf 1319065) (lf 1319065)) (node (lf 15302435010) (lf 1008908577555447866) (lf 15302435010) (lf 15302435010)) (node (lf 8121098345) (lf 1062977068226936936) (lf 8121098345) (lf 8121098345)) (node (lf 3326247) (lf 8560181053094384680996) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10268778629) (lf 3342691) (lf 8560136028093227171896) (lf 10268778629)) (node (lf 1351139265865924644) (lf 963853888912785432) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 50033483997203) (lf 9150566962934502342742) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880275) (lf 6051198665889813790732) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 837765199141748782) (lf 9002956974950468698186) (lf 12013756563)) (node (lf 1499191) (lf 819750793317351470) (lf 1499191) (lf 1499191)) (node (lf 12691900407449786155032) (lf 860278798225293332) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16846315739) (lf 7453376395475658784780) (lf 16846315739) (lf 16846315739))) (node (node (lf 12684845197) (lf 123156241842252) (lf 12684845197) (lf 12684845197)) (node (lf 1548349) (lf 136347495530548) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 1044940128856637490) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 8707854076080038838292) (lf 8658034753) (lf 8658034753))) (node (node (lf 1368227) (lf 981863889644191760) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 1135012667535753280) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 9002641686692668473352) (lf 15906726091) (lf 15906726091)) (node (lf 3473719) (lf 8707709970787567370278) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155659) (lf 3440955) (lf 8707664936990316838954) (lf 155659)) (node (lf 15369281669) (lf 7084369458605781860368) (lf 15369281669) (lf 15369281669)) (node (lf 581641) (lf 963875879145603136) (lf 581641) (lf 581641)) (node (lf 16846250155) (lf 6936642379230459625480) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033271307) (lf 3408241) (lf 7748515317645549535288) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 1134990677303001112) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410953375891) (lf 9150593986731289870426) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 7453151215494289850380) (lf 2007157) (lf 2007157))) (node (node (lf 29138736029715) (lf 963865988708352046) (lf 9003002015344788996178) (lf 29138736029715)) (node (lf 93696104730989123407757334) (lf 1008901980485484590) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 882810540257738772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 8117477196528920117260) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14832378005) (lf 113262784577614) (lf 14832378005) (lf 14832378005)) (node (lf 68723570860085) (lf 131948912214068) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 882806688410271800) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 6272640672762163413028) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3211591) (lf 7305793452179133595690) (lf 872488965)) (node (lf 11208532105) (lf 9298023783451228373008) (lf 11208532105) (lf 11208532105)) (node (lf 129206509461643) (lf 113255335444556) (lf 129206509461643) (lf 129206509461643)) (node (lf 1957999) (lf 6936741458422261956616) (lf 1957999) (lf 1957999))) (node (node (lf 9731940491) (lf 3416479) (lf 9003074058645175894072) (lf 9731940491)) (node (lf 131954281660560) (lf 9150422813661565763608) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135158293) (lf 882810539452432392) (lf 64327135158293) (lf 64327135158293)) (node (lf 136355885498596) (lf 8707601870102859120652) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10268893319) (lf 138549404860468) (lf 10268893319) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 927837185985052718) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817045) (lf 765702102982148132) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067180221) (lf 6789140490831622602772) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270351) (lf 1008923977362178134) (lf 270351) (lf 270351)) (node (lf 1564859) (lf 864791189114060854) (lf 1564859) (lf 1564859)) (node (lf 15638241445) (lf 909834883244310596) (lf 15638241445) (lf 15638241445)) (node (lf 3285391) (lf 7453286336677250744356) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3162451) (lf 8707691962986127622194) (lf 13221601413)) (node (lf 1044936279761125512) (lf 8265105194513416765456) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12249124496039062568972) (lf 1135026961187029068) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577380161132323242088) (lf 8560117987306438590472) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706439) (lf 89619861962768) (lf 8560280145480326545468) (lf 13892706439)) (node (lf 837769598262853778) (lf 1080947480969445400) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116164759) (lf 738667311078342668) (lf 135804116164759) (lf 135804116164759)) (node (lf 2039929) (lf 8560090967907697573900) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462613) (lf 1008908582051905594) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 9150666020136072118318) (lf 12416639129) (lf 12416639129)) (node (lf 16980353243) (lf 1098983323445657636) (lf 16980353243) (lf 16980353243)) (node (lf 9445872510601273245884) (lf 7453286327881157722132) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1826971) (lf 6420151563962208682000) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 9150593966940080570422) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 945866978798223434) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 8117414159328276348964) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 8560235103986494619698) (lf 13356032135)) (node (lf 4093992997) (lf 783709903683698712) (lf 4093992997) (lf 4093992997)) (node (lf 15101190289) (lf 1117010363385823316) (lf 15101190289) (lf 15101190289)) (node (lf 17248952553) (lf 7748524298456525225992) (lf 17248952553) (lf 17248952553))) (node (node (lf 1319057) (lf 107212584878104) (lf 9002956971651933814852) (lf 1319057)) (node (lf 33538930286613) (lf 9298122867041077215256) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120885273) (lf 945832893937762316) (lf 8120885273) (lf 8120885273)) (node (lf 1121531563521933496) (lf 8117414146134136815628) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269899) (lf 1080969474624847936) (lf 1269899) (lf 1269899)) (node (lf 138001394393267) (lf 963875879145439284) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 882798991828877354) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 7748515297854340235284) (lf 2023663) (lf 2023663))) (node (node (lf 12953329817) (lf 783705505100316688) (lf 12953329817) (lf 12953329817)) (node (lf 1630279) (lf 1080966172667183162) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 5460866824533992112136) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440943) (lf 8707773020082839044132) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 7453313361573549899818) (lf 1204357)) (node (lf 56628540203047) (lf 9297978747454954586128) (lf 56628540203047) (lf 56628540203047)) (node (lf 7046995977) (lf 1116998268757901376) (lf 7046995977) (lf 7046995977)) (node (lf 68727060930637) (lf 6272631650169745866760) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476770955) (lf 3506545) (lf 9002893914660080746552) (lf 11476770955)) (node (lf 16040452267) (lf 819738700702728216) (lf 16040452267) (lf 16040452267)) (node (lf 1089988771729391762) (lf 9298276029010826690656) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329169461) (lf 8707529812508821061644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981044251920580612) (lf 1116988376039227438) (lf 9003074078436385194076) (lf 10182981044251920580612)) (node (lf 135802102669491) (lf 7084369475098456277038) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439131) (lf 909808494965243924) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 8117513225325939146764) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12684796045) (lf 1080977173353726030) (lf 12684796045) (lf 12684796045)) (node (lf 8389140541) (lf 1117010363385823284) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 1062950674377728056) (lf 7852597349) (lf 7852597349)) (node (lf 17249018081) (lf 6789167521225479897124) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 8560181056392919564330) (lf 1409392645)) (node (lf 1908903) (lf 1008885487811264528) (lf 1908903) (lf 1908903)) (node (lf 1053962173196812426) (lf 1080977167783411788) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 8707628889501600137224) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973579) (lf 3359103) (lf 8117450201319434911804) (lf 1140973579)) (node (lf 63225610018867) (lf 864774696976515096) (lf 63225610018867) (lf 63225610018867)) (node (lf 7852433477) (lf 909801897895477256) (lf 7852433477) (lf 7852433477)) (node (lf 8121147447) (lf 6936741460621285212172) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 864791194952532022) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136309) (lf 1116988373153185838) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605909) (lf 882810541331480612) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653533) (lf 7748371182666264117268) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 778267) (lf 1008926169741606947) (lf 778267) (lf 778267)) (node (lf 11806208975238779568160) (lf 8855301946572114755638) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 990899676537126980) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 6936804524210208047140) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3342675) (lf 8560136024794692288562) (lf 7231862348606289805445)) (node (lf 7181033515) (lf 9150566924451595370512) (lf 7181033515) (lf 7181033515)) (node (lf 12322848423038629232654) (lf 1117024657037197388) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200706664) (lf 7305757404690416893960) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224988445433233416) (lf 981874338628845584) (lf 9003074060844199149628) (lf 1224988445433233416)) (node (lf 8929061901273685835922) (lf 8855364980474223640600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951382) (lf 765688908842614796) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121032761) (lf 7231952416195958210572) (lf 8121032761) (lf 8121032761))) (node (node (lf 101715094446217) (lf 105564055633984) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711688377) (lf 100060658843700) (lf 16711688377) (lf 16711688377)) (node (lf 778331) (lf 860288695038050342) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 9002812830075578630164) (lf 1007727) (lf 1007727))) (node (node (lf 1318945) (lf 7084234350616960499728) (lf 1318945) (lf 1318945)) (node (lf 1614019) (lf 864793388137316410) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 1062960569982378058) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 7305793448880598712356) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1140924421) (lf 3490145) (lf 8707908135768241799218) (lf 1140924421)) (node (lf 7315365931) (lf 9150368770466037219352) (lf 7315365931) (lf 7315365931)) (node (lf 16107815056) (lf 1135026961187029076) (lf 16107815056) (lf 16107815056)) (node (lf 7852679251) (lf 8707773004689676255240) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570453523) (lf 1008895936929988632) (lf 8707908145663846449220) (lf 5570453523)) (node (lf 64325255864341) (lf 9298140881439586730008) (lf 64325255864341) (lf 64325255864341)) (node (lf 991317) (lf 1044912086343999500) (lf 991317) (lf 991317)) (node (lf 8389615707) (lf 7305793435686459179020) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 1135014321366990912) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109995) (lf 1116998268757737524) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 1098971775352168490) (lf 1925349) (lf 1925349)) (node (lf 1827007) (lf 9002902902068126203924) (lf 1827007) (lf 1827007))) (node (node (lf 15101075617) (lf 9150368766067990708240) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821735768159698950) (lf 9298276008120105762874) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465828) (lf 6936606350433440595976) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162419) (lf 8707854084876131860516) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 8707691958588081111082) (lf 1204359)) (node (lf 12282355879) (lf 9150422809263519252496) (lf 12282355879) (lf 12282355879)) (node (lf 58829979623499) (lf 8265123235300205346880) (lf 58829979623499) (lf 58829979623499)) (node (lf 139104396091627) (lf 7231862342004387381256) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476885643) (lf 3309941) (lf 8707773031077955321912) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 9150404799263056248856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933445) (lf 666607518017028104) (lf 5704933445) (lf 5704933445)) (node (lf 112434528969722038816768052) (lf 6567779557548658819084) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10182981059645284720644) (lf 105564055535668) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 100617327796375) (lf 7084387489496965791790) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 990873288258060308) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 8560280119092047478796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 846764701211852940) (lf 123158389325908) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 16980091067) (lf 1080987063388209204) (lf 16980091067) (lf 16980091067)) (node (lf 7315693637) (lf 891816086688284732) (lf 7315693637) (lf 7315693637)) (node (lf 17248821441) (lf 8117333094534983532580) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 8707809052178392956970) (lf 4630683653)) (node (lf 1908901) (lf 8265069165716397735952) (lf 1908901) (lf 1908901)) (node (lf 59929625469003) (lf 123151745450060) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943823) (lf 7748434226463977652232) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 3473791) (lf 7453376421863937851452) (lf 5301985295)) (node (lf 63225878470707) (lf 8855301930079440338968) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995510293) (lf 1044940126038065160) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 8117333081340843999244) (lf 16712130775) (lf 16712130775))) (node (node (lf 7896026202252887867526) (lf 1116992774085738550) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 963865983540953134) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725987057741) (lf 909817291058266148) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104664527037) (lf 9002749779680795328532) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86441664369572614215221262) (lf 1135026963804553306) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 1008906378532192310) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 1062957271447494724) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 7748461263454904713252) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 7748515314347014651954) (lf 4765048839)) (node (lf 129205167055019) (lf 9150666003643397701648) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714443) (lf 1008919572671791182) (lf 16040714443) (lf 16040714443)) (node (lf 16175194345) (lf 9002857859474782650376) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956877) (lf 1116982327450206224) (lf 9002902928456405270596) (lf 9731956877)) (node (lf 64325255864371) (lf 1008889885857841176) (lf 64325255864371) (lf 64325255864371)) (node (lf 712789) (lf 860290892316508172) (lf 712789) (lf 712789)) (node (lf 136905775456441) (lf 8117396131735627300876) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 828746454143238280) (lf 105564055699520) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1531963) (lf 1080963973643681844) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 891817740720455718) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 8560117993903508357140) (lf 2105595) (lf 2105595))) (node (node (lf 4362346513) (lf 7895891089861657165840) (lf 4362346513) (lf 4362346513)) (node (lf 1613893) (lf 9150449853951027707962) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1098993770618060882) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 8560172045895129923620) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9731907719) (lf 3195235) (lf 7453331383668640809016) (lf 9731907719)) (node (lf 7315169293) (lf 864774695634239512) (lf 7315169293) (lf 7315169293)) (node (lf 1728595) (lf 1117024657037197396) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 8707908112678497615880) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 1134996726496591896) (lf 8560235114981610897478) (lf 14161191059)) (node (lf 64324987297813) (lf 9150666008041444212760) (lf 64324987297813) (lf 64324987297813)) (node (lf 794649) (lf 1098955282677751820) (lf 794649) (lf 794649)) (node (lf 16980599019) (lf 8560172032700990390284) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403094669) (lf 13086916684) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150620029082) (lf 119852807847988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 1004410480989077554) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 8117513229723985657876) (lf 8658067553) (lf 8658067553))) (node (node (lf 352291) (lf 864770297587728400) (lf 352291) (lf 352291)) (node (lf 963883583311200390) (lf 1008911876090331200) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181262891) (lf 8117197971152999383048) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 9003074047650059616292) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597579) (lf 3260741) (lf 8117414162626811232298) (lf 1597579)) (node (lf 15503646887) (lf 8043645186436697161744) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233316286277107722) (lf 9298167925027583557696) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 131957302051044) (lf 8707601867903835865096) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1155085) (lf 3187075) (lf 8707854095871248138296) (lf 1155085)) (node (lf 12953444497) (lf 837753099212242968) (lf 12953444497) (lf 12953444497)) (node (lf 64327672045651) (lf 860280996443275272) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028069) (lf 7305649320498383061004) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237015) (lf 123156241842228) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8043645202929371578414) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 1062930883168428052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245805) (lf 9003056020057410568204) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 990895282450497676) (lf 138549404860500) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 516155) (lf 1135039055815114804) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 1098983325056270396) (lf 6778560549) (lf 6778560549)) (node (lf 3195139) (lf 6789203550022498926628) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 9003074050948594499626) (lf 11074084997)) (node (lf 1515657) (lf 1008885487811330064) (lf 1515657) (lf 1515657)) (node (lf 51132458639373) (lf 981902372551442508) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040714415) (lf 6936804508817045258248) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 89619861766160) (lf 8560199080687033729084) (lf 13892722831)) (node (lf 92487031301390908245950482) (lf 83568521478168) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839151175) (lf 1098953083654496264) (lf 5839151175) (lf 5839151175)) (node (lf 16577781975) (lf 6789203536828359393292) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410069) (lf 102265520750650) (lf 3825410069) (lf 3825410069)) (node (lf 11511308769138242387992) (lf 1116988373153251374) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 12839492374438441861204) (lf 1044940127917113380) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131196) (lf 6789203541226405904404) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564833) (lf 1117024659922944112) (lf 1564833) (lf 1564833)) (node (lf 17248559293) (lf 1008906378532257846) (lf 17248559293) (lf 17248559293)) (node (lf 7449927719) (lf 990900776048754758) (lf 7449927719) (lf 7449927719)) (node (lf 3178773) (lf 9002839860469435924516) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3178845) (lf 9002893911361545863218) (lf 11208351879)) (node (lf 1053944579064422562) (lf 6862972505321892069400) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040714383) (lf 9150666037728258162766) (lf 16040714383) (lf 16040714383)) (node (lf 16175177961) (lf 8560172030501967134728) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 837759151089598488) (lf 8707773037675025088580) (lf 9731940489)) (node (lf 29140480991253) (lf 8043744270026546003992) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967255) (lf 891789698409218060) (lf 8120967255) (lf 8120967255)) (node (lf 141303956185273) (lf 7231970430594467725324) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107127827) (lf 981890282822516800) (lf 6107127827) (lf 6107127827)) (node (lf 94905178124558541550665754) (lf 1116994970222805044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695200) (lf 1098983323579875366) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 8560136008302017871892) (lf 2105535) (lf 2105535))) (node (node (lf 1319057) (lf 9150269686876188377104) (lf 1319057) (lf 1319057)) (node (lf 13222035588) (lf 1135009369000869946) (lf 13222035588) (lf 13222035588)) (node (lf 13282196226605860044900) (lf 1062977062656868447) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391789) (lf 8707755005684329529380) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10268844169) (lf 3178857) (lf 8707709980683172020280) (lf 10268844169)) (node (lf 1351139265865924620) (lf 981868287690702872) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 102158438020456222141603906) (lf 8855446079352376918102) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 6272559594774731063308) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 864786796906020910) (lf 8560280153176907939914) (lf 14161240211)) (node (lf 31339772796967) (lf 864786790262145070) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 860280997248581652) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 7748524300655548481548) (lf 16846315707) (lf 16846315707))) (node (node (lf 14832328845) (lf 131952334995532) (lf 14832328845) (lf 14832328845)) (node (lf 35738222026805) (lf 138546787221556) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990891) (lf 1044932977064927282) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 9003001981259928535060) (lf 8657969249) (lf 8657969249))) (node (node (lf 1400995) (lf 1008885487811067920) (lf 1400995) (lf 1400995)) (node (lf 581701) (lf 927847081992372288) (lf 581701) (lf 581701)) (node (lf 15906726059) (lf 6051198663690790535176) (lf 15906726059) (lf 15906726059)) (node (lf 3522871) (lf 9003074048749571244070) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 9002812842170206535722) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 8043600150440423374864) (lf 125355399856260) (lf 125355399856260)) (node (lf 7047012361) (lf 981890277923520576) (lf 7047012361) (lf 7047012361)) (node (lf 15772246187) (lf 7231790284410349322248) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 3441009) (lf 8117450199120411656248) (lf 5033517067)) (node (lf 11142328850567594819598) (lf 7084369463003828371480) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361344659) (lf 9298167939321234718810) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867093) (lf 7748299120674179547148) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29138736029701) (lf 981880387217866798) (lf 8707908153360427843666) (lf 29138736029701)) (node (lf 93696104730988573316399126) (lf 1116988373152989230) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357895706) (lf 882786897200971796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 8560199054298754662412) (lf 2072701) (lf 2072701))) (node (node (lf 12684894349) (lf 963883583041880142) (lf 12684894349) (lf 12684894349)) (node (lf 8389107771) (lf 136347495596084) (lf 8389107771) (lf 8389107771)) (node (lf 8929278100447367282850) (lf 909828286174543928) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050849) (lf 6936723459416915230756) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 8117450191423830261802) (lf 1409359877)) (node (lf 15637733541) (lf 927820693310636048) (lf 15637733541) (lf 15637733541)) (node (lf 1053962173398212802) (lf 963883575726948428) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 7231889363602151653384) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940485) (lf 3473789) (lf 7305793462074738245692) (lf 9731940485)) (node (lf 1466419) (lf 9297996766251510611992) (lf 1466419) (lf 1466419)) (node (lf 6241820741) (lf 882780300131205128) (lf 6241820741) (lf 6241820741)) (node (lf 138554908754148) (lf 9002749775282748817420) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12282175639) (lf 138551552344116) (lf 12282175639) (lf 12282175639)) (node (lf 1515577) (lf 95663149383726) (lf 1515577) (lf 1515577)) (node (lf 53332555817037) (lf 860285396368900132) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067049149) (lf 6936714443421567451156) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 778273) (lf 1080981571400237142) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 7600923349557583544374) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 945863686705791044) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 8560090981101837107236) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3195219) (lf 9002839868166017318962) (lf 11074183301)) (node (lf 1400875) (lf 9150548910053085855760) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153036) (lf 1080987063388209228) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657386792662171752) (lf 8707691939896383438856) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892968591) (lf 927831143100301328) (lf 8707854098070271393852) (lf 13892968591)) (node (lf 1089973376620322978) (lf 1116976278525280280) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804116066455) (lf 860278797688422412) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131113) (lf 8707664920497642422284) (lf 8121131113) (lf 8121131113))) (node (node (lf 101715094462601) (lf 1080966176089964602) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622839) (lf 9298276001523035996206) (lf 16711622839) (lf 16711622839)) (node (lf 16980386013) (lf 1098968476817285156) (lf 16980386013) (lf 16980386013)) (node (lf 1056891) (lf 7748434233061047418900) (lf 1056891) (lf 1056891))) (node (node (lf 1237135) (lf 684626311687372816) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 9298167919530025418806) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 990902975072010314) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 8560136017098110894116) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 9002956961756329164850) (lf 7305658333200028598407)) (node (lf 2885984269) (lf 8043564126041450856472) (lf 2885984269) (lf 2885984269)) (node (lf 16175079569) (lf 1008926169741606996) (lf 16175079569) (lf 16175079569)) (node (lf 1974505) (lf 8560181037701221892104) (lf 1974505) (lf 1974505))) (node (node (lf 1204243) (lf 107212584943640) (lf 8560280149878373056580) (lf 1204243)) (node (lf 64325524332597) (lf 8265123213309972791320) (lf 64325524332597) (lf 64325524332597)) (node (lf 794709) (lf 990896930777956364) (lf 794709) (lf 794709)) (node (lf 1153058410315186360) (lf 8560136003903971360780) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1532059) (lf 1080971125838446656) (lf 1532059) (lf 1532059)) (node (lf 103916399583387) (lf 981890277923356724) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 891806191083634730) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 8117450179329202356244) (lf 2023615) (lf 2023615))) (node (node (lf 15100813465) (lf 783705505637187600) (lf 15100813465) (lf 15100813465)) (node (lf 5839118407) (lf 1135009369000935482) (lf 5839118407) (lf 5839118407)) (node (lf 16175145189) (lf 6051162634893771505672) (lf 16175145189) (lf 16175145189)) (node (lf 3457327) (lf 8117513238520078680100) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 7748461266753439596586) (lf 1335429)) (node (lf 10846928735012479320070) (lf 837748701165731856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 860169) (lf 1135012667535818816) (lf 860169) (lf 860169)) (node (lf 8389533805) (lf 6567779555349635563528) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624254603) (lf 3539313) (lf 8560181064089500958776) (lf 13624254603)) (node (lf 11745419407) (lf 7896026202248525037592) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970752647314) (lf 9298276037806919712880) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582389332) (lf 9002677717688710758412) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981059645284720658) (lf 1135002774548742190) (lf 9003074085033454960744) (lf 10182981059645284720658)) (node (lf 101717107859607) (lf 819750795330633774) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 945860935041040404) (lf 138003542139083) (lf 138003542139083)) (node (lf 68726792364093) (lf 8560235083095773691916) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14832279693) (lf 117660831105108) (lf 14832279693) (lf 14832279693)) (node (lf 8389107765) (lf 1008926169741606964) (lf 8389107765) (lf 8389107765)) (node (lf 7047258181) (lf 1098983324787834936) (lf 7047258181) (lf 7047258181)) (node (lf 17249018049) (lf 6936741473815424745508) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483134469) (lf 3260747) (lf 8707755008982864412714) (lf 2483134469)) (node (lf 15637733513) (lf 1116971880478769168) (lf 15637733513) (lf 15637733513)) (node (lf 51132458688581) (lf 1117005965339246668) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194347) (lf 6789203534629336137736) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973575) (lf 3383707) (lf 8560172059089269456956) (lf 1140973575)) (node (lf 32439150206995) (lf 7896071238244798824472) (lf 32439150206995) (lf 32439150206995)) (node (lf 5704818709) (lf 945860934235734024) (lf 5704818709) (lf 5704818709)) (node (lf 7986667575) (lf 7231889365801174908940) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 981884785264377910) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558553) (lf 927837186387722286) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605901) (lf 882795693293994020) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224653501) (lf 8117306064141126238228) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 188431) (lf 1008926174237950042) (lf 188431) (lf 188431)) (node (lf 11806492703664705601592) (lf 9150449851752004452406) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547813) (lf 1044942878508122180) (lf 16443547813) (lf 16443547813)) (node (lf 3326221) (lf 7231952429390097743908) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3424599) (lf 9002857882564526833714) (lf 1105927)) (node (lf 32438747488267) (lf 9298140877041540218896) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322920488879339945998) (lf 1135043453861691468) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507192107241) (lf 7453331357280361742344) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224996691971784716) (lf 981891930814890000) (lf 7453376426261984362564) (lf 1224996691971784716)) (node (lf 33538930286643) (lf 9150512885654113337368) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568553853078) (lf 860285394758287372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943288) (lf 7305739392490930634764) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6789122479188201341064) (lf 107215269232704) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136902151184537) (lf 100061195714612) (lf 136902151184537) (lf 136902151184537)) (node (lf 778327) (lf 860290894061338662) (lf 778327) (lf 778327)) (node (lf 974959) (lf 6936804515414115024916) (lf 974959) (lf 974959))) (node (node (lf 2214797329) (lf 684626313297985552) (lf 2214797329) (lf 2214797329)) (node (lf 1630403) (lf 864793388674187322) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 1044950575089516626) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 7453367401470543560740) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1677860873) (lf 3514795) (lf 9003056040948131495986) (lf 1677860873)) (node (lf 7315218445) (lf 9297942723055982067736) (lf 7315218445) (lf 7315218445)) (node (lf 131956429406352) (lf 1080987063388209236) (lf 131956429406352) (lf 131956429406352)) (node (lf 7852679219) (lf 8560235080896750436360) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 1008913529116033048) (lf 9003056050843736145988) (lf 10134659219)) (node (lf 33538661720085) (lf 8855446045267516456984) (lf 33538661720085) (lf 33538661720085)) (node (lf 696345) (lf 1062954524816015372) (lf 696345) (lf 696345)) (node (lf 8389615675) (lf 7453367388276404027404) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 113260637044812) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109979) (lf 1135012667535654964) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 860290894866645042) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 7748542319452104507412) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1335331) (lf 9297942718657935556624) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 105558754033728) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 7231754255613330292744) (lf 1925227) (lf 1925227)) (node (lf 3277107) (lf 9003001990056021557284) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 9002839863767970807850) (lf 1335431)) (node (lf 11745419399) (lf 9297996761853464100880) (lf 11745419399) (lf 11745419399)) (node (lf 99740291233317385855918146) (lf 9298140903429819285568) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 139104396091621) (lf 7305649318299359805448) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624369291) (lf 3252619) (lf 8117513249515194957880) (lf 13624369291)) (node (lf 1581231) (lf 9297978751853001097240) (lf 1581231) (lf 1581231)) (node (lf 7852433491) (lf 860277697908342792) (lf 7852433491) (lf 7852433491)) (node (lf 112434676543674628493180980) (lf 6789140486433576091660) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10268876947) (lf 10939367476) (lf 10268876947) (lf 10268876947)) (node (lf 135801968418983) (lf 837765193840148526) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 1044940126843371540) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 8707854071681992327180) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990879889287708812) (lf 131952334995540) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 16980123837) (lf 1117015860944044084) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 909830485197799484) (lf 7315693605) (lf 7315693605)) (node (lf 9482761497348356702400) (lf 8560054952304818077732) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 8707854088174666743850) (lf 4630814725)) (node (lf 12416491657) (lf 9298086833846011674640) (lf 12416491657) (lf 12416491657)) (node (lf 51132458688525) (lf 131948912214092) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943791) (lf 8117369107938839773192) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 3506559) (lf 8560181066288524214332) (lf 9731956875)) (node (lf 63225878437907) (lf 9150449835259330035736) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327672045589) (lf 1044909887320743944) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 8560054939110678544396) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 1135007172595253302) (lf 1253401) (lf 1253401)) (node (lf 66524816023605) (lf 981880382318870574) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556749) (lf 945860936114782244) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104664395965) (lf 6789167512429386874900) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319067) (lf 1080987066810892384) (lf 1319067) (lf 1319067)) (node (lf 12953559225) (lf 1116992771199696950) (lf 12953559225) (lf 12953559225)) (node (lf 7047274567) (lf 1098986074036666436) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 8117396144929766834212) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 8117450195821876772914) (lf 9597689991)) (node (lf 129204361715851) (lf 9298275985030361579536) (lf 129204361715851) (lf 129204361715851)) (node (lf 13893197967) (lf 1080977167783460942) (lf 13893197967) (lf 13893197967)) (node (lf 16175194345) (lf 7305793433487435923464) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956873) (lf 1134996725959720976) (lf 7748542345840383574084) (lf 9731956873)) (node (lf 33538661834789) (lf 1080947480969510936) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120885333) (lf 882810539720867852) (lf 8120885333) (lf 8120885333)) (node (lf 141303956283625) (lf 8560117989505461846028) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 828750302635278472) (lf 107215269298240) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064487979) (lf 1116992771199516724) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 945860936248999974) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 8707691946493453205524) (lf 2105591) (lf 2105591))) (node (node (lf 6509830161) (lf 8043465042451602014224) (lf 6509830161) (lf 6509830161)) (node (lf 5704884293) (lf 9298023806540972556346) (lf 5704884293) (lf 5704884293)) (node (lf 7584161895) (lf 1044956066809110620) (lf 7584161895) (lf 7584161895)) (node (lf 3260711) (lf 8707745998485074772004) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10268778631) (lf 3260771) (lf 7748479288848530505784) (lf 10268778631)) (node (lf 7315365901) (lf 83567984410648) (lf 7315365901) (lf 7315365901)) (node (lf 50033618231379) (lf 1135039055815114836) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 9003056017858387312648) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 95668450787374) (lf 8707908146763358076998) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 9298239960631389061144) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967193) (lf 860277698713649172) (lf 8120967193) (lf 8120967193)) (node (lf 16980599003) (lf 8707745985290935238668) (lf 16980599003) (lf 16980599003))) (node (node (lf 12684845205) (lf 117660831105100) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150619963546) (lf 123151745384500) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 909832140035276850) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 8707809040083765051412) (lf 8658067521) (lf 8658067521))) (node (node (lf 417827) (lf 79169937899536) (lf 417827) (lf 417827)) (node (lf 1035941177349128326) (lf 1080969471202000960) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040960235) (lf 8559919828922833928200) (lf 16040960235) (lf 16040960235)) (node (lf 3408183) (lf 6936804525309719674918) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335443) (lf 3293509) (lf 8560136020396645777450) (lf 1335443)) (node (lf 15503515783) (lf 8265006115321614434320) (lf 15503515783) (lf 15503515783)) (node (lf 99740291233317385788735498) (lf 9150666030031676768320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554573168874) (lf 9002749773083725561864) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 42332338626565) (lf 3219847) (lf 9003002001051137835064) (lf 42332338626565)) (node (lf 1581201) (lf 8043618169236979400728) (lf 1581201) (lf 1581201)) (node (lf 51132995624981) (lf 801715506838388744) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863588) (lf 7453223273088327909388) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3691192343) (lf 131952334995508) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 8265006131814288850990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 1098983322371915796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 9003074034455920082956) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 990895282853150860) (lf 138551552344148) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 516151) (lf 1135043453861691444) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 891820491177246788) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 6936777502612443775012) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 6936804531906789441586) (lf 13221568645)) (node (lf 1908921) (lf 1080943082922999824) (lf 1908921) (lf 1908921)) (node (lf 59928551661581) (lf 1008923970718318668) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855513644349823500462) (lf 7231952413996934955016) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 819744752043212816) (lf 8707773033276978577468) (lf 11745222795)) (node (lf 92487031319405306755432466) (lf 963853888912982040) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038389123694614) (lf 860268902083624972) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 6936777489418304241676) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825410057) (lf 927843788759089210) (lf 3825410057) (lf 3825410057)) (node (lf 12953526455) (lf 1135002771931168814) (lf 12953526455) (lf 12953526455)) (node (lf 12839492374438441861196) (lf 1044925280483532836) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 9445872513900345000124) (lf 6936777493816350752788) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269911) (lf 1135039058432458864) (lf 1269911) (lf 1269911)) (node (lf 12953526433) (lf 1080963973643927606) (lf 12953526433) (lf 12953526433)) (node (lf 6912794663) (lf 1044943978019749958) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 7231970443788607258660) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3244381) (lf 9002902918560800620594) (lf 13355835527)) (node (lf 1053937981793255562) (lf 7084333434206809341976) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717255) (lf 981902372551442516) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952557) (lf 8707745983091911983112) (lf 17248952557) (lf 17248952557))) (node (node (lf 10805715085) (lf 864780748853870616) (lf 9002920942854914785348) (lf 10805715085)) (node (lf 64324987412517) (lf 8265105198911463276568) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510272537) (lf 909832137485139980) (lf 6510272537) (lf 6510272537)) (node (lf 1153058410315284712) (lf 7305757406889440149516) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6107127819) (lf 981891934036115520) (lf 6107127819) (lf 6107127819)) (node (lf 94905178124558541550600218) (lf 1135009369000722484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17248821469) (lf 860285396771553322) (lf 17248821469) (lf 17248821469)) (node (lf 2056439) (lf 8707709960891962720276) (lf 2056439) (lf 2056439))) (node (node (lf 1581217) (lf 9297843639466133225488) (lf 1581217) (lf 1581217)) (node (lf 125357547602052) (lf 8265069188806141919290) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803303) (lf 1099005865245966440) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457325) (lf 9002902910864219226148) (lf 3457325) (lf 3457325)))) (node (node (node (lf 684626317392527492) (lf 3211625) (lf 9002857885863061717048) (lf 684626317392527492)) (node (lf 1351139265865875468) (lf 1008889885857579032) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 102158438002440724053245970) (lf 9150593984532266614870) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 6789068428839538032652) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 878307492130979886) (lf 8707854105766852788298) (lf 14161436819)) (node (lf 65424633159703) (lf 95662612316206) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278219) (lf 860285395295158292) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 8560181039900245147660) (lf 16846250203) (lf 16846250203))) (node (node (lf 14832607387) (lf 136350381572172) (lf 14832607387) (lf 14832607387)) (node (lf 4362575931) (lf 1117005965339246644) (lf 4362575931) (lf 4362575931)) (node (lf 1925315) (lf 1062954527366152242) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 8707908119275567382548) (lf 8657969217) (lf 8657969217))) (node (node (lf 1466531) (lf 1080943082922737680) (lf 1466531) (lf 1466531)) (node (lf 7047012421) (lf 8265069192104676802624) (lf 7047012421) (lf 7047012421)) (node (lf 16040943819) (lf 6272559592575707807752) (lf 16040943819) (lf 16040943819)) (node (lf 3211577) (lf 6789203553321033809962) (lf 3211577) (lf 3211577)))))))
set_option maxRecDepth 524288 in
private def p31348 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9c18f4323874e0c8a192c3a7064912261e9848886f30e941bc4373874a0dca1b8c3a506e108860fd822084c307f4130512d812244b2162c1ff05890b260ff82c889230f4c248448b87a6122a1fcc3cf07f113462ab84d0899f155c26744cd8aae133218ec3a706390c861d38320859b07fc16642c783fe0b1a165c1ff0595098e0fe826287ef0f3c1fb43f3879e0fca1fac3cf07e910ae1e8842a885b0f44216448f87a6123a264c5570991132e2ab84ca87870e8c1e145638aa6158a290c5550a4114762aa851c8a37155428d451f8aaa147a891c3d122450fee1e783faa4130d2490451d383fa474a8acc55722b1067e0ff819ea2cb0e9c8b2521b808a450a90cc049227d485e2d086a08f8b226c3e252158aee1a823fcc89b0ff1484e02e81caa41f483c34a521182ce0652907c81f11294836145809104bd482e33288948b8f173c2e386e0a2a705c48a943fb80ca17441fd40c3818602fc0105209874e1adc0938320a40f125c25884ad1ec9481637b85450e7d12361e9848ca4071294870520182c21bc423b8504a3ff1be41b951fd89d2135c60843e1807e0f828fdc4f109d2135c56f462f8c6218bc2c351f9874e049c18e4f0b886210fc78551f79ed6126487251f59efa43ac2519104a3e71d5c3af873a891b1a0c24651f183ce054a246c0ff091947be7718e8109463b728f6c55303ce1e1c2b14375874a0dd28f5c1b7037e053a1f1c04b07c547a68f181db037e06628f3c0f5091d47962e785cb0edd0af60fb82bca3c7076c0a751e187a603d424651df8df20dd28bfc78522fd47763c483c2a2970f4c24647e1a2961f828edc0b1050d47662b482130f5221ea1bbc3a506ed475e1d286f906ed47560b3819aa3a7181c04c82609e13151c239420783f216bc1034f058c7618dc2c34ef3827e04ec73f4eef9dde3c1477984311e2d3c167778f05085e3bda782c4351ddf3c24782843b1ddd4746711813b1e6d29c654a8a7123a22d2c19d8b56a3a30cbc1998b6c94e32a545418a71066229d28e7c75f0eaa1b9a8e6c7730e29472e09484cca3930e9433a867906f143a621b843321d1471e0db81bf02a1470e0fc91c2a38b16541ec481f90ca207a3e0c1b7037e055a332c8650f81195e33286570edd470e0218206a383169c39a86a0a37f1cdc35151bd878a10f48b0917d237720843e1c8090f8546e621d843d1bf11c162ba85770e0946de1d1879503da0f0a8dac629074202c414251b38ee61bb4306852f0e2e19248d8c8a3114a22121d9c775073607641c683b2a35f18a43078648a35b1ddc1d851ab8a961df42ae51a9a3261e0c3b751a78daa1b743b7514d827612c408842bf8cde12c40748697229a0afa3f6c89d0fd9469630786111895468e8d1859b0b2e43c28d1cfd70b263f620acc5870d3618620aac155037205628d0c0ff09210c0e1cf8302a33f134c26f8abca33b05a40b28428a337202c8ccc8af0fc1465e0948156a32b452c41e51938dea1bcc2c351918bfe18fa8c7c08f0855463637b85450e81462e047842ca313167c2fd861ca30b152c0ec91850aba461e409886d90de21b28c2c1d90769460e02080f100414606378816106b945fe317876e87bf01241ef419f8d0603fc164419d833a06dc0cf517d85c212e40748112a2f71644101517983c6055a3d5c7cb113e1eaa8bbc0e101511ba637c876e8dcb1ba43ab86e4a2eb1e1439d51738ae215ac1fb51718e1212dc34b516f8072036c054516d83ca054a8b5c1db02a545a617891678e161a5a8b2c6c102660c82414c829113a20628b1c1490286072a8b0c599006a12e41ec515f8b0615bc1f1515d8d021c0c165515b894a03ac08951598d8204cc26651578f9a1efe44087bea2ab1b4436b876ea2a71bdc28e515187a2181c04c842aa29f0234144825e81e303c407781caa29b1fb444e8890a24f156431e84608e8b09b47ca43dd879a0f723a1c7430eaa1d123edc1ff224d1ea63d487da904f1f644328826a29722bc4414823913a20a23cdc79b104520de445883690ff16a41f1484b8252072a3d2c7a510951e7e3cf887e8fdf1e943f748258f3e20928a4c5b12279451e4168897109145163b9864a8fab227c3ea51438b4645061e683dea27f0f342d683e28fa722743e9513d83f2081a89dc86b0f6f222c3db4623825a04c4010461f8c4615b430f5139825e04ac0105137824a048c01051358dee05a428e513381620342898c6130142111a897c801115e22825d7c39b07651aa607982c880f301d403c80208d471aa42b786a2952b2a545d78339065a2a1a5d7ca95175e0cac55b4a95866e0ca419a8a94a25b07ec149825aa25713ac27484d315c52f461c48bcf07062f4c2928bd0979f0e0c5e74a39948228f426e8a38a253124c2539084a24f03cc33c82c8a12706e40df819aa107420c84384332125420e21b843d210544960ed812702ad448e0b28169085942568919095087e420a891c4390866422a890c43f21511d6e3ae875b02f206140e5511d837607040cd511b8966126c84d5119a236447488c4ebf9d7e3a6416f8eeaa23b44747e582d1209d447e366813f158d446e88d82e7059e0b8c7d5511d85aa0bac7cf5119a232446e88d82db05e23e7288dcfbd05ae411a88ccfad207e0b7c83f511780ba01840e55115808a0f8a889c495094e3dd2888c1d90761) (ReplayFast.packedGroup 6 0x1dba93ec41324f718b422752798cfa1dba93bc62d050949d60ef91d4a4e7011c89e479f8f3e1f2a938d12308c149be3028262a4ab1c041bb517ba2f6066a5abc6f70a821d02425c0b10c5245a2315c0b1019d16ee12391b4853b17f412e409f853a0a8c04f45038aae212a221c77707d1027e500809f243d0fa65d7871702bf224c406409f96ae2db40ea829d08c62dec5bf80b3013e057c3a48777173e028406787b1107a0afe227841108262e4c37b923e82bf0dec5ab8b6d053a2dec2318b7f016605760ea80a124a9027e14e846316fe2dec5ab8b6d03aa0dec49189210a46151c2a18b9f17262e1c3bb8baf07ae104c37680b31026203440488411072224c2838503089e113422182bf02be057423c862b0b760fa404f87a6a43f487c5cb522d8232045c01051ab85362c1a5abc2a1053b0a740f08b570f0e151c2b14b57973646ac5b6877f16ae28045bd829d03c20dec5cf860d245a1924446888f1082205491a83af034a07441938a8300fa465c5c6926788ca48945bf522d97362d5c50092218c520a6458351ab96ae0a7c5004b5796f62e6c1bd8923124246ac1cb839516da2d743bf81d50c22028491a926724aa204c405880d10222c1c05581ab015e02b405987b910021f744448b7f01a609f413f86490c8e18f4036824711161d3414a87c906ba08543cc82b316ad46ae5bd8b9b06f62e7c3b9860d23562db40ea9220a3572e6c8d58b9ea45301bc068429d86f62e5c14e839716da0764914922d16f50a765cf8b9717360dec5bd8535053a2db48bec1d924510a7630685350efa0dec1c88b5d0dde49148be8717034228044508801053a0d7a8d5c37b07222d749008297160d45f63be917d235549b602283dca4d7080c934c7d11041499e0588249019e46d4932d1990f61498e0e3814ea4c31bc42098506a4bf44e4191525d816a114292dc7030a4149660598451080e192a92bc0b124ab2ebc91880cea4a7488c324525182e6147a927c1610de20d7a926c1610a0d492e0dd81c702a149260938322a48f091c14252458eea14d43099243a2fa1572920c5a907b548fe0b4851ea47b17441fc523b8dda141a910cbaf101a204444988890c921d349108716a473202445452378f86214a434c77310d246aa900c6ef116e18a41248883233220049008284a4674664142464d82e61c0c28f429d84920a72323c64d0e92191a14ec29d160d21a6434886b1126222491952358efe2eba919c7170e9a1922918c7b9102548be0ec8781175e20343ee827904f61104914522d8a622e1a3efcbaf04fe1f7c408522b8f022eba914c781175e461e8c3855ca44f222432552258c4e0f9c2285223902a223a910c537170d487e2738b86a40306ac1af51f78aba21b444651dba29e03428e2c83d0f6146f63168286a35f1e9440e51ad8dda14128c2d1b10e2d45fe0e38156a2fb1c5c4498868a2f705a45c9517180ae01640e547a7800e1e9a43dc1b510f545a60678649229f1eec447514d81660342888c0ff0d060b2a15fc7150b261c5a0acc5a702b107de0fb82bea1d3481c8fb48b9804e453245bc773235d22d62c991709167166c8b4439b87364612457c54d2401229621c90e891471bd48bf489f8742476a44ec39b2359226e1e291c4912f00d48de488b83e245ea437c03522f921960fe914e857307dc15c43b587360ed2142c3a10509107e1e4841e90b30754899455d8a961572182c39f0609084e0f98212842307cc108420f83e6083a143c3a1050d0a0e1d0828288370f2420d4307873e0c1a180c39f06010d6e1ce835a840707c410142bb83ee0aea40bc39b22210ec61cd83b0875f0e6c1d743ad87360eb21ecc3c507b111fe1e5847e87db0f1c1f6447d879611f2241c3cb0905141e2a68506889f154422745038a9a140a40ac8171029201e40b88068ffb205c3fe47eb902e1faa3ddc8170f7506d643781b4907321bc41c484190de2102404c86f10b11ee643787b88fa320243e847af90121eba003c865000d218e43288629113222c44447e791161f9a3efc88b0fbd213e44d884e912722944514857914a215a41ac8a51069200e45288028fbb22943ee4877915e21da42ac8af10a920f6457883c900322bc40047f5915e1fd2440c88111252186440886090a32204428485f912e217a416c89710591eb644b87ac8fff227c3ff4873913a21ca3ccc89d0f31211644e88448ea722d43a948b191721d4a456c8b10ea521ee45b875290f322cc3a94877915a1d4a2b4c8770ad121d643a856890e721cc2b447c790f615a23d3c8790ad106d63e381b4800f1e9c00347a38f46001a3d0c7a1000d1e763ce80068f331e64003435d873a0d721afc39d06bd14162a68504897f153c25f444d8aa21132228c55108a110661e48418883b0f2420e44178792105a240c3cb0901444e2579112a41b07f4906487f879a21fa8a9c55522a547fe1d291fe87c30f341f051dd874647721f1c3cd07c5472e2ab91caa3bf0e948ef51e787a6479a8d5c1d7235546761e8919ca3431a0c8d0518b87a2462a8b0c3c522c145760ff915ca3030e748c0518f87a2463a1efc3cd07bd44561e69114a26b151489a429587520a52230c55908c1096e0fe825a84bf07f412f425d83fa097290ec3d1222914662aa851887b70f341ed442987a210a2213c3d1084d1aa60ff86a8863f)) (q (ReplayFast.packedGroup 6 0x11c3b1875d07520e8c89e856d0b5609746ad8d490e16355e0c8873b07311c2e3058d5d0ec60e943ae8d4f0e7a0b6c385835716bd35566638d211aa3011c1034cc7a5da352c6a882df1aba0b5c6a782dd19f60e941d18399031a1cd46634d519aaa08fc6ac8d5708123542980c6770e661a9a97dc3a507460e62975c08d04b54ba608891571115355e6aa83a3074e355c1a983db0eba1d9c2d686de9aaf35646aa813706a201b49748c9b0052222c3e7866525d635742d686a5228219dc0248d5719f603ac08552eb9ab20d44363806ca5d30f842d686c71ab935561008d4d25d635546a892fb00da4ba46ac82450d92357497ec5ad07c14bee97c92e98b4607240de92e89aab4bac0e481bd1aaa054a97ac3a907460a926aacd5525d54bce2e283f89aab35343ae87671aaa357437186cb00d935560e481bd02ae01dc6a692f300da1b346ac85a10d4a15dc6aa52f3839206f40ab875d0ece09043734d5583921d8c0e1876707fa35541fc83f7099a114c33b91e70d4e151428f52eb9a9a07241d38767074629c497992f525f6178c97e8d510b3a102c1fe8203193635543e7805b07f2199426692eb19f600ec97fc0f502354bae975813d095e044297ec5a107b54bee1d383a31a9a29c497cc75d0ece1b9a97bc0e300fd4bd60118037227e3542979c3a707463534538875d0ece1b8a976c3a5074e0e8c16382c5033e2e6c33c80e71aae33ec6ae84a505ea00cc2cd82030f9e1f34332888102224bb409b86c506a629c46a64cc79ab609d466352f18cde1a52977c73507314bb61d283a7058e19ac33c86951ab94bae1d283a701ce03a41628d4aa5d345049738049029d4b9e2d183e0a5cb19dc8f352e38c521922970c38b11394b7e0ec81d7143549e63409278a5bb1bbc38b52db8b5a445296cc1e70252158c3ab84cea5af1e643de8110a5ab17f430c527b816a49ea969c12902a11eae3d58202a5a305cc381851ca59f1e3437152cd816e02e401052cb8f1a4b0a964d23107694b1e35f8324a58b1dd4294855ca58707842b152c183ae0afa182c6af02420c1295fc7f9100922b640188aca30702340fe9182a34b46946458613188d4af695e90a10d96443a95ec6c70d9a429295dd2bb15e2138456f52bb89c613e463f52b989e6139c56c52b389ea4aca95bc60f0e354ad63768b8ca56713cc26d8ae2a1ff058c0ca50d99dde229486c843f21fd03e607e80f903954ac63088af6a55f066c8ea92ad82ca09828e6c6ed0a5a4732955c1d107161ddc19a83b0a5531ddc376852f07d14a9e1d2816703954a960b38376a533092494c52a3842a0a525b6c12116d94a861bf929f8492493a94ec18301e14a6e5cd9118a5330aa4800529786be4a5c5d7522b83b209241bf86f102c248ac1af929790062032949c08d0bfa097a8cdd19b05094a3e1ca928ea5230764915524d8de24932945c16723bd4a1633c86a4a507151c0f091d4a4cf466440583b4a4a31bc4500513ba276033a921c3f908c145ee8bd816d058948860288212a2f7067c8bd82c6a43f181413051ab8dda1c5a8bdc6810a3931ee01d807e973f0aa48c04b9b81e60b125cbc133099d2e4e09484ce966702cc0588b32971b1dd49214b8787a60f4428d4b7f89be31ea500c249236a28041af4b7b849246d25b6c6af06052d760b8851e960f01a40684a83a38a0342500c8030fc5248e104889e90d3183c4344921808a21fa42ac03b22e20082425c03f07b920ee2e683f89067049c0a947bb8ada15f435245d784be096c30392508a0f0a8c30f44798b421a92227c8090a0d0afe05980ce813f1834425406d80da027c233921e813f01b45cd85d708ca2dfc5bd8627057e2db43bf809f089e20f44418478813f01b40708b9b057e2db43bf85d708ca2dfc3138b7b03d6027c3088649111e205491a838d06fe4a0a227c2bf16da074454181a5173601b42eb846516fe189c5bd926708a2113c5c683e50822104c0948b93099e05a42a1875f0a3d175e5cb806d0bae076414f8b6c8baf2dec5cd8b970efa01b40ee80e10bae157443588890c22488432445d982c6059401045d7813e148c293917a88f3184432442bf853e01b650091ab00da19a4331846316f62dfc15f81d525150afe059809f08f2028406787b1107a0a845b69287173e1d0415f86f90e922d741bf815c88f705a40cd44798166028494280cf015b1eec41d406da356280404f929323562e6c0368773173e151c3bf8b6d03c24a42036d1ab03c201b405687870ac5105633b91e0815b28045cd8b7b014218444258b07052e2db45cf838d175e204c40887b91112034c207864680db2e6c5bd8611140202848d589231242148c2a1854717262e1c5cf86ed252e06ac05780ad07ae1124419883b106a21543dd88850a0a141c069864708f611e420a806d0bae17643d3529794022e6c5bd80a10c22212c5839287052e2db294ac1cb062a0a5242bc857107d4a4614b9290a52707540e78b6d15060d2c8db5291854a4a363ca8562a35728045cb84730cd2198c5bd80a1251a46ac0eb809f0162033c3d887b7233221ac2ae87490eea0a145cf824704922d74947c16723ad4a3604f85350a4e2e7c8c68b92a5170a845b652898eae1d7c3a052878eee0e340ae52858a46150c2a38b93173e104c898528396ba2e7c2a391d4a50320f4227527f8d72) (ReplayFast.packedGroup 6 0xea41d186672615093e128859d006e2c3c1278cf781d23402127cb0f0812345c67b8d0b04d2346c32e91888417093c1054cf78b3a00dc5d083d9085e344a5d0c59d006e49aa587c2df05ba347a128c3a507460944587826907321cd468d4b0f810e1c2c1d4826919ee0b740748b0f1602082e2ce8037078a07cc1059324961f0e941d383a9174209245874cf7874a0e8c9778d7e84a309446bb8d0b05ba03a42ce80371a0109461348cf71a3635fc2ce803705ba080c1e2825099ef1cd467f47c781da1f1a128c2510f911f1e3388480841b1db4073820d1ade364468180370b3a0b7407482030f9e199408984af1a051e6639982638b4e1a9a128c70b03e60e941d383a9169e2d6c58082b504a108363b68cf71a4d020638581f3074a0ea4106820b0f8e1e642f7808104c5349e1328273199629cc6774cf78eda039c67b82651936358a67fc5a70bf6188267bc3a51a4e34cc67f82d716b60d5c67b4d33874a0e8c1778b5b06fe2d8a693c265095e33da5a4c2fd1691348e2d3930099ef326c67e476d81ce34b43b68d291a5a08fc11e8d3d081a325a5a5c4ff170122ce21d889a8edb330c4598d270eda34ac167870b05fa0e941d383a316932d241bf8b4a8edb1db425a818d19ed32be2b6933097c313fc24048b39a4e330c4598cf717c20b3c0c68d2a97c31c2c17e83a7169d22ce693870b05fa0e9c1698b4e903f003400c917681cf207c6c488b301ce330a3b6c1931a71039e6a683a5074e0ea41d182c517360b1c07380190afa19e41318d23195e0e6469b8d2d19ee128c3b183a50eda1d741d48193226a34e439d930f1a6613fc5f08249166d32be6a28d371a5a33dc25180350cd634ac1798dbf195e4cdc6a04dbf8e0e1a5c6c7c8950cca456a6c4c3a5074e0b14163800d0ade44f2657c4b9006a0bcc8b39319112922ce40f88b30b1a16646d782351a5922ce40f83a5074e4d842c792ed1a8a08d46ef481f854e207c2ce859b1b7d207e9a9935b26be4dac40f936926be4d6c9a9936b103e32fc6a68d8919c5207e6a6881f1166373c6578d89806e4d8a657d3651bbd22ce25780371a9a08fc45982f504061f3c332915b022a362409b8139195e00e403f8d0f802602a2459c0371baa22cc680d31b040522ce1d283a705d20b1c33c8d8e903f345c40f823f1a01207e6a68d0f006e207c68182e304061f34440936d1a3e128433688b326ba346a9b6c3a5074e19e41668ca980320034054481f9a9a0e941d392ed064e343c01b8d1f1952128410187cf103e0f649ae8d1b0876344e0c98d129bab039c6ea536ba6be00dc9ad8d4d01c2338c65f936326d34d9467953678b8a4d5a9b1c2f526c54cae2cf932aa6cb0e941d392eca6bf4d6c6a682a71b4e3414019935f26c24d8e101866d094a03ac3e487cf0f9a2114332888108fe04442728694a6c30a9c6df535f85ea36fa9aec3a9074619741525167894a19b48b3535b874a0e9c5cd4251841a094443953378ade4cda9acc60d22d14d5e33385eca6a710249a95355801a005497b5353854e0e941d39353173636fc17a8d04a6a735346d383cb19ae1c2c2dc82a703e60e941d383a9058a2e6c1638dbf01ce0064682866b0afa00cc25282631116358c3e4884510e612042f985f509fa36cc9878da2a6a3038497a534f8fa2222a9a6c4ff08394d2e66b82671ac54d269a4802b004a335a9a4cca5006232429a3cccb265a337a9a2c677229532a617582f51a011c2e385822d1951375607583a5074e353416686791ba94d0e04180851ac64cb46d1534185d6080a995c65b0bd94c4612e931104b532a69958ca90e154cfe2ba8618a667169c999533d8ad615d430e533b874a0e9c07982cca67317ec8c753378afa188299ac5a70e661a7a6c5cd8b00d94cce30c93318afa1a8297dc73525f54cbe004801502354c5e39a86a68f3f1e7c2ee4dbf874a0e9c6db92ed1ae132a698b8ca91b5e36fc11584011969367e04682629953367c654822b194932a698b83ff045632a26cfd317080e10346cf532d874a0ea4303809904c54cae38583db07520e9c2b58221265300241ee5327958e4c869908bb6a64b1e643e48202a64715d42155321865e0ccc5fc531f95d6149c578531d93920cc44e652e981d20b74974531b8f9e4c663328112a62f0e9c1d493158ba201941104d8b9b161b343658dde9b17362c3638d8ea62700cc174813925d14c462ba801304414c3e2fd918aa61b0ea41d186632617038415253098cce11a2983c5a307bd4c162299150a607016c1fc4d5d810e17d420e4d5b8cba187a6acc6c709621a526a7c5a307b535361d283a71a9703fc34182cc9a4317ec30c4cfb983e0ccc5d64cc78cce0a9264dc3a507524baa539c3a507520a723f8c66f01d229cc15e87f10fda1994448811106761a52539c331065e044490586948e171c2c67d8d591a9e352c6638d2103920e940de83a3046608c464d814f1a9a04e453a837f14e535663858d59198e34840e4875d037a070c1d3876707464bec6ad8235046608c40a78d4d14e2065c39b86e09ab71d8c3ae91c30b5e064c39d4d59874a0e8c6ac8399198e34846a48d5a9a970e941d382f305b235746a592ed8cf20b1a6acccc71a4235246ac8d5b837a070c0ca4d599a9206f40e18d558e72065a6a4c5ab23851c2e6aa83a7074a2e6c6a58cc71a42))) (q (q (ReplayFast.packedGroup 6 0x417c16f82dd1ed9417e7a182f520bd4dce9b9906f05ea3d229b9c2df05ba3e02105c20b19ad4dc693c82ca8ab3156405e81ca91d707ec1e785d1232523a647488eb0b0d4dbe9b7843b086242ea9b7d0ad086a42a2895d12b15e244ac26c8c7e85f30aa417c536d8c0e02642a2842ca4b3189c059881310221ee4420888924b203429b5c6350b0d0e6e3c0839aa6d3183c3b98648a6c702cc3138450a51b07b49465361812e1444216535f811a09829aec7590ec21cea9a9c7830dbd113e29786ed23564aa445481a1089d4d3e0ef83c2857b19bc15e4be181d62f829a6c6790d414cc61748202a64b1cd430d4d898066362298dc0f32633010408d5317811a097a432c5fd10c94c4e2d3931699ef126c2178cf69b7f4c4c6df8a7ea627137427b8a7aa603169c35252fb85920de2977c6630c3d4ba63458c76a5070a941148294a4d7053408d47998bfa09822d8c6790f310f8e2d883e2a47b1904237522786a2055a910c2890441482e07982caa3b317f42d387350cc6186a8d0c5af007a44f28cdc46b054611a28b3c7a1105a0faa3e1c7c310dd457e006915ea2b716a41ef503d88660f627fec0f31f8319e41654fa580163e4e2b691409f1316bc8e14f8786c20e627c2c43d07b13866079811a9c1f482c34b4dfb816a49da2a9cdfb0546154a700c0b50c5a466a2a9c5590aa611aa6fdc5530ab211a26eacdd5076922b637888ad173d377e3bf83ae9bab489c4084dcf81ea12426dfc4e5171536ae07a848a9b1f0f4c8d04d8985ea080a6bfc5ab24e535ee2fd84269aef016c1fa4d5f8f0e151c9614d598e0605cc1bb43e98eee1bb41f44d4d80ca48f26a2c78b0dcd1ba63c286e89a830d141914d398b1a356269bc055042134ce04284372699349e401835c9a3f099c7164d1b9a360b7c1708dfc9a37380417a8e0e9a2f17141fb4d138afa0982685c6c70d1d340e02583da99fb0d8413045198dee146267bc4ff186532fe2fe8620969717f430e4b0f8cc6187245cc5fb0855120655e84f718690c26303842c8097011401f804b009216b42d485a3022212642408308909b05a42a447bd8a921e760b485208903120424b8f82890309d424b8f348613125c7474111961e0444207830888ff0e5416543eb810a17c45a543099c1237f413a8de4822315bc2b685890ad6008c006800b001203ac3ce866d02220c2470e8de7197e384c1f58845112233dc1708e0f05960d841378e0c87d70f2c23f8481097613f41fc842d1c2e38642db80850be210e44b883eb0f4d0c2633680eb079607c417a83091bf21ef423f8481097613f41fc842d1be237cc2db85f10ad21efc8ad47bd85ea1ef2184c2f506121ef69a7884c861309d433680eb08fe12ec1fc84bd1cd10446075856f0b1215ac08883090f7a19b4075858919fa342c17088b91a05342e2b6856b1a2621244168d1708723e9421584531a15345e2b584071f460fdc3e3844b1f4a02142f8841a9a2711fc25d83f91a17101c7d14d03912a33da67ec66d1f520b8467e88951ab133f607588b8997f0bcc6c79166861315ac2c48cbf0cda03ac2b78cfd05e60bb416482cb0612213423f84bb07f2101c7e08fdd06c234061378f9286130bec3d48ce31a020c247dd8fad04de0d847c64d019f1209bc7c383611f0933f66c7858919ef19b46ac4cbf81d61ef617a8cf6822319b407583cb02221ef465f8cf784061f3c45cc665117132fe67b866d01d6213465f847e99ef0f2c33687bd01d61f0c45c4ce38b7248823dec2f505e60bb416482cb1d4a3a6474b82fb06120d847488e9303e616e402885f323b1044608882e105ea3a52088c66d01d604ec08887bd0f7e21143e6847f111632fe25d83f9080e3a723cec56f0b12008c006879d1d4e37ec65f8ce31d9132fe0758ea71e3e32fc10187cf0cca04ec0884cbf85de0b2c775836104d23aea3cec0eb0ade1624011800d079632fc7fa8e7903e24c4c8528cf720e233f417782c90596433417d830906c23ff481e85b900a2020c10987d50f3933f66808ff499ef008c671c13b25d132fe20782751c3d2d2e21c841a961f15bc2b58023001a00245878f7f1e6209d47454b0f88ea2c3c1fc84bb22b2338c65f8e751696443a671cf1d1bee2d2e09d8b4a997f32fc09d82751c3532fe5a582751fe52d2e075866d08fe21343e1811105c20bd41648fa6961f2c3c77f8fdb04ea43da587c4051cea386c13a8df68f8f15b42b5845307ee147e009842a85670e54941420b8ec6070c667820b05ae33540c88ce70566338c972851f08224d1c97d826919dd0ace25382d719aa167401b92fb19de0acc21d87c7235e0f62159c2d719aa4bec67784ff04d24d1a105cd2719aa06446738b0f268e129c1d283a7169e2d6c159820a961f339c3b181c30822147c9728ce309362d2a3f6c677056b14248f3424f82a2090c0a9420d8b3a00dc10140818eda0834040824e84a3166c3378203057a1fb43e4424f99ae039c6b88d0505ba0ea41278b011936358c1d2824916b5093e68284ab032636aa040c20d0eda039c1278cbf095e039c6678251199603a416e859d006e0f141d283a707522d3c5ad8b01056a080c3e487d10101094607482dd095e082e38583a5074e0ea45a78b5b04162c02127c24f094e093c2578d12849f326c2ce8037049e357c67e82dd19ed093e12784091af6) (ReplayFast.packedGroup 6 0xcc4545503b84ce40ea68fcdf91a3e3872a4ac45f2321524e7eb902b04ca42c2a48d13702ad442688490f1092e438a884c495095a4422a47d381279a005424740ff8d0603fa703c0331c0d52362cb8202a91716548d154899c4609a47085487a01609a47d7548590024a828fed1fd18112e9e1998ba6a907428413a8fb8a9033b9c13a8fc6a8ff3ba481082671f9151f607c848aa8f709246fd54798bb6192a9e6c7650b925054a2b47698ed61da49e64f759eea12847b352b9a57250f456a84ed15e151de3bf83b495130cc419d8a88a8eb100477f547383f607e4122543ba87a4ae4559512ba2563034a1d8aaca84f488c91a51dfa3fe509c8ef54718efe19225e5caf9065e2f2aa33c76528cd43760df81c7013644da86cc5ff08aa109a3fbc7f727193bbe1ce86ad065a0aa445887fd100e0d769c681a983520d72452ceef21b22294220843d21b9349e02a82128fef349c3fb546f8c1a4b72a36c1b90ac550fe2a1923e966302cc0588b30a4271dac3b4943f2426088207fc0ff091d51ae2a0873aa7bf4f7ca358a2306722732a35c335066e27729efc06d13ea0cec4e3531d80aa4f7a505c03900fd2816505931d06760ccc5024a0b944627741978a0aa8d30fc4033546788b22e4aa1ec4f928794ff63b0876527f9519611b82250645518e2bd85810c7d0ec63bd83b0a8c310cc7b4545f8cf20b2267dca9306622ad25e4cbc919f550fe030943ea8bb18345fc545ba8b610242078e4aa8b742bc2058e509fbf3f7c27184f909de31927efcfdf15b213545715459972e4acaa2bc5c907e551560f58562a89f15aca27545385b2411aa21d07f1e9e0b8481f52bba7fe2b0a959d2b325755036a09940ca88351042709442a83f167ca0f54518ed61d843b48759271e507ca27c56d0c7d50fe3b587610ed21d64a1f544d8bfe10aaa25c08b0112072aa24c05f07ed511e300825ea88b02540e5544389aa3032a20cc1309da3012a1fd1e5044150f627a84ef18e150ee27b84f1181150e60fe81ff12ba4ef449c543780260fda57dc33315f550d6300825ca867138453d543180b204d25bec60f0c222df2a17c01707ed50b603e8127068a45e2a15c5770afa18faa14c33500d9509e0b7825ea84b17dc30d542383f607fc18f54218c024c5aa0fc5c10bd950762fb861ca6d718e49b553a3a17e4e8c8584f779eee12547b4541b97264e0c89a5419842a0d1c9ed5417825201f41a89178a82b1334264813107ed504e1e983cf099150460ff83d30d06161a282c6f102c21412a07cfdb08023f52182c2090609503631184cea81705a4247540982d2065aa03c0c9039550161ca873ca7df133c9f784c8a807024412f5401989e1a2c5be53ff89f2312242bd26110ae49f29fec521037e13429fdc68d00d94fe629b868d0e354f8e3b8868727c54fde29b93f587ae11229b9c545247d0e7e2a6839e9fe704cc1924f6d9c3e3cac2038d1a915b1d643b286de873f0e7c4564e1fa6e63db49fa8ff29a37346c70f53f585c20bd47d353f389f213bc63a4bc986760cbc5e453f183ba15629f7c12d091d417e00c816520bd047e08f938ca30f0a9c9c648178f02461c40b53ed8a5630527b6d3731e613cae7b68f2aa7d722740af91aa8f5710342038fcc80e31eac03853e989be318a9f3c03707b14f960788134a7c714dc38d53e1a12a3b6476684311da14f7e2df83eca7bb10c444d416b82e605ac24753db82660c8a9ecc01500fd4f5e81d902b07fe40ba9eacf1b1dee0ffc78053d39cea43b420090f6a7a30e543a04d378b7e34da9e7d1011e3610cc876436381f60d8a9e6c0f9091d4f2e9e48e6907fa397a9e4c40b080a434a68dc2011a36382c16e8e3aa78f0b7c76353c59fe238742068fd69fbf13842768ad09f474284723840d21153cae7ef8f2b05c23e8a7f2cfd71d4a10cc7f253c380b213429e0cc370c1e30ea9dfc60f17f54ee627a8ab499134ee457a8c7509d632229dec17306f14eb69d68fe51fae10bc7f653bb83264b0a70fcd1b1c3d4ee69dc8aef09d22b5a9dcc4f709e231ba974c68925d10d8e1b182caa57313d495c487b8d5a047c43d53b59f5e4ed470853b7a76e38541fe8e16a76f10142058fcca73f002c9cf53b588023ec29d9c407081a434a9d8c0f909214ebe10a8322a75b4eb47e984351f9d4eb6218843b1fc14eae02d8d16a753059c1ba53a79dc210c476e53a5a74a3f3c21c8e9aa74b10fc2188e9ea74710cc77453a1811a02a29cfc01300fd440e878910308663c7a9cec30b01ee0b229cdc1dd0329463e22a918ea707016c1fb444f8eee113a3f8c2ed0fe1082e073820a84a30b7c12852b58a524ad295bc773256d48061c39200a4af075492b41f785c207da8fdc5c1270544ae8fd912aa66300cc99853258b4e4c9281ec03120792f8624f8be08dd30e943744f8580623e1293ec0b524f949860b09260a7330754315537b825e4dea6a0c1271a8144d60f39196902f1e0440b45558aaa44d29cbc1ff03fa4e561cc939382ce0de29c8c50908592e5e3608b96a71f17042e1876ea71b1ab4181538b82d214729c4c2e905da387a9c3c06307e94e160df81b9032d4e0e2fb859f0b0d4e062e483f6a6ff1dac3b285570262133c9bec05f03954dee10d8322a6f3139c27a89d2a6ef4dd463984ef15e54dd627384f515b5417e08d81969edb)) (q (ReplayFast.packedGroup 6 0x186a08ec32d05521bbc3b8868906ba1fcc45082f70e260474402826906b5047634486ef0ee20aa4196835d11421c4c38a85230d5a226436787f305f212ac17b810303520c0c44e87b105f61b143fc8301023e4e340d7811d03623bbc32184f30fea302451082a115dd28861a5916c8feb08242ea8201251a1fd455a835308ce091458389cc8feb4a340f3856302a21e44034807d01a22882181c32d05520c0a1aec7f510020d72a9ac16903c2150c0cc531ba516059c8ea931b0331548e35a84c882e305c4a9151af807246baa99c1292a63076c0a8552fa2ca03fc8ac552d8b4e1862a95c1730e060dd2a94c34f03ca0f0aa93c5c5260554962d683daaa330f442d39518aa4705b4010551b8952546a2ddd1990b7513460e384d0a4b705cc92d55218df61bfc2c3551f8aa2152c62a551d883220bc430853a90a71f44429551b89623452a8cc5fb0b0d545e329876eaa2b15442a680870bea107aa89c2331a5d45e620b91792a0554463c5950f8d6a1b7aa86c2731b25542e0479509808202a2a83c08f015110662a8854d0831540e2a6854b2a0511f62a6854f0cda11f2a82c241194d46be0478020913715342a784a10cda46bc44d55038e1214e28d7d1af08f9105e2a8854d0be2105a20cc0850831540620c917990462172286c0f50041122e286848f09161ae45c9407380e645e25e7c0b5179d205e0ec8816a9ff1a6c34e936aa9f30e9c35b876e86130264184540f80ca53fa2efc5e50bbe161a88bc00f003602a2812d1170441389ea7c82f505be3d0270bd0252052101c71347ab9c2e1eaca0754ff8ba20fda70bce1b1c2a0ffc70b54fd9c3e100c795543389f250caa7dcd1b080a3caa90fc369243d53e679482e11f41249e93c82c6923324644cf89c30d16249a48cd3fb13361a2448c54f79ef63da42178f72a7f71a1c9fd467f8cfe19ec3b7512f98762dc43448c3886bf44bc1af54f58cea19cc3b754f38b5e1a9aa78c6ed0a5a1c42a77c1d529db0e345d754eb83aa0dfc5d751bd816a46f2a74c59f0bd9539e35986b10b0d4b260ea92c8a9cb049c0f386b724120d240a98ffd259d538e1a49248a5934b2406854e188461182a6fc7830e7553760ee8d552735536e0cb809d01015366261806307f1121e243852090df1664437866f1c1d535e2b5856f282a4fbc247801507ed53561f9945729a717343b754d1a71e17b2a67d1c7032d53363c68562a997046408b83a90186072c0b2922ca99307ec14a54c7a3a60a5294bc229252d53160ea94aaa7934f2468f547980be0fd2a17c34522494cfe0ea8baea4a707543bf9259175d455e3bc9478a03709242f34bcf8c5a49ec2f0828696b714b423b910494974b24067410b8066080c8ab810a891319dc2444a1d8aee17b2508ca1107120dfc5ad4a11979e2d8a503c57b285d233e31394aa90f315ac99f47fb84da3f1a3fbc04907b90e7630184268607068c0d087f68353203c40587f9100206a418141158dee0e745268115143a233446787550ebe406c1a686e10e424d3a1cec6f7022a287415086f713f61bdc08a8a1d073a1bdca6189d724a60e5c8db439d8dee045450e8a4b0ef2530c4f486290df21bac19f89d714220e7450386ad0552047c3fd87f90fce21e40d982490509530e1a581e529830e5c8ee52978456053a929c4f71491406e2f485e3232528ae2f285df2325045637b89e90df21bd412e81150dee1bac37c8a111d5a292c3338a2a9d5b0dfc124877f0c523ab414281a503564a5a756c7e32332200c405835f034248d2515c7210e4e1bdc37c8a1106fe09243758a2b1d5a28cc6fd85e70fc646643ee88031016406c1ad835f206e068421c83ad04f20b444fd501b886a10dc13e4ead8dee1d7c2318a4909e64d4c52645e79bf649ec2f0c8410fd1045637a86f904ba1bdc4f48a1106fe09241d588cd119e408415285e1022a3ab22f0c5e10bce464a08ac11514553ab680f86f70ebe407438f935320461b1c5264115886a110480d918b1d59043e3bf9253075d000608a8001021d415607580e920a952762ce949ca917182ca45541f8c9e507aa0cc6b72831047e199811ea4bb18b492e53738dee4dca9edc6c127b5463e2ff918ea5170e54945529587524a529e1c05b27854e0622c9380a95f09d47c6547f9d3251fa757ceaf04ea09bc7c84eaf9d5e09a474d49b1934e26c423b89989d3352bc74c503b9fe240ec78d54af84ee09b41398e929d3352bc74c82691d5952be13a94aea40f170431f50e9a1d2481c25784951ef14fa69f48c6ea97f3f1c7738267203d52f62d483e09037217c40d54bb894a3bc28a9d15304ca09c47574fc39f863a62a5ad4b529614fa69f48ad72973134c57053e989d64fa28fbc77d23ee1922a51d4a328ed52de7dc8269202552d67c6826f1d2d52ce1388eb8a9633eec76c8267202952be13782771f1d37a66f4826f04ea3832a56c5c908b218faa55d4a3246952a6a27941ca94f12cc1ec54a59be20ffc6fb54a3a44651c28a9cf9104d63a6a7e1cfbf08663f0a45cd153117152861358e0c9fdf01543d34f2f9fce3cbc2528feea93f3d447ac84a11ea552762ca858f1fe1526e2c885970b3a43b2a4cd4990972128c84d5499a11a129484246978cde1a5aa4bc66d0d2d523e27084ed131d4dfe1f99381279a523c286937e9bd337a41348de69517) (ReplayFast.packedGroup 6 0x528c3a28feca94709941399036970f05a45c35365803a528c3319364a9470f341e888a512e94d962b8857f079a0f449b28974a93f49946fd401d81c2004600e8011015152763c892c2a24f031c893549b8536097aa4cd26d0fee065a419c34910654e960ed92a69fcb4e947f2540983b65022a37c5a70c3951167af8fc905ea4332a03d40705e23642a03d4071e6a0b6c791540785b20bcc7d554018ede14547f753e58e5a1c8c3b753ab89f213cc53f538d8b9a1b0498153658c3a22921a0c34123f14d668b18196a6970e0496e53438b9a1ad4981532d8896106a364ce270d914c262fb85f90edd4b5ea259406a2db1e0c3734b5596aa45b4197832b16d531f62758c7ca4ff04b47f9526b8cee123a049c091012618228cac7650eb21b9a8c8d49b293a3f5c2c58fd4a30f1a6c34e858686871e3c1a1516d95020ca455a4b1186562c42897c1db2996054a5d6d085092e42325aacb5515260cd45d6506b9ed612a47b35069895e12b47c150678c0a0dd2832cd510dc9418e01d926a9f4f3cc416c8fa6955b027c55650618e6654b282cd11122c9415e68183dca0a704a47f9c6b5099919168d886449fb31b047f946c98d923f625b6c38505522e7c95f8b6c9f4311548c84e3188a64e1a6bac01300164bda025cd75009610fc7d0840f1c613e86025843f046609d47d04f7788a6503a6bac04b087e10e48298d7508ae3ddc06c846c9d5f0264303825e9aeb10fc02590591aea41441208eae9fdf19fc2474f77809610fc33390589aeb012c21f905903e635d422090570872414c2298d170026018c2148511039615849844f458126115c2144eaf880a38c271bc56d26ad0e762bb856f0bd90446287839c80971fdc088804b1a9e3d22025c4390882012c2038111087238dc71a87f71e8538de3fb8f449c6b1f1c22991410012002c99183f69c67114c1fb4111822200341ee41119c6a38cc0884db78b5a1a9a088cdb700d20f8c081860b013a353c1ed952507ba044420790649c6738dc7198db70872369c6a7840f20c138de6db8441081e353c8344e359c6610e422084b1093238d471b8da72a4a418a71bd52520d538d6a9290669c6715bc1ed4db7887211040254db38e6e1a9a6d7c6771b4f1424247404b87b6212c1ee856d1c6e38cc005804b272238d26d1c2df05e20bd479f4d919b220b74177904e9b233d8416b8f4c9b071adca714d71a46203326b1c32f2945355e3c795289a5b15b42be86a696bf2d7c1bf8b6e9a0b12cc7c24cd78afa123a2abc55724fd2e3629a8b8c998749e41664ca58ee64d62647c56f0c312f7609986c1042a0c92586d28b06ea1bf4353450d97922bd2069c03b0a19033606681a501a52a0e0598a8326c52a763b9946e910f15ac2bb86a683470e3c434409f852e027a08ec3850239027e55e8a65161a2b6c14f82a113a62b5c050860f0ee64804971809f153a221c44181a303ae059c1c887f923322b548da91b7048e0c9c19f834d06e22a348c38ad8961b2c3414f89d2961b0a845864ba3a32a49f258ac16926e615140cc950b03352c361cb81df23ba2b5c586834d15b12c363bc829714ca18a458691b52332220c324861115792c361238249251e2a72585c25b012251121a1c343160f1adc3734a5d9eae128c845492ba932527a472d12f27f65002471c94f129a0082450c8e511c6008244ec89d28522b1a44ec337067629da44cc5fb085921f65548ba506562d82402c5e30bd2161a105c20b19851fd69f281ca8fe716042b986208fdf3a941328eb88af715ec2b985ec8faf09dc74b46cf871a0dfc5ee46c98402389c82e82dd1ed516562ca858f0b32443a348c495095a3c4a227c413089d1776308861318ed0af63088613191d0aee2bf85710c310ae62ba856d0bd90ade0fe94c8855f17ac3c583470dcd084e757902b1fae099c77b41f383e6084c15780808427084c1578d91031a335a157c1f31a5a027413a934b14e636ca109c1f31a5a09cc1328db314e6358a0f9c70b0fe635c411a8233046236bc6528d830b72014417e82130fae1fbc15781f305720aec074866f1a0a35446db41f383e608c46c187f31ae20b547c48db6855f07cc38582351b5e16e43f98d710462360c17e8233194a014410987d70fde0abc7c48db705aa0af20f9c70b046a36bc2dc87f31ae208c46c182fd0466329402882130fb21b3c0f98cd726924d0c3fa82af000e0f246d18249265a358a157c70b046a36bc2dc87f31ae208c46c182fd0466329402882130fa621f43eb88810d9e0abc15b80e91a0a35446db86c90b1a1a4490085dc8feb335c9a1823326921c2c11a8daf0b721fcc6b882311b060bf4652805104261f640f983a50eba0e9c3b3892b000e03a46828d511b6e1b843648ba28fe71fcc1188d828d9f08c43858763074a1d741d383a90746360c36787f31ae20bf4586837f1b2208cc3fa8d7f1aa2355a3facca51b0607240de83a7075234140a7813914b51fce38583a5074e352c073936526b6369c9a18db71a0a0f2c07584a5005a0bb43f9823319491fce0f9805102724b5a367cd830e1607241d281bd074e0ea41d18b0b162a0bf41978d7114ba4d6c119814e8c87114c9d5435d81b6282a1adc0f10076046c0bc916286073ddc257849921c50c060e881d513b10be6047916e85ef07cc7f741b1811a45ba0d4c59f0cba)))) (q (q (q (ReplayFast.packedGroup 6 0x3c33384632282281c21582131fca4f5421882691d6523de151911691b30a8c30e44e58cc60a921a7c34111fa0e2447b434189ca1e3c1a6934f069e23e41a088d911f60cac47b48fb83f20a841a6834f11f23b8447d81ff11ee0aa47818f9c89cb24341a08ee311b10d3e19f834111b207fc0fd8fd9120a258c272890c868307fc0fd834f068223e21a7c34f11ed241e3b9860f0e250d3e77e834f1aae3b8447d82a9120e07fc0fc85810542242c7818fab264a243c7d44f039216241c2b985811e060ba44878f0b2982186a487c60f2982243a785c1ff03fa3d2c8028267031a3b1a781c1ff0b0207f48238fff264a3c0a77ecefd120e3b8447d858503fe07e40fe890d069623dc154832d208e40fc7ff8f9d23823c0e1349044920f241c77ecee111f60e0c47b490791ee241c4878689121a0d3447b8907121e1a244868ee111f607fc0fc85730b0207ec4b188f905520a84485861b0c1e41141758fa8920f23dc3428789072e530490289071dc223ec1a6834b067e243446c88f905522e7c95f811e9df707fc0fc8f3d05be3c92778c77325b93b8e27889029dc307fc0fe8578936305cc4d84edf8ae6161435347478c6e0a5238dc71b092a12647a8471b9ea612bc84247198e361d1c38c4a2b802228ac32b4de9872235626eac63d2899347e1ba8371175b181498b4ba382ce15e41bb86810eaa0b2419f934e970f194432f94f496b70e540cc49c38d66174a2efc0110dfa1c042ef42f78b7e0bda4dcc4ad092e43824d9c4a9094e124c87249b183fe07f4381837881a700440e380c1018a055c069815293571dfc6ea49a98b3e18624d3c9a71c96101c85749a788020ffc72849a5a4b251da4d0c34f2981267e203908093373b5c1ff8ece933339041ff8e44932b1004206908e93275224723498f8c522e8ca38498d8f1644ea143c629050d1ffe6f48d1e8f971ffc3e549878ec21cfa4c2c40d205925de3c7878b05490a1e104828692331adc19148f387224d3a477d0831da923a63af873e91cf440c78590df08723be21afc1a106bd232e76e842f1dc1160e9b790bf216210bc863457f83a251da2bcc39112bd15c680182df207112f610491bc802323cc00843d3a2263d9c24c90e080230f4c00892cb1196135400892cb1dbd0f4e25e90b911de00445c385830ae20f4c352936509ae26e44d991ed138624645ad44bd8022160c2b8857f0af212f447388e9134a4b2c4bb401d89263d92008c01d002125de4d484f1131d25d65d684ad092a426a4a9c1db032a0f3e0df815280230f3c00848ef89a613744cd48cba992263a25ec55b0b0615c42bf857911de263c27588e888cf02f42304011802253244ca43d18eee4b221e7c95309a6004476f43cd87ce497215dc77f0c9500464a9897512a6004415d846709aa232a15dcd5f2a7a264c26a82bb0976232c4cf8465131a3b8a008c95309760f341e789772a7a004426a898508c6357c1e882bb097a26c44cf8ee30c1a10cc86943d1857612ec1e683d3133e2664771860d216900464c383d1002215fc1e683cf097a3bb421884091e023bfc39c81a8930f0f341e783d31dfa0ff47784977aa7a254c4c9841301420f42473c4e309aa239a1e8c3cf07a20f4c77d84bd1e05254e47983cd07a20f4c4c790d5134a54f46af89a112ee269c231898708260f5c86b849712a6437a4d3cd5f135625dc1e683d3134e0aec78850d589ce263a860c433218142e6a4789a891df23bc4ca84df11cd23be26984d911dd3b7e26d89948023357c00884d5133d0046270801112eb13544ba40118b0615c4008899b0d3e42e486a93fb21f500462718edf09aa239c6ab838d0021264e26a89929e2318344a99108931b0f341e98413130a263423b860d1e2242d621990e29dc70f341e883d31dc618344d88f03087e435a771c3cf07a20f4c87c84bd21e53b7e85a8edf08663b8a87dc3cd07a20f4c87d843321c943561e683cf092a125c25e90d4a1730f341e986911de2125c77c4ee3879a0f3c1e990ab097a429a76fc3cf07a63b7c25e8ee2a16b0f3c1e883d3216a12f485c48f3aa76504caa184ef09da23caaa1d53b2826266c27c88e6aa831adc37155299f7a405c1338eda9b471bb43bb87149a4f167481e496d8d964f820e2c1c50edd258e35b831e92bf059c1b8495781d6042a241c54f0a9a120a4a9c5830ae21a9a4a7c7b927310abe35b82ae92771d7c3aa86e291ff13fc6ae48e18b7e349a42bc6e10a331d7c39e42b381420332008c963002211944a98da311c225b428c895f129e54a447f82b31276255c42b4da381c200424abc52b12ad0046a9482a512c60044470854712d9004600886631b4554fe0eb80cea27717ac3704967a2761572470c8e112c5256e31491f691c354f44af894f12ae256c2318953082623824adc94f0e0e259c15d860d12ae1c1c2c18571079a0f4c353910891c3253c4a983cd079e0f441e983d7219e0f9c4ad84ef099604a447045198a821462a94c2992a51258e4ab84e712c5368e1e683d1114a253a6c8cda31b214b7630792dca983077ca60451987a20f4c28c5529853654a4236553d8a862e1aa9dc3cf07a654e609484caaa6f079ca6654138d6a504aa94c63d079e0f440638460a9c706fc0dc8198a9930f4c27384ef09da135447789b920a62692a51c745218e40741348fc48e8b) (ReplayFast.packedGroup 6 0x57420980cf0e924a043d8505b83b647ac0ca46458c4e191281cc55323c93e7e7e582e11f3d40b60628020a043076c0df8195200b02940538940a0071ddc309838d27d540062648b970d720b2246cc08f008a02a42d485fb11b13e3e0dd8057232d3d4e03380209e231dcc30691aa9e171d943ac86e09e0b073c03791db22ad3c0e2e494d2904f0fb44138d369dfb08b414a4011802244ba778c011230d201600888049ddf00448d74ec1802254820b8c01102e1176600885d89d4b0044a734dbf8022532a682c01124bd2d5e00894fe962b0044a484a01802243724e0c01126d526f600891fa9373004496649b5802248b24cec0112305263e0088f0490ab004442a462f802218ba4a5c011235105660088158929300448c94943802244e24a0c011226d188e008862280f3004403c4021802200822c3c0110b0d057e0af8718927f0e145cf49378a864a32499cdbf00d924be00f800f02351ff60ff81fb0ffa24b238ac68d0a661c52494c1f903fa52d248dc6b51a8907160e181c492270e1c77848fb895226e246ec77726950aee31482ba91ab0deca0348bf8b224d0243dd39702391bc62cc8d04890f16449984073824a01ca180c1d9060105b60b684868a8f023490f40c380220a0415b80c286e717249bf434f8b96484a08ec1fd069e04740fc866306e504761a781fd03f204742b985810c3a0384a3f411d8a8e0d3c15b81ff03fa1f9408e887b12664a6448f411d8de204743f281df162a151c1a782b703fe07f443d82492002058449782a9123505860b092508de304743f294c1056e234c314834d0de21de446a46f18a8e04740ef8b15119a1bc42a694c1069e0d3443d88d5117e3bbc45e4547856e0a042a38913054a07fc0fe811d23fe53041a6834b129223ec46e49138cc6151c0fe81f9069e445ca3f48f98f02495a2a3c2b703fe07f408e91ff0546251c14f8939127a0d3c2b9801b0b02003c47c89450a8e1194215893f22824dcc9b7898f128523e615b81ff03fa04748ff82a3128e0a7c49c8629127a0d3c0ec86458c2252aa025d05b00963b021a7c8f90c820d3c15b85730b02244c124861d01c207e40fe8e990c89244e47c8641069e07fc0fe811d23fe07e42b985810c3a24f430880e10c8a09941358ea491f30d3c0ff81fd023a47fc489829f11f1244e151834e922306740cd9123114a48643a148f58ae61604587434f91ea0dfc1a788f50706245247ac1ff03fa04748ff834f11ea24e21a7c2a1069d23ee2788940869f07fc0fe811d23fe0adc3f294c1069e23044a380b10c520d341a5894911ba1de40e7893d11b702843089168869f0e0c08e87e503be2c54a6082b7074222f448f891b016218a42a681610de20d341a5833f00da236c1a7891091eb0e2448948b18f0e2d5a44fc96906b224b23fed1f911bd1f9e31494aa8fcb0adc350c281054919160fc81fd29663e6208ec11d03f207f43f98373a8fe038488b435f8dde1ddc9a5835f088504761b9811d03fe07f41c6895f11f50dce15b811d03fa25ac1b9894b06fe0924322893706b207e47c781ff200216142b986a1124a0b7c8114645856e04740fe896b06e6252c1bf824903fe3bf4800437383fe07f44af42ff8dd61bb43779438836b202c8cc8813074202c40ea889f05fe06d21acc1ff03f60d1c4b141ad8ee6191208ec29f056e07fc2b9858103fa21ec3f2811d054224cc2bc89290c36183c1c382492041047608e82a10fca0d640d6891e86b304742c281ff03f215cc88c8ee10d4106b615b81ff03fa4d3c3aa837302b74804489411d8fca0adc1d0834b069a0474314877311ea22f403688db01621ab40e7899d02b6244c37789b5035a1d4c45887e70ffa46d41ac811e936b0adc31480b1039e056c500891282b70adc1d081ff03fa26c41b9837102b6246a4cec1ff03fa267247ac1ff03fa23d44cec579133923d63f2834d0ae61614350811d0c8207fc2c081fd0af223d4344861b0c1e433247ac2b703fe07f494c8948823b0474150891e823b07fc0fe82a1137a04742bc89468fcb21ec46b893711ea0d2c3f282a1137d23d6771858503fe07e42b986a12232249243dc1ff03f60cfc18f831d0eae06e41e147e591ea073c77189c1056e02c443d87e5129521ee3bc82b70c520e840ff81fd13620dcc1b889b502b71bac0ad854d10f51f9647a8ee313820adc12491b50fca1fe408f8efd85522492771c34d1dc31e3c9a746458c8a46aa23dc1df08f5240688b87f31201281e420925c934b07948ee494d814225324cec99d12260e1c492499d871e0e0c4a549919e660b4c7d4490b92161572464c5311191243e29988c8921b1ddca77490b8a662552484d17d0a66265a482c1ff03fa4e4a481c1d50efe2692480c1f903fa1ffa47ec1d528ed23ee4b58387127123e64b2837f128d23de47b837b0b02006c2158585003e15cc0079141091e1a9c452819121d226444c1899d0c4e46ca47bd43f0a86233e3aa92c291770754467434181664a1a15bc34105320d0414d846d018e18f415b434f839e1de443d4341869e0d0445d930a869f0d0445d82a5069e2424480890b0c2216042b9861d03f207f4007846501c6281c8a093c8869f0d0447e8901069e23da45dc901069e0d0447e88bb121223de8be8531120522ee3318901054622ec05088f703f215cc00d858103fa)) (q (ReplayFast.packedGroup 6 0x56e330951681a34a1407987db1b06046a00fd001025a132a007c1730e0635641ba8eaf033e496a003c007117a003c00381b5023a249400f83971229007e00f877f0f02247c231891c803f0adc058811d06f6057448b4017849202c43f48813050a1d24a75400f836a007c00b801b001e07bc0ad84630542199c12588e312f60344279897e849704741bd824b12c20bfc30981d71719092e08e837b056e1ddc92b81150ae1056e0ad8007123d056e3838007056e056c08e83910d4107be08e837b056e23140f788d30c5246cc46689b121a907be46281b5023a0dec23188d10a6a45f415088c2800f0aac2f381ff03f6001c19382a103de092c12687fd066e23c48fc8934849b0bec19687d484970c9c2f586e483df0ce41958335113d045629a917c800f0aac15082ab0fca04542f3811d03f215cc2c081fd001e21b41ca91170c421ea411e823f120245048c88213078a00ac3f982b703fe07e4125824d10f6001c13493c6800f07fc0fc81ef03f63a4474a8ea300a216e4003487b9d4e09a478f47a98bce1ea476d486d856e0aac3f28115036a04741bd846310da0924460893911f22512436c2ab0fca04542f391170fe707fc0fc81fd1d523aec16f8e928fcb1e4c3f2411585560a8408a82ab0bce06d408e837b056e1fcc231857103ae21b443d873b072a1bdc4a683ad0142202c49e948512f121ee08e8399136204741bd894d014245f44c0852912f121b62318571023a0dec291881712991fce33182aa8ae302844bd41158556179c0da811d06f60adc0ff81fd0542230c3f281150fe60e542318739118223444628249245e23242b847e58eaa1e1443d411591860aac0da811503b21f9208ac8c3036a0aac2f3811d06f60eb4409880b10da200408a88d7073226c446692c50fcb118c4684115856e0a0408e839511824a8446681150a8a1cea280ce971db60b7c75e42ab8556179c08e81ff03f21f941db83971142411c7de88c705ba219c28048a1855607fc0fc88a110ce3bec17082f51f3922862b985810c362282463c1f903fa54a2450c2ab0f531ea4494487785ea3cf243ac7730c1a4b8a3ecc88323322dea3eac935065225a23d3c6b50dc50aae15b8281023a15cc2c082a5072e186c88b81ff03f207f415582eb05aa3a54156cf8b04de3ea2155c5e703f20aac1568267056309bc7fa42ad8bce07fc76485e703f20b4c1688f3510ce3a9a155c1ff03f207f480382d11f35001e0038ce305560ab43d340078fb21f5400382b110e9219e0c6811c8f53179c3d4811d03fe099c16f82f51d7a063477d47a983fe07e40fe8fff1f1a0b7c80b45e78b0a15cc35287a9054206d408e837b056e0d642f5866308c6219c2f38961126225ec0ea832901420eb4918862a8bcf445c00785732282007c00b81f9003607f406888e304260f5c4aa40d183ae0adc058811d06f607e40fd87812522495c40987b901a201a412283510142179a433d117001e15cc8a0811d06f607e40fe88c311a223148be82130876102481d47a98ae6161435284730f1a4b0c08e85850ae636ca38ac3b70549179e15b801f002e006c00788c50bce2282280c1ff03f2047479a8f4d05a20edc7ac41b58a0206d42ad923c8d430adc314811d06f6249448a89170c1a53122f3c06f10b1140628085e7036a1a8408e82b713760e4486946a18bce06d4320801b023a15cc2c083910c3610ac88b88f7056e2604900893c8bcf04741cb8501856e06d432086a0836b06d41508714836b25f408e837b056e06d446388d111864a448be8813108249ec2088501121e235a280c11d056e0e549b988c1245623320dac11d056e06d428087a9137626241ca89450492179c6fd84110fc64dcc40192a1135d1ea615b80b1023a0dec3c087a902ba25ba3d4c2b7023a0dec94888130f722164420890a8a0304741bd82b712a225ac1ca89390492179c6fd84110fc64dcc401929f12b906d60da85010f52242449647a9823a0dec948917d1026202c29a85330a5221048cc8983056e49ec92e8dfb237a357441887a911c1140608e837b056e25844c48777267e204c420925d03f607fc4988fd907ce268a0dac11d06f60adc1d0886712c226243bb85510c5a495c99f8813101620344209199112649ec6fd8947128a24144d886eb135e09bc43b91ab0a0206d24a3c249056d219e15b811d06f6219c948917d102614cc3dc884110b2260c485c40524b9219e0eb811d06f60adc4a8890b127226c44ae92c5256a219c43591990f6e37ec13792c092171dd40eb890b056e219c8cc947a921307fc0fd8fd906b2256426e89688e2b25f415b898b136e04741bd8e01137e1dd448489650722251c48f86ef049237ec3f188930e2a265a484c9b7131638044df811d06f62422700c11d06f60adc1cb839512ca251c94882491c013ae61fe8efe92fb25f488b8573001e357c3f9914103f207f4204821292fb0adc14081f90ae6006c2c081fd001e10ac88b897d054a357c3f98667228240ec1098eb9086210fc7834eb9823a0dec15b801f002e006c00788e312de23144c0890d0eee202c92b919904de37ea4bed117023a0e441cb87f30542234c15b81fd12fa251c4df86130142092475c50d5a4022302869d2011289431e0e181bd29b542fe2d086a6a173018c9be50b58bb2065a5adc16716b5426e05981d50142) (ReplayFast.packedGroup 6 0x49ca918c59f29d221e4397872512791c063b287590dc51bf637e8701100942468458e470802424288bd117129948be2fd8a00a45b1cd42d3922b92c2186a52dc32d14b548163029204a42703dc749520f8e064ef24b7c5a712de1a9a8d7d1af124944be009912e92d305ec49a8969001202a2902c36904b947fe5b48689183547ee12d825d001615b489e5059a0b2456270fc40f1c3d47962a983f8a3bb15ac93951dba07224a24c5c98b114945ae393916aa3831aec3b751af8ebe0d9419051ad9f7a3e741708f24a34f469ca52840d28e946ae2a983f4a08b3eec8228f56a3531e0c49251a79dda3bd42038dee803f067c00f519f980e2fbc2938c089f9b12d424d4eb9893612e48fa432b96d20cac55945578aae1af42c34cfb99f6306a4fac9f5138e0cbc4f84c05980a3bb42018ef4980b102475c48e191c23f342018fd491c310241fe8fda89bf23845568c0509be30225d8cbb11845238647084eb09b230428cec95921d11f9602193a08a531f9429285291485464e0e989cc9de704fc09e8e089bcb3bcc09e8de4a30f3dfc7b4840d1c11128e25184b91e25460e33f917381f2452a8b8ce831d1e1284743516b8e621dba7b9cef31bd52ede3638ed686672edc1994e85a8c23dca5d2ce831d1a10c4742433386662e928b1c6132561455e25784b1095643aa35fc97907ed1aee35f86bb0b0d455614082b70752094c1b38941039538ae73a8e2b04d2386a8a4c6030edd411616e9044a2771b4c36c876e9f633ebc7dc83ff1f6125960ed89649be3103c2018df0a2731b2468d840d1c3d44de2fe8586a25f006409a5047922a060c0bb9046a22f0d9c0e551098e4a1cbc3b74ecf9bd63b342008ece898f018c26351039c7a102c83950f981220322366d0f90d9a1b2c86550fb83b60652817c453233938a671490af0806429a714c3fd081242da707ce0f0225385e9e993b31cbe0ffc73449859c2e40bc4c28e28a05f0ffc2008e2a934f269c81790a6a1f341fc363907aa1e725844a88620a1c3023468f825a97632ec41998ab8a1bf1e0c39e50dd838206ec0cc50d78ebe1d5437050d5831205f40e550d38d82258285cc0452741411e09a81caa05f42dc2068e4ca04b076c2814f4fa0fe0bd47a750018e5224c27f7c5a90c393fb649885869fbb059c4944fa985da3f2a7cfc93501513e2e2f5878b239e0abc7bcd03904413dd66a286e50b4e3a9206fc0f30041035606f80d503953d960ee8167032d3d367e082c702563aea39dc9490e753c0e4a0916a95f701b457d8a589df7527c8994cfb865a2eaa5e4d3ab00d905c60b8851c8a1b2f2467d850c977330041978bb89d77246419185c30bd936262cd8d889d63188c2654ea98d6a505274ecb8b00d93a4e48b82c89a0334047498f0104ce40ba749c26904ea3ac2748c3a50bbe1dba700d1110c9a363a5c5c4f309c22e2a680ce9d1a023f726dfcf951d4209bc7f64ba18dc61ac4164483b89b62d92263c4c7107505260a18149174205d44824db38b3e34825dbc32f06762eda6c8c1bb24c535be1d381270395356606080b708e1343e0ee890e99c736447cf8f269987137427b8adc98cb46ac91c91ac988b0d848884ba1800e24d44da4b8d8f0e15042b14b8790961fdc0a84b7b8ede154c9c04b0b83ce28ee0948152945716749f34a1d81860a524e4c2891d5d0fee22983fa80c3018402e81ca937f010c8a449bb8032046a4dbc175039523fe21788fe9363367416f8d6e893726c424d8f7909663d9224dc49b093a3daa4d8cf751ef926be04a81ca9347077c0b38391032926761a88154931710ac21486030a3926262ec81ca84c7169c1318d2d0ce619d40ad861a93071ad43734981930204fc09d8f249303384409e8dfc92ff1a7c4be86730cea195a4beca1d0d3d154e2a990b892f3154c781415b8aa6056a4b7c553170d25ae2a98a2a924f154c49349698aa64b5a4b2c55326b125862a9930892bb154ca0049598aa63fba4aac553274925462a993e48023154c00847f58aa61fd24a6c5531615252e2a98cc286b7154c1ad49478aa651f24a2c55326e124f62a994d09273154c6df49358aa6512a33fc5530cfd24c62a994f4925b154ca6a49298aa64092492c55329f1247e2a99162923b154c9c746578aa6195a374c5530dd1245e2a99278922b154c94e490f8aa64a9a485c553133903e62a980f890ab154c42a49098aa64a52482c55322e1228e2a988a29203154c8d348f98aa6252a47bc55322a903c62a980f08edf154c3b741cb8aa6072a478c1db270a054a471c5530cfe4ec2470cab309a62aba46bc7390c3d234e75286e291a3154c85c83f6919b1e34a8748c9805e00b479248c789b63192001c003021523162698a7a91874c5c2b691c2918315dc35248bd80320982450c9c90652273244fc2c9001a44f244ec25506ed21ee2ce82e910f50cae1958baa8d2f166c16f869690f72e849f3486f85c221ba436c58f006a0f62106c20d0b3a49a49f347fd8b32483c9f347f389c231823f2ca3b0a66293a3eac89d17f22aa419c8b608f532fcc2948bfa8bcf16e42f38c428d43467c55f84eb1861198661f84d91869179e625852d186916e62dc85330a4a31122dccc3b0a5230ca2b8c57d0ade187217fc0091a1d0aae1ee83db001245ca126c5350735092e059927683df139c0dac4ef1585))) (q (q (ReplayFast.packedGroup 6 0x395a0f2c1e50f260f0aa96c4c708c140160c6811d200954860fe94a4aa2f06f40e48156a9ff48143b7517f837645faa7cc5c523c953d62b583dea9df095c14a54c78c7a449c06394c6a9cf24742c354dba7b60fcc9c385cd0645534631e94d0a9ab1ad41fc54d3863e131c18e54d1818e0a52a67c38d06fe2a9a7cdc4cd25650ac675382b11f35532e13682731f19532607090b8a0d741ac25684af1eb152e60708472a96b2b143078ac8a583183c57c50158c02181447b4699a02a3eea255c69909564b047dd53bfa77e2fda896c3bd077648149889435225a1dbc18d9116a57f09ac7c647d781c24e8234cc4ab257e1f5a349c4d515a9159634c85650d2552ce4088889293d2ede5db8edaa963169c2b886a4a95f0234a23c28d288d529636b86d1294919d633a871f217d390620583fd1c81529647c8931217d29ee26d84f514f5527e3078646a9230e3c30789072362191a7d6c0fb06ed3d3e7a78faca227496c16544ab9d963eb413a907c87a707a43c783c2803b444c1e984ab00393df67be906aa91f09c478d548ba9024322a3ed47d07f10e165e983851839499e3bd92671bf552264c782949d33166c88747ef9d321fbaa42c3690731338e5f78c3b07162dc246ac8d519c551fe16b8fc6a8fb1c144bc53c7837e4f1aa3ac18b02fe072aa38c7670eba1b7aa30c18702f6072a9f4c2cb2856251292dc0f724b53f367e7861e9d7303c408d449b9d72126c25b8fcca11f1e343c386a2960f1e345834e858d6e1b7a477d08311de423c2178ed0974b2e947428439087e3d8a30dc5a712c21c7430d4c7d98fa4fa29c8d149084d369e9c8857d1b4d5136a2f8679203f03ec07b901f058d512e8a4842c8dc31e0c37054398d4e50dea158930a29317fc8a44485890a3fcaa14cd2d2a59505619d9428a8271c849e454078e3e4f22a00c8f9221204729f5c69d11f14f9e302860122754f961d386b712c1423e8418ecca103420484483fd211d4206201840921013a0e01b8e82a7071d34221532388a64c8c9c153d58f061cfa9e9d3ef256531c6a26842b08521bfc89d46a1a29643a2330c6a10cc22b0a0f7c1ef18e213d461a4c7d98fa52e45774c7d89b231f2741c02f00663a0a9e4c75f0eaa1b7a6d7c4cf099204b46d74fe1964e30dc5f78bb31ac62af27e7c5a70e523dbe4b0861c991f15f464742d79ede0bbc16b8f489edf413416e8f5c9d4312bc24a8e8708663dba74fce9f1d423f4c21b8e9a9d4310bc2198ea09d3f3a7c7e7843d1fc14f1e0dc8194a00714bc80140d38376034a6b1c1d11ac524e60ed8938a42707249094f118a5e3c42810c11d20413bf631e8efc90df12e4437416d8df605b29dec5090ada10b400c856f091d4c6e30b86150546001c2c35039841240e2586c1671619358e3148d6297470e5498d438187222e8a1afc38106bd122e07e848aa2af076ca6742f185de0bc47ac4f7d894e3df2835d15720d539b615180071cd93df62568f7ca76730745fa853718114ec619094231285439608e89b521f53f3624f8fcd21c905ae341816b22213416a118d04a7570ce460653a7866e0cd456c53a5880a420297dc33b06622a5a195c32b15234bec53f832915214bee197833516a5496e07d81ca98e307bc55e47f38fe631c217bc66f05ed480e08e89b882df00640b792faa3eb188c2664e6d8c5e496a5fdc53317f537ce7368df3086237e2736c43f086639b275cd1f51d72480c24d48c789ce13cc46340f981f225629cbc5350a62303a9c9c6b522d9155e2ab876e9e571e143a046c99e560ff4364538f812e10a2052c0a5014e00829bfc3651289343e6878398a6fb24c423c53718df23dca9b7c7610e814dae3bd83ae891b4b44246920ea0731c2c81c536582f603529acc97923c938961338e249f2b3a841358f94a03b09c41328eb49b0336046b082651a513f167658fad04ce4022772d01d1dca099c7e2420b841602029a5c5a70d3d1e7e3cf888aa64f0b249ca506381e2418a34fc9310d3d1af635e85d2a643402c76682671f5d3a467528e90a03f0e940e547fb8ff609cc3fd8269203d4c269848e1c80e300a40385309a61238b2985d0091f5a09a483e4481890230e27ccc26904ea3ada706cf991c1a09b47094f9984d209cc71247fb8ff63e5a3f7d47f0fde09ac1388f98a42b15ac90a530984ca394a80ad01504ca41f296ec941004203c40a952d78c0a09721e3d08b1d9a09bc80542f7878e0bda966c6050edd4b166f58e1104ea391a960c2711db14afe13982751d954ad613a908aa56348144925121a2424e9a953cea304de3e5a94ec25b225e253294cd12f04be15b48a08009001a04d2890c43922414a568588e53081a4322943d1a7130a09bc70b5281a34e385c13b89a6a4f33f64a078b96a4ef52c493b826f295d49de74b82691d553e9612e8fa504b549a6291917c86cf48148e083a512f247041b388d0a4c71eac70b8275234d2f362e186c28d9f1b3c5e6838717f5470612e825b0aea50da7b9c7850e7937fe30a8617129247026f2c7250bf21882544c6b502690cce993833315122aa2199c33326412c4609e813f1bfd2bee6f28f7294b72bec52d83391621296e52d8a6ca4bf13043b7525b8c12161a92cc59f0c39495e1b181caa4a316642ce948b1fe948f62d0872112793df68ab8f7ca473023c23045a58b4a) (ReplayFast.packedGroup 6 0xb1a8a9d11b21193f167e28271257d3ace138915304ca10bc75951dfa24e0a9214ec5fd23be0a728ebcca9251e0b321b6c36d0edd413e1528229244540762fe829d280654ec8ef4b8385920b1c07d91d6970308541524385870a2e045c14fa9808232a408d4f4fa4161aa409389549e7f40747724a59842a4f6a179ca5900d90bc61788f3f05e63ea479342f385ce0b9479a42f19e9e0bc47de82f31e493d863ab904e9e7f0ba417182eb1ec1358e110824497233cfca214b678eae51b25a8c22d27b5296619c833b14b12c0e92d82c495ff29dc5a68b6115fe358c5bc4a7d97222d9c5a88a7d1ac62c0a8dcc363032d4306860911d00cd14a629491b8a9ff060c0bb8904a97700ec0a6807ea7b300349ec54ad874a0b12a3bc05b270146ae1ad81948f2f15648d543b987721e5a731ce63081e102c86d4e639cc639ac1ff8e588fc34b8c3f091b4a7db024402f80c8927b1c74394893ca37328f4529852d149142ee85684332175430608e91b922ad26ce33f89b2a097157c91550498612449a7e1c1c103760652620c4e318810dbe27c84e113a90716185830d06de07140e54ebf9f863afc824843321820b7c82550a9a1521dba816c0c120594d864b094ad0edd27064e0846c930f1d644c3494ba4b6252a474c75711d135ee236945508d122e645c8d7a98ff1fcc46384ed09aa31fa35ec3ef0d794c2e0f9840b081232d2966d3612615497e82784cc9a5742cc0a849b1936234aa8aec145039543068608eea918b13ac46250b3830a05e40e549bb801626ea854d0390c7d301e2e189509367479c285925f136506b660581ad180d026e04d86229b371b1c6cd50499f7e412416f90b297e72e6c354868125492d4e5b48b53160a29fc6b18b948a4b4b34298852517e50dbe0e5836f222526ce33f91e091f726cc47d4b8fa2ba4e2a5c0cb810a4e2dc25bac437087a42a21c2cb8f16ea14945bb437d870a0e2c1be8be8a0cb4194a3b51eb825213343ab91eaa20b2d8c1cd8b82a1d7456495948fb91f643ac24a9104a59b4fb45fa4bfb8a622fea28dc1690a35488ea68846e864b424c8808324a3d71d7c3b28556971f14c42958b8ea373066c0b289b4a2e31aa4164812302a144060ce91d5241532963138ca4a0cb488c323504f8ebe1d943b38556a03f407c16447f3918e1fca6aac433087e440219ccafd16420ce452f4bc183023e7a4cfd1b91cbe11046f748bd82ee47aa1b6c60506da22f44a549999d821482361c6c3133e26646aa8bc09c6306448f94d55a0ca05525e0c245133317ac361c9990d86199c8b846c393321b0c4cf81db23d62f046aa905a97832ea44ccc6c3133e199caa881191332091414d8d51178206448ba920503b60a8c003919702ae280471892869333063c0c689990e851b0e333955122e2267caa881db0cce0a845e08177031a0e641d28245053649cc2b5856f209e47943348659224a1b0ca7f9286a09f55445e08667133e045c08c82a102ee0914939856d0ad60a6c1cc83a5031a076c1518007025233ec97c92869783267caa8866717820914939856b03b6545c3e0919723ca4a025e0c99f2aa2199c0ba82450536470c2b5856d262e076ca8b945b232e4794966432d865a413c19b8329178145c66bf82449753199c6a482448947128c8b8432da09e2ea41968c0c8947128ca5d8ef8aaa7385c13a87aaaaa305544cf4bc5978a01b45b4833116a5553e4fe954b943e0cdc528504f80da2d8c1988b4e9e7f413c17682d51e7d413e7b082d3209d535622d88d0a96f252439e4bc397860ca46094cfb8aa6072c46880c100412f1667d8329066e2f1235dc6bb249126be04889aea5f3500c88b499f8cc6267a4facad9155a0cdc53c499f8cce553c4cf82450f22465437292f9126252da450c8a113e952de2d78d5f0d4d267ea5b899f0cce0a8c15094d48a3f0fcc1fa85750a3d5356a6a952b1cae0284502552baa5637dc2048deeaa57102c2078ef4a9ab395c19954b78cce0914a5b8f890dc952deaa78667054609143f282a1133e52dc96693bb134d532e59f824917cd52de23194db14e1267e333954a93333e241224995933e26544cc548789de13b456354699c2e261413487aaa6371acca6a530b88ae072a984d52b0a914b364c2826d1c2d38367069308a47345248c540c58262031272dc43f1cb5485e0449238818b0314a34508999364b349af499fa112267c71f504185c24102850d4b721414276800871d12f24c6a84cd30b213a4264559509d86720cd460d4f3da42e3cf421e843f21393cf676c843b1da90b6e16d82f31e794c2e0368b69067629fa84cc33715e1297652e9098a117521c84546998d32532c985554f8542553caa892b91a8a0abc35a8a9189be2a3e5488a7b09ea136c1948a8eaaa3553caa554cfa99e2ae41c38a98a5772aec92e8a608903120495d84eb09d22b1aaa7c5eb257155360e08066aa97552c844840f1c7d552e204840b1c89485e845908708823b3251cce4905ea380a26bc931242d134e51c84d3148a135c52853a5a0823ebc16f908c9c8339049d28e3e89a713a42698a469ea7026c5008f52aa931ccc30f55458fee05523e5d545236d0cf619e87cb0405551e6af861ea7771e449dd5545a51a550e33188d6a907520c76b553d83264a32a6dd40f29b554ee92d82c89caf4f6c7ef4793881e)) (q (ReplayFast.packedGroup 6 0x2f408e81710b4203445868df30bc6529403987c1270250d47d08f5282e302f405d80b7260e036408c823f046a08b40f1807d05320a8c0b894171b060dac8598179077253e46af84650f1a358c2ca91190fde3abc9db93cb04e644845be8b7886d702dc05e811d0176046411f836a877302dc0b885e9282e02f408e80bb01b2046411f81e3054642cc0bc894129f21c0449d903b0546437c23494e10a9105c605e80bb016e4c1c06c8119053e08fc11a822d05460e747a791f9223201b41dc90b302e204a42a184650abe2f346b18b61272225b21dcc11d02320dae0f180732aa905c688c806d216604a45c540bd817602dc151819106d637cca9b836b016e0a8c05d8df30dae1b4491685e3022e03640f1823f00fa22f4281934529f2046403981cb03220dec983829f046a0a6423493cb017a51fc3b0863508aa07f40b88ef1114a46949df85b922f90dae0f180b7047e01f445e80d90a0653e405d811900e6072c6b78191260e08d414c82a306d64b0c96584650cf61d542bd82b9246223ec0b88427114a55821b5c23f01b2078c03e88bd1ade4c1c08c829f046a0a641518bc50e0202f62348d6308c23abca3f40bb816e08fc03e8154816f01f405b40b9822e401205bc0e107721fdc1dc81e31bde02dc06c80b900e6055c8cb83f9098e3fb446040b983c605144aa81cb02ee078c14c8351046225341b587ee816f37bc1dc8117023202dc81087c1224a078c14c8d51048a24a42b585771182173cab340b78546070405b80b9017602f48bf89b921ca15cc2c294631dbe1a94a09913a9bdf0ee40f1942d0532430498a8def00e6465c12291dd07f137be1dc8119022e0a7c06c81e3053205141188def12aa072c4a69280a50f13b4036528182ee05a4151928123ce15c43f7528191f6480e508945aa1830ee406c902103c61f0414c942d054643041228929267a498a860d0c10dca078c8cb829f285a49cc6bf856f23c223ecab0832d1e792f164638bc51c8143060c882a3285a1b940f1829900e655648cb90c11abe141c94050c183221b948fd90c1247a3a72860cd7f218147ee9459308a18347ec9435021822e04640f18145045237bc0e58177218137be0c8920321650ee64ce83b88007000c03843b983c60544810815522ae471c96982a3053208c446b83b907b60f742b5856d0016479412f94ee8773078c0a8902122ae0a8c0aa83b711ae08c496983b908ca4e1c93143b9a2ae235c0aa8151024e471c92592d3077253f42a483990e0637baa7ed1bf072a1c9c5818e9d26b253f2882c3611605401680289b7031a480a473c8e7174a12e48825067a806419c4a6555b8fee4c2a6b1c8f52ab519ee8f0867b259e358aab3c6e522da1a9aab2d0bf0e3e23da7f6d16d110d1b662d686d927ce3fb2245d2d9091654e2ab1c78728a94b1e4bc83f89c37102c2048e1a86c715dc1b192c69be70e7423c4defa6b2498a398cdf31bdd0ee639883b8a4a3014471e51a3a4a2468aab0cc3109c230e2aafc5ab169554ee13b8e12a213025c21550a98e5e1c948848291215152c63ff8213081a3a62460c56b1181344e4d3898504d6469a1b5c2a32961025604a836b1a26444a2cad25b2a75162e2ca858b21de164c876458b8b161634878502b84ca09cc815555d92520912aadc59f207525b64b688e696c301b45a68b61066212aaaacc6a90ade49cc6b1553baa7650ac74955579a020ff4109547f8ffe084c2008d009f4f1eac4c28267234d0b5e16b8fa728fd4e3e288938e9aab355421c90daaa9b38542078fd4a8af353414a94d128ad4e8e89093a2a217442c77a8f1b08763c52885d54d21da10f4885554d888210fc873461b8ebe1d5430d54ef9d321ffca76c4071a01358e2bb856f0bda358aa56cd4d0489342e2c68d0a9c7338e470e82df1cf14a9e5b5839b1729490e2d4861d283a4cf443f85fb0012490a917c2771d4540ee30e8b4b245d3a6681d8e99254d3e662d48b4a9d333e6481d42f781d20bda732c203291a3a62681c403081e340c73253b38ec61cf28c9c301232540661809019039e287a080c1c7020240b29cbc25d0fdd4416170804aa0330c048c98ab29ee309a480c44298a2e10a272cc43b08623dc26f7ce5f1cb210e46f7401f972e007a5fdc385220920de9d9939717f62fba3d4c7a90a6a20da5fdcbfb2765464e0eb919288870e342214e93a95a3a4a9bfcc730a5e319a5e0c04117814a6e04480c8a4eb01349c281972a9a42d2545ca8b155540e681c8220982f125479647718ee21c4241bc7a90a4e305a38bc4490e2e20dc4534e9196c2205c5bb4dff8f1a1b9a643c65d1ee931b6293853518d914ae298852b0a6e321a2f2c5e51d212ee61d38dfe974f2e9c5dc523da5360bc278cc7551e31467e1c892748d7b18e435e49838f1a260a8cec77729d9121605f94ee825b04b42424efd818e3bf206fc1ff01bd44de0fe9136932f001c15189969fbb1d5c8ce4f4d8cf23d327cac3a51fb93a463c58e909bff1e146ff4f3f8e5648f24bfc5a112fd3c663b0937e8a4b14948cf4f0d84d640421b6d44706d93b9635c91e6974f0cec5d34e899e7e3e54772409b837e071c04d44a59d123c642528f0ca943528470955558bb2066aaa8c219052951b69d79443838e4a8a95fc22929a20a92911d4470edd2f5e1c48383071e2f5a7d6c2c91f5a) (q (ReplayFast.packedGroup 6 0x16ac2d3859f074e51c45398a7106a62d32391c0e108d10c6623480e108d20364331861f0a8a11a40398e2529ba26ec44c859f0b4e357c2b791e71c661c8c46b8e1f03ba16a42d581cb063225449a99447254a482c5e443198b3e169c6af85450ade479c71980f11376226499787230e5a16a42d5876515120c645e4d43b179212041c48ebe86330c643544e338ece0724a388f9a9c4b198c30f854511ae387c23485a90b4e167c2b7817902ce058c071848f21d2480a70fc29f08d3198c2344e19a98e0a92707c143127107160e2901e9be71ccc9a54c179be612bc60b4df39fa212647944c21847e3082327c7850b421c7430a864f2002539a6f7c19f25a245ea67bd07520ee41e467b90729ac7354412285a10bc654820fdc2090e1607ec9f54d618cb64962544c925151134a69e58731080a102c86784391dd9344e28580f89a1f158c3c8846c989f44541f09156984308b43614bfb8cde03a47074bcd816218a47824bc58bf651ba233d52b28b609c41358467081e3e5a5e1cfaf256a3b325c7d423063e19e42c34b8ba43e488a26bc8f709ad2d862fd932496a739f474682691cf50aeea1382ba969b334469482671ac12bfe1978335169925f62d0897c94ff44a48438495212d29f63ac936e92db4bcca5646558caa23dc9be49558b8a38ca499c5432585249e3b7830d124d245603684d5178523d603b87c091ab07f44a0826104be030c4aa48ad84461b0a36ec66325e9032602b80c88dab016ca5d45b9881616e233dcd5f08e504060e081008bbb471c0f3855308c6079c96983f48b730ff47334469aa8e11ca233d4a104e23892062d3bf0c26031208dc5dd057a046c151846708d20d1c06c82a30c3e1e0c0ee80730b7205e4997950f0fe916e6151861f27924f52234c2a3057a046c233861f0e5e543c2ee82bd00e60d1c2dc436b80e60a8c1b58aff16a6149c53e44678bd21b5436e8f6e823708fc070811b08ce08c4a2d952b04ee09c49e244678fee177208dc2bd0bba064433d82bd0bba064496593c9053e0e6408d817701c20a641a380730452036448a8467114a3abc99383790afa1a0c5c789bb0859119e06c8d0f279222b446a819f272a3abc03982a308d2198435e94d908cd235603982a311f64f047f045b9a65e0364823411b8bba064414c82bd053e01cc02493c929be450470c811b0ada4e54a018914864b16e453f81d116d10af614f88d50bba0af415185710c3e0384039835311ea077411480d9064a1814859432591d20c9247ac07306a623542ee82bd0546187c397872501b20a64072817703960c4c9b0945891ab0af4460c2a32a8d0af611882bd01c2177403981dd053226ec460829f01b20d4c3f7842704b647ec3cb48c1857a177403981dd02ee0a7c06c83530396181609992b2857b08c42ee80e100e6077414c89bb057a0a7c06c83530fde109c12f825b0c0a4ea215ec46500e6077414c829f045203641a982bd1fb23f7a45ec60504bd0c463b783111ef11e5e84991d51299177611f807c8bb330e427c8abc8b9343840b392ea8b0b1724a4a457b8bba4f0214ec42f041903163088c2080fb01f4062829d01b2038407282a30ae21614889429d818a0a74118807311aa15ec11880c511aa0a7403e860b064e0a7c14c80e106d6148c0ce436b85460daa2bdc347045215ea1b5c36b254d16e60e981d914e9031606c822901c201f414e823111ea16e41a382a30c3e1cbc03984690f2e0134a6e85d9018a4aca40bcfd925651e5e7f790d3248516e603e88f501ca0364114829f01c20a6414e8231054615c480f861f0e4a1cbc46b832708d24904a6e816902c649d49b084591fba44e45fd429d80fa08c415181eb08ca16e430f8571267a1e1c14c94a901c20a7c11480d90f2e07147ec829d07e6490468947978546187c99e857103d601cc80e8353119a0fcc9208fa68b7301f4151861f11ae1cbca2a407d8462036414c80e101ca01f42dc436388ca0aaa03ec36300fa0394070829901b20a7c1188327102e0d1c45688bd0f061e5c2e748bd80e60a8c1cc8f650a46173c88288c112da4ee449988bc92db2da4499ce1f1a35230603982a3073646945a98e1f1c7122f65be836a902f0d8c1dc4797a40a445c263876e8cf747cc9a9436380fa03940708299046211941b1878d119a0d9c1fa83f3001215ac8a094b086c7119403e80e505320364114829f00e60d8c1a945cf9d32103c3ff4363857a3f641f9938706c61e5a03ec0e501c20a6406c823100fa16e63f78595a78e25342c2d3c7121d109e185809503950ee603992b880fb08c414c8229053e01f41a383b9084d15ee7ec8932884f01cca2c43b981ca036423282bd1eda3f64039943300d90af6151830b057a1e1c68742bd8616496c9f482c324ad01f61bd823101c2039414c80d9053e0c9c15182bd29de441488b8f6d037e065c291807d06d61844748436b80e60a8c5a9839b14ea2bf40e9895a857b498c03983530f1a1b7c35a94ef2532445a0f1c2bd189e183c626417180e60a8c8b18073054652d205dc0731fbd02e635a935280fb2dac40b8b9480e702e403e8073047e545a05cc07d0172556c03940b980e607240f1807d02a101ce0f18073014e02e405d40d1936a054a05ec17722b902de5c28b890c1a2dc2039c0bb022e046405b823f045a01f414c82a301b2) (ReplayFast.packedGroup 6 0x3e025b9c0392a0d2db61f18f3496bf2db45af8e8e96db2db43918f8296db03841348f3b217210347b54b5f84ea099c7c18f3b081a198c7cc8f6a8f3b187c070867a89a34ff43ce84610ebe13425acc59f283e17b46038878937f282c02b805921a926c617a820c931b3534a68947928ad25de8db847282c30e0c0b04965825e0c7249ec93d22a6427a49ec93d212e1284843493da236127484247f3846249cc2b687f30302042c49e920d01e124f63f99319030205d4046810b0082045c2ef47f39aa206340c7818102ea49cc2b785a507c6042c0208bc1195202a40e3808f1f5205147a78d6f0252452c372895f057a146c49e91b70fe524f6508832d19ed1db60c787428ecf4a2453e88f882174d443858209021608fc12093070d85042e3b3870b0412042c49e82a30eda26341d283a7031a48f46c5493d84662ea2085c7670e1608240858233137e1b0a085c70b04120274122810b2676039c2b783e08ecf08c4986935b02171d743b3876d0dbe1d8c1d283a3031a1cf449e806d0216366c6ce493d874a0e8c5eb89b08edb35444b2876d01c2090497a95170bd624f24b2c23f0ed924f664d83a7074606345388d808edb4864985921903e602743b68c9b081235ac06e86dd04d2376a35dcb95054627f2327c5870bcb087435d4113896a00d408991bb07b10de62d3864f12790966039846c849f30ec6198bd917662db4618414797ae042e5af8387071a2d62030c1db00c2042c1278061133a042c03081c712ca076c419816700e6051c117893b0e0209641bc829512ee484a12cc07b00c225940a3893b16e60e44380810b038e076c03980071282455412c85e505492dce0a3807312a63de495249658216018436d824102a9042e030835102aa01ec0ed806106a2054c0aa88330dca473c0e3816f12ca254c1ca83a5232a2e843c589311b6e351435991a106c2268c091812900e6001c4a0809904b23dd49a29303026e42048c88b731fca2e94174933102161f3c82a86651d4200025b9cd6316e613545b84d6397e62fbc1948bb297e7305c17482d11e8212547a34ba180c20d440aa807b00c2076c1a8815302aa20cc37291cf038e05bc4b28953134601cc8aa82a492cb01cc7bc416f82ce3fb2030c3510232045c0b383a503b601cc00385df00262e8470780611b061adc11789770dcd01861d281671742247c03081db022e04642ef8089223a467c03980070026383c4b2928f17e61bf40b793950cf219f44bb86e2974325940ed83a502ce045c08c85df00c254dc039912506e20e445f985eb17423bf42384bf38dca473c8e4816e92cb076c1d28167022e04642ef8061011a02441298259255e467c6b78965072a2e848ca86e51ac6221c4944ba180e617ac15245df80e6001c42a8b1480c3045c0b38073000e06446ab80610bbe0dc45d0818f0322046408b8167074a076c03980070186094c8d58b14974301cc152437182ce2fcc1b840618232045c0b383a503b601cc0038d83224a35bc03080c3205a43e411791cf2549177e3c585df06ea1f6c5d045df8bbe473a7fbc2a51fdf0a241224feda89a0de22e3c8870b8d3f8604e80cc931b1d9c4c692f49fbb199c80a952108b23f661469206838706fc0e1911683d31e240f44fd1a4a23fda48bce4905be38ba1e1d25f0392155a0f4c1e90785071648b81c49f9f0bc40364a9d8a6e2a727d7c587131e12127d5c7650ebe1d5c004800d15113e7e0e38bc11f3e00e49254fa78376071c0a94f9b8032002c1298a1c8b37166c01493409edb0a941db82449d93016c03f4e3b9d924174204906f0482102c71d4ec99eda3eac7cd8ec904ce09d480390710cc63e627cdcf6d1f56038485c900704d224848384f7980724e827b7c6b70dc13db61f1905d046638ec11a840d20dd22b6119823111593d9e118823304463d961f186c29cef061ca6a94609cc33d9473b84091cc13d96205840f21dd3d662ab92c6998735c447e42db85b6514c7ac4339aa5e4aca179c2f306720cdc19a8a6c93eb27d466193a72755330e036833b16c52dfe2938cc316fe4c7a3adc74321661d6c9d94f63823a1e0c2f185e9296d1d1634d88048a331d5c28c45838e8a160a7a9c007001a005465490b49e0b3c1465482ca9e531be49e84f05a3720672776d457224d04d665481349cb353dc72c8f67086a3d8a3a2d3ad20561d141328273085e40c261ec54f0a9a30f276fc21705493afe1528e91851e0912742c1f9054a088ca444e7d931e0a9240dc81b07b139ee70c846c9ccf196c99e932a9c7303847d44e3384c2096c2ba8601075223e23b5c7650ed6261c7e78a7c9c4b0a941a694c08e7f151437b8789072e1cfa70fc1c72a592d3676b84091d9922660f38b0b06b644d21b5c03b02a50c661339012857b452c47d407d874e51c41a940758cc6187c18c846900e616a42d585a70b3e357c03a90c701c601f406bc6e5257101d66af87230632387c23481dd00e616ac2d3859f0ade182c03a81bf038605a4071817711d24d4c15e8299220244641908a7106d501d639183191c3e11a40ee80730b4e167c0cd872f11322d3403a8e85057a035c831407580e60d4c9a986b5023601d406b87f4969b11a40398e1f06321c8c0ee819b11320e542b7920b1abe16ac2d3859f0dca01cc5a68bc9a2ca4aca5a6c1dd0ad6038c14c955c9133)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25fe002897e91c7001447148d1800a23422a9c0050aa525e6002897882b700140ad496b800a25aa4b0c00512c12576002895c92b300144ac4951800a25423fac0050fe92536002894c86b700141ad4947800a251a4a2c005128924d600289348cff001433f4931800a24c2496c005125924a600289288ab300142ac4503800a140a48fc005123d2476002891c8caf001432b4855800a2152482c0051209228e00288a29203001448048f9800a23e247bc00511ed03c600280f08edf00143b741cb800a072a349c69309de138c63046938d262b7a64bc005230530866108c911fde34b498b47d780121f5a648c0e10fc9308600281fd0d46405436b880512620a3498b4c1785a20ba47a48f4107fe3d0a5d3c2eb16bd2a2e0e7922886930d246ab8a8a86930d2435b8b4922da0d0c5bac06107312d261168d8295170abc5454aff83b64a5a567c1bb252d2a2e6c1807317010b0e90483490d6e1e34a7286e3160e0b0c85f4a73800a1e3403b82410dca473c4c19525258e42021d8c00503820a2c833433b86760ec24c4caff10f9232e00281db13111d76002815500f64b72385c0052871147e229851e8dbb12b42578b5e8be300142cf86d70da2178c4b08ef1245510060e0845713310f261e4840507fa392a1e4d0a708163932171c3c91eb60b8c9368e8085c7100479382e304ea3d7a234c0452a0d10061e483e31eb50f262058e05081209047ae43a9800a4df21d3d0d908aa15048cd43a380ea2c3a171c3a31c0a0b8c7ae94bd08123d6a1d2c0db08d10e8e92082e31eba10347ad42e3a48209047ad840b1c09046e002811a853b0a741718fcb04ea4332171c27104ee3fd214ecea71e3e09cc7754251800a383a105c2e3059e0b9479141f3982e0b8c38d414f80ee053a085c10b2475072674f8e891d662dd446541bd937a3c2a03ecd4f27c100fe5f78c0f0c1a302a002c70b041207cc01f807d048a212c002407d87c6001201fc20b007e0f74002403f800a012401f81f3039206f41d1815100f9082ea92800483e7353c002410b879202148b340e7974e2a2c567408180ee01ec0104005800a09440738cb5046607cc040810b19d507ce073800504a232d40f980e7000a094465a82331a7a09d46ed41f381c61b72073c40903e5001611a8f79000a3dd438583a5074e0e8c100829d041633cc66a80e7199e0b7c11f8b4919a10bf62fd9060853b0904002825104e2328a128c40b03e500160f98241046a325c11a823f04823dd40f9829d000a09d42058cb8800b4d240f9870b0eba06f41d4820b19e633440738cef1922333c2cd826905fa10043e48ccb268e094466d8823086217c4002932d06cd0a761208f75046a308411f81f3039206f41d4859f14e6235c5878c9d041633cc6688ce719be12cc175829c993b099c2058c9c9ef309040f98c978816325a7bac09d021608d40404f71923a1b9a7b5cf6b04e6099479c4f6b9e6609b47904f0f9e1e524a7a7cf6123e93d362be842c9e6314241844f1d83be065266bc1630a2e335c8914b7596ea42ea587c5fb161d3c561398f308b2b3f0c2ca4f0f9e1e09cc7b84f0f9f2209b47df4f07a7c21cc409c8ba49deb4da4307877323093b166f3953b1c393a2e757894d25ae50d470f876e929f01cc0f740178142253c00b4df78b0e25244b087409b4f311413a81f71c6a0f8c7ed4d55a77a4504005800d1b4d165e2cb884511223c52622c1f71c6a3bfc42586d9880a37da1aac9c91d3107de3058d55086210e46e482011e0e3d3477a861304e63a64773884b0b2e08040fb83dd07b6002c2b68fef04bd07de0fe8ceb03ee3c7489f8737237e002c44394470db107de3fb8e8b20ae0f741ed8f0f001615b462282611d8a0d540fb4f4d9aaa10c49368f071b92064c13990ae9e2b184ca4b4f079aaa10d421890e7087249b478a4dc99aaa10c421a8dc921ce0f8c7f54dc99aaa10c46e48f071fa93c6607087f29e0f355421884391dea064c8578f070fca09b48144f07886210e40708ef49b93355421c926d1b913a8e93f9159059137261f18ea29aab3724783860b1aaa0f8c13a8fe29b9349b486d843b21fa372478c8231031e3d1e11981549e333f8c0c98273217939ae32c84729b93038493690db087643f46e4840b137e39aa00dc01b1f5d070e0e081c28c0318047ec4eed818e3bb25e0c10b178131b62988c6c8293042c0a4490b8216242a2ebc8bd0bad3a1e3c38e869d9300fc7644c218482308270fc7651c3d1d8e06094e0885340642ad9192812f025c21446378ec63c62242c63709093cee1518d809e6b06044dbc10b136d3cbe8d5819a9d6708047594f2d8b425292789c5a11e9902fe05f916e9d431e1484e4e8f8b4254821c1c383249d3a1e37b946a9c1f26bc12f4e0b823a076caaa4d9d86a21b926cdc6a31cc112962528d9b16be127c7894d9b893a12dc7434d8b9e5e362c79a849f1fd1362e24e84b71e59360603a8b4a94e717f453992f89ad701cc2394283a3320a0a6b1cea31f2e09aca5f45f78bee18fa64dc3191f71133626684cb0b9a0fda603cb27186e30ec9008bd897af0d445054b9584d2405a5afcb5f1ed6102c2048b949753187c2b88ca908fd2d7e6a78b5e96db038c2364b5f9f022db45d48b5f1c152ea64258f6b048210247c04ba1811e001c01c89bf128243525cace0b0482) (ReplayFast.packedGroup 6 0x157c091924b238e055401f83ab0a86357c0ed80730bba332c74f938119b63c7c2b5857700c21a7c3508fd51ee100fe01f834b04150b0e0ed8073000e051408b811902f23d0c81682598aa60fd2105c155032246da04ccdab2496251a01fc543013200fc09481ad899e54e47729532807f00fc1a894408133150c6af81db013251043c680611e3e016c092805f1a55026601f8543047a01f60948073000e076ca988d2b022e04640bc805f205a33ec266857723cd00fe2a1835b288201846af878d03b601f40a981251e3e071c4a3812302aa212c16182c514ca026411d86c90cea00fc32a8258807f01cc00388871e1618940aa823b0baa212c2918463037a06b438d803f208906b61058bf3181e00fc0d640998dca46548408c17126253cc470407d86b651046af82c300c21e342a18073000e076c08b8119031e06440bc87f71736177c0098f1f120e071c0a185c708da06f403e86e5232a24c423094f301321fba03ec0131e3e1fdc4f39441126e01f49d18731080a299420582cf20a129965b284d516c5279e5f784d517e124de86c8425100a24c435886e2837b50a464781bd0dca36cc23045c78d86171c489c29b0441241e2a1835b288201846af878d03b6045c08c81790bbe004c78f87f7032201cc0038f43205a17ae12c85eb028e38a21adc54300e6001c0ed8129232e2c2c08b811906b63e3c81684cd23ce15dc35c941a8683357c35142b385020de2069c34114ca0acc0698fb91635226640a933e8e2352cc486427f864e1b92069c2b3064e5304069878f05660c9c1a08a6506f2279c59f82a116764d3c4798b0106f62c5c377806f04fe0284593427f8c1e03343d987dd112609fc1758906856722647ee891316360acc1bc89e701660d045328a8b0f6620d41bc89e7251a148c5939131082624dc59b42b3965e2c9c1a08a6508c62cec6af8b3f0566138c59a42b38c1a244c58d928d0a46034c49b8b370dda0acc3b9888d1152191c38885d516731a1446642b386f2279c1a08a6500de1ee4159491386f2279c1a08a65039e034c7ec83ad102620343dc889311321e34037914d165e2c9c6af893308c62cfc59b8f111675226659c8fcd0683034c1a8889906f20a9406989a1068122661a080d30bd60a8458d88991672034c9c984db166922661bc89e703ce2e342318fe3164e2cdc84d8b2e86830de44f38b3f11322ce44898b3b0542118c58d8b2706822cba489c60f0ee6034ca9b852306f2279c0308b17164e0e1c37789130142229e45488a70e2e1ee444480cd081a527a44ccb3f01a60de44f381d711312cf640291ce86d704a40ed88cb06d6465a44cc061162e0e1c3779245164d034e1bc80d311320a84236489981a62cf458d8b270ef60de44f381d5165e02cc44c83b510261ee405080ce9443154c68b4899866e2c02069cb3d09f229942708b3509e62ce4593848b06f2279c44c8b1b08c62cec2ed80d3064e23f440888890c8e08fc0fb40d3891604a4a3382b7226a01ec03b80d308b6232a069c1290996034c2304899967a13e453284f31672138459a8129056e4a347ed8a21226a226401d80c108b6034c758448b8252079c22984570916072a7f1c38d1fbb357c59f4fdb869613e4532437985320de27eacb4f290a516a546c24704f119163228a8d065229e25a7c389071a2e22322c335065e2d3a127c24f16e10de67ed8fd516722c9c1bc807314ca07441518b3b0c8a11945974fdb86f23f661c48b009fab01cc7e6c4f514c93ee619a8b009f5f0e34a554f9f970a4ba463a4df78c1e47da1bcc29f05322c6a188c735023a0de210ec21d0436252418845d3a512174c6fb4f71800e0a944c792829e430a441524e6585a20bac71d4d8b96a609bc13a8f209117222c73244ff9f663ed427f8fb6894b12941524877a35a21dc5af82dd1c7521de16f88768c77263415244a58c76554224fcd8b094a099c13a8f39206e127c81a4005800a3dc26fbc0051bed3a2e0028e8a9f3300147ee4f97800a4fc275cc0051d71177e00285de974300145d04767800a1d9a1bcc00506f126fe00289be96b300145ac4f91800a53fa73bc0051ced26be00289ae9f1700147cf4969800a25a2689c0051a253d660028f589be700146f94f83800a44b244cc0051131135e00284d6971700145c54797800a1e5a2cac0050b29177600285dc924f00144934f81800a4b1a213c005084d071600281c4862300141884655800a19527bcc005215102f600280bc812b001404a4f75800a4412695c0051a553d7e0029564960700145814f5d800a4d2a7adc00525390db6002836c9e5f00147974f49800a412a4d9c00513653d0e00290b29e8300148f5494b800a252a79fc00525993cb600292389d4300147504f27800a435267dc00519f53c7e002947c9e1700147964eb3800a444a74fc00529f13a3e0028e8e9d03001480a4e4d800a512a707c00528e9186e002861a9c0b00149f34ddb800a45ca69ec00528c133ce002914899df0014a004ceb800a4e42673c005286d31c60028c7099bf00147e640f9800a03e24b7c00512dd155e00285568d3f001434f4cdb800a4d6266ac00526c93346002916a999f001479f4ccb800a479235fc0050d7d32e600291da996b001489d4ca3800a409264ec0051f152dee00290f295bf00145bd40d5800a0352131c00504c5)) (q (ReplayFast.packedGroup 6 0x32cc21b951c896f10cc20c882920790ad633582b4893f153c2a5813d09f648dc000449199da0904649448f9aca09946c9435b8f1a1e9a011c0e10cc6008c04e860b0c3e1d442a681a703661d2c2a58d5f26e6320c8b48a488047198c1ad833d0bf6236499c930f05f2542ca8391890c3a008c021861f0ae2162438385450e7e357c15294d1042a08a48eb848f1b5a389c6838d73096e2fea247c33d091e12442068d1910de35f2248c33d0a96346c6508c95193e1fc45b4448f896612e468a435ba5260a6c6c0433d867a378c1ad872319e9105e381943e87eb466c088855f0d7d0fce2d58b0e86d3198c6c0435b867a378c1ad92411b710d6e1ad8cbd067a378c331840d1bc2167c11a8b4b1a8e099c6b6435b867a378c1208de1297a0d6a19ec33d1a8e08d46f0833d1a8e0da465e840d07c636e21b4c33d0466351a19ec3691b72102c19e43718862105a1b4c27524da33d219ec33d19790d6e2048db8867b0cf413a8cf4867b00e406e8269274235b2189c31b06261b0a167c2cf155213bc5f742cf8a9600445fa42bd89ea136c568424f96fa2de43098b9c837b37249e7419582d2076c09485031e7e116c268415387b615b41ee800b02a606f43fb884b085a065400881db00e6466c7358cd11c3e2e1a0cac1db238e0652117c2c522be0b1a0dec84b0fee455a0a9c0110a920f8c0ed80730fee0f6ca92924129323d4c2b6856f02ce123c956849e8287437404c412384b20fcc49681670e0902de32e8b5880fb315c93e8c68807f07545254011807e08f401f81db0246071c0a980b7032246dc1ad80c11aee01f46af81430d4600440a381ac802300fc091805703b6071c0a980b7032201cc0038011018243e40e0807d254a0dc492a895f0ebe1a046a094650c9e08bc03a85b2835b090471441439abe01842f54123816e0d6c03e803f00e6048c6bb8143032600e49d08241046611b43318e2911c209cc13293d68287048c039846d007e02dc0a180d103b6054c0df90fb1abe0a841cc82a10cce00fc05b814301a2076c0a981bf21f60d6c0918d77024e150c4a3807d00c246fc874832d2101048e01f807b016e157c0a1803f03b603440a98073000e118c09381bf0a860d6c03e8d5f024601845818f1f037a06b487d8399075608cc120919104821b1409b88e114e63a0c60b833c84172fcc38d41ad83262e849a791de824702dc2af81db007e050c0688153024601cc003802108c60d6c0d68193174202349a78eed054906b605b855f03b600fc0a180d102a606fc1ad85431abe01cc00390fb035a114c78f8cdb06d228020d6c07d007e02dc0ed855f08c6357c0d688f3052e08cc30f8e8b2aad06b603e803f016e050c068854306b6076c4a3834121d2054c093832d048242020a1c073000e002400981251e863c0a05bc03f00ee00fc0ed80731a1e02dc06085630eb25274946800706d603440a988f1024600e4777802108c2023431d40d180e6001c08c8143119503060ed8073000e071c02b80c101a102de11e803e813301cc003807b00ee232a03ec84b007d019e039800708b6016c465403f83b600fc033807d0fee54cc8e38c4f0ad6332a03ec06703b6026403e9533238e3a7a03ec03f2a6e527404c942f00ce17142f685a1073a01f40ed85630eaa01cc6878453287e1d5c9468d5f23ce472c47d8e9f065a059c127409980fa00fca9b8d5f11ca366a03ec03f293a357c30f81db0ac61d540398d0f00ce114ca1f845b2a6e4a3409b88a519520bfc03e8d4d07f24bcc2b58577092202640aa95311cb2049ca7192150b16398415e8f7104623dd49d6913912ae3e7c05b806d0bb6441a04cc07317821fcc0a2824480fb01cc0948bc12a65019e01f806722ae076c2b1875900e6343c92584612a0e0114a4e91c702aa4b643aa953700fa14746ed839d058501f62b187591a1e1184a4e928d0612462c2b6857d1ee1019e01f92d903b601cc68785630eb21d54a9b949d251a357c003811702321fdc351902d08c201f49c588fb061202644658edf00cd02663fb8119022e54dc6af81db00e6001c0df8127028a2504196921703364c9c1ce899480fb04640398007022e40b423081db1b56335c3b18941039500fe2a1803f025201f40d6403f8a86076c04c82cf02ce0fd401f8155041608fc161c4cf081216e201fc1db0a860264167816707ea018401f83ab1abe064435182c3224a19548818975169d0b0e0c78119022e076c2a18099059e059c1fa80611abe01cc0038145058634ac8168f4508da199c3518e612a56398c4728433099f133c20284031cb9133e3c990d0859f076c2a1803f0756357c0398007059e045c08c818f03221fdc2678145058634ac1e4902d1e8a1b3c23686631a51133e26782cf0fee046401f83ab0a86357c0ed8073000e45fc0ab9125162a04942af8f1f1c8219542e385dd08d9195619684ed1229177638086e5126e1182267c2cf0fee05e40c8803f0756357c0ed88871996051c1e444cd86a21a8a167c07303b6150c04c91c707ea0b3c236866703b6150c04c91c707ea082c0aa8d5f099a064c1e492ef279608c413988e0899b471c01f83ab1abe0e6487d43f587ba0f6c6a790570ad6332c68190f5080a39ba167c99d08c654c4093924b02aa076c2a180991abe082c3518b0325de43a49e580b7046253ea105d531024a) (ReplayFast.packedGroup 6 0x8c19e82251a3a32ec3f98d430812377412183fd1b1a370c1758643041a10bc6e64225867a1314247840910ba00dc411837107fa089424b8c950fe6326224bc23b1a6a190c69842259a321fcc69f402f867a025c018802319e233a4649843b0966540c24b885d006e1e6c4118cc506e233841128cc90b8e3374204864319d900ae01580e1006200ba015c097006200ac25c44a1aa1a34ba247c599091d00ae015833d095a1282262c43b2a0512e60708cd88943038424bc33d0b3200c40118cf119d2123e21d881b2a0510e6047808d091d025e01184391b6a025c0c98d9304da359404b80e1004610e46da81931b261f941398d2e8917102c1fe8cb71956114c2e2938f11a110e621c848b081632b42048cb707fa32ac2298955271e466c2b085528917102c19e84ad004632ec15a8409006e11f665b8235193110e619e809701ba26fc21c84ad081211f41208dca88fb03740a4802308fa347468c82b5047600dc67c447d804600d415a82411bb910e606e89bf1742004422b919a812f00c4011833d19e2336404b8cc1006a12e415a8ce1081233b4205847d19250ad61b8882927b9025e0188097198a00c42118031067a12b42048ced087233940118cf10b26090c66986cb05d6122c40c881d104622041b88695056a3382245c031067a00dc256840919da008c67893dd19c211f61fe864319b910e601b8031004633c419e84a1113611f42cb82eb19a6102c2048c93048633b204bc031012e108e2058c92812f00c411d803d881233b2018c33d0a72164c2ee803d006210fc44d84b7012e089c6e243cb8aa2153461483fd08a636ea113c54b05ee30d204bc5dd007a0cf429c843f0796025c2c984b70812372c2058cad0476089a1e5c0310b2610fc1ec881d10c2125c13a8d3b0812375c11d840b1965025e2a68509186500f629c8439007a0f8c04b83cb044e108c71a8dbd0806375c97384051965108e2ee853900460cf42a58709088209d41378d25061230ec7438c34879735546a7884b1b96103c6564097807a10e429c809707c6089e13a8d34812f00f471a8d4f1096415c6e8858d196100f621c85dd067a14e42c9854d0a96369432880971b520f2c336847d108e1e94412848b2336114c6d085c71aa600f418489ad1aca17cc2b485b7044e36c201ec4391b4a122c19e8539012e36a48cd84531b42115c2ee847d1092217c24b8dad108e2094328854f0a9614442118c61007a06e4265403d8b8e354c0fc81cb044e188c6d8803d080e329a245c33d0a72177404b8da908fa212442f84971b5a150c2ee8097087236942a8854d0a9e317c629848b08a62b4ca9184f918d50bde2a8854f18623094229848b2a46176204bc4391b4a177429c8023067a025c6d68709088209bc6b282f706123a1c61d42f78a9630d204bc4391b4a17742a6854b0a12319c21c8da51e62359404185390be6142486c8f45067a164c2af85610cfe238c8f38d07005a025c2298da1080636c400f822d1ae60bdc6a94097812e33ac26281ca8ca334bc13a85388c9f114c6d08403080a54146d845eb84ea34ba21cc5dd067a14e421c855107d620bc43095030bd636b42a6854b1866150c61a45eb84ea0f8c6a7884b1a7e103c64c45dd867a15942ee84ad2a361fdc6d645dd8a720cf425685dd0fee064413b8d928bbb12b42588d0707c609d467c45cd996209046e845c78aa2153c98e45b9887210fc6d2458d880e36ea2b2c4a90679152604285510a9a10dca8085888a73008c29c8db50a92212c65d4549804614e46da840f1a9e377229cc023067a16642568409096e37746e6849f87fa370c321840b1975125e220950289231544612448f9aca107ea8a8da4805f038c64940238a92107c9208023067a01d4247802f0b3212b425b8ce9085e1024676865b0922102c5158c9304763312248c54d0a96206440e882310c2545424f8538805f01d42a6854b19b2341c6d6843709521064418882f0fa2218429c87071afe34bc01784911b62103c20188bf194e125c6c280e30da9124632d92d504ce3592247c33d004649042a48491092e159420184051b62329c32d823b11ae36042478d2e8acb0ff424bcda10aca3372248c58d00ea162c2a4841f2482008c19e85c7136612446d4849708fa212441695150b723592248c58d00ea162c19e80232482107c2a485c713662dec2e6856519ca1a4423e849110921c1c41693372a2a44dc66645c79a0e1594660458d8cbe1cb430f458b8ca25072248c33d095a008c336847d108a22442058d0b092115962cc84ad096d152692083a31b4a10246e58241081632b220fd2410746008c19e841f0a9210246d24549867a008c1d192410962107c2c685650a92162c41784192a2a10dc6b285c71b59162e2b2841f0b1a152443085891b5a162c2e3d5431b2609c469785ab0b73198c5a5458b8b1a152443085891b5a550c6b2826b1b2516262a6854b086e14ea2b2c41f0812336220fc54f0a9612c420f8ce119da167c32d8d61169650742fc82b9199a2404362951519a620bc09e885109f5127e666870725a9107e258841f1b96196c2cf8d61283a17e415c89010d8a361c176849e883f107c2cc84b6883f02146d8865b0b3e15442a68d5b1ac2507438385ef0bf20ae420f86c5120220bc6c2888105da15922a4c4b9096d133e2a6854b195a))) (q (q (ReplayFast.packedGroup 6 0x152c2d387350c4237942fd923f05ee310a0dac02300a606d215cc73312dd06d68cd80250a960ae40b4842f036a30d41d383ef08b6328c0f743ef812e00942578d08874f0ff401243578cd21dba0dac025007a10cc21f8dcd08a606d215cc0250a9a152c62183d718cd06d61fe8dc2832b129c68a4097804a00f401185510a960ae404b8195086610fc17b8dcd0b62169c3998d79032247ec6cb81b517be32fc1ab8d68836b025c15c819505ee008c01e8025086610fc6e68733109a108c2178191023a169c691899907de13420cac023032a19dc8f080f5012e15442a58c2b12f6108c0b481ef1946046481641958846025c15c80230a960e9c61a851b032a1c7c29081bf0a963fcc2768c48832b0ae404b84230a9630d428d855118560e9c3de86ff032a06d2211c0970a9a152c633842309de2b9a211c0970a9a152c63380970a9615342a78c7900464b9482984ed190903b68a380ec812f004404b42f7804a00f4219843d1b8d025e15c8025007a0bdc219843f087a373404b8dc685ef0bdc2a182b9119e50fa17bc54d09410ae601182b907960bda210c011265d0f2e84792c285ef0ae417b83ed0aa2152c615845308ae115415c82f707da0e9c01283d50046152c1e592e50a2a145c3b1842112f6108c24086b511ee503401d82c28847152c4bd83a700462e4c48f8f610b420b0a1e5c45305720bdc1f683a70a9a152c2649523099654e43af81bf0a3a319c64284f115cd0f0e2648b6709950e9e2a7854b187d0bde01185fb05fa169c17b867723c24b9419e8515023a155c317941c85ef008c2fd82f705fb169c394865f0c310bde012802305720bf422a82f7085e17ec2d383a70e6a1c7408e8556874f33fc01142fd8bf6169c45c862085ef008c2318bc48573008c3f6842308aa114c1e1846305720bf41d342b9807a009421f855f00460bdc24a83cb1b76143c2a082b909ae37421d3c023084611541e1855f12620e9c22f43c3804a10bc211845308aa008c3f68025007a36bca9195390eae1d7c8df8df3023a0f0c21f84808787115401280230a9a152c6e9845f0b4212541e1842118cd108e01187ed086e0444211854b0aa23154a91953918b613c4565442380461fb4088843722a236bca9184cb0ce64cd48df81c708461fba088d19b271e04442b0855f0aa61afa22fc0250812377221bc0250aa2153c62883d7184d10be2a7854b187e0f5c63043ed804a00f421f843d1bb10e9e85f8479074e3d7a19ec67726250ae61ff8024848734ec2a48d34804b00ac0124237a64a16042f882b8804b00f401180251b5a08dc6d885a10cce08b46a982431b4a10dc217882f1056218441285c71b42171411a85ed1a5e1b5c36882751b6a0fb44b081a88487199c0118243067a2d846da43f18cce008c2d085ed0dae1b441208cf3194e10142c38f0b1b4219dc22f93cc8487199c011811d02b20cf46da41598b4217ec1218d210dae056438e891c87db15342a587070a7d08de01e840f194e0fc411b8d2f091e0fb46da448f846e17aa1f8c4031b42103c65385d5004a00f4247885d104612e4a3b805b1b5a008c2d383f10e6a1ca438e8ea1023a35ec7c0876f1eb2114c26085ef1b4a34cc6d443f1a8ee008c262865f07e1123e2078ca708063684a3b85d5004614442478ea10cbe1312288c03d097312e46da448f881e329c2018da10baa0094247803c898b3d749a186e6891f36b4011854d0a960fc438387291af6114c247853e87e3008c2d38d2110f24ccc6d29303130610dc4a78472804b008c0128db50e660fc430f40318e6600c21f8c0250cc636d2012c03d07e200921fac45300b60fd21f8c275115a34ba012c03d004a0fc45b68ca6897309d4a8943f18bd60fae11a840f1b61009601e855107e2032c3278da50b7202141f588310f5e038c653802501450fc61f8803c8953100c6d843f188e6157c2b0854d0a9e3c24008854307e2317c2778adc87e3153425085b908a6008c1f886b51b5d1286619849989de2b021f8c02312fe36c4201840f1b42329c229845907e2116c63d85b901f2341c2ec84991b51125e2a1816903c2065a247c4371b49120e33184358e6a50a2217c4370831108e023856100223ae21f6c02304e2099c6c991d91ac90dc690c8da0867b08d42f540ed8ce203b424142438bf60c440d4403d8056336401e82410056108c66c42398b4e196ca128030812f008c029c73325dd00c632d897f135200be2fc88f680575494011c031004600ac6a7884b19da103c649402ba4da008e19e8097004600ac2548dac8047008c015c40b005d008e04b8023067a15342a58db51b5a1c24015885d0a7900ae19e80231b6a025c6d687090a9a152c29e80231b6a00c466c802b10c6225402987f3031a1282029c33d0f36008c6da80971b5a0dc46d28709005e15442a6854b1a0e014c6d0845318aa314c7438c5880a715442a78053080e0fb46d88567116a0bd41768d2f04723612017c02b012e00c4011833d005e33646da8dad194e090c1b88b731b490dc621a9178848700bc04b85651b5900be19e84ad005d089602c80571e6900be017802b012e008c1128dd91966090c68a87f31a7606341398d988487008c04b8dd9005600d415a8b731b8d0896011833d044a00d42478cbb081237741fe8dc30c8608ec6e68d43085e26c2112c02f0056) (ReplayFast.packedGroup 6 0x18bc7124185823a1d9c70580770bc6087c1224179826a03d408e869d048504d67fe80f501de1e0c8c6811d0d3a1d7c3b286b51d4a1acc36892890d6e05e40c28135265e1fd40e383b11e8a182209ac18502f201cc08b81190bbe004c0498f2f048a088414d8fef0c12109423640f581de04743c18f8901ea063c94487410dea1a6c34e87452acd03d607a822b01ea03bc07094c1023a1a7411680311d7e0a945c08f211dbe08643b381fb1e4e1ad40aa813481eb03d407794c1023a08ec070869b0d3a1e0c12286d112d60a943a2898f0dea33cc304423b81ea03bc34d869d0476047477880db298245bc04487450062129211dc0db0aea1bd48b78b73090a39b471240f581de3e24975935f05120234740916f048903be1a6823b01de03d4702935e81eb1b6c01880e101e90ad62058f0e81eb1b4c08e869b0d3a1e0c1528f71131e03d486e40ef8db608ec018834d04520d443698783231a047434d869d13764b940c7931902ea38cc53e85d324fe03bc06a863a847708c41a886d3023a1a7411d819d048726ec71987ee847708c408e869b0d3a1c7c65a898f286a1fba11cc1db0132489c3524143a3d2538c0a1402380461d4a0dac72b0e421dba0d3d3c70e6e4e120a8c1db135e2352081c8f7075103d638f876e81db037c9d84097a70a076c0a8819703820262045c6f92809019e718851880bf06343b64035828e516a018c2a30d3a001c34d862f0f1600c436988f900be1ba48448cb50e420a8c003862f0cc600d48e191151e1e102c706405f86a200c201ec145029626da018d1cf006100d61158195138500c634e869b0f160a8c003862f0ede1acc4928663006239b490e82a316e60bfc48986c280631acc15190b9011a0bfc8b792210d8500be17f8a0b2686004490b919a804f16844988586804b05ec73b4023804e102c0118035004a11f2011c035004a00f40178027095e008c2a7854b0b3a00c465b805f194204f433381590d8a4cc442984fa80bf00c401a8025047e32da01ac409004d00ae06e8007032a00e40154025807a009401a808f264500d61208025005e009c25780350812372c15a87231bb900f601e80311956009c20482411b8100c62058027807a0094011802725b63682015c9410022019c8cd4027805600940138ca701ba001c0ca8039005e040c119823d048234bc6c28db1090e1f2441184391e05009e015802f004a008c013840f1b6216842e280311a5e017c36d8d8505d203843918f99000e36d46b2948d0f92208c1f8841e80bf008c3338158806300ac1f5402f804a008c0178031004a0604017805f004a025c0398007011605d42a989b4811700940118089011635bc28187db082a4b6c21c8da901da35ca04bc05f004a010401185510a96063c97f8eb9012e36a46d6845b09260f2c62a4097a432008a02fc03d06e2008a017c03d004a008c0178677012e478402f81e101ea24d40da84c3031a365207ac0250082008c33b91e1034e001c07a8421004106d601280230cee47840d387f3007a023449a84c31a6209946b3405f804a008c33b91e1034e017c0da81b91781017e01280230cee47840d3800701ea010401e8089205a0084a8f805f094e063c6de41b5804a06d40df8f34836b0094011867723c2069c3f9803d039604c4261890b1a6206346b382651b29069e07a804110ce05d40c080a5137204c40e54097834e10241208d18805f00f4012802f1a22342424a8097036a065411c84091a3108e601e8d090b8a08ec321952719f234348298037056a4cac68e41b5805e069e2058c94832b016c50541598b4217142f6402f881610240ca8097034e00dc01e80250046001c0da8cb71956171411c8955270232b415a8cbb0cba0564647802e8473018c02f8f34844f018c00a804102ea060467d41b5804a06ce0a4822518f5069e24a85cc832b10240ca8d3f0482102c64c41959aa2008a01ec3fd007a00ac254415986221c7447b412d8cba04b2017c9bd0b4253a40178586825b16842c5933d0c3623dca74409781c2009201ec24100560ff42028ca680634b6c6834025874e06cc09681a70ac2025c012803d0046102424583f51a12370425780310a82142411c8227087e370a018c025012e06cc09681a70ac2102424583f51a1212bc6e0803d00460b3c86c843f0062370a096c03d004a056421f81a7032a118c232812c832b0654248412d807a00940ac843f034e06540d9854d08da115422981b507864b642ec8c330f1a1ad4096895c836b00f40128159087e069c04b8497187905660ac845f034e008c0d985fb05fa4b0a0acc1b3034e0094011849f0bf619740d481592ac6001a0cac097032a00920d9c097004a06d40d98195895e06520d9c03d036a0bdc0d98419104620644178861004a0ae4515840b07da090a0d9c1b505ee025c012803d0a9a152c6e38d0d036614ec430881d10da28ac2058dcb1a6a0fb611d84ce8573009401e84b70b1e16246eb41b5834e06d404b8496836b069c012803d004615342a781b5059e10cc21f8dcd0b4e1ccc62f82b926661ad47a442cf8a9a30ca0dac1a7007a00942a681b30866004424c41b3812e00942578d0c834f466c04b854d034e06cc3a5854b036a06749c2837b07de0fb4621816928123e5c0cb8ac3145a077c1678baf10261ee454543ef812e06d40ce80230a9a)) (q (ReplayFast.packedGroup 6 0x19dc9f7402f8536199c151803105fe327401780a99eca0912017c2a30cce00c48ca8d45005e45ba018c03106a20a8c8cd80a9137e4b2a054c667044d00c63338031054618cc90b916f015201141614227806249b416141c580ba4a6a0d9c77b007d00f6044803d137500c6333878b05460bdc11381b304ae010436f8d450062063c0c0818d259639ac8cd845b274207144af82a10069089e00386b3044d095e003921b222a48642b586df044f089c12b42f78cce0a8c17e926d0cc61e2c12b86df1a8a00c444382f707f20fdca99846326ee07bc30982ce85fb0a8c17f42f780b62f5a167c2cf0816102473a42cfa1da103c72f42b99c36553212bc75f0d6a3e02121c2572572199c1218293047a0ade97e86e48487199c12b92b90f160a8c76482b70dca1b7ca8882310d660fe400480130486450215bc25705463b2433392b90f16001c2d682b70c5e0abc14d931507c609143698cb50d4e06d437c88a31d424e5a15bc9310cee18cc9e642939be21b6477f42578cce4ae4a958c05268608f46a242519bf2379c1398dec8487199c2b685a92936173a02bc05708c108ee11d84f9188108ee56384e1157d08e6a4385d8843f1dbc7608e4c84330dbc4ee84e3148d04c628f895508a6002400a813123364e3c2b08cfa805300a47034217941605ec0c3890483ff0ba45d341fb842e24e20f9c1e71add07262cc94a6815b2a2c05693f6834f02c45454189884e5132072c29f01c2062433c930100e6062414c81a706a60c2c3dd80e504a1069e11881790fdd06260bc86790da61e0c1a382c9170600641b64179800a1cdc395817902c5061610984091d3105e6a2a83b882c701e433c839505960b1c00c872b0e420e5c6af8163061a249c5c58659209d058e03c83950cf20b2c00c82c7001a44447fe80051abe07fc78190ea82930a2c12d40799abe001403c91110cf20b1c875867900f20b2c0b18ffd195243ea06dcd5f257101e60b3928f00f215b40028d5f01b64ae20a1c6590edd036e0ed920d1ade513203cc0052509006e38e872900361dbc0ad85a72839007603994c30549006e33985a70d4a001634e80050e3a1cd408e801b0c2a3a940ad401b800a1cd408e871d0e661a6c34e87831abe006c0818cb50ede2494a6093930d6644dca8c928f26e6122403c809300e6036c00e40939242456c0ce401d803a35fc0708e8880f31e0c002871d0036040c39a811d0d3a32d49c9869b0ede1acca8c93730912249489b928f29821ccc6af80791a92248404981430292036c0bc945b1422125481982651fcd05e68568fd304ca409a06dc3850a4a2f4467b832901b6129c24990aa81b72ecc5de85271775024e0028d5f0f061a7434d87330e3a1cd400d8cb52982040c08e93930ede01e449086b32a324dcc2448925226e4a3c7d4801d89be0074508864519ed01e608e876f0d66546489b819d212644746bf921904720724330401b800a1a74a0e40058d361a7403c87370036024c09a800506a2036c0bc8e2503ba3e8407a863918e105e615180070c5d036e03c8395012603bc390869b0d3a036c3188e6c81b701e40498005047a1b6c118839501de006ca58869d0d36024c09a80791c4a07749b9801b072e001406c87692432069c7f98351064e18941bd8d5f09be31f408786110cc1001603c869d0d36024c09a876500361cdc39087831abe559c00286571c4a3e84a928073114a07ba049c0790e421e0c0da81030d6a024c1f18233040e00247c082c28127006c03c87370e4232d434e81b50f06040c04988f10d6a24941ca8d5f01b605e497e88a50cc105e612294731d4a086430440db803601e439b8721196a1a740da87830206024c4788395124a1ad41cb8d5f0309024e3c18925072a0e5c6af9273030605dc06d8073022e04642ef80071d4a024c48f82451972095c14d8609084a11ba06dc0db0d6a05e40c2d1d3152249da0bcc6b5125e1fd475281c70c120a2c4a640db8012004c00a85df265d006e03c869b0d3a036c09a81b50d6605e4115801b22dd05e603c87830e421a7434d80db026a040c65a8299036a0a0415b8ea5031a3e240aa8fef1d22182469e8fab2a0d036e03c817b030e3e24390878302f2040c65a8925006232e471280db048905e603c83970d361a7407080070c5e0a9209ac281056e263a07ac00b20bd03be146943480f31e0c03c8f29251e4a2c37c80ef1f1202340c4916f288e040c65a876f124a0914359944d05263e52077c07925161be408e8d5f01de1f6c0c291a881df01e434d81670df2047434e8d5f273603bc65a8b570c5e11ba077c07902ce4e6c78e8783231a4a2c07f869b1d463ca429180610df2047434e8d5f047645b435b945f001a44f489f84ab0656137c322917d03e6231203cc783231a047434d869d1abe03bca6080f5026a06747e181a70e3e05e403c81fb04764e4c10f848907c622b474291d30cc231f49d186110606284211dc6d10cae39f47af421fa2da091435b87ef04333fbc98841fb81de530407a8135034e05e46af8233048208ac9c9891909be2a3c255407981ea04d40ce811d03ba4e6c87f816500f2059438f869d1abe0a6412d81fb0eca3a943688609205e549416141fb8f061dbc0c2cb57233505e67e1809920b504d66a880f501de047434d869d0f0604d40bc80730232061438f876f131e) (q (ReplayFast.packedGroup 6 0x1eb43df80a300de0432135c3c704d610e2170c3e3010e0b841ec83f087df3c3483c43d985c2021c119840b078f388c1358e3c85c309bc2d5927301da0f8c1f982330406021c11a83d9078e0fbc21782e121461034724442f9c5e103482143efa08242321e3c26f0b56198c1e3913d001a15c423f43d98b5649cc835908316e10f1e977826e840709bc0f492ee810f09bc331808703d2187a043c26f1d56490476682031db63b542598075161e3b4447780870bea0f1c1ec8819103a2204411841d08360fbc47f84fd08963b4c3418d8f0d52007ca0793da87df3af41f78d7f0a010fbe7668edb0b324bc41f78bb687b33b345158e97046a2d321e3c5f5010e3b5476d8ecd01da458440c88211046107447f84fd1da603fc3e18ebc8407490476682031d2e08cc2058dea8407169c5878ed10bea021c3319549248223bc76a8ecd04ca167401b8ecb094e0f6440c8823083a23fc27e8ed325ca03b410181791d79080e01b859d094e0f6441087d105ba080a137d27704de0f1c1f18ecc878f09bc93b83c7046637aa1e3c40d04de49dc11a8ed684df49dc13783e3078d09be2179277086e09bc7118439846a10348094437885e49dc11a83d51f4510be1199276837b1cc420781bc884b52fc6b1826504e23ada010c11d011a05d40c080df0042438414580f088471b343728fce8843522c20f948f1fe1107e139922e88330b8c78a8f7e83cb46dc0f28d6a80af016c02b441583ae0ff631480b12266499414243f782aa04744a980391e0505e633c81790d4d0b2e01b88b2858316042b9861c80f701ec05bc07903d101ee39c811d0e66086c1fb807b16923dba03dc07b0e7226941f68b4b054a2e04a68846c80f702dc39c89a507da04742b786170b562e04152924923f209143b2938d00f601dc1658021058239ea165c0191f360b2a1fbc65317710fd603980038546000a1f6c0730546000c0f4cd5f0cc611cc03992b907da1ce4291865b1abe11cc1fa807303d2254435a84df07361a4a1fac1fd1cd50fc6839826b20150fbe766840b048237aa1f6c7330dc90fae1208e40879f187c35b8cdf1edd0b9617382e516bd0f369a692ed129205e444e43cb9bd6102c76643c3922e38421d8c1770306072a1d4c5751c6d0e9e8a78a8a873f4e148f143859b162d4c79982671e710d9657a806f14a903f607e940a86b31dbc1b28944862714d429b8ad485e72be45369201154909fe36381f72579097612e884b1c9109766a7840f214503d6189903881db03b413f80ed01ea09747a840f587c603b60768e7f1e4a09d407a8f5684bb103417940ed84ba3d5493680ec84bb49b412e4339811e01148bb40ed81da090470142f38466380a13fc2351ea909762048f50843701cc003856b0aea179207ac26706d23cda076c40b1ea1029e1b0935f011a15f40a481871d65029605281ff1471029670893891bf901e60018667014d01262d5955f1d09000e33d80a70092178c2f480030d6e0d640fe88f8800719ec14c80ed014a029c11a80490bc609041bd80cb000a0c9ca608d5f065601e4291800322fa3e8466886b509bd000e19394c11abe0cac1bd8049000a148c0c9819122fa353c001887c81db029405385d5072a0dec0248783064e53046af860b231249649b993e512c20cac5aa86ab0efa191c447881509ea4a4452f8ab1150e29d454c8629073d029e024800504fd02960248005064e1b9402480050f060c9ca608d5f0bc617a411a8f63070a1b8c2b891370d6e4a3c91e8a7b065501e63c1832723e61b8a024c3272982357c024842900f20dec84c87d527be0284052829b05e618ac3db8811252250ea052c327298201e46af80490faa42641ca837b074e0a945c08a59043615549b9911123a60c7c18e8765288501e61d883272982357c02487d521320e9c4fa853101da1d0c53e928900f21eec9bd8321014a06e405340eda982006c474898726f61394052d3af28da06e40e390931216538a024c3a7064e53046af81dd213227d43ea8531053201243dd80a50752029e00d8ba3122209747c494a2814b0c9c6af83a702f22f22024c3272982357c3ea83a7014e0ea46af80490d824aca024c39503ba357ca11937b014a03d419c817701da0034024860505460c84191855922220b2c4c5857d1ef10ce60ee8d5f032e05a419c40a7864e53044fa8d5f21321f5429881dd05460e9c1d8874311d22e8c2b8937b014e4374a718eb30641029e79d89bb1afe03b40538e8887630c9c1d38d5f0753151419c421ba2562dfc8be412b84362592052ccd5025602921d3c327298229c21c2c783000a1e9a1b8c53315790dbe11e811a8153199c054436d8dfa473a1a3c615190d0c460718994861b47141e6430b8c1e110a17ed369071e46c495b42f7836e0f3a12bd3db033d089e3e68567110234e20dac1b5290a32d20fec1fd08ca089a0fec1fd0546180412b80e10b8208d414c85f70fdd07f607082a3046a18d422a845924b208fc0fe4257847e095c07082352336115422c81fc84af1d643b28241054608dca0f811b0dc5000e8d18fe527c21cc45d28f0703fe000a0fecd4f0482119431a807303fa0bdc402870104ae19dc45295230cc10bde694848084af18d43b08701100a2d5c33b87bc83fb07f4a3f422785320a8c11f945123360a8c6af944f28561a9c3804031aa46) (ReplayFast.packedGroup 6 0x3440a28bc10f2e06b611887ee835302f40688145029a0d1408b811903b605444a6857d02ce45c41ba4177817a03440a28351022e04643a18a7d003a08a43dd8151143902f60688073000e045c08c80bd205a00448cd40d181a20a5c06881e5035a034415083e7022e046400881db02ee177c0e481a9285e0914a7a841a8393045c08c81db02ee177c06882a1002206a40d683e703b608dc12241ad87ce076c93983e30ad606b40bb8233232e332c16141ad83ca03420d4cd59123d0346068807300220a6c23940d183b60f9c06881a900c236747fe9209083601cc0e481470732354415282451a8a4bf49a181ac8393001437081c900cd106e49488f50441055e0ed8156846f465c11b40d1822e04640088073000e106c03b80d1205a11aa20dc01103b6465c63f41fb80e6001c0fd43e78cce00446b5433b999e25f2172c41f29010306060917e829f071c5674125824a053a16fc0730835052e3aa814a85b70a247c1419585ca0b6a0a4c00b05bd02461ca83e6806f02440a44029806e00a206ec0dd0329070e0e8833a836f06dc0e140958382025210dc345043510d60c38968885f16847cc441d95121dba20dc1bb1f15052e3b08d12817b052c05e4095836e02521f4c49b06f10c5e749831706b10bb616a82ed1e450dc65af8e3b05a621da10fc5011cca087c753430b8c1a14dc125d3832955069614682610dea1dba0d1c3f11592068c554838d034a068c55480af22fa2b0a0d2c3f1159202bc1b88ac2834702bc56183f115920dc40578ac307e22b241258ac5053e273c0d18a76815f0fc4564824b158a02bc11c834d052e46dc530920107222a6a057caa9015e08e2087c3e903423192057c3f115920e341258ac50c1e187c05789cf08ca2aec313810f26d252ac6a78241111a0694420845107ca4f2a087c3f115920e341258ac50c1e189c9b494ab021e22340d28327108248944c18abe815f1e340f083f115920e341258ac50c1e187c55e877303aa243445d8711298a203455d85d50e9a1894314889306161c4c53085230a5a1a14259849d018e2b044668169192e5264871406b80d602bc96443f19abe07ba1f3d28b0546058c9b8430da4163c12125c2a103de08e415189cf08c62aec017830d0cce2aa40ea83f114ee49041f183e71abe0a6c56492e11026202c42091992576092c20382471d310fc615189cf08c62aec017830d1552075453b83e700d2357c56492e11026202c42091990cc60a6c456824b2576091c1f2947e87cf02cc1e88d5f15910c363338463064e260c55f833715520a6c55d83e714c24aec186884300d21fac25e86c2861b0a8c4e7846310b20c3455d43ef8c5207442bf89ab10260f662018a06878f04ec076424b939e29841258aba878b0f144259544878b0cdc11c43478ffe49dc09c8384867b0984a7743379a9e0b86a9286e484a30944762827504e2394a16fc019011a287216ec7b10e9248ca088c45302210aeea0a8af9066e2a12143c2ed05d63cca112c039031a089401042838a6645f2137c0b103aa1dfc99f82bb101617548cc8287048909ae0ea81cf1569099e14187b084af3c5c1339036846f3534161421f85aa3a52101c78d0bd223dc46941f588aa087a0f8d0691ed212c4878410d927604348e741c9800e0d1c71241a98ad615dc3599566821b178c78540ff80e6077475c40ebaa6631fa053ce47040209cc4c98e3d014e03ac70180e1217238fc05184af041903ae7238273031a38f2053c0a71c5e0b740c680ec814738fc0518e43087610f472387231bd5028e10080a31bd64b1413383691c45028e0518e4704e6064c71e40a383d2064c30f8e3d0d8609944328e22810f1dbc8e78e8f0dc5021635b8d048107198c236402d810e00b47e2802d04de198c10180870146456c990808304ce404404295290b4e4c9419e8b0f0bde29fc807900d1a4e20a46994085805a09bc051915b2642021c101808304ce40440428409193502162cf8b0f201a0214378881d1102206441184b3087a198c075900f1a6617bc92c40eb8b3e2c3c8068823021a17bc2be841d083603fc27e844b0cde373c0758ffe821b167c0d487070e4a1cbc34b891d28223ffa07fc59f161e4034411859d03e20f14331841d083621cc27e844b0b6a03fc36285ec81ff16743fe868f05be1c1c7ff8c8f1b1e03ae354801f27b6019468b4083840600b47db808704de198c051915b264210f47c680830c3e1cd4a9486f11032208c03a86630c3e1cbc587861d1f6617bc20d844b1af5028e051924104dd028e076802d04de080c0439321014616741339011096a3e1441087d101d63624a9440eb81da099c80886630b4e05e47ff80e905ba03aa051c26f0cc610d405140eb887a044c2c782371935028e0169321010e080c7db843d1f1a020c07588c901da09bca9481c9112e20644108f9d10461ebc05180cb021a2c3c07f410d8cc615bc08640ff9f66357427e80ff09fd043630f8397072a2e0416340eb84de0e8c0169321010e03b4101908301d654a48b088191042208c3e88d891f1a3edc7d988ff112e3ed47ce82571c0103ae241826e805b09bc33182e1086a0b846a880ed04de198c30d83e30406021c1f9908304660f1c1f783f1096a09ac80481f50106088c7e8802d01d603a483b903f0cee3eb49ed8e00805b0f1401687a10f46))))) (q (q (q (ReplayFast.packedGroup 6 0x1f44cb878d0d6a5064a668933177e11b42918c690c7a368c49f876f0d0a2f9437e93c8823f01f46af80b918de13cc63a407780ee148c3ba855d10e220548ce407780ee0074605407780fa28fc0088c6f03ae00d40ed878100d601dc63485270aba21c440a811f076631da08fc07d147e2d6ca758be480ef01ac0088c6f006a076c0b48199023e01dc63b411f86f6045203bc07723da31ba03bc07d00ed007603e8a3f00d6028414b80d30162007463b811f15ae004463781d70219047e035829700fa28fc06980a1039e18ac0358297003a31dc03e8a3f0142034c05881cf021a31bc0a087950af61ed43d987f90fba09f4123824917ca23cc2bc833f069a0a9c5df811f18e905061c78b84821b1dd429a8966803b01f46af801d1c4a322203ec06b00e62b5c0a08c77021a0a7c60581d10eee08741da824d102631bc420806b06f21e34232893300f9087603993f315ad0436039810c828301cc56b8d5f09ea31ba09bc231070901de4cb8035026e08f403b8fa706d602e44634137806a2674a998c7509ba318a086cad7053e302c19a8b848217198c085847306de169c0858299053e01cc160861f19be507439480e50da60d4c10e8816821701d4085810d0c3e1e1c3999454821b0dbc085c61f169611b495f8d5f053e0a8423941078b464d9a082c03512a502e605c867a82071e0c7b1885681730014333866301724f248ba40b9800a198c33380b90316501c86f40b98cc63d9c6af829b233600143c1808b005e199c74593530dca02e43598519047a05fc66594b107ba0f6c005856d067901ae12b806b00221762035c2570022068c03582571abe30ec1548a2900de1e3409b8c37053a2fbc4b98b7119c60cd492983d1184a02c427180d3186218f44c1835b021a040a035c2571abe30ec0f082a9145201bc3c6829d17de075409b8c370efe25c419383d1076a240c661806b16e2338c0d581af101e204c3e28809299a24cc0a085231866041c082810b04950aa612b8d5f053a2fbc03981a303a204dc61b83790c5230ec2bd8fae853b0a7414f8a28853b095c057829701a602c409b8c3704ae2a2c5e687b10f7230e48cc888d069a46d48db8249116e2f641c98c3a84af30d412b84f50345095e6b5813784ae0a7409b82a9015e30d2154c351005e0a845f7803500c223c45089268853b30e414e8257026e02ba14ec4f31869095e1508bef054628a40d181cf00de0a6c06988590f6e20448ce83f1187508de01a953283830704938422f88e639ac1ab421f972a42920fdc035133907e687489f483e70bfc0088a0a83cb00d40aa40af802202ba0e4c6fb0dfe2cf203fcf9118f5015e03f805708e106a642590f104821024887419b8b8a4caa0cacc451e3505f611f8b5082030134080417790ee0dc417582ec82db06545c8416ba5822bd20adc29701a5052e00881ed0f2a158c8db8191040246dc3e5953d03da1e542b18233046a0f8c0a5814f858604440de414b87c608d40f687950ac607e48db814f029646fc69685af1d4a1b9a0a7c3e303da1e542b191b70e6e052e11a86e5052e052c5af8d5f11c9052e0d187cb05421e546af88f3180e07c4084824e828b46dc0ef816908f600f40cc40fd8f8245fc0f94053811a2e2a025c011028a0044025802f1ad5012e01a801101fa0dec6048b6900a6216c403816b00c22f4c0a58c152812151460e868d0095052e8c08b9f054e48245d540538022051400880fd00a630741ca8bd30296302401a88f10022148c2a2817d1829014e0088b6918121a340ad852302d601845e9817d182a012e0b6801117ea01845e980fd02fe2da4604814f17564bb4154952507ae014c025414f806a076c6c1814f1add05b6008806116d200d40ed8073000e2d7c0bb82d31c7620cc88882c516060b1c00c85770afa15bc0b68401085505f64578505182211d48294177806a00440308bd316d2052c604834917560aa471d819f045e24aa0b5c0110289056e0a58151806a23c20a5c01106a2051660d8011028a2fd207ec01116d200445fa8073143e0284039801103b600d487d80fd1096471a07ecc0902d243fc90880fd183a0df434691ef24d63baa07ecc0902ca05a487f8fc3033a2fd40a880fd19ae05ac935814b128e15f42b786b911ce056c30e4151833a128c3998163000a05443dd842c82a347bc5d282d91d8e012c2188ec2828b00440398a1f01422da401a86c502a205dc04c837b028a307439b854518121a2c36e81531df1026601a90fb278e3f0c04c91c682ef0544008817d02ed0546008814d02a205ec0bbc2df194647f20a8c035012d053601a94e321ba0264a9841458142184c00891ff028a1c6445487b9107203342058448828b1c1c0088836822f267c08b403d81c200f4a84411997ba0d4a08bcdf51cb639ca068c24729a102f6732821f05620b5415640939b7e095c13482751d6900d608c83e701a2053405e8035031e024c08b887f1afe119a08bc0bd01a2024c01a818f0359024e08b811901a2051401a8f430186076c4d788bd035100d605e80d1069605141a881170232076c0398bc123aa44740cd8165006a07ec118829b012605dc35181470fde0a740a891d311ca15b41ef93a281271e6430f876b052900d60ed80bd00e603440a28bc123aa0d2c0a683e70392024c01a86630039072605e81db00e6) (ReplayFast.packedGroup 6 0x509c32341bda8ba308a0bcc62905322c7a0a7c1d309d60a8c00e895b06f1026e03981d90fce026c53741418016046a098d2011541039602783b8817713ac035407180e2038ca92811a80e3353c02780732a4a035a027c0e30532039402780bb00e20d8c1f18245172e4ca4110856b07b501c607281f501ca013c05d898300e2038414f846501c60b0ca0794db048a08040a78131053a0b3a05dc071009e0394070846501c602ec46082c3281e147c1228201037902ee027821d017501c602780e508ca038c038878d066e260c12c4071858201cc0d180e50532038414f8465054600b4123807109f22cb461783ef17f101c65fb8b2b185a31340e89266809f039414c80e1053e11940398179075209bca6d8d170026097c02783330059013e0bc83a908ca07ac1378a212212345c02780e529b635846a7823503d2038414f80e300e6032c0a08fe50e622a5409f807084df05e411a83a91ac2353c070846501c609bc0bc83a91ac2353c11a80e501c2038c16293b51d9e09d484842c582f20b0614f80730fa905e63c68d4f01ca0a7c23280730582068c091800b12760d6c496898902f10b0607180e101ca1e346a7846503ea002c11a893b06b624b4137cd2922a2555a12cc2c3239e24b210ec0e505c105066a7814083eb141c1f6956283d3468c005919082472c1c35b800b259d0396071811b047e07ac23280e503d2157ca9282c3125a096438f8513024507a60f594cd2ac61a8c08d40e583d2038c08d829f08ca01cc1a9927901ca1a8a0f4c0e302360a640f5846505461e3436994cd03d21dbca278ce706e6087438541e982360a8c3c681eb299a1b4c11f940703d2142ca6b870a83d3046c4438ea8837f07dc9e7418395ee31dc2758c8a82ff00d403c407d853e01f201bc0f306c2060c01b8427058905f65b486bb0fce2c120bcc3eb210105060a083ca82b304d484a81112121050609a8159026a050484a415983d2356a09acf3d074623ba098cf3d11de04c415185fb08a61f1c6bd919b0f0e1862098c2a311de3cf48c48310825b26447dd4101840209d4822808785d20b447a5404d869a0f4c3338976806343a403e400b809a002c333812d0b424d5c2e1839d006205641f3897f1fbe22c49f7404d80160f9c95c40318016199c19d400b8cce002a013c4ef00d5002e005804d004e08d4120812d047e168401880871de611cc176807d251a46dca92873702f21a9c33b820b049d00c60268473047e4b2c236819100623b841524087847e0b02005c04d000e3a044028677047e1d141208c210bc61b5c3688087051a009c11a812d07ce0a94a23807d001626ec8a1898115f609d4181404d8bc604040138235048204b411f804d05b2063408ec7ff027e49da080c6d10dae08fc0fe8086809b009c2f18235048204b411f80e103fa3a3c1a3402787ce009c026829f0532047400281011572237c52f920115321bf40fe88f6820300140809374823b2ad40028af702030e348be809b8a6a068a026c0270ab611ca018c5e30da21b5c11f8efd0c7a021a013c0270062013414f8472809b0f9c013803115de23b41bd85e3046a0904368823f0b421754559804d053207f453488f70dd60db47568aa0809b2bbc559877f11da2764137933f14d2204409a8889293e2bca018c12d0da21b5c2d08933015e4b2c0f08179032205fc0c9804d08ca001c018404d9a9e09046758a211a5100c611a8d4f0482013411f86d1045a0c7c2f1812d07ce00c4217813108b63a7c04d81ca8063353c36886d70b4200c42448101039644bc0fa8d28804f05f4013857d037e032c2f186d10b4234b408e89c111f1009e0df82d5023a08fc8db82d30bc608b436886d707ce168434285d50e8a20145c780270cf2189416f832b157245144428893067a2c34a67433d955a46dc8e6893315610cae3bf83290c962a5c447838b11310b7e542871114e906fe169823f236e04742f1822d0da21b5c1f385a1037e2e3c01381fd114106fe169823f236e08b409683e71d0206fc16f88a0837f3a0411f85a11d76258c0df92551e250bb61528efd08d90b7e11a82d981c21fba16ac2d3047e46dc2f1822d07ce1b4411f85a116aa3aec4b18b8f037e3c4c740925485a708fc2f18235025a1b4436b82d282fb178c11a812d0da21b5c11f817d05a71a6425594af010d05f61f382d302fa1a4a169c3e7047e3b8419542c789ce1a4a160c3c703310ac607093e0826b1a6c09a88f8855b38541398e5e85533dac171429d80e60a8c308850c84af4a24451421d971a4fba0ccc12d046a029e70880a7258905060888e4081a70ec43ad407d80ee1e3c00e80b900fa31cc1a6829711e6034c9008be280fb0eac03e84f5155901de03e801d1abe01dc521815b01620a041d58aad0f1e2a2c3d89199236a0d3447994ca80ef01dc00e807d00d60eac556829701a602c41d3887480ef1e3c03b8a0f069a23ca03bc0770039047e05883a7116d01f600889a100c2355c1bd801d00fa2f9c5f18a0f10d214d4035407d93420a5c00e80d304924804069801d148631cc20a806903f501de900815a803b050456b801118de01f451f801d1816075408f807718ed05065c2807d003a302c51f806f023e31dc9558813101620343dc88011126138c27a885918c631bc069814109f231d20a0c1e1003a302c08f8c770716)) (q (ReplayFast.packedGroup 6 0x8f4114818702f6526415186670cc645d40c386f30df20c346af818d1ece001c01787850b661cec8cd91390d7a3a7208ac1270182055a084c6630f763dca07fc00b130503e6193807902fe47a2072c00308e5038e005824481bf09cc1388ef681ab353c06a40dda43600aa06ac02b1096103c70940958c9a175c96b8b5c8057025404e802b20f6042c864823105c902560018ee7012a11a4a2d802b01c90256015907b012a00f41714095805641ec08590c9012a42bc0fb92db219612c40354095805641ec08590c903ee01ac04a84af05c50256015803d20f500ae06a802b012a0b8c193813d1e8e068a06ac09505c600ac06a90af095e037a015c0d5215e037421f8ee703ee023c2058e51005638a206ec0d5215e025419390c90cc603e40718ee701ba10cc85e85fb20c20fcc21140f9812a0b8c09e90c9064e068c0aa8369074a08cc21240df81aa42bc04a80df05c503c60ea81d281bb02540ce40d587c6025419395250845025606e8e51012a102c857409587c6035439180950ff6432206ec84b006a03c406e8e2881e308cc06a40ef847a0302072c23d20f5037e43d8fc681ab10841b48424812b089400190b9004206040ba8553134d0216172808d1f8e0394020803d20f60b44175904d2196037c04a87db025e035479a8163241a01740428cae81cb0b947e382e305ae0ba417a809520f6432c33c80e5273a0352072c2e920f608a47fc82f5219642e485780ef03120efc0dc860b1e4e431421d84b5059620643e9884501e20a0469b90b7260a42f40728e5100a20844107856705f62f840cf90c281e352bc0468bad04be0a9465a8f2b195d03be33c920d0ada3814352402180820082072d0c5096a08f443d907a81c71c8c86440e18546466c70f822e81b33df419640c181c203248cd80d9006a030417b8ca318fd038606492b90cce032448d8693058e0af206cc66710960a8406c80350546036401780b900c20e644a940d9819200bc15082af123607a433180c9005e0a6c15082af123619847578a9127c1032642586590cce036415087910546001c119829b01c203246af8011126607849cf93d912b2526c12d8caf02ce21540fc40c98cce08cc14d80e10546118c157891b002207849cf8f5b27b250c4064890e81c30a8c0f986630309036623187910546199c119829b03e6420402d86bf0cc60364902927681b3198c25540d7844a00f412240d3a7b604cc01a8afe81970e3408a40bb806a0e7a04dc0352811024e14d931480e716443cf4071941a289419789de80cf103c964404f86a2013c37292190b5a0f840aa404f8b460f7c0aa92e7056d011e9d2840b0785000e049804f00e6011c24080730126011c0d180bb01361e0c0398093008e068c033800301ae01c402782a316ee311c2bf838910162004071852326ba537c79486eb0dee07745ed8ead1886038406c8b29173e0e0c5da8247019600b414a83e9061e034a071c093000601cc02381a30546013c623857f101620045bb838901361e0c03380d70116038406c8bdb01c6537c37b8c430706091c07840e38a8a01ac621810909b22e7c61f8bb5026603ba049c3f50135011e033809b01ae01c407180e10236011a033c09b000a0392023cf3d005a4db415840038136036407081dd01f2013c14f8c0901ae01c40398bf5000603fc02380671746229404991d3094e084a033c09b01f2013c14f8c090006036407f804700e6077406b806680070a8c14f804f18322fd430880e100e6000c5b48ab30212035c03880ed174a3da4746843d1ef64db409b40f980e613d40d18073053e13d404d80d700e2013c07c8aad0a62077407080d901fe011c049806783220b64033943a81272e8c45291d3012503e627a8073053e0a8c55a86110136035c038804f155a50ec00281f081e300b4118809281df034c70782e2819700149ae878301f1019e0028783011603bc07880d313764cbc033841d034a49ba04dc073009e026c0f740c582ce051a04dc2a30136093c14f804f00e60c940628b6f17322e74542829916121f9c2758b4e818b026c151824f05320a7c0278073064a0a8c06580c516d22dac57e85350c5237da062c38d022a05f204dc11701ae01c404d80c50c260e3c83e80e105623cf401681911d5e3cc452e82b2818b026c08b829f01ae01c407182a3029e03140a0414f809e01cc15181830712026c08b829f01ae01c43088ddf20fa203407087dd1e7a3b640168191048e3e1c080827a8137013c03982a3029e056419a838902e22bcc57b917d0532026a0acc073053e013c0f58c1c829f0a7c02782a302b20cd40a78c1902f2056419a82a3053e013c0a78c190ee60e3c3098649110a224c9fc8c08829f05643098535029d056614f804f00e60a8c0ac8ab5037e18a414c8a5e837f2acc29a82fd0d1a2ab20acc38f0c26013c03982a30eee0454577815926d2221444993f915a905660398629053229a20a0c0e102b23b6208bc0e101ae01c40718141037e103c08b81110e6106fe07080e30282035c03881bf2216044608882c283fb1cc420781be83eb094c5c541eb981e13ac55c40d78216013c03981eb03ea098c06b41f583d6038408580e5053e3cec027807305460f3c9c981e883d7039428387830216167c00581fd01c20a7c79d804f00e6178caa08cef0d6a07a6548802c83a7) (ReplayFast.packedGroup 6 0x59c0148196802b0da4016400d82a6003400a8663045a066c15282411cce042c49d8701040617f43a381bb22fe533405b8d5a801b0034331815303360a92006c3690cc60034a688170801b08ac00a810b0dca00343318019248209147f78297042a398415c879d2a56006c036801f03ca29c200fc6c70631006e73280468033020c06385ab0cc6042c0a98b4b0ae2052c19740158036098a006c15325de042c0068233002a03f400f8b0700321a0c8ac8fde80331e1c085800d0466005407e814b0cc602dc2b181bb0091005600685ab113e00342d586630afa1872006c07b001a0b243318570801b07a4116807503d201ec331810b1696003437291cf0cf2120c7d6400d8cc62d2c079810b01ee054c0b08155001a21fc0cd80fb002a067c53880190aea15f42fc82211f5a0dac1a588d702690066079810b01ee05840aa8019001a0d5c7ef41e981e603dc085816103d2167c12241e982a6066c07b80f302c2198c0858083048a2d2c0f3cefd06c90586085815323e24d5203dc15300f607b40b0419b82161f2a03dc10b02a64bbc3c3807a82c30584977815302161e1c0cd807b80f6158a0cdc15302164f6c00f8b0703ce3f7a0b0c66306a5007e08581232656086c0cd801f1fbd04d609a893d00d5054e33180e4827b0a7409e929f0581013e02781a509de07a2027c6630596013c02282a102fa0e2404882c102a6026c09e80b904b64dac4058801254205820a9c66301220b04150817d008a151410e813d03d2054c0f5936b0172096a0f5c5231026202c404880124c2493445792a104fe104412c829d018e4e8c0948e0e810b00d4042404f809e0db41508b75006a08f4042d5330449013e1b782cb02b20e3c042825b0f160d246ab81eb02fa1ddc1d7880f0ff20d443d380c1009e096418286c2810b0dbc1658159071e198c34490cd20fe08c47e58269204608fc11e808506e7103c074436f899a0db606081e481ab03547df432986520a841b64329869207ac19482a102f9058614d829c812b3abc04a412782c64a2a040ca6915ce0584550402980520dbc11f823d076e064c01e810b01ca05c46af863d064a031c2a394c91a7a0204263876f0f1a1a8c7be857b059d02060148171076e0c94a64823f047a0b0a014c081005e19a4022823f103e08f41188193007a042ca4e919b0586049c22986370d460ae401491391efa222c03587cf1cb21994a1e8000810305ec0c98071830e5262001c00300e100c6001803080ef000c03b4007800e02020f9c00303e508be001822e8173000c05c407f800601fa0e4c00703910dc6001954e86df000c38a40578006015a1b6c0032a95020e00180828407001c101436b800e0f321b2c003198d0d8e00183648433000c10c42178006085a0e2c0030389058e00181628093000c024435b80064fb21acc0070eb90d5e0038f4e86a7000c5c0434b80062ea21a2c0031ed90cf600184348677000c75f433780063b7a19ac0031c310c36001830c865f000c742432b80064a0a192c003257d0c7e00184288623000c5e0430f800614a2180c0071e810bfe00182fe85fb000c18042f7800e3a92176c00327bd0bae0018a0485d3000c9bc42e580064b7a170c00712850a9600182a485bf000c4e942d98006276a16bc00313f10b5600189f285a7000c50142d1800627c2165c00313f90b1e00189c6858b000c50a42c18006284a15ec003142d0ade00189ca8567000c4f442b180062782157c00313dd0a8e00189e4853f000c4f1429d800627aa14cc003146d09fe0018a3484f7000c519427180062742137c0031435097600189de84b7000c52842598006291212bc003148d094e0018a40844b000c269421f8006289a10ec0031459084e0018a2e83f3000c4ff41eb800628220f4c0031479077600189c4837f000c4f641b9800627da0d2c00313b1067600189d48313000c4ee41858006295a0c1c00314a905fe00189cc82fb000c50f41798006288a0b8c00308d9057e0018a1882b3000c5294157800628920a7c0031461051e0018a4e8283000c4fd413d8006292209bc00313ad04be0018a4c800f000c003412d82be377a08dc21f1f7903fe07f835a810f4114043812c822f14ac636937e82272adc2718c1281d303a472581132482394a089c1170226384c13a8dec822f0f8c72580e981d21024015411381d249b4a2d40f980063fda074c0e91a9e392a074c0e91bda002c72a83d50cce08d47098003095a08fc71e82eb0792083421980f881d3002c72a82351c26199c3918e5301d212b41ea800305d60f24106843101f311b42298e4e81d308fc71e404581de01140178d5f031e03ac06d40458cc6011479586f704ae462c37c874305460a6c6cf8f6702c603e411e803d25b6199c33191911e1e3834a518583081a106416b87fb022603a483640f98cc601147b382571e561be414d8d9f018203e434c40458546199c01781171ece063465480c102360f14022846902aa01e489f87850cc647cc9ae825d06b209fc0bb806c82373d9c08b8667018209146af8663031a1e1408d917523e64d742d986f71e5a23ac8cd84611b2201e44ca411b9ece045c333802f054603041228d5f05fe1e1414d81630e4240e408a8bc8822f045c39087850cce08f46af811b0586049e4bc817b030e466c56f802508a6387a08dd2db022f))) (q (q (ReplayFast.packedGroup 6 0x8248cd80939ece0004333866300ca02a420385cf00523832019c2a100c20a6c00080710066028405982bf019a073c04a8097080e01a47b386670cc6024c04240978096297a042c62d010a497204ac07100660a8403080a1057e073c066829b000201140258a5f1572184c203925d107e20d49fb8aac80670a840be804b02fe00cc01784f902f100ce032829b05420a7c05a862d1ece000433386630b9e091c0198284810b17841424071802e156c8cd403387b21fa200bc01700e200cc333846305363d9c150866301de02142e7809502ae01ec75786631f4a07f204ac6630cce3d9c07782a10536118c0198071002e02142e780a1012a3e94a9540958536005c150866708c6198c7b3803300e203bc042807b01422c8c60e80b103ae54fc3d887b7233221ac04a855d0e92491c2e740958a461ea404a809b0ffe01bc55c4085808a00bc60e84f31845005e038803308c60a6c0518085012e2d0c05080b1002e00bc64684f903662bcc1938331022a2f1a00bc66708c600cc051809700e2021414d8b43002e2fa40b380a101de3d9c33480010cc6103c2e78243052608dc128920503b6336a04bc085008a01c423180ef012e02841214085814600cc231815901de02e40424097808a0a6c3348007006a076c08a8097017602a409287272071021612d808509f20692051c463014613d427980eb01720624077808481d700cc12e818501de07ea069c045005e0612051c0711ece000433180ef0142103c05140c981be3a6a060c327008a00bc5a38a6f0662045458940a38f02076406687b710222ebc204837b055a0944a648e0c80cf1e040334093848e173a038c29b08c600cc03880ef1ece001c0694071834613d462580b927fd00ce231829b054200cc0308071063e068c8ce88130f7213d410e81a7165101c6003803301de04d2019c001081e184c07786670cc60b3c30980ef08c63d9c1508663006602840668df90f6e00bca6488111c1a040c486943a806703bc383846305363d9c15086630066024c0be8523061e0e340b4809501d201c43ff409388c60a84019817d071a184c077829b1ece19643348663018239cc07481930ffe091c75781b7240a0d7c398801b0126062c16080a31c3e02a465c91af06e10306207800080e7103c70e40338c2603bc7b380010cce198c32084f3081e0b3c70e95250fee020c70482f50066362411380728127118c00383270126093402740938542118c0be84f502fd019611e80c880a703ec15c4027854637ec10f4001804e014c00380650002199ca4e919b03de07dc22982c3067231146d384410271009e02980070126009c0d1409385360194000866703ee3abc08883390125019611e80528003014c11e86670cc639d416786670cc654943fb8f7f07c604ec33186671fe2443c25882f51b121f3c332800080a7030405480530cce03ac0fb810b00ca014c333866306720652075c0650182199c3318f1b24da0b3a032c0c10152199c33180f51cea0b3c20290f700ca503c07584630fee055495c40f5818202a4333805303ee3ddc16183db00a6199c0fb809d01ea0f740994139880a39c2099c66700a607dc06080a902173ddc16140f5818202a43338663040a0d52049c6670cc63d9c74c405381820a6c7b3810b078a199c33180930f22118ca078e170f5651a413a8273234e00ac17f8bad067a03d40294093a336199c14d8f67078a04d416181a30216198c04980650ba20fe436081330036050c1888025175a0aa434c81391c55050e21092051d3104d614d8f6701a7042c06986330cce0f143318e170f5600d46c8846104d23abc4c240d3812601942e880d307f1045ea079449052900560518117012204d41d28014826b2f0c0d8908a822f08cc04840a585ea03b2051c84b0123024471f80a32482391a051c0911c7e028c1f18e108147182c10080a6812302440068e468123024405283d50145029608b80911e323844052827301d102960c680908147169409a409187aa024411a8134812338440518e3f026a0244052820d1c7e12b472441359c8a102471f41179c2209d46f54005800a1b92030c11700c104a627781a2822f009c057410b878a1b0a030c0e50216057c01780b901de045c03781a300c20d441cc8096822f042c0778f6705362fd4017815304a21ffc902822f09b61ad45f8410b97ea13cc5fc40fd81fa29d42778b6281fb004407e410981663292081c0350052055207ecb69003200d40ed8a3b107503ee13a82ce81ef001407b810b0a323d8c9a940f7800a0034081407d854201f200fcfa7003d03ae14d8c9c81c32c448e840c5821606b205bc03507ed026608b85e6812f00d482d4091847e0662045c54302890126024808a80bf012402f4083835239e203dc663012101d602483970f124632024cd5f02a5011e36981b4803f04941ac401986a2004401a823d01d5001e07780352496199c00880ef0032001c0c98e0f04620a6c00f8eaf240a038200fc1530b9d001e1a88011000e04a463f4007800e0264008919b0032116c79340078022466c3198035000e007c87d81c10ada0f848e3401fa4da001e008919b0c66199c003921722de0b0a003c6670c6600d415081db21f643fc7e181650382001c2308603134e0424062401b8cd2050a00cc0350032011404b4019829a00d40ed82a10732) (ReplayFast.packedGroup 6 0xcc6af802300222a142778b888047003c0198011004629e4035806f121a02846b8402380660044007802303aa01dc094407d8bb61c42011c03300220214277801c801f06e404980331abe0b4c16b800f006203f401181d100ef0e34185402380ee00ca007c033001e357c16982d70a6e06e2007c06d00fa003c04980331abe0b4c14b82b1072203e2007c297001e0e84158400f806646dc0498d5f05a61dcc14b833f05620b4431488b701f21ab4444800f00461bb40a0407d812600cc6af82d301fa183c1c6824b03a201f2085d1cf001624ea07dc39111e60e0440f80c481f3480416a407d83aa01de00882c680630d340a58795069a0a5c8db812300ee00c48e782450dca03ec81c8009227e0b0a018c34d251a048c8db954301fe357c6a7800b259e1ac401891e1033e05dc08581f100f900c6946834d001646dc6a78191006101de9468d5f069a1e5412086e50dce19cc6db8123236e550c07f807701f2517c9a281910606082c08540f980224d5205ac291016901ee0198d5f01f22f546068c2317f214dc377807b0ee606f40bc80a1070e0f5c38b41098d464fec88640f980f6357c611877317f205e407c8b210c5202c40088ab7039e236a07ccbf902e61c0c0bc807b184606f497780a1002207842a1923f02862adc0479177039e37540208043021254d407c8c0101fa031c0438f87121237ba0a1c5431e2e14dc606413d97624bec5e540fba62a03ea09cc70f0e1a020a09ac55b006503e624b80292a69000600080f8806300040184077800201da00ec001003904ce000816a80af000402b4125800209aa08ac00103c50446000836282170004127410380020d4a07dc001068903d6000833a81df000419b40eb80020cd2072c0010655035e00094b881a7000419240c18002161205dc0010a1902d6000863e8167000415240af80020b62056c001154502a60008bea81470004535409b8002317204cc0011599025e0008af4812b00045774093800207e2042c001150101ee0008c1e80e70004570407180022a4a033c00116890196000818280a70004640404f80022ba2025c001156901160008170807f000457b403380020392017c2e10639009e0ff82871fe900960508252802f48fc04c40078d8e2b62001c40f002900063338007012a01940008293000202540328007000600cc00b829b1ece199c33180a12aa60f1419380af00de0092000c09500ca00cc00181d5002e0a6c04e80110002009c3d887b72332204448683ad175e0c9c01f8749124602a2013c1d5019a033c9cc806f0166298a000c095002200bc022809d00ca000c019829b1ece0004331838d0096013c0138b4709f229ba027c66300023d9c04a8065009600cc1c6809d00060a6c19380a9041200fc0588267273100fe0178045168e13e4060402781624e6416e803e804b0754128837b075a204c3dc914d10b22c92003c0ef0066000c0ea80171ece00043338663281e02a4193800700360dec1d688130f72103c7f085ce8037103c706400781de005ca0780a9064e014c001803305363d9c33480010cce47041ad804f005e2eb498b80d72992006c49689790ada131c2608f27121e001c0f080250b92009ca2d934d00ce0e3424d8c72809f005c14d80ef1ece19a400086670cc6018490286bf0012004c12f856d2282013a030c40f04a1014e0228f670cce198c02985cf002e0a6c33491c10df21afc00480131f26097a029c0451ece199c331804f80a654aa013c0b301622ccc59884f714c5000e0388033002e0a6c001807b1abe0b0413f829d06fe406ca3d84110fc64dcc401813c800703bc14d80610006204c4058841233202140278027029e0abc93e927b28f6051c20884170579013e04280ef00c2000c405919900e20a6c14e91bd041202a4193804e804f021407780610006204c420807310164664019801705363d9c333866303c2025c04d80270c26113c9dd85cf048e3abc9028dfb287e0aca013c01705360a8c01383c524ba091c11480928137385ca348613048e009a04bc01705363d9c33486670cc6503c1b380a90052173a042c0ef00c201c401980170cd20a6413f8011043e09c430981d1255224cc13d4073800201841b94003802e00cc0388097053602140778f670cb219a415086670cc601cc04d8159002209740e881c3075a034c0c280032562173a04dc0ef00e200cc3bb919d075e07340e88327015208248de8bcf0fd2210404d82fd06520b2a04dd25d07ca199c3318011015e104c30981371c2e150c0b49498812f0a6413f919d002207441384085853a0abc008919d03a20772039c0011ece03a420380330cc602d492e80851086091c3f587ef237a08240548327075e4dac3bb80d280c300cc00b829b1ece0004331838d05320abc05a804b08060212025c26d04ca01ca019c01705363d9c15086670cc60184019826f0142012c6018045012a01942e78eaf03fa0aac1494095802e466a025c2a1002e0a6c0198b1904de02c403080a100962ffc172810c8097005c01982a10ab60184309829b163209bc05880a100962aac0568bfc80670a84030829b000200cc3d887b3107a20d404a829f014202cc0388b1f012e2c74209844d07fe11143098d5f1645025e14d82a1012a01c458f86691265025601987b1107a466400b862d016a0a148de925d048e)) (q (ReplayFast.packedGroup 6 0xa5c02781c508ba088c114803f103e01c2027c223045200fc01483bb077a008414b817b03960c541a7894a805305dc007401f8206061ca26401d803a17fc2e58455016900760148223045608a400e800b003e03d4147805d29820ef4027875f20721adc351404f809e007c0dd801d005208ac111800b045203d41de893107220c34147805d2982071c19088870441007e0278029045200744e4806d011e45dc0c68d3d030e01cc081801f0eaa4b0c019401f82de007c3958398803f1dbc00f92c31f564ae2039c02900da34f417f8297077a01cc3af831b207101ce01483bd04525304047801d1c9a1dbc0e486a280db013c111822b045200344e48151023a008a027c029044608ac114800d1392064c0c8834703ca008a014c223045600344e48e0d0fde0ce415a401d844600a44e4800d00da08ac3ff822d009e0c9c0818e99003a003c05e86a9033e15f42b784071a021b94538830107f501b600689c9045a3a6400e804f064e1fbc1de822b052e1ffc00780bd01e60c5c06094ec803b08b4115800d13923a6402783270ffe0d1c3728155003a447a027c22924ed00a6047881f22ee463c036804f008200a40388103001e05dc1648def1e9901c61de800f062e05da027c08f22ee0104027406d811e45dc0208193009f08a4024404ba982077c007803f00423b849a787570eaa012c021913d1f12088c14b856f02da230c7598fad0112341201fc03d001e3c640c68ee1298200fc07986a3223100fe01a931880430e440b38021067e0a5c1e08d1f103e3a4ca1083808043059c479875506ee32440b388f30eaa0ddc04680b7052e4c5c2be8eaf0eae46dc77181df007e063c010923f0aa64f4a01fc29702ce23cc3aa8377262e3b8c01f8caf0091012e351804985e2003a01fcd5f0f120e4c37c8153024e1cf2011c1a3003b008c0248095009e00fc00e8531003a025403c839b00960e5c07b84e9012d013e0358023009202540eb80a10196043402580b1052e028a024c0230092025c6af803f0c2601ac050806d00ee013c29786ed013e1a1c3b888a910724fd2036c0230092025c6af803f0c2601ac092804b233a0e34406889327c60072024c0231abe00fc309806b014200c40598125009646741c692a9101e204c406804f0ff21ee43ee8893057e09f404c82470c7a031ca6880e52546082407f807100e604843578307054e483c05688dd0a6e0072011c13500d6028430880850ef2008c024807500da01f455c85db293e2ab44428893111a20e429b868729e2111c5588411082d01f6362806b00fa204444485db0c8d01f648682bb11f901b6308831f15662bcc1c6806c8093008c0428611026a012403acd5f00f20c7c55985db20c9012609a80850046533c024806b00ea01f455940758c224bbc01194cf010a0124362800f07321a241a090cc809318440358ab903aa176c0e94023810a1de4308806b011601246af8075154e008c3ec92e280eb01246af8795011602143bc861100d60a5c07d8a6f048e1f82024c08b026a2bcc3c480752516058c0244075811604d4579807500d60a5c040800e811702143088135011601dc055829714d102ae0359201116e2a8444185bb1bd101de38392ef0d8a150c3838077013d022e09a808b15ce1e54035829714ce480445b8a9f110646648da824701f5022e04287790c2201ac050852f0dda04244538f10810b04d404580d3010a02e45794085826a022c069806b010a03e41bd86110142357c55c8adb03aa1dfc0ae933f2956074c05581af101e204c406874f0c4a213c3dc87dd019a09f4203824701ca03fc0878ae515da11dc25f408b80d604d404280f906f602bc38392ef00d604d404280f901661844050808b03c21e340678029046208f411f8df907323c6c20381671e02154c2e7931b03e9033e3b9837b0c2201ac05080ff021e03f45588aad155e14bc7888477115231943dc81ab0342033a087c78d1265022e09a808501f20dec308808a81f30a5c1cb839105e600c4579813114d1021609a80f9052e3b8c069808502130e3c00740858e0e29b41798af10c5202148d98aea81f303e40848032815f2adc0ea80ae821301ac05086110e0e4bbc007838f1dd21dcc71c953505c603f45568ab10a6e1bb4257871681fb184403581d525520c2c56940f9801e184403580a1026a034c07b8af325de2ae40ea877f07123ba43ef81d31c7208042ea94452a4a07cc94a40d395f2357c57840af86162b62045c31f156601b6189824a80d701ac17481a480d701b40188d5f001e09740c4868900d602bc2ed949080d7357c12e86ef056e1bb409b806b010b0e44045406b80d60b7a036c1a305be357c12e817f071a01b403582b680db357c12e86ef016605fc057861100da14dc54e835f1dea22ac12386250c4e20541388ddf018e034c95180ff05d501b626a819c80d701ac29b81a280d705fc0368085015e183c07c806b01fe0c9c11f8b39025901ae0bf806d0166021407c878d03c2067403581370a86193424692d10c0e48341468c9680d702bc307847700d503e6057860f00da05fc0c4868705da04b2042c283034901b61c6817e80d702bc3b9810f02fd008e14b8a6e801f021400e80850066008c07e803100da003c049806b1559024e0088032810b008c07e803300624a1a03bc537021101ae5e6815a8047) (q (ReplayFast.packedGroup 6 0x1b94161820700124c6c6ff822e8007001c01880328003000c11880071dc20004001823504660f8c006952b28b609dc1674001800608d405980070002010c8ca8016800700340078241002610840038409004208f437292fd001a000a009c00f0482001c01c82f9002600c41a68d57232a015a009c241000202cc11e80bf232a024c14a87d706b9003e0068013002a003c128840b0007037c00182771fad003e00a8013000e000400c80b3001e038c3808049029201048bb400f801a08fc01e82b9001e09cc177918680333b8c0034015a4da003403080190841004e0068013002a5324030802b0033002c11f85a307be012200ac00d0fde006c06e401381d2001c000945b0792002c026823f0b8a1c0402480b300260054a688116802b0a2c012401388160072003c0070032001c00a81e4800f001c00f80db0026009c0378179071a0612013cab7071a2be2009c01f0222036c0138013000e02cc140800d00023fec028802d005608d4005823f1f92433483e859b0f921f4c107821105f616f4175806f298a2ada016c40f003f036c00f402583023cd4031890a803f045400a801f0122004c074800701660114063863d001a00940168d5101060b9c007402d801a3bcc0114025812203a4059800d0002094407181490092063c79a80411ce60b8409c813c803f004c00a8007008a08fc006823104a202cc00094d1022a53241674013808a007c0098015000e02cc140844b004a12ec01680331abe0452016c00d000239a471080550b7e209a012c0070166004c016807b004a0862016c00120925342012c0250046138c029402583aa007c1bd923510261ee406680a10475007e088800706f600ec0bc806b03a213d412d8d5f030a084c185801e8027001c009802d006a00bc0128111048e0c9c1bd8037007701bc011403782f201ac0e883ad101a1f7427a825b1abe009c0c2827d013a084c8018497025d00d60128035006e01bc12d84db04ad00de57184db15e100d6012811106f6001c6af80270432103c03780f1156d0096009823f002a009495c8d5f001a0454167402f816600dc08c4025a57200b400a800d1abe53240118115047213bc0128df8805b001c05980058002001200fcad900de094a009c013003e00540488111046a003406d802707c63e8a013c60f026601bc0c2401f800e02cc000801f27b62634a6980791f0d007e009820107ca0dec00382eb003e0284199401f85d602ec0598001003e03340378ab70efe07549298baf01ce2034a6887dd1519007e17580bb016600043d887b3107a1f749b1827901a2039a009c015000e02cc00080e3048a0ea40838013003e064c0c680d9002a0034053801f00020914083819301c603b4835813b15b1007e00380b3002a000412283a90026041c006801f014e102c5e1401380024f6c4c6896d002633f4095401f87ca003405d82eb004601bc0e78a8301ce114c3988332802b024c00f8007047a08cc0598001004e00ec00a8395008a53441b086a30051005610b8241047a08cc034800d005a00542049482805b01e41cc4027803e085c6ba8241000e08f4119806900024bdc02d8f91004e00bc006800f14e200541ea899b02023ec2013d2f7003e085c003823d04660034013802d06c229c493b402d80b6007c10b8d7526aa0dec003823d00020b340758d4b0afa19f49e18261022600b405d82eb24a6039a013d2f700b2007c00380b326aa030c707805b047a000419187570eca0a541b080eb2586466a00fc01f004e0bfc1ae40278022035a00fc01f001d0086119884b0039007e119800d000e08f42558001020a395c54a401d801a035476e82752161001e00383b7047e003400f8231003a00f40308420803b003c14b8231076e0efc006801d004e4bac01082a90ff600ac1778ff0804f16540624021801a4bac00d401f847a001e14b8006803b00844d1400780661e546af801111e6001c00e8af9168e06145f6824900de073c1fe40078f2a23cc00880650046019c08880a9039e09240038efb0135001e3ca88f30152019c1248011022207b46af800d1d1604540038e2c803b46dc3ca88f30022156c00680010c1e001c07c801d037e01bc0488a5b27b6138c5a0401da402047c1624007846646dc3ca801111e6001a00bc14922ed001e007807f26aa001c7e08086800f009c7dd80a521490016a688044800300cc6af92ef045200cc0008289016646dc1c882da800308ac0008223045a173a001c0c91db90006001800d0016088c1158229000a0a24000802125d50016001800b002e08ac114801d239e0014111800701ea007c9ca4007803a000c00582970686001a00ec017045608a400e803f00420a5c0aa800720b254f495940078456001c001800b04464c54a34401d8446001c11582290206079453889930816422a00bc229009608ac00681e5045602cc14482231c1a1a6409f8022800f4b6c001c223045208ac0018049007e02cc144800712421a64706813f006a008a003c2290446000c024803f01660a24115822d01ea040c077801d009200fc0c0817500be063c01a87f5001a1a642c194a3066603fc86b8016800708ac11682290446013c0598103051206340c98155001a000c7be8006800700340aa83d50046260407082691de6000c85040078dca0cb44c980ed0236428409d8006809f) (ReplayFast.packedGroup 2 0x401984f90022008a000c003016600140198009000e1e3400180b300020a2c14692c31266383c02283091c3e37fc02386de8013001c019878d0012000c0598001001608fc2f4800f05160a3400681e10f1a4b0c0918191129600a2007c00303ce0112006c1f504aa0bda004c3e3046a08c411980070216)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31348 : (runProg 6 (evenMask 217) (s31348,get4 s31348 0) p31348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h78 h84 h86 h88 h90 h102 h104 h106
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31348 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z7412,(R u1 Z5 1)⟩,⟨Z864,(R Z4824 u90 90),Z864,Z864⟩,⟨(R u36 Z1822 36),Z5730,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2739 113),Z6735,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z194,Z3823,Z7643,Z194⟩,⟨Z1129,(R Z4976 u90 90),Z1129,Z1129⟩,⟨Z2108,Z5860,Z2108,Z2108⟩,⟨(R u113 Z2956 113),Z6890,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,(R Z4334 u102 102),Z7815,Z455⟩,⟨Z1363,(R (R Z5424 u90 90) u106 106),Z1363,Z1363⟩,⟨Z2304,Z6122,Z2304,Z2304⟩,⟨(R u127 Z3165 127),Z7007,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4618 u102 102),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1504,(R (R Z5567 u90 90) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z6450,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3274 63),Z7171,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,Z7442,(R u65 Z34 65)⟩,⟨Z969,Z4856,Z969,Z969⟩,⟨Z1911,Z5751,Z1911,Z1911⟩,⟨(R (R Z2804 u86 86) u102 102),Z6777,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u22 Z263 22),Z3873,Z7685,(R u22 Z263 22)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4998,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2144,Z5983,Z2144,Z2144⟩,⟨(R Z3013 u90 90),Z6913,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4413 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1390,Z5462,Z1390,Z1390⟩,⟨Z2347,Z6170,Z2347,Z2347⟩,⟨Z3210,Z7038,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z726 15),Z4676,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5591 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),Z6535,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3321,Z7217,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,Z7568,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4887 u106 106),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1944,(R Z5805 u102 102),Z1944,Z1944⟩,⟨Z2859,Z6820,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z4002,Z7711,(R u79 Z341 79)⟩,⟨Z1273,(R Z5024 u102 102),Z1273,Z1273⟩,⟨Z2229,Z6031,Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z6961,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z586,(R Z4486 u106 106),Z586,Z586⟩,⟨Z1426,Z5497,Z1426,Z1426⟩,⟨Z2377,Z6226,Z2377,Z2377⟩,⟨Z3227,Z7097,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z748 79),Z4730,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u88 Z1650 88),(R Z5636 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2621 113),Z6591,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,Z7239,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,Z7609,(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),(R Z4957 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2029,(R Z5839 u106 106),Z2029,Z2029⟩,⟨(R u88 Z2900 88),Z6847,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4080,Z7755,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1298,Z5044,Z1298,Z1298⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6071,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3119,Z6984,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z634 15),Z4538,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1478,(R (R Z5533 u90 90) u102 102),Z1478,Z1478⟩,⟨(R u104 Z2495 104),Z6302,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3254 127),Z7127,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4799 u90 90),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5688 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u84 Z2680 84),Z6707,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3536,Z7268,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z7423,(R u65 Z19 65)⟩,⟨Z917,Z4834,Z917,Z917⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5734 u106 106),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2750,Z6746,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z3829,Z7649,(R u65 Z221 65)⟩,⟨(R u88 Z1156 88),(R Z4982 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2130 u106 106),Z5869,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2978,Z6897,Z2978,Z2978⟩⟩,⟨⟨Z475,Z4354,Z7842,Z475⟩,⟨Z1369,(R Z5430 u90 90),Z1369,Z1369⟩,⟨Z2326,Z6135,Z2326,Z2326⟩,⟨Z3194,Z7014,Z3194,Z3194⟩⟩,⟨⟨(R u78 Z712 78),Z4634,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u22 Z1511 22),(R (R Z5571 u90 90) u106 106),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2541,Z6470,Z2541,Z2541⟩,⟨(R u127 Z3294 127),Z7186,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,Z7450,(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4869 u102 102) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1919 u102 102),(R Z5791 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z6784,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3878,Z7689,(R (R Z296 u86 86) u102 102)⟩,⟨Z1236,(R Z5003 u102 102),Z1236,Z1236⟩,⟨(R u44 Z2148 44),Z5994,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6933,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z545 79),Z4422,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1395,(R Z5477 u102 102),Z1395,Z1395⟩,⟨Z2351,Z6186,Z2351,Z2351⟩,⟨Z3214,Z7043,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z731 15),Z4688,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5601 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),Z6547,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3328,Z7225,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,Z7578,(R u65 Z70 65)⟩,⟨(R u22 Z1025 22),Z4894,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1950 u40 40),(R Z5812 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6828,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z349,(R Z4022 u106 106),Z7730,Z349⟩,⟨(R Z1285 u90 90),(R Z5028 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2236 u108 108),Z6039,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,Z6970,Z3086,Z3086⟩⟩,⟨⟨Z602,Z4506,Z602,Z602⟩,⟨Z1430,(R Z5509 u90 90),Z1430,Z1430⟩,⟨(R (R Z2395 u102 102) u106 106),Z6234,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3234 63),Z7104,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4738,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5650,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z6618,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,Z7246,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z7627,Z141⟩,⟨(R u22 Z1083 22),Z4962,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z5844 u106 106),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6854,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z414 1),Z4098,Z7764,(R u1 Z414 1)⟩,⟨Z1302,Z5048,Z1302,Z1302⟩,⟨(R u44 Z2254 44),Z6087,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3123 u108 108),Z6990,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4546,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1482,(R Z5538 u90 90),Z1482,Z1482⟩,⟨(R u49 Z2524 49),Z6319,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),Z7135,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4808,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1772 36),Z5704,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u84 Z2688 84),Z6716,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3542,Z7282,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,Z7430,(R u65 Z23 65)⟩,⟨(R Z940 u20 20),Z4844,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,Z5739,Z1871,Z1871⟩,⟨(R u22 Z2769 22),Z6752,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,Z7658,(R u65 Z232 65)⟩,⟨(R u88 Z1162 88),Z4987,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,Z5954,Z2135,Z2135⟩,⟨Z2987,Z6901,Z2987,Z2987⟩⟩,⟨⟨Z483,(R Z4370 u90 90),Z483,Z483⟩,⟨Z1376,Z5441,Z1376,Z1376⟩,⟨Z2330,Z6147,Z2330,Z2330⟩,⟨Z3198,Z7025,Z3198,Z3198⟩⟩,⟨⟨(R u78 Z716 78),(R Z4654 u106 106),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u78 Z1529 78),(R Z5578 u90 90),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u49 Z2545 49),Z6494,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3298 127),Z7192,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,Z7466,(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4875 u102 102),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1930,(R (R Z5796 u102 102) u106 106),Z1930,Z1930⟩,⟨(R u127 Z2837 127),Z6808,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3882,Z7695,(R u15 Z308 15)⟩,⟨Z1245,Z5007,Z1245,Z1245⟩,⟨(R u44 Z2152 44),Z6007,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3045 127),Z6937,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4454,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1401,Z5484,Z1401,Z1401⟩,⟨Z2359,Z6199,Z2359,Z2359⟩,⟨Z3219,Z7050,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z737 15),Z4700,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1629,Z5607,Z1629,Z1629⟩,⟨(R u113 Z2577 113),Z6559,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3392,Z7229,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,Z7588,(R u1 Z91 1)⟩,⟨Z1038,Z4899,Z1038,Z1038⟩,⟨(R Z2002 u40 40),(R Z5817 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2888 104),Z6836,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4034,Z7738,(R (R Z378 u24 24) u40 40)⟩,⟨Z1290,(R Z5036 u106 106),Z1290,Z1290⟩,⟨Z2241,Z6054,Z2241,Z2241⟩,⟨Z3099,Z6974,Z3099,Z3099⟩⟩,⟨⟨(R Z613 u108 108),Z4522,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u84 Z1440 84),(R Z5516 u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6254,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),Z7108,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4743,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5658,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z6663,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,Z7251,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3764,Z7632,(R Z162 u20 20)⟩,⟨(R u22 Z1093 22),(R Z4966 u90 90),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5848 u106 106),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u49 Z2932 49),Z6878,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4114,Z7768,(R u65 Z437 65)⟩,⟨Z1306,Z5052,Z1306,Z1306⟩,⟨(R u44 Z2258 44),Z6095,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3140 63),Z6995,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4593 u102 102) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1494,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z6410,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),Z7148,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4813 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R Z5719 u102 102),Z1809,Z1809⟩,⟨(R u49 Z2706 49),Z6722,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3560,Z7290,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,Z7434,(R u65 Z28 65)⟩,⟨(R u84 Z950 84),(R Z4850 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1893,Z5747,Z1893,Z1893⟩,⟨(R Z2800 u102 102),Z6756,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,Z7676,(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4991,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 Z2140 44),Z5963,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2991,Z6906,Z2991,Z2991⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4396 u90 90) u106 106),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1383,Z5456,Z1383,Z1383⟩,⟨Z2342,Z6159,Z2342,Z2342⟩,⟨Z3202,Z7033,Z3202,Z3202⟩⟩,⟨⟨(R u78 Z720 78),(R Z4664 u106 106),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5583 u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2549 49),Z6519,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,Z7200,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,Z7485,(R u65 Z62 65)⟩,⟨(R u84 Z1011 84),(R Z4883 u106 106),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1934,(R (R Z5800 u102 102) u106 106),Z1934,Z1934⟩,⟨(R u127 Z2849 127),Z6816,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3886,Z7706,(R u79 Z331 79)⟩,⟨Z1256,Z5011,Z1256,Z1256⟩,⟨Z2156,Z6022,Z2156,Z2156⟩,⟨(R u127 Z3056 127),Z6944,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z579,Z4470,Z579,Z579⟩,⟨Z1410,(R Z5490 u106 106),Z1410,Z1410⟩,⟨Z2369,Z6218,Z2369,Z2369⟩,⟨Z3223,Z7080,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z743 79),Z4716,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1645,Z5630,Z1645,Z1645⟩,⟨(R u49 Z2598 49),Z6567,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,Z7235,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,Z7594,(R u65 Z116 65)⟩,⟨Z1069,(R Z4952 u90 90),Z1069,Z1069⟩,⟨(R u104 Z2009 104),(R Z5822 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6840,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4062,Z7744,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1294,(R Z5040 u106 106),Z1294,Z1294⟩,⟨(R u44 Z2246 44),Z6063,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3110,Z6980,Z3110,Z3110⟩⟩,⟨⟨(R Z617 u108 108),Z4530,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1464,(R Z5521 u90 90),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6282,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),Z7117,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4747,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1737,(R (R Z5673 u102 102) u106 106),Z1737,Z1737⟩,⟨(R u36 Z2659 36),Z6695,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3505,Z7256,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3773,Z7639,(R u84 Z179 84)⟩,⟨(R (R u22 Z1097 22) u24 24),(R (R Z4972 u90 90) u106 106),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z2089,Z5853,Z2089,Z2089⟩,⟨(R u113 Z2947 113),Z6883,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4318,Z7806,(R u65 Z447 65)⟩,⟨Z1311,Z5056,Z1311,Z1311⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6103,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u127 Z3154 127),Z7000,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4602 u102 102),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1499,(R (R Z5556 u90 90) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z6419,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),Z7162,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4819 u90 90) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1815 u100 100),(R Z5723 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2731 113),Z6729,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,Z7350,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z7419,(R u1 Z9 1)⟩,⟨(R Z888 u20 20),(R Z4825 u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5731,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2743 113),Z6736,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3826,Z7644,(R u1 Z200 1)⟩,⟨(R Z1150 u24 24),(R Z4977 u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2109,Z5863,Z2109,Z2109⟩,⟨(R u113 Z2958 113),Z6891,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,(R Z4342 u106 106),Z7817,Z459⟩,⟨Z1364,(R Z5426 u90 90),Z1364,Z1364⟩,⟨Z2316,Z6126,Z2316,Z2316⟩,⟨(R u127 Z3166 127),Z7010,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u78 Z709 78),(R Z4622 u106 106),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u22 Z1505 22),(R (R Z5568 u90 90) u106 106),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2537 113),Z6454,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),Z7172,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z7443,Z35⟩,⟨(R u88 (R u84 Z997 84) 88),Z4857,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1912,Z5752,Z1912,Z1912⟩,⟨(R (R Z2805 u86 86) u102 102),Z6781,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z269 u14 14),Z3874,Z7686,(R Z269 u14 14)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4999,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2145,Z5986,Z2145,Z2145⟩,⟨(R (R Z3014 u90 90) u106 106),Z6914,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4415 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1392,Z5463,Z1392,Z1392⟩,⟨Z2348,Z6174,Z2348,Z2348⟩,⟨Z3211,Z7040,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z727 15),Z4678,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5596,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),Z6538,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3323,Z7218,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,Z7575,(R u65 Z67 65)⟩,⟨(R u84 Z1016 84),(R Z4888 u106 106),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1946 u40 40),(R Z5807 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2860,Z6825,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z343 79),Z4006,Z7720,(R u79 Z343 79)⟩,⟨Z1274,(R Z5025 u102 102),Z1274,Z1274⟩,⟨Z2230,Z6034,Z2230,Z2230⟩,⟨Z3068,Z6963,Z3068,Z3068⟩⟩,⟨⟨Z593,Z4494,Z593,Z593⟩,⟨Z1427,Z5505,Z1427,Z1427⟩,⟨(R u78 Z2378 78),Z6227,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3228,Z7098,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z749 79),Z4732,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1655,Z5641,Z1655,Z1655⟩,⟨(R u113 Z2622 113),Z6595,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,Z7240,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3747,Z7611,(R u65 Z129 65)⟩,⟨Z1075,Z4958,Z1075,Z1075⟩,⟨(R u104 Z2064 104),(R Z5840 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6848,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4086 u102 102),Z7757,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1299,Z5045,Z1299,Z1299⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6078,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R Z3120 u108 108),Z6986,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4540,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1479,(R (R Z5535 u90 90) u106 106),Z1479,Z1479⟩,⟨(R Z2503 u108 108),Z6310,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3256 127),Z7129,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z789 79),Z4802,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5689 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u84 Z2682 84),Z6711,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3538,Z7269,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,Z7424,(R u65 Z20 65)⟩,⟨Z934,Z4836,Z934,Z934⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5735 u106 106),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2753,Z6747,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z225 65),Z3830,Z7650,(R u65 Z225 65)⟩,⟨(R u88 Z1158 88),Z4983,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2131 u106 106),Z5870,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2981,Z6898,Z2981,Z2981⟩⟩,⟨⟨(R Z480 u14 14),Z4358,Z7849,(R Z480 u14 14)⟩,⟨Z1370,Z5431,Z1370,Z1370⟩,⟨Z2327,Z6138,Z2327,Z2327⟩,⟨Z3195,Z7015,Z3195,Z3195⟩⟩,⟨⟨(R u78 Z713 78),Z4638,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1513,(R Z5573 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2542 49),Z6482,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),Z7189,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,Z7451,(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4871 u102 102),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1920 u102 102),(R Z5792 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2820 63),Z6790,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z300,Z3879,Z7691,Z300⟩,⟨Z1238,Z5004,Z1238,Z1238⟩,⟨(R u44 Z2149 44),Z5995,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3018,Z6934,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),Z4423,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1397,(R Z5478 u102 102),Z1397,Z1397⟩,⟨Z2353,Z6190,Z2353,Z2353⟩,⟨Z3216,Z7044,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z732 15),Z4692,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1606,Z5604,Z1606,Z1606⟩,⟨(R u113 Z2574 113),Z6554,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3352,Z7226,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3703,Z7580,(R u65 Z71 65)⟩,⟨(R u22 Z1026 22),Z4895,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1977,(R Z5813 u102 102),Z1977,Z1977⟩,⟨(R (R Z2884 u24 24) u40 40),Z6829,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z353,(R Z4024 u106 106),Z7731,Z353⟩,⟨(R Z1286 u90 90),Z5032,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2237 u108 108),Z6042,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3087 44),Z6971,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z603,Z4510,Z603,Z603⟩,⟨(R u84 Z1437 84),(R Z5510 u90 90),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6242,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),Z7105,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4739,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5652,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z6619,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,Z7247,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3761,Z7629,(R u36 Z148 36)⟩,⟨(R u22 Z1084 22),Z4963,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5845 u106 106),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z2912,Z6860,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z415 1),Z4100,Z7765,(R u1 Z415 1)⟩,⟨Z1303,Z5049,Z1303,Z1303⟩,⟨(R u44 Z2255 44),Z6090,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3124,Z6991,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),Z4550,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1490,(R Z5539 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2525 113),Z6338,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),Z7136,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4809,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1774 36),Z5705,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u84 Z2691 84),Z6719,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3543,Z7287,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,Z7431,(R u65 Z24 65)⟩,⟨(R Z941 u20 20),Z4845,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1873,Z5741,Z1873,Z1873⟩,⟨(R u22 Z2773 22),Z6753,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3847,Z7663,(R u65 Z233 65)⟩,⟨Z1167,Z4988,Z1167,Z1167⟩,⟨(R u44 Z2137 44),Z5955,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2988,Z6902,Z2988,Z2988⟩⟩,⟨⟨(R Z484 u14 14),(R Z4374 u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1377,Z5442,Z1377,Z1377⟩,⟨Z2331,Z6154,Z2331,Z2331⟩,⟨Z3199,Z7026,Z3199,Z3199⟩⟩,⟨⟨(R u78 Z717 78),(R Z4656 u106 106),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1530,(R Z5579 u90 90),Z1530,Z1530⟩,⟨(R u49 Z2546 49),Z6495,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3299 127),Z7193,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,Z7475,(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4878,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1931,(R (R Z5797 u102 102) u106 106),Z1931,Z1931⟩,⟨(R u127 Z2840 127),Z6810,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3883,Z7696,(R u15 Z309 15)⟩,⟨Z1247,Z5008,Z1247,Z1247⟩,⟨Z2153,Z6015,Z2153,Z2153⟩,⟨(R u127 Z3049 127),Z6938,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4458,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1404,Z5486,Z1404,Z1404⟩,⟨Z2360,Z6202,Z2360,Z2360⟩,⟨Z3220,Z7051,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z739 15),Z4704,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1630 u24 24),(R (R Z5618 u102 102) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2593,Z6562,Z2593,Z2593⟩,⟨Z3393,Z7230,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3732,Z7589,(R u1 Z92 1)⟩,⟨Z1063,Z4900,Z1063,Z1063⟩,⟨(R u104 Z2004 104),(R Z5818 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2889 88),Z6837,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4038,Z7739,(R (R Z379 u24 24) u40 40)⟩,⟨Z1291,(R Z5037 u106 106),Z1291,Z1291⟩,⟨(R u44 Z2243 44),Z6055,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3101,Z6976,Z3101,Z3101⟩⟩,⟨⟨(R Z614 u108 108),Z4524,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1443 u90 90),(R Z5517 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6255,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),Z7112,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4744 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5659,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,Z6667,Z2645,Z2645⟩,⟨Z3498,Z7253,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z172,Z3765,Z7633,Z172⟩,⟨(R u22 Z1094 22),(R Z4967 u90 90),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z5849 u106 106),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u113 Z2940 113),Z6879,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4116,Z7774,(R u65 Z440 65)⟩,⟨Z1307,Z5053,Z1307,Z1307⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6098,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3151 127),Z6997,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4594 u102 102) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1495,(R (R Z5553 u90 90) u102 102),Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6411,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),Z7150,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4814 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5720 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2707 49),Z6723,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3563,Z7291,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3635,Z7436,(R u65 Z29 65)⟩,⟨(R u84 Z951 84),Z4851,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1894,Z5748,Z1894,Z1894⟩,⟨(R Z2801 u86 86),Z6761,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z244,Z3861,Z7677,Z244⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4993 u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2141,Z5966,Z2141,Z2141⟩,⟨Z2992,Z6907,Z2992,Z2992⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4402 u90 90),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1387,(R Z5457 u106 106),Z1387,Z1387⟩,⟨Z2343,Z6162,Z2343,Z2343⟩,⟨Z3203,Z7034,Z3203,Z3203⟩⟩,⟨⟨(R u78 Z721 78),(R Z4668 u106 106),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5584 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),Z6522,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3318,Z7201,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,Z7486,(R u65 Z63 65)⟩,⟨(R u84 Z1012 84),(R Z4884 u106 106),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1941,(R (R Z5801 u102 102) u106 106),Z1941,Z1941⟩,⟨(R u127 Z2850 127),Z6817,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3990,Z7708,(R u79 Z334 79)⟩,⟨Z1257,(R Z5021 u102 102),Z1257,Z1257⟩,⟨Z2189,Z6023,Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6945,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4472,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1413,(R Z5491 u106 106),Z1413,Z1413⟩,⟨(R Z2370 u14 14),Z6219,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3224,Z7081,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z744 79),Z4718,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u88 Z1646 88),(R Z5633 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2606 49),Z6579,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3399,Z7236,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,Z7595,(R u65 Z118 65)⟩,⟨(R Z1070 u86 86),Z4953,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2010 104),Z5833,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2897 104),Z6844,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4066 u90 90),Z7745,(R u88 Z391 88)⟩,⟨Z1295,(R Z5041 u106 106),Z1295,Z1295⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6066,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3112,Z6981,Z3112,Z3112⟩⟩,⟨⟨Z618,Z4532,Z618,Z618⟩,⟨Z1469,(R (R Z5525 u90 90) u106 106),Z1469,Z1469⟩,⟨Z2454,Z6286,Z2454,Z2454⟩,⟨(R u127 Z3251 127),Z7118,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4748,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5676 u102 102),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u36 Z2664 36),Z6702,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3506,Z7262,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3774,Z7640,(R u84 Z181 84)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z4973 u90 90),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2090,Z5855,Z2090,Z2090⟩,⟨(R u113 Z2952 113),Z6884,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4322,Z7807,(R u65 Z449 65)⟩,⟨Z1341,(R Z5418 u90 90),Z1341,Z1341⟩,⟨(R u44 Z2265 44),Z6106,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u127 Z3162 127),Z7001,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4606 u102 102),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1500,(R (R Z5557 u90 90) u102 102),Z1500,Z1500⟩,⟨(R u113 Z2533 113),Z6438,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),Z7168,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4821 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R Z5724 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2732 113),Z6730,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3577,Z7351,Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3593,Z7421,(R u1 Z12 1)⟩,⟨(R u84 Z906 84),Z4827,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5732 u106 106),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2744 113),Z6737,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3827,Z7646,(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),(R Z4978 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2122,Z5864,Z2122,Z2122⟩,⟨Z2965,Z6893,Z2965,Z2965⟩⟩,⟨⟨Z462,Z4346,Z7839,Z462⟩,⟨Z1366,(R Z5427 u90 90),Z1366,Z1366⟩,⟨Z2318,Z6130,Z2318,Z2318⟩,⟨Z3175,Z7012,Z3175,Z3175⟩⟩,⟨⟨(R u78 Z710 78),(R Z4624 u106 106),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1507,(R (R Z5569 u90 90) u106 106),Z1507,Z1507⟩,⟨(R u113 Z2538 113),Z6455,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),Z7173,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,Z7444,(R u1 Z36 1)⟩,⟨(R u84 Z999 84),Z4858,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1913,(R (R Z5789 u102 102) u106 106),Z1913,Z1913⟩,⟨Z2806,Z6782,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z275 78),Z3875,Z7687,(R u78 Z275 78)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5000,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2146,Z5990,Z2146,Z2146⟩,⟨(R (R Z3015 u90 90) u106 106),Z6915,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4418 u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1393,(R Z5473 u102 102),Z1393,Z1393⟩,⟨Z2349,Z6175,Z2349,Z2349⟩,⟨Z3212,Z7041,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z728 15),Z4680,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5599 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2571 113),Z6539,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3324,Z7219,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3697,Z7576,(R u65 Z68 65)⟩,⟨(R u84 Z1020 84),Z4890,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1947 u40 40),(R Z5810 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2881 u24 24),Z6826,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4014 u102 102),Z7727,(R u79 Z344 79)⟩,⟨(R Z1282 u90 90),(R Z5026 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2231,Z6035,Z2231,Z2231⟩,⟨Z3071,Z6968,Z3071,Z3071⟩⟩,⟨⟨Z594,Z4498,Z594,Z594⟩,⟨(R u84 Z1428 84),Z5506,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u78 Z2384 78),Z6230,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3229,Z7099,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z750 79),Z4736,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5648,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2623 113),Z6607,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3434,Z7244,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,Z7620,(R u65 Z130 65)⟩,⟨(R u22 Z1081 22),(R Z4959 u106 106),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 Z2065 104),(R Z5841 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u88 Z2903 88),Z6850,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4088 u102 102),Z7758,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1300,Z5046,Z1300,Z1300⟩,⟨(R u44 Z2252 44),Z6079,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3121 u108 108),Z6988,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4542,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1480,(R Z5536 u90 90),Z1480,Z1480⟩,⟨(R u49 Z2511 49),Z6311,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),Z7131,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z790 79),(R Z4804 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1765,(R Z5690 u106 106),Z1765,Z1765⟩,⟨Z2684,Z6713,Z2684,Z2684⟩,⟨Z3539,Z7270,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7426,(R u65 Z21 65)⟩,⟨Z935,Z4837,Z935,Z935⟩,⟨(R u36 Z1834 36),(R Z5736 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2767,Z6749,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z226 65),Z3831,Z7651,(R u65 Z226 65)⟩,⟨(R u88 Z1159 88),(R Z4984 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2133 u106 106),Z5871,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2984,Z6899,Z2984,Z2984⟩⟩,⟨⟨(R Z481 u14 14),Z4362,Z7851,(R Z481 u14 14)⟩,⟨Z1371,Z5432,Z1371,Z1371⟩,⟨Z2328,Z6139,Z2328,Z2328⟩,⟨Z3196,Z7023,Z3196,Z3196⟩⟩,⟨⟨(R u78 Z714 78),Z4640,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u22 Z1515 22),(R Z5575 u90 90),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2543 49),Z6487,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3296 127),Z7190,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,Z7458,(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4872 u102 102),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1922 u102 102),(R Z5793 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),Z6791,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3880,Z7693,(R u15 Z302 15)⟩,⟨Z1239,(R Z5005 u106 106),Z1239,Z1239⟩,⟨(R u44 Z2150 44),Z5999,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3025 63),Z6935,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4426,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1398,(R Z5479 u102 102),Z1398,Z1398⟩,⟨Z2354,Z6194,Z2354,Z2354⟩,⟨Z3217,Z7047,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z734 15),Z4693,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1627 u24 24),Z5605,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2575 113),Z6555,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,Z7227,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3706,Z7585,Z87⟩,⟨(R u22 Z1027 22),Z4896,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z1999 u40 40),(R Z5814 u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6830,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4030,Z7732,(R (R Z376 u24 24) u40 40)⟩,⟨Z1287,Z5033,Z1287,Z1287⟩,⟨(R Z2238 u108 108),Z6043,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3091 44),Z6972,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z605,(R Z4518 u102 102),Z605,Z605⟩,⟨(R u84 Z1438 84),(R (R Z5512 u90 90) u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6246,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),Z7106,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z758,Z4740,Z758,Z758⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5654 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),Z6623,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,Z7248,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3762,Z7630,(R u36 Z154 36)⟩,⟨(R u22 Z1085 22),Z4964,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z5846 u106 106),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u49 Z2920 49),Z6861,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4106,Z7766,(R u1 Z426 1)⟩,⟨Z1304,Z5050,Z1304,Z1304⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6091,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u63 Z3127 63),Z6992,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4552,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1491,(R Z5540 u90 90),Z1491,Z1491⟩,⟨(R u113 Z2526 113),Z6347,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3262 127),Z7144,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4811,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1791,Z5707,Z1791,Z1791⟩,⟨(R Z2694 u100 100),Z6720,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3553,Z7288,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z7432,(R u65 Z25 65)⟩,⟨(R u84 Z948 84),Z4847,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1879,Z5743,Z1879,Z1879⟩,⟨Z2781,Z6754,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z237 65),Z3848,Z7665,(R u65 Z237 65)⟩,⟨Z1181,Z4989,Z1181,Z1181⟩,⟨(R u44 Z2138 44),Z5959,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2989,Z6904,Z2989,Z2989⟩⟩,⟨⟨(R Z485 u14 14),(R Z4378 u90 90),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1381,Z5443,Z1381,Z1381⟩,⟨Z2338,Z6155,Z2338,Z2338⟩,⟨Z3200,Z7031,Z3200,Z3200⟩⟩,⟨⟨(R u78 Z718 78),(R Z4660 u106 106),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u78 Z1536 78),(R Z5581 u90 90),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u49 Z2547 49),Z6499,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3300 127),Z7198,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,Z7477,(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4879,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1932,(R (R Z5798 u102 102) u106 106),Z1932,Z1932⟩,⟨(R u127 Z2846 127),Z6812,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3884,Z7697,(R u15 Z320 15)⟩,⟨Z1248,Z5009,Z1248,Z1248⟩,⟨Z2154,Z6018,Z2154,Z2154⟩,⟨(R u127 Z3050 127),Z6942,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z562,Z4462,Z562,Z562⟩,⟨Z1406,(R Z5488 u106 106),Z1406,Z1406⟩,⟨Z2362,Z6203,Z2362,Z2362⟩,⟨Z3221,Z7052,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z741 15),Z4706,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),(R Z5621 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,Z6563,Z2594,Z2594⟩,⟨Z3394,Z7232,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7591,(R u1 Z104 1)⟩,⟨Z1064,Z4901,Z1064,Z1064⟩,⟨(R u104 Z2006 104),(R Z5819 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2891 104),Z6838,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u88 Z382 88),Z4042,Z7740,(R u88 Z382 88)⟩,⟨Z1292,(R Z5038 u106 106),Z1292,Z1292⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6058,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3106,Z6978,Z3106,Z3106⟩⟩,⟨⟨(R Z615 u108 108),(R Z4526 u106 106),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1447,(R Z5518 u90 90),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6258,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z7115,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4745,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1712,Z5661,Z1712,Z1712⟩,⟨Z2647,Z6670,Z2647,Z2647⟩,⟨Z3500,Z7254,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3767,Z7635,(R u84 Z173 84)⟩,⟨(R u22 Z1095 22),(R Z4968 u90 90),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2083,(R Z5850 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2943 113),Z6881,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4118,Z7784,(R u65 Z441 65)⟩,⟨Z1308,Z5054,Z1308,Z1308⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6099,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3152 127),Z6998,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4596 u102 102) u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1496,(R (R Z5554 u90 90) u102 102),Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z6412,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),Z7159,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4815 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5721 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2719 49),Z6727,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,Z7292,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3637,Z7440,(R u65 Z30 65)⟩,⟨(R u84 Z952 84),Z4854,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1896,Z5749,Z1896,Z1896⟩,⟨(R (R Z2802 u86 86) u102 102),Z6762,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z247,Z3866,Z7683,Z247⟩,⟨(R u88 Z1216 88),(R Z4995 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2142,Z5970,Z2142,Z2142⟩,⟨Z3002,Z6908,Z3002,Z3002⟩⟩,⟨⟨Z512,(R Z4406 u90 90),Z512,Z512⟩,⟨Z1388,Z5459,Z1388,Z1388⟩,⟨Z2344,Z6163,Z2344,Z2344⟩,⟨Z3208,Z7035,Z3208,Z3208⟩⟩,⟨⟨(R u78 Z722 78),(R Z4670 u106 106),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5585 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),Z6530,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3319,Z7215,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,Z7488,(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4885 u106 106),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1942,(R Z5802 u102 102),Z1942,Z1942⟩,⟨(R u127 Z2852 127),Z6818,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3994 u90 90),Z7709,(R u79 Z335 79)⟩,⟨Z1259,(R (R Z5022 u102 102) u106 106),Z1259,Z1259⟩,⟨(R u44 Z2191 44),Z6027,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3061 127),Z6959,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4478 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1420 u20 20),(R Z5492 u106 106),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R Z2371 u14 14),Z6222,(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨Z3225,Z7095,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z745 79),Z4722,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u88 Z1647 88),(R Z5634 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2607 49),Z6587,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3412,Z7237,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,Z7596,(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),Z4954,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2013 104),Z5835,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u88 Z2898 88),Z6845,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 Z392 104),Z4074,Z7746,(R u104 Z392 104)⟩,⟨Z1296,Z5042,Z1296,Z1296⟩,⟨(R u44 Z2248 44),Z6067,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3115,Z6982,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z631 15),Z4534,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1470,(R Z5530 u90 90),Z1470,Z1470⟩,⟨(R Z2478 u40 40),Z6290,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3252 127),Z7125,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4749,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5679 u102 102),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R Z2669 u20 20),Z6703,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3528,Z7263,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3793,Z7641,(R u84 Z184 84)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4974 u90 90),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2104,Z5857,Z2104,Z2104⟩,⟨(R u113 Z2953 113),Z6886,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4326,Z7812,(R u65 Z450 65)⟩,⟨Z1343,(R Z5420 u90 90),Z1343,Z1343⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨(R u127 Z3163 127),Z7003,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u78 Z706 78),(R Z4610 u102 102),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1501,(R (R Z5558 u90 90) u102 102),Z1501,Z1501⟩,⟨(R u113 Z2534 113),Z6439,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),Z7169,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4822 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5725 u106 106),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2733 113),Z6731,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3579,Z7397,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z7422,(R u1 Z18 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4833,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u36 Z1828 36),(R Z5733 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2745 113),Z6738,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3828,Z7648,(R u1 Z213 1)⟩,⟨(R Z1154 u24 24),Z4980,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2128,Z5865,Z2128,Z2128⟩,⟨Z2977,Z6895,Z2977,Z2977⟩⟩,⟨⟨Z473,Z4350,Z7840,Z473⟩,⟨Z1367,(R Z5429 u90 90),Z1367,Z1367⟩,⟨Z2319,Z6131,Z2319,Z2319⟩,⟨Z3177,Z7013,Z3177,Z3177⟩⟩,⟨⟨(R u78 Z711 78),Z4628,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u22 Z1509 22),(R (R Z5570 u90 90) u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2540 113),Z6463,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3293 127),Z7177,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,Z7449,(R u1 Z37 1)⟩,⟨(R u84 Z1000 84),(R Z4868 u102 102),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1918 u102 102),(R Z5790 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),Z6783,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u78 Z284 78),Z3877,Z7688,(R u78 Z284 78)⟩,⟨Z1235,Z5001,Z1235,Z1235⟩,⟨(R u44 Z2147 44),Z5991,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6916,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4420 u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1394,(R (R Z5474 u102 102) u106 106),Z1394,Z1394⟩,⟨Z2350,Z6182,Z2350,Z2350⟩,⟨Z3213,Z7042,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z730 15),Z4684,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5600,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),Z6546,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3325,Z7224,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3699,Z7577,(R u65 Z69 65)⟩,⟨Z1023,Z4892,Z1023,Z1023⟩,⟨(R Z1948 u40 40),(R Z5811 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6827,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z4018,Z7728,(R u79 Z346 79)⟩,⟨(R Z1283 u90 90),(R Z5027 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2235,Z6038,Z2235,Z2235⟩,⟨(R u44 Z3085 44),Z6969,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z599,Z4502,Z599,Z599⟩,⟨(R u84 Z1429 84),Z5508,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u78 Z2390 78),Z6231,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u63 Z3232 63),Z7101,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4737 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5649,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z6615,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,Z7245,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z139,Z3758,Z7622,Z139⟩,⟨(R u22 Z1082 22),Z4961,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u104 Z2076 104),(R Z5843 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6853,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z406,(R Z4096 u106 106),Z7763,Z406⟩,⟨Z1301,Z5047,Z1301,Z1301⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6086,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R Z3122 u108 108),Z6989,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4544,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1481,(R Z5537 u90 90),Z1481,Z1481⟩,⟨(R u49 Z2515 49),Z6315,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),Z7133,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4806 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u36 Z1770 36),(R Z5692 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u84 Z2686 84),Z6714,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3540,Z7279,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,Z7428,(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R Z4842 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5737 u106 106),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u22 Z2768 22),Z6751,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3832,Z7657,(R u65 Z227 65)⟩,⟨(R u88 Z1161 88),Z4985,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2134 u106 106),Z5872,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2986,Z6900,Z2986,Z2986⟩⟩,⟨⟨(R Z482 u14 14),Z4366,Z7852,(R Z482 u14 14)⟩,⟨Z1375,(R Z5436 u106 106),Z1375,Z1375⟩,⟨Z2329,Z6146,Z2329,Z2329⟩,⟨Z3197,Z7024,Z3197,Z3197⟩⟩,⟨⟨(R u78 Z715 78),(R Z4652 u106 106),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u22 Z1518 22),(R Z5577 u90 90),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2544 49),Z6490,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3297 127),Z7191,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,Z7459,(R u1 Z41 1)⟩,⟨(R u84 Z1006 84),(R Z4874 u102 102),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1929,(R Z5794 u102 102),Z1929,Z1929⟩,⟨(R u127 Z2834 127),Z6806,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3881,Z7694,(R u15 Z305 15)⟩,⟨Z1241,Z5006,Z1241,Z1241⟩,⟨(R u44 Z2151 44),Z6006,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3037 63),Z6936,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4450,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1400,(R Z5481 u106 106),Z1400,Z1400⟩,⟨Z2356,Z6195,Z2356,Z2356⟩,⟨Z3218,Z7049,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z735 15),Z4694,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1628 u24 24),Z5606,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2576 113),Z6558,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3380,Z7228,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z7587,Z88⟩,⟨Z1037,Z4897,Z1037,Z1037⟩,⟨(R Z2001 u40 40),(R Z5816 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2886,Z6831,Z2886,Z2886⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4032,Z7733,(R (R Z377 u24 24) u40 40)⟩,⟨Z1289,Z5034,Z1289,Z1289⟩,⟨(R Z2240 u108 108),Z6050,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3093,Z6973,Z3093,Z3093⟩⟩,⟨⟨Z612,(R Z4520 u102 102),Z612,Z612⟩,⟨Z1439,(R (R Z5514 u90 90) u106 106),Z1439,Z1439⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6250,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z7107,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4742 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5656 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6662,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,Z7249,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3763,Z7631,(R u36 Z159 36)⟩,⟨(R u22 Z1086 22),Z4965,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5847 u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u49 Z2921 49),Z6871,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4108,Z7767,(R u65 Z434 65)⟩,⟨Z1305,Z5051,Z1305,Z1305⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6094,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u63 Z3128 63),Z6993,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4590 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1492,(R Z5541 u90 90),Z1492,Z1492⟩,⟨(R u113 Z2527 113),Z6406,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),Z7146,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z811,Z4812,Z811,Z811⟩,⟨Z1808,(R (R Z5718 u102 102) u106 106),Z1808,Z1808⟩,⟨Z2700,Z6721,Z2700,Z2700⟩,⟨Z3559,Z7289,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,Z7433,(R u65 Z26 65)⟩,⟨(R u84 Z949 84),Z4848,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1892,Z5746,Z1892,Z1892⟩,⟨Z2790,Z6755,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z238 65),Z3854,Z7674,(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4990,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u44 Z2139 44),Z5962,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2990,Z6905,Z2990,Z2990⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4386 u90 90) u102 102),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1382,(R Z5447 u106 106),Z1382,Z1382⟩,⟨Z2339,Z6158,Z2339,Z2339⟩,⟨Z3201,Z7032,Z3201,Z3201⟩⟩,⟨⟨(R u78 Z719 78),(R Z4662 u106 106),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u78 Z1542 78),(R Z5582 u90 90),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u49 Z2548 49),Z6503,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3316,Z7199,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,Z7484,(R u1 Z45 1)⟩,⟨(R u84 Z1010 84),Z4882,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1933,(R (R Z5799 u102 102) u106 106),Z1933,Z1933⟩,⟨(R u127 Z2847 127),Z6814,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3885,Z7702,(R u79 Z328 79)⟩,⟨Z1254,Z5010,Z1254,Z1254⟩,⟨Z2155,Z6019,Z2155,Z2155⟩,⟨(R u127 Z3051 127),Z6943,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z565,Z4466,Z565,Z565⟩,⟨Z1407,(R Z5489 u106 106),Z1407,Z1407⟩,⟨Z2365,Z6210,Z2365,Z2365⟩,⟨Z3222,Z7070,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z742 79),Z4710,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u88 Z1643 88),(R Z5623 u102 102),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2597 49),Z6566,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,Z7234,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,Z7593,(R u65 Z115 65)⟩,⟨Z1065,Z4903,Z1065,Z1065⟩,⟨(R u104 Z2007 104),(R Z5820 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u88 Z2892 88),Z6839,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 Z386 104),Z4046,Z7742,(R u104 Z386 104)⟩,⟨Z1293,(R Z5039 u106 106),Z1293,Z1293⟩,⟨(R u44 Z2245 44),Z6062,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3108,Z6979,Z3108,Z3108⟩⟩,⟨⟨(R Z616 u108 108),(R Z4528 u106 106),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1452,(R Z5519 u90 90),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6270,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),Z7116,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4746,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1723 36),Z5662,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u36 Z2653 36),Z6691,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3503,Z7255,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3771,Z7637,(R u84 Z175 84)⟩,⟨(R u22 Z1096 22),(R (R Z4970 u90 90) u102 102),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2084,(R Z5851 u106 106),Z2084,Z2084⟩,⟨(R u113 Z2946 113),Z6882,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4314 u90 90),Z7794,(R u65 Z446 65)⟩,⟨Z1310,Z5055,Z1310,Z1310⟩,⟨(R u44 Z2261 44),Z6102,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3153 127),Z6999,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4600 u102 102),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1497,(R (R Z5555 u90 90) u102 102),Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z6418,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),Z7161,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4817 u90 90) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5722 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2727 113),Z6728,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3574,Z7332,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3639,Z7441,(R u65 Z31 65)⟩,⟨(R u84 Z953 84),Z4855,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1897,Z5750,Z1897,Z1897⟩,⟨(R (R Z2803 u86 86) u102 102),Z6763,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z260,Z3868,Z7684,Z260⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4997,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2143,Z5979,Z2143,Z2143⟩,⟨(R Z3012 u106 106),Z6909,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4410 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1389,Z5460,Z1389,Z1389⟩,⟨Z2345,Z6166,Z2345,Z2345⟩,⟨Z3209,Z7036,Z3209,Z3209⟩⟩,⟨⟨(R u78 Z723 78),(R Z4672 u106 106),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5586 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2568 113),Z6534,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3320,Z7216,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,Z7567,(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4886 u106 106),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1943,(R Z5803 u102 102),Z1943,Z1943⟩,⟨Z2855,Z6819,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),Z3998,Z7710,(R u79 Z340 79)⟩,⟨Z1260,(R Z5023 u102 102),Z1260,Z1260⟩,⟨Z2215,Z6030,Z2215,Z2215⟩,⟨(R u127 Z3062 127),Z6960,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4482,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u84 Z1425 84),(R Z5493 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2372 u14 14),Z6223,(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨Z3226,Z7096,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z747 79),Z4726,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u88 Z1649 88),(R Z5635 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2610 49),Z6590,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,Z7238,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,Z7604,(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),Z4955,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2015,(R Z5838 u106 106),Z2015,Z2015⟩,⟨(R u104 Z2899 104),Z6846,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u88 Z393 88),Z4078,Z7747,(R u88 Z393 88)⟩,⟨Z1297,Z5043,Z1297,Z1297⟩,⟨(R u44 Z2249 44),Z6070,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3118 u108 108),Z6983,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z633 15),Z4536,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1471,(R Z5531 u90 90),Z1471,Z1471⟩,⟨(R u104 Z2494 104),Z6298,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3253 127),Z7126,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z4750,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5683,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2678,Z6706,Z2678,Z2678⟩,⟨Z3531,Z7264,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3794,Z7642,(R Z189 u100 100)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z4975 u90 90),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2107,Z5858,Z2107,Z2107⟩,⟨(R u113 Z2955 113),Z6889,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4328,Z7813,(R u65 Z452 65)⟩,⟨Z1361,(R (R Z5422 u90 90) u102 102),Z1361,Z1361⟩,⟨Z2300,Z6118,Z2300,Z2300⟩,⟨(R u127 Z3164 127),Z7006,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u78 Z707 78),(R Z4614 u102 102),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u22 Z1502 22),(R Z5564 u90 90),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2535 113),Z6442,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),Z7170,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4823 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1821 36),Z5728,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2738 113),Z6733,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3582,Z7411,Z3582,Z3582⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31348 ok31348)
