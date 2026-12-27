import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s37557 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 127556167467082) (lf 90117)) (node (lf 8486285992611741450374) (lf 981890282822516800) (lf 8560054953404329705510) (lf 8486285992611741450374)) (node (lf 12322920488879339946054) (lf 864783491727261736) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194347) (lf 9150548947436481200212) (lf 16175194347) (lf 16175194347))) (node (node (lf 93468824289419) (lf 3539327) (lf 765686708007419912) (lf 93468824289419)) (node (lf 131403384938639) (lf 8043483056850111528976) (lf 972880879511175228) (lf 131403384938639)) (node (lf 134704738771155) (lf 1135001672419278892) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880279) (lf 81370235961356) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237127) (lf 878296496611885096) (lf 972870983906312204) (lf 1237127)) (node (lf 16577388711) (lf 8265006115321614434320) (lf 16577388711) (lf 16577388711)) (node (lf 68725987057755) (lf 7896071250339426730030) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007735) (lf 1044957719029415956) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 981891932828155950) (lf 7969939277134040809492) (lf 1564833)) (node (lf 106115557073053) (lf 7822239228152575868956) (lf 106115557073053) (lf 106115557073053)) (node (lf 2007269) (lf 8043735279319965663286) (lf 2007269) (lf 2007269)) (node (lf 3391773) (lf 105015306436658) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3359067) (lf 1044957723592818776) (lf 1335443)) (node (lf 11342766217) (lf 1008919579315667022) (lf 9002956955159259398182) (lf 11342766217)) (node (lf 1974417) (lf 7822284270745919422504) (lf 1974417) (lf 1974417)) (node (lf 16175194345) (lf 8855446079352376918102) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745239183) (lf 878304191582781456) (lf 8560136001704948105224) (lf 11745239183)) (node (lf 4362444841) (lf 9150341744470226436112) (lf 945864778902454340) (lf 4362444841)) (node (lf 103367511432038939215151126) (lf 9297996777246626889772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130805) (lf 14965833740) (lf 16712130805) (lf 16712130805))) (node (node (lf 14563844233) (lf 963877533915988008) (lf 118753430536204) (lf 14563844233)) (node (lf 67623924949035) (lf 8855446040869469945872) (lf 67623924949035) (lf 67623924949035)) (node (lf 778327) (lf 9150593962542034059310) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 1004418176631062564) (lf 2023647) (lf 2023647))) (node (node (lf 4362346513) (lf 117660831105076) (lf 8560036937906308562980) (lf 4362346513)) (node (lf 1564855) (lf 7896134290838605381660) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 8265096210403906191418) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 972882535489667132) (lf 3162411) (lf 3162411)))) (node (node (node (lf 90169886703749) (lf 3309923) (lf 765686706262343688) (lf 90169886703749)) (node (lf 96218878664843) (lf 981902377450422358) (lf 891806189405896746) (lf 96218878664843)) (node (lf 118211795902611) (lf 9150548923247225389096) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315699) (lf 127558314950719) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 1134996725959720976) (lf 1044909887320571912) (lf 5570207763)) (node (lf 92487031319405306755432466) (lf 6715398548333900709904) (lf 1099005860212703300) (lf 92487031319405306755432466)) (node (lf 66526426882133) (lf 8265096202707324796972) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615707) (lf 127550328922124) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 837764099630121004) (lf 747678906567671828) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 8855193845887406506012) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876645) (lf 963875879145439284) (lf 876645) (lf 876645)) (node (lf 8657838145) (lf 1004411579695415334) (lf 8657838145) (lf 8657838145))) (node (node (lf 1351843) (lf 954870335600754742) (lf 801730899799851044) (lf 1351843)) (node (lf 5839118407) (lf 9298140883638609985564) (lf 5839118407) (lf 5839118407)) (node (lf 1117024664621465768) (lf 8043735284817523802176) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3424567) (lf 118760074313796) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2751602697) (lf 3449251) (lf 6125057697579801018376) (lf 2751602697)) (node (lf 3020201997) (lf 1080987068958376032) (lf 8560136024794692288562) (lf 3020201997)) (node (lf 51132995625029) (lf 7600842279266732589100) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028053) (lf 122604673859592) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29139004465157) (lf 927831143905607708) (lf 765702099425329164) (lf 29139004465157)) (node (lf 64325524299813) (lf 1008885487811067920) (lf 1044953867785797706) (lf 64325524299813)) (node (lf 16711885013) (lf 9298276000423524368428) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227619388) (lf 122605479165972) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 846764701413228692) (lf 1135001675037114412) (lf 7969840197942238478356) (lf 846764701413228692)) (node (lf 35738221977645) (lf 6862972507520915324956) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925315) (lf 1117010363385823284) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 105014769516586) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 963872585778118714) (lf 1098968476817063972) (lf 1368103)) (node (lf 5973270537) (lf 8855211866882985787432) (lf 5973270537) (lf 5973270537)) (node (lf 16980517093) (lf 9150666030031676768320) (lf 16980517093) (lf 16980517093)) (node (lf 3178821) (lf 1004418178912763974) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 134155384815690) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 1080969474624847936) (lf 846767993974652966) (lf 2751782949)) (node (lf 16040714439) (lf 1008898681950601256) (lf 16040714439) (lf 16040714439)) (node (lf 16040943823) (lf 9150566961834990714964) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887652990688889487364) (lf 878287698908119056) (lf 6936777487219280986120) (lf 9887652990688889487364)) (node (lf 1071961176664227982) (lf 9297861653864642740240) (lf 7969885255928744820796) (lf 1071961176664227982)) (node (lf 134154915848402) (lf 7822239236948668891180) (lf 134154915848402) (lf 134154915848402)) (node (lf 16577650871) (lf 122606552645644) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 107213658423336) (lf 891816085010481164) (lf 14429642899)) (node (lf 1581239) (lf 7896134284241535614992) (lf 1581239) (lf 1581239)) (node (lf 68725718605853) (lf 9298023799943902789678) (lf 68725718605853) (lf 68725718605853)) (node (lf 909407) (lf 1004393987374891044) (lf 909407) (lf 909407))) (node (node (lf 1564827) (lf 1080971124630487086) (lf 8560262109091584475156) (lf 1564827)) (node (lf 864795044787617948) (lf 8855274910680699322396) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7047274567) (lf 8855401025763917086774) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 972875382422962226) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3244381) (lf 127556167467100) (lf 872488965)) (node (lf 15637749925) (lf 963886879429279828) (lf 9003056034351061729318) (lf 15637749925)) (node (lf 50033618231379) (lf 8855301938875533361192) (lf 50033618231379) (lf 50033618231379)) (node (lf 1990771) (lf 9298239994716249522262) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 927848735286345744) (lf 945830694041976840) (lf 11745222791)) (node (lf 7583834157) (lf 6715389541134645952528) (lf 1098987168514752580) (lf 7583834157)) (node (lf 119311441649815) (lf 8043645201829859950636) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283625) (lf 6375948300) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1777801) (lf 1008913530189774888) (lf 1099005860212703244) (lf 1777801)) (node (lf 94905178124558541550600218) (lf 9298239956233342550032) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 954863182198259764) (lf 1827031) (lf 1827031)) (node (lf 1827007) (lf 122606553104420) (lf 1827007) (lf 1827007))) (node (node (lf 10805813393) (lf 131954482479156) (lf 765702101170208804) (lf 10805813393)) (node (lf 12953559201) (lf 7896161312436369653788) (lf 12953559201) (lf 12953559201)) (node (lf 8121098345) (lf 9298122885732774887482) (lf 8121098345) (lf 8121098345)) (node (lf 3326251) (lf 1044940129527726140) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3408241) (lf 972852292208394248) (lf 4765048839)) (node (lf 6862972516324592599178) (lf 1080981571400237142) (lf 7969885246033140170794) (lf 6862972516324592599178)) (node (lf 120410953375891) (lf 9150566937645734903848) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306159669) (lf 666607518017028104) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10134659219) (lf 774708756574732316) (lf 972852292477452296) (lf 10134659219)) (node (lf 837769598262853778) (lf 7822203192758487072784) (lf 945864779573641286) (lf 837769598262853778)) (node (lf 6510288981) (lf 8043744281021662281772) (lf 6510288981) (lf 6510288981)) (node (lf 16980599019) (lf 134155384815628) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 954857689941966892) (lf 6936741465019331723284) (lf 1286173)) (node (lf 9224227823600260169882) (lf 774704901304713244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 1116998268757737524) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 1004418176765280294) (lf 17249050817) (lf 17249050817))) (node (node (lf 1351717) (lf 1008913531129298998) (lf 7305757420083579682852) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 9298239962830412316700) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181262891) (lf 9298113881832055013440) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 12818546756) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11342520455) (lf 3219847) (lf 738665110243147784) (lf 11342520455)) (node (lf 11611234469) (lf 1117024662070427760) (lf 7969885250431186681906) (lf 11611234469)) (node (lf 46734814781461) (lf 8855220876281263800364) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863572) (lf 122604673908744) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 83418980840616371454885892) (lf 963859940924637212) (lf 891802890870751244) (lf 83418980840616371454885892)) (node (lf 11363716799950764785684) (lf 7084369458605781860368) (lf 972892974407680082) (lf 11363716799950764785684)) (node (lf 51133398278219) (lf 927837185984856110) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025498824769596) (lf 105013293170708) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 270363) (lf 819750800632234030) (lf 891794094777991188) (lf 270363)) (node (lf 68723839311917) (lf 8855220867485170778140) (lf 68723839311917) (lf 68723839311917)) (node (lf 1597603) (lf 1080987063388209204) (lf 1597603) (lf 1597603)) (node (lf 3211529) (lf 122606955610154) (lf 3211529) (lf 3211529))) (node (node (lf 30239724199943) (lf 1008908582051905594) (lf 972867685371691044) (lf 30239724199943)) (node (lf 7046995977) (lf 6715398561528040243240) (lf 7046995977) (lf 7046995977)) (node (lf 16980517037) (lf 8043735292514105196622) (lf 16980517037) (lf 16980517037)) (node (lf 3342661) (lf 122608834805830) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 115455097012306) (lf 1335429)) (node (lf 7046766631) (lf 1135012670153392192) (lf 945847186716393510) (lf 7046766631)) (node (lf 1843407) (lf 7822239234749645635624) (lf 1843407) (lf 1843407)) (node (lf 16040714415) (lf 9298167936022699835476) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 878296495001272336) (lf 8560090965708674318344) (lf 1171471)) (node (lf 3154485265) (lf 6715371526736136437776) (lf 8560235109484052758588) (lf 3154485265)) (node (lf 134154915848340) (lf 9150404810258172526636) (lf 134154915848340) (lf 134154915848340)) (node (lf 113643749955258445950943320) (lf 93464864047116) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1237141) (lf 878304193193394216) (lf 108856349327372) (lf 1237141)) (node (lf 2039991) (lf 8855391997673941401616) (lf 2039991) (lf 2039991)) (node (lf 68725718556701) (lf 8855392014166615818286) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 105014366863396) (lf 2105583) (lf 2105583))) (node (node (lf 1826967) (lf 1135014320159031342) (lf 9003056024455457079316) (lf 1826967)) (node (lf 1135011022429847708) (lf 7822284264148849655836) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16577798375) (lf 7822284280641524072506) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 1044957721042681906) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 134148203995228) (lf 2483134469)) (node (lf 1400875) (lf 1008922871206674467) (lf 7969795174040592597034) (lf 1400875)) (node (lf 63228026183699) (lf 8855364989270316662824) (lf 63228026183699) (lf 63228026183699)) (node (lf 7718199347) (lf 9298167939321234718810) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 981874338628845584) (lf 1098953083654275080) (lf 1187857)) (node (lf 7583637521) (lf 7822194185559232315408) (lf 115454895603780) (lf 7583637521)) (node (lf 9076798002144061571270) (lf 9298023798844391161900) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114409) (lf 122609640030220) (lf 16712114409) (lf 16712114409))) (node (node (lf 6107144219) (lf 1116999921246863400) (lf 6936714443421567451156) (lf 6107144219)) (node (lf 138001394393267) (lf 756690502795198492) (lf 138001394393267) (lf 138001394393267)) (node (lf 12986944728738600517664) (lf 954865381221548084) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658067569) (lf 1099000915631702052) (lf 8658067569) (lf 8658067569))) (node (node (lf 1581217) (lf 138551552344116) (lf 7969759141945038684196) (lf 1581217)) (node (lf 565315) (lf 9150539909450900865052) (lf 565315) (lf 565315)) (node (lf 136905372803303) (lf 9298167921729048674362) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244337) (lf 108858027065412) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3506545) (lf 6567707497755597504520) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 1008926174237950042) (lf 1098971775351996458) (lf 8633913991695749628042)) (node (lf 8929188018558074372242) (lf 9298167911833444024360) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528305913909) (lf 860278797419986952) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013723795) (lf 89620667072540) (lf 1098953083654471688) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 8855220860888101011472) (lf 8560262136579375169606) (lf 8929061901273685835922)) (node (lf 123709622509781) (lf 8265123224305089069100) (lf 123709622509781) (lf 123709622509781)) (node (lf 16846315707) (lf 860278798225293332) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 981879287706239020) (lf 7305712375291212873748) (lf 51131384569877)) (node (lf 35738222026781) (lf 7822194192156302082076) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 1117005965339246644) (lf 1990885) (lf 1990885)) (node (lf 17248952513) (lf 91265841201190) (lf 17248952513) (lf 17248952513))) (node (node (lf 88255274414891845003001860) (lf 1116999922186387510) (lf 846766896073637924) (lf 88255274414891845003001860)) (node (lf 963883583311200390) (lf 6715389554328785485864) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925291) (lf 9150548936441364922432) (lf 1925291) (lf 1925291)) (node (lf 3350935) (lf 127550328922180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342585993) (lf 3441021) (lf 8560027915313891016712) (lf 11342585993)) (node (lf 1433647) (lf 1135043458626453624) (lf 97862709493810) (lf 1433647)) (node (lf 51133264076821) (lf 837764092583641132) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023543) (lf 122604674056200) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 981891931620196380) (lf 90166127788044) (lf 10537312389)) (node (lf 11437260579116744491030) (lf 7084387473004291375120) (lf 1098993765584699474) (lf 11437260579116744491030)) (node (lf 67626072694859) (lf 1116988373152989230) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249050869) (lf 1004418175557320724) (lf 17249050869) (lf 17249050869))) (node (node (lf 221207) (lf 864786796906020910) (lf 1044916484390289428) (lf 221207)) (node (lf 68723570810909) (lf 864776894657495068) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258181) (lf 1135039055815114804) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 93464864456746) (lf 3293453) (lf 3293453))) (node (node (lf 88859811120682653817520134) (lf 1116999922454822970) (lf 9002956954059747770404) (lf 88859811120682653817520134)) (node (lf 12175328519692063694914) (lf 7895990182247599030312) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1876141) (lf 8265105228598277226574) (lf 1876141) (lf 1876141)) (node (lf 3424585) (lf 1098987168514957382) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1099000918718709842) (lf 1335431)) (node (lf 57727112224777) (lf 963883580894396494) (lf 8560181054193896308774) (lf 57727112224777)) (node (lf 15101190289) (lf 7896044225443127574568) (lf 15101190289) (lf 15101190289)) (node (lf 8657969257) (lf 8265123247394833252438) (lf 8657969257) (lf 8657969257))) (node (node (lf 5301723143) (lf 107212047810576) (lf 846751501702889480) (lf 5301723143)) (node (lf 7583686697) (lf 7822176171160722800656) (lf 9002983988851651575868) (lf 7583686697)) (node (lf 48934106587159) (lf 7822257251347178405932) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872528070710259417176) (lf 105015977410572) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1777815) (lf 954870334661230632) (lf 972886377069330444) (lf 1777815)) (node (lf 2039977) (lf 8265105194513416765456) (lf 2039977) (lf 2039977)) (node (lf 12839492372788973043740) (lf 9150548926545760272430) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056431) (lf 1004411579561197604) (lf 2056431) (lf 2056431))) (node (node (lf 1318945) (lf 107215269134388) (lf 7305658340891777351716) (lf 1318945)) (node (lf 516151) (lf 8855301932278463594524) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 9150449853951027707962) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 891817742196850748) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 1099005867393450088) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 1117009268907638868) (lf 7305757423382114566186) (lf 90067113590792198824411146)) (node (lf 102158438020455122562727954) (lf 9150539916047970631720) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 9298276037806919712880) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805715081) (lf 1080953530431176720) (lf 8560181037701221892104) (lf 10805715081)) (node (lf 32439284441139) (lf 8855211853688846254096) (lf 1044953867785797700) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 8855364991469339918380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018073) (lf 12818546700) (lf 17249018073) (lf 17249018073))) (node (node (lf 12550643867) (lf 878297596391964716) (lf 7969732111551181389844) (lf 12550643867)) (node (lf 102816351084699) (lf 7822176177757792567324) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821465) (lf 1116994970222805044) (lf 17248821465) (lf 17248821465)) (node (lf 8658034785) (lf 860290894061338662) (lf 8658034785) (lf 8658034785))) (node (node (lf 303139) (lf 878307492667850806) (lf 6936777502612443775012) (lf 303139)) (node (lf 1630403) (lf 8855401011470265925660) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465828) (lf 8265069192104676802624) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391797) (lf 14965882948) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 7748299118475156291592) (lf 13355901063)) (node (lf 3020251149) (lf 1117012567442522202) (lf 846774591044419634) (lf 3020251149)) (node (lf 51133264076883) (lf 783720896652492844) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104933028083) (lf 860290892048072712) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161436819) (lf 837759151358033948) (lf 81368424022028) (lf 14161436819)) (node (lf 29140480991253) (lf 864770297587728400) (lf 9003056051943247773766) (lf 29140480991253)) (node (lf 15101272279) (lf 9150593961442522431532) (lf 15101272279) (lf 15101272279)) (node (lf 9298289549712696230074) (lf 846758100181942292) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186389) (lf 1080958479508570156) (lf 846758098370002964) (lf 103914386186389)) (node (lf 68723570860085) (lf 8855211860285916020764) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990887) (lf 1080980466318344244) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 1098983323579875366) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284316102818) (lf 927843788759089210) (lf 945846087204765732) (lf 1026915284316102818)) (node (lf 5973270597) (lf 7822194198753371848744) (lf 5973270597) (lf 5973270597)) (node (lf 1974507) (lf 9298140903429819285568) (lf 1974507) (lf 1974507)) (node (lf 3473729) (lf 134155384815684) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5033271307) (lf 3383707) (lf 747672311108517896) (lf 5033271307)) (node (lf 91277957943849737030778894) (lf 702640710196887568) (lf 9003056040948131495986) (lf 91277957943849737030778894)) (node (lf 64327672045637) (lf 963864884029063212) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 1098983321566609416) (lf 16712130803) (lf 16712130803))) (node (node (lf 954848892909928580) (lf 1116999920441557020) (lf 1044926379994693644) (lf 954848892909928580)) (node (lf 12282388647) (lf 7600923328666862616592) (lf 9003056061838852423768) (lf 12282388647)) (node (lf 122060489244826) (lf 7084387489496965791790) (lf 122060489244826) (lf 122060489244826)) (node (lf 1056891) (lf 81370236551188) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 954870335063883822) (lf 8560181044298291658772) (lf 86441664369572614215221262)) (node (lf 139101174472891) (lf 1080949679992504348) (lf 139101174472891) (lf 139101174472891)) (node (lf 6778560549) (lf 8265006136212335362102) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 105015306387506) (lf 3277077) (lf 3277077))) (node (node (lf 100617059360903) (lf 927848738507571264) (lf 1044925280483508260) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 9150368779262130241576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 9150666037728258162766) (lf 7584211023) (lf 7584211023)) (node (lf 3195211) (lf 118753631862858) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 127550328922186) (lf 90119)) (node (lf 8486322021408760414342) (lf 981891934036115520) (lf 6936777503711955402790) (lf 8486322021408760414342)) (node (lf 12322848423038629232654) (lf 927833887449972776) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194343) (lf 9298122900026426048596) (lf 16175194343) (lf 16175194343))) (node (node (lf 24740957921293) (lf 95668450910254) (lf 7305676339897124077576) (lf 24740957921293)) (node (lf 855780147877691534) (lf 8264843985735028801552) (lf 103360267583548) (lf 855780147877691534)) (node (lf 119311307530389) (lf 6863008545114027376684) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880247) (lf 122605478772748) (lf 16577880247) (lf 16577880247))) (node (node (lf 1499287) (lf 783718705078321192) (lf 1044928579017981964) (lf 1499287)) (node (lf 16577388695) (lf 8855301925681393827856) (lf 16577388695) (lf 16577388695)) (node (lf 53332555816989) (lf 8265006131814288850990) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 1098983322371915796) (lf 1007727) (lf 1007727))) (node (node (lf 1826977) (lf 1008901984982138926) (lf 945837291782946836) (lf 1826977)) (node (lf 139101174472877) (lf 7084387479601361141788) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876133) (lf 8265096208204882935862) (lf 1876133) (lf 1876133)) (node (lf 3490077) (lf 122607492481074) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1098997069152944216) (lf 1597587)) (node (lf 15637749927) (lf 1080977173353726030) (lf 8560262118987189125158) (lf 15637749927)) (node (lf 16175079569) (lf 7896071247040891846696) (lf 16175079569) (lf 16175079569)) (node (lf 17248952553) (lf 9150593984532266614870) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892722831) (lf 864780748316999696) (lf 9002857859474782650376) (lf 13892722831)) (node (lf 3020234769) (lf 9297915697060171284496) (lf 972886377069330500) (lf 3020234769)) (node (lf 103367511432038939215052822) (lf 7600923344060025405484) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775456473) (lf 108858027065356) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1777813) (lf 981877088682983464) (lf 1044953867785797644) (lf 1777813)) (node (lf 94902964506261946789871642) (lf 9150593946049359642640) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778319) (lf 9150666020136072118318) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 972882533879054372) (lf 2023615) (lf 2023615))) (node (node (lf 6509830161) (lf 119859854393396) (lf 9002758795676143108132) (lf 6509830161)) (node (lf 1564847) (lf 8043708243428550230044) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 9298113878533520130106) (lf 1908841) (lf 1908841)) (node (lf 3195179) (lf 1004421476776607804) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3506539) (lf 846751500762972168) (lf 1105927)) (node (lf 129204361732267) (lf 981902379597906006) (lf 93463454973994) (lf 129204361732267)) (node (lf 133605361361107) (lf 9298122875837170237480) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 105012487356424) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570224147) (lf 1135014318145765392) (lf 7969939270536971042824) (lf 5570224147)) (node (lf 102816619585683) (lf 6862972500923845558288) (lf 972886377069363270) (lf 102816619585683)) (node (lf 6510288983) (lf 8855392013067104190508) (lf 6510288983) (lf 6510288983)) (node (lf 8389615675) (lf 127558314950668) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 878304193461829676) (lf 7748380189865518874644) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 9150341751067296202780) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942181) (lf 981890277923356724) (lf 942181) (lf 942181)) (node (lf 17249050873) (lf 105014501130278) (lf 17249050873) (lf 17249050873))) (node (node (lf 1368227) (lf 963877534855512118) (lf 8560090981101837107236) (lf 1368227)) (node (lf 5302181895) (lf 8855446047466539712540) (lf 5302181895) (lf 5302181895)) (node (lf 1117024664621449384) (lf 8265096213702441074752) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3506487) (lf 118753631862852) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740061023700435124228) (lf 3506553) (lf 6272631650169745866760) (lf 9740061023700435124228)) (node (lf 4094009357) (lf 1117015865977405536) (lf 9002857882564526833714) (lf 4094009357)) (node (lf 64327672045651) (lf 7822203208151649861676) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641205973) (lf 891817738707189768) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46732801187861) (lf 927848736091652124) (lf 801730896981164044) (lf 46732801187861)) (node (lf 64325524299797) (lf 1080943082922737680) (lf 127550328897610) (lf 64325524299797)) (node (lf 16711950553) (lf 819750793317351470) (lf 16711950553) (lf 16711950553)) (node (lf 114852675792889672658288700) (lf 891817739512496148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103364831715482) (lf 1135014320024813612) (lf 846758099980615700) (lf 103364831715482)) (node (lf 35738221977629) (lf 7084333436405832597532) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925283) (lf 1008926169741606964) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 93464864260138) (lf 3293443) (lf 3293443))) (node (node (lf 30239724216359) (lf 963877535123947578) (lf 7969885242734605287460) (lf 30239724216359)) (node (lf 7047012361) (lf 9150359772062875484200) (lf 7047012361) (lf 7047012361)) (node (lf 1974501) (lf 9298239982621621616704) (lf 1974501) (lf 1974501)) (node (lf 3227973) (lf 1004421477447696454) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 972892981051457618) (lf 1106053)) (node (lf 22542605918217) (lf 1080971125838446656) (lf 8560136018197622521894) (lf 22542605918217)) (node (lf 13893165199) (lf 1080956277062271016) (lf 13893165199) (lf 13893165199)) (node (lf 16040943791) (lf 9298140914424935563348) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652997286160605194) (lf 756694357259911184) (lf 801715505026449416) (lf 9887652997286160605194)) (node (lf 8781505959233624260750) (lf 6346436645261274316816) (lf 8560181066288524214332) (lf 8781505959233624260750)) (node (lf 118761551708308) (lf 7896026213243641315372) (lf 118761551708308) (lf 118761551708308)) (node (lf 9150697582724241866934) (lf 105014500835340) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 819747502097350696) (lf 972880879511109644) (lf 14429642887)) (node (lf 16711688375) (lf 8265069165716397735952) (lf 16711688375) (lf 16711688375)) (node (lf 68725987057749) (lf 8265069182209072152622) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 1004400584444756004) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826971) (lf 1116988376039227438) (lf 9002983966861419020308) (lf 1826971)) (node (lf 1135012671898730668) (lf 9150422815860589019164) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7047274535) (lf 8265123229802647207990) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 1004421476105519154) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3277149) (lf 127550328922204) (lf 2483101701)) (node (lf 128104447385737) (lf 963886881576763476) (lf 6936777505910978658346) (lf 128104447385737)) (node (lf 63228026200147) (lf 9150449844055423057960) (lf 63228026200147) (lf 63228026200147)) (node (lf 7852679251) (lf 9298276023513268551766) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 954870333050617872) (lf 972852292208853000) (lf 13892706439)) (node (lf 7583670289) (lf 6862963493724590800912) (lf 118753161986116) (lf 7583670289)) (node (lf 135804116164807) (lf 8265006130714777223212) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283609) (lf 14965882892) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 972865490509791368) (lf 1080956280485314600) (lf 6125057704176870785044) (lf 972865490509791368)) (node (lf 94905178124557991190806554) (lf 9298275985030361579536) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827023) (lf 1008906378532012084) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 1044940127917113380) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12953329821) (lf 136350381572148) (lf 7305676355290286866468) (lf 12953329821)) (node (lf 17248559293) (lf 8043735265026314502172) (lf 17248559293) (lf 17248559293)) (node (lf 66528037642281) (lf 8265123232001670463546) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 1044957721713770556) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3441009) (lf 74772964802568) (lf 9597689991)) (node (lf 8633913991695816810658) (lf 1117010368419266646) (lf 8560181056392919564330) (lf 8633913991695816810658)) (node (lf 133605092909203) (lf 9298140890235679752232) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867093) (lf 1004384089891045384) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403094675) (lf 878296495806578716) (lf 8560262102494514708488) (lf 10403094675)) (node (lf 1089973376620322978) (lf 7895990169053459496976) (lf 8560235114981610897478) (lf 1089973376620322978)) (node (lf 66526963769429) (lf 8265105209906579554348) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599003) (lf 860277698713649172) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537319477261) (lf 954870334929666092) (lf 9002776801278559600660) (lf 33537319477261)) (node (lf 1548349) (lf 6715389547731715719196) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 1135012667535654964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 972882534013272102) (lf 17249018097) (lf 17249018097))) (node (node (lf 29140078370853) (lf 1080963977066709046) (lf 846766894865678372) (lf 29140078370853)) (node (lf 127008023109831) (lf 9298275991627431346204) (lf 127008023109831) (lf 127008023109831)) (node (lf 13355992209000575352874) (lf 8043744292016778559552) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3440955) (lf 6376095812) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9731907717) (lf 3375485) (lf 7305649318299359805448) (lf 9731907717)) (node (lf 12684992683) (lf 1135039058432458864) (lf 891810588928819250) (lf 12684992683)) (node (lf 64327135158293) (lf 9150368781461153497132) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117027414004498644) (lf 1004418174752014344) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10537312403) (lf 963877533110681628) (lf 90164919828492) (lf 10537312403)) (node (lf 1499191) (lf 7896026197850478526480) (lf 8560262143176444936274) (lf 1499191)) (node (lf 67626206978131) (lf 963865983540690990) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599029) (lf 81370236403732) (lf 16980599029) (lf 16980599029))) (node (node (lf 270359) (lf 878301994572759086) (lf 945837291111743508) (lf 270359)) (node (lf 68723839311901) (lf 9297942725255005323292) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 1117015860944044084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 1004418177033715754) (lf 3178765) (lf 3178765))) (node (node (lf 88858040197222780681601030) (lf 1008913531397734458) (lf 1044925280483360804) (lf 88858040197222780681601030)) (node (lf 7047159817) (lf 7084333443002902364200) (lf 7047159817) (lf 7047159817)) (node (lf 1974445) (lf 8265096221399022469198) (lf 1974445) (lf 1974445)) (node (lf 3162439) (lf 1044943978019749958) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 122609640112210) (lf 1597573)) (node (lf 57727112241161) (lf 1135014321366990912) (lf 972868784883269670) (lf 57727112241161)) (node (lf 1974479) (lf 8855256902879259574312) (lf 1974479) (lf 1974479)) (node (lf 8855513644349823500462) (lf 9150666041026793046100) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154255887) (lf 783715955024183312) (lf 9002812823478508863496) (lf 3154255887)) (node (lf 7583686701) (lf 6862945479326081286160) (lf 9002956967253887303740) (lf 7583686701)) (node (lf 1761367) (lf 9297978762848117375020) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515496) (lf 122606955347980) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14563860629) (lf 864783498371137576) (lf 118753161936908) (lf 14563860629)) (node (lf 1581225) (lf 9150539902853831098384) (lf 1581225) (lf 1581225)) (node (lf 12839492374438441861204) (lf 9298113871936450363438) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105567) (lf 90166329376804) (lf 2105567) (lf 2105567))) (node (node (lf 1564815) (lf 102265520603188) (lf 6567788577942053109796) (lf 1564815)) (node (lf 1135012671898615964) (lf 7896071240443822080028) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 15638257863) (lf 7896071256936496496698) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 105015977476156) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 134155384815708) (lf 4630618117)) (node (lf 32438747504683) (lf 1008922877850550356) (lf 801734198334734378) (lf 32438747504683)) (node (lf 102158438020456222141603906) (lf 8043735271623384268840) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 9150666047623862812768) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140957193) (lf 981891930814890000) (lf 891787497976676360) (lf 1140957193)) (node (lf 7583834129) (lf 7895981161854204739600) (lf 1044950569250865220) (lf 7583834129)) (node (lf 8191327264458147414166) (lf 7822347323339725979692) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114393) (lf 118760074313740) (lf 16712114393) (lf 16712114393))) (node (node (lf 6107389979) (lf 1134999476013858856) (lf 738671707312914452) (lf 6107389979)) (node (lf 103916399583387) (lf 6715371533333206204444) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095537184) (lf 981886979388424244) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067553) (lf 860280998456541222) (lf 8658067553) (lf 8658067553))) (node (node (lf 1843361) (lf 837769597188259894) (lf 765702102780821540) (lf 1843361)) (node (lf 581699) (lf 9298113862040845713436) (lf 581699) (lf 581699)) (node (lf 132506789404841) (lf 9298239979323086733370) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162419) (lf 122608834625604) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3178869) (lf 6936642379230459625480) (lf 11208351879)) (node (lf 1417261) (lf 1008926176385433690) (lf 9002956957358282653738) (lf 1417261)) (node (lf 8929206032956583854226) (lf 9150666016837537234984) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329169461) (lf 1004393985495842824) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 107212853116956) (lf 9003056017858387312648) (lf 14161207443)) (node (lf 33538661834789) (lf 9150368766067990708240) (lf 9002983994349209714758) (lf 33538661834789)) (node (lf 136903762043093) (lf 8855419034664868462636) (lf 136903762043093) (lf 136903762043093)) (node (lf 16846250203) (lf 860280997248581652) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569869) (lf 981891932693938220) (lf 7969795161945964691476) (lf 51131384569869)) (node (lf 68723839311931) (lf 7895981168451274506268) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 963886874261880884) (lf 1876163) (lf 1876163)) (node (lf 17248821441) (lf 122606687322150) (lf 17248821441) (lf 17248821441))) (node (node (lf 88255274414894044026257412) (lf 1135014320695902262) (lf 8560136017098110894116) (lf 88255274414894044026257412)) (node (lf 1035941177349128326) (lf 6862963506918730334248) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 9298122889031309770816) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 127558314950724) (lf 3375425) (lf 3375425)))) (node (node (node (lf 756683911430455428) (lf 3506557) (lf 9002749773083725561864) (lf 756683911430455428)) (node (lf 3154468903) (lf 6198808649475800924176) (lf 8560262125584258891826) (lf 3154468903)) (node (lf 64327403610181) (lf 864785690750517292) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147479) (lf 1044940126038065160) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295474325) (lf 1008913529384468508) (lf 1044925280483049484) (lf 14295474325)) (node (lf 11437512784544503578662) (lf 7896044212248988041232) (lf 9003056058540317540434) (lf 11437512784544503578662)) (node (lf 104576584825608357357961242) (lf 7084369475098456277038) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050813) (lf 972882532805312532) (lf 17249050813) (lf 17249050813))) (node (node (lf 778267) (lf 878307492130979886) (lf 1098959680724041748) (lf 778267)) (node (lf 68723570745373) (lf 954848888547082268) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258149) (lf 1135043453861691444) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 122606955757610) (lf 3326221) (lf 3326221))) (node (node (lf 100617059377319) (lf 1135009371618508858) (lf 972867685640241188) (lf 100617059377319)) (node (lf 12175256455500754599946) (lf 8043564134837543878696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2072749) (lf 9298122896727891165262) (lf 2072749) (lf 2072749)) (node (lf 3457353) (lf 1099000917913403462) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 118760074346584) (lf 1597575)) (node (lf 7046766601) (lf 963883583041880142) (lf 972868784883318822) (lf 7046766601)) (node (lf 16174932113) (lf 8264979106917989695528) (lf 16174932113) (lf 16174932113)) (node (lf 1657395039200723048) (lf 8855419057754612645974) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301985295) (lf 819744752043212816) (lf 7748479262460251439112) (lf 5301985295)) (node (lf 4362461201) (lf 7895963147455695224848) (lf 1044938474623041596) (lf 4362461201)) (node (lf 65426781003847) (lf 8264979109117012951084) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710125199448) (lf 103360468844556) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 10805747849) (lf 963862685005709347) (lf 1044943972181000204) (lf 10805747849)) (node (lf 136352328237224) (lf 8855401004873196158992) (lf 136352328237224) (lf 136352328237224)) (node (lf 1826911) (lf 8265123225404600696878) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 105014366912548) (lf 2056415) (lf 2056415))) (node (node (lf 2214830097) (lf 113262784528436) (lf 747687703063347236) (lf 2214830097)) (node (lf 516143) (lf 9150449837458353291292) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 9298023806540972556346) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 103360468959292) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 666607512983797768) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1135023662652096547) (lf 7969840210036866383914) (lf 90068884478223274941366282)) (node (lf 102158438020456222074355730) (lf 9298113868637915480104) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 122607492390962) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970662170760) (lf 1080971122617221136) (lf 9002902895471056437256) (lf 87970662170760)) (node (lf 63225878454323) (lf 9150359758868735950864) (lf 1098997064119550020) (lf 63225878454323)) (node (lf 1777753) (lf 9150512896649229615148) (lf 1777753) (lf 1777753)) (node (lf 16712016089) (lf 6376095756) (lf 16712016089) (lf 16712016089))) (node (node (lf 14698127515) (lf 94568939159596) (lf 738671708923527188) (lf 14698127515)) (node (lf 138001260109995) (lf 7895963154052764991516) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272225) (lf 1135009369000722484) (lf 15101272225) (lf 15101272225)) (node (lf 8658034753) (lf 105014501081126) (lf 8658034753) (lf 8658034753))) (node (node (lf 319523) (lf 927841589735833654) (lf 801730898189238308) (lf 319523)) (node (lf 1728707) (lf 9298122869240100470812) (lf 1728707) (lf 1728707)) (node (lf 9150666052579048063144) (lf 8855365002464456196160) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424565) (lf 115461539381316) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 666607517815701512) (lf 13356032135)) (node (lf 24741897609229) (lf 1135026963804553306) (lf 846774591447072818) (lf 24741897609229)) (node (lf 48933972369477) (lf 6715398563727063498796) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641320661) (lf 1004406080123928584) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7748434236364146507923) (lf 878304192388087836) (lf 1044916484389896204) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 954842291477315600) (lf 115454895603786) (lf 64324987412517)) (node (lf 16711885015) (lf 9298167914032467279916) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 1004406080929234964) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638229) (lf 1080971124496269356) (lf 7305757411287486660628) (lf 103914654638229)) (node (lf 33539064438813) (lf 9150359765465805717532) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892547) (lf 1135023662652096564) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 1098969576328912934) (lf 3219847) (lf 3219847))) (node (node (lf 8412490009117514285188) (lf 927848738104918074) (lf 972867685371641892) (lf 8412490009117514285188)) (node (lf 7047012421) (lf 7895981175048344272936) (lf 7047012421) (lf 7047012421)) (node (lf 16175161517) (lf 8855446067257749012544) (lf 16175161517) (lf 16175161517)) (node (lf 3506497) (lf 108858027098182) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5033517067) (lf 3408255) (lf 8560036922513145774088) (lf 5033517067)) (node (lf 96218744414351) (lf 6715317483540607893520) (lf 891816085010546748) (lf 96218744414351)) (node (lf 51132995510293) (lf 1008900880973856812) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 1098953083654496264) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 1134996726765027356) (lf 846770192460890124) (lf 1237015)) (node (lf 12282388631) (lf 7822284257551779889168) (lf 1099005860212703324) (lf 12282388631)) (node (lf 1126021967331868826) (lf 8264979110216524578862) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1056887) (lf 122605479362580) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 963865988708352046) (lf 9002902902068126203924) (lf 1319067)) (node (lf 103916399599773) (lf 1116978477548339228) (lf 103916399599773) (lf 103916399599773)) (node (lf 1908965) (lf 8855301946572114755638) (lf 1908965) (lf 1908965)) (node (lf 3293461) (lf 122607492431922) (lf 3293461) (lf 3293461))) (node (node (lf 127005875364007) (lf 954870336271843392) (lf 1098968476817260580) (lf 127005875364007)) (node (lf 1695823) (lf 9297942731852075089960) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 8043744303011894837332) (lf 7584210991) (lf 7584210991)) (node (lf 3244363) (lf 122610042732618) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155655) (lf 3440975) (lf 127558314950730) (lf 155655)) (node (lf 8486322024707295297670) (lf 1008911880586788928) (lf 8560090982201348735014) (lf 8486322024707295297670)) (node (lf 12322920488879339945998) (lf 954855485616848936) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194319) (lf 8265123246295321624660) (lf 16175194319) (lf 16175194319))) (node (node (lf 80999653353768227677749252) (lf 107215269134371) (lf 7969759126551875895304) (lf 80999653353768227677749252)) (node (lf 1071961176664260774) (lf 8855139796094808195088) (lf 1044938474622844988) (lf 1071961176664260774)) (node (lf 134704470319253) (lf 7084369473998944649260) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781975) (lf 105014366601228) (lf 16577781975) (lf 16577781975))) (node (node (lf 1761431) (lf 878297596123529256) (lf 1098971775351734284) (lf 1761431)) (node (lf 9076653868811560468630) (lf 9150449830861283524624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 8855301942174068244526) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007711) (lf 1099000914557960212) (lf 1007711) (lf 1007711))) (node (node (lf 1269911) (lf 1008913530592428078) (lf 9002956945263654748180) (lf 1269911)) (node (lf 139101174472861) (lf 7822257242551085383708) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547813) (lf 9298113876334496874550) (lf 16443547813) (lf 16443547813)) (node (lf 3522845) (lf 1004418177570586674) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 1098997064119607384) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 1117005970372755534) (lf 9002983976757023670310) (lf 128104447402121)) (node (lf 131956429406352) (lf 8043645199630836695080) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974505) (lf 9298167937122211463254) (lf 1974505) (lf 1974505))) (node (node (lf 11745222795) (lf 878307490117713936) (lf 891787497708224520) (lf 11745222795)) (node (lf 7583670313) (lf 6420241635954756255760) (lf 108857825738820) (lf 7583670313)) (node (lf 119311441748167) (lf 7822284272944942678060) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130793) (lf 122608834625548) (lf 16712130793) (lf 16712130793))) (node (node (lf 1319049) (lf 981891932425502760) (lf 1098997064119549964) (lf 1319049)) (node (lf 94905178124558541550665770) (lf 9298167898639304491024) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843423) (lf 9298239972726016966702) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 1004421475165995044) (lf 1958111) (lf 1958111))) (node (node (lf 6510092321) (lf 123158389325876) (lf 6567806592340562624548) (lf 6510092321)) (node (lf 1581121) (lf 8265069172313467502620) (lf 1581121) (lf 1581121)) (node (lf 7584161895) (lf 8265105217603160948794) (lf 7584161895) (lf 7584161895)) (node (lf 3244331) (lf 103360469106748) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 74771354189832) (lf 2617319431)) (node (lf 102815948431499) (lf 1008923977362178134) (lf 972870983906525226) (lf 102815948431499)) (node (lf 133604958691475) (lf 8265123222106065813544) (lf 133604958691475) (lf 133604958691475)) (node (lf 9224480056519836713138) (lf 74773166129160) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570256915) (lf 756694358065217564) (lf 945830694713180168) (lf 5570256915)) (node (lf 133603213631667) (lf 7084333429808762830864) (lf 108857825771590) (lf 133603213631667)) (node (lf 66526963769431) (lf 9150539918246993887276) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255135803) (lf 134153237331980) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 864785697394393132) (lf 8560036929110215540756) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 9297915703657241051164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 1008911876090232884) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 122606687174694) (lf 17249050865) (lf 17249050865))) (node (node (lf 1400995) (lf 981884785264377910) (lf 9002812838871671652388) (lf 1400995)) (node (lf 5839052807) (lf 9298167905236374257692) (lf 5839052807) (lf 5839052807)) (node (lf 1925227) (lf 8855392024062220468288) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 122610042732612) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9731907719) (lf 3539321) (lf 6567779555349635563528) (lf 9731907719)) (node (lf 33538124849165) (lf 1135030264486920288) (lf 1044932977064706098) (lf 33538124849165)) (node (lf 51132995624981) (lf 7895990184446622285868) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298276040563618513108) (lf 1004411577682149384) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981046450943836164) (lf 954852741669879836) (lf 846766893925957644) (lf 10182981046450943836164)) (node (lf 64324987297813) (lf 1116971880478572560) (lf 134148203970634) (lf 64324987297813)) (node (lf 1117015867454570708) (lf 837765192095268910) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 14020102025499227422780) (lf 891794096455729172) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 103364630364308) (lf 95668450787374) (lf 8560136008302017871892) (lf 103364630364308)) (node (lf 68723839311925) (lf 7600842270470639566876) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990851) (lf 1080983764853276724) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 122606955561002) (lf 3318163) (lf 3318163))) (node (node (lf 30239321546759) (lf 981886984287633466) (lf 8560181053094384680996) (lf 30239321546759)) (node (lf 7047159877) (lf 9297933724652820332584) (lf 7047159877) (lf 7047159877)) (node (lf 16175112365) (lf 9298276011418640646208) (lf 16175112365) (lf 16175112365)) (node (lf 3260741) (lf 108864469696582) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 972892974609006674) (lf 1138821)) (node (lf 57727112241189) (lf 1116998271643877440) (lf 9002857875967457067046) (lf 57727112241189)) (node (lf 16040714383) (lf 1116985074618105896) (lf 16040714383) (lf 16040714383)) (node (lf 16040911055) (lf 8855446078252865290324) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652997285959254020) (lf 878294295977984016) (lf 7305712368694143107080) (lf 9887652997285959254020)) (node (lf 3154485289) (lf 6420223621556246741008) (lf 9002902924058358759484) (lf 3154485289)) (node (lf 1098997070630109332) (lf 8264961094718503436332) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2039929) (lf 122606686879756) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 878301994170105896) (lf 1044938474622779404) (lf 14429905047)) (node (lf 1499305) (lf 8855364976076177129488) (lf 1499305) (lf 1499305)) (node (lf 53332555767837) (lf 7896161322331974303790) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 860290893927120932) (lf 2105595) (lf 2105595))) (node (node (lf 1237135) (lf 1116999921649516590) (lf 1044916484390486036) (lf 1237135)) (node (lf 1135012671898730652) (lf 9297996768450533867548) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6912794663) (lf 8855446061760190873654) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 122607492628530) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 127558314950748) (lf 4630585349)) (node (lf 15637749897) (lf 981901273039798307) (lf 801734197126774826) (lf 15637749897)) (node (lf 63228026216531) (lf 9298023796645367906344) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 8855446081551400173658) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 963859940119330832) (lf 74772965261320) (lf 13892968591)) (node (lf 4362412049) (lf 7084324422609508073488) (lf 6174621764) (lf 4362412049)) (node (lf 118211661586583) (lf 8855301941074556616748) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018101) (lf 115461539381260) (lf 17249018101) (lf 17249018101))) (node (node (lf 1269787) (lf 1080971124227833896) (lf 6272631656766815633428) (lf 1269787)) (node (lf 103916399648939) (lf 6346436651858344083484) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555800609) (lf 1080963973643681844) (lf 53332555800609) (lf 53332555800609)) (node (lf 2105473) (lf 1044957720103157796) (lf 2105473) (lf 2105473))) (node (node (lf 15100813469) (lf 136352529055796) (lf 765702101572861988) (lf 15100813469)) (node (lf 1153027620231151776) (lf 8265096193911231774748) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584161833) (lf 9298140900131284402234) (lf 7584161833) (lf 7584161833)) (node (lf 3178801) (lf 1098981670956818492) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 1044909887320064008) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 1135024764781297750) (lf 9002902914162754109482) (lf 8633859947400709554314)) (node (lf 8929206034056162730178) (lf 8855446054063609479208) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867061) (lf 860277697908342792) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013707411) (lf 783715955829489692) (lf 9002983960264349253640) (lf 12013707411)) (node (lf 1089971177395601554) (lf 8043564121643404345360) (lf 9002956972751445442630) (lf 1089971177395601554)) (node (lf 8120901717) (lf 8855401020266358947884) (lf 8120901717) (lf 8120901717)) (node (lf 16980598971) (lf 738671709124853780) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 963864889196724268) (lf 6936777493816350752788) (lf 33537050976269)) (node (lf 35738222026805) (lf 6862963500321660567580) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892581) (lf 954876376337989684) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 1004421475300212774) (lf 17249018081) (lf 17249018081))) (node (node (lf 88253503491431971867082756) (lf 1080971125167358006) (lf 7748479277853414228004) (lf 88253503491431971867082756)) (node (lf 118211393151111) (lf 6420241649148895789096) (lf 118211393151111) (lf 118211393151111)) (node (lf 1958123) (lf 8265105220901695832128) (lf 1958123) (lf 1958123)) (node (lf 3506491) (lf 14966030404) (lf 3506491) (lf 3506491)))) (node (node (node (lf 92918464454789) (lf 3391869) (lf 7969732104954111623176) (lf 92918464454789)) (node (lf 12684992677) (lf 1135039060579942512) (lf 8560181060790966075442) (lf 12684992677)) (node (lf 51133264076869) (lf 9297942734051098345516) (lf 51133264076869) (lf 51133264076869)) (node (lf 1135041812513980628) (lf 1004421473286946824) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14295408787) (lf 981870486713819164) (lf 945846087204503564) (lf 14295408787)) (node (lf 30239992635415) (lf 8264961079325340647440) (lf 9002984000946279481426) (lf 30239992635415)) (node (lf 51133398278171) (lf 1008901980485484590) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245757) (lf 122605479215124) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270351) (lf 837765199141748782) (lf 972858889278619668) (lf 270351)) (node (lf 33538661785629) (lf 819740897712701468) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 1135030259721961524) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 972882534281707562) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120685952419553314) (lf 1080966176089964602) (lf 7969939285930133831716) (lf 88859811120685952419553314)) (node (lf 1477237858288320520) (lf 7600842277067709333544) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 2072805) (lf 9298113889528636407886) (lf 2072805) (lf 2072805)) (node (lf 3211591) (lf 1044957722384859206) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1044957723190165586) (lf 1138823)) (node (lf 2751766537) (lf 954876381639639118) (lf 1044926379994939430) (lf 2751766537)) (node (lf 1695889) (lf 7084387486198430908456) (lf 1695889) (lf 1695889)) (node (lf 1974385) (lf 9298239993616737894484) (lf 1974385) (lf 1974385))) (node (node (lf 5301739535) (lf 878297594512916496) (lf 846751501300236296) (lf 5301739535)) (node (lf 4362461225) (lf 7084306408210998558736) (lf 972880879779774524) (lf 4362461225)) (node (lf 48934106587207) (lf 7084387488397454164012) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872528070710259515480) (lf 105015306240012) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1237129) (lf 878307491728326696) (lf 6174572556) (lf 1237129)) (node (lf 16711688361) (lf 9298113855443775946768) (lf 16711688361) (lf 16711688361)) (node (lf 12839366271999406669852) (lf 8265105211006091182126) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105535) (lf 122606552907812) (lf 2105535) (lf 2105535))) (node (node (lf 1826959) (lf 107214866432052) (lf 6936723459416915230756) (lf 1826959)) (node (lf 532543) (lf 8043645193033766928412) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 8265006138411358617658) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 103360468910140) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3473761) (lf 1099005865245966440) (lf 2483200005)) (node (lf 32438613270539) (lf 1080980469741125716) (lf 9002812842170206535722) (lf 32438613270539)) (node (lf 102157552558725185994768402) (lf 8265096200508301541416) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 9298240000213807661152) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035172900632860393480) (lf 1008895936393117712) (lf 7969885227341442498568) (lf 10035172900632860393480)) (node (lf 11215908652483279650832) (lf 8043555114444149587984) (lf 1098993765584617540) (lf 11215908652483279650832)) (node (lf 9076798002144061571222) (lf 8043708252224643252268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185305) (lf 118753631862796) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537361555) (lf 1135014319756378152) (lf 7305649324896429572116) (lf 10537361555)) (node (lf 138001394393259) (lf 7084306414808068325404) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450695200) (lf 1008908577555300404) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067521) (lf 860285396503117862) (lf 8658067521) (lf 8658067521))) (node (node (lf 12953329809) (lf 878304194132918326) (lf 8560054952304818077732) (lf 12953329809)) (node (lf 614467) (lf 8043744272225569259548) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 9298276008120105762874) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195187) (lf 12818399300) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 666607516205088776) (lf 13355835527)) (node (lf 3020251173) (lf 1080983768276009050) (lf 9002983978956046925866) (lf 3020251173)) (node (lf 8929206034056095482002) (lf 9298239969427482083368) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389332) (lf 860280996443275272) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013756563) (lf 819744752848519196) (lf 738671705165299724) (lf 12013756563)) (node (lf 33538661834773) (lf 9297942718657935556624) (lf 1044943972181180486) (lf 33538661834773)) (node (lf 14564384981) (lf 9298140892434703007788) (lf 14564384981) (lf 14564384981)) (node (lf 16846250171) (lf 1004396185324437524) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 1008900885470511148) (lf 8560090972305744085012) (lf 85837127663781805736280084)) (node (lf 33539064504365) (lf 8043555121041219354652) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876131) (lf 981901273039798324) (lf 1876131) (lf 1876131)) (node (lf 9482761497348356702400) (lf 1044940128051331110) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 95119098552453) (lf 864793393975787578) (lf 9002857874867945439268) (lf 95119098552453)) (node (lf 1035945575395639430) (lf 7084324435803647606824) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250155) (lf 8265123235300205346880) (lf 16846250155) (lf 16846250155)) (node (lf 3408193) (lf 134153237332036) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1138699) (lf 3539325) (lf 6936723444023752441864) (lf 1138699)) (node (lf 7449468971) (lf 6346382602065745772560) (lf 9002983983354093436978) (lf 7449468971)) (node (lf 48933972254741) (lf 927836086473228332) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 1044909887320743944) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408773) (lf 1080953531236483100) (lf 1098968476816801804) (lf 14295408773)) (node (lf 11437512784544503578646) (lf 8264979093723850162192) (lf 1044953867785830488) (lf 11437512784544503578646)) (node (lf 104576584825608357357895706) (lf 8264961095818015064110) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980549821) (lf 972858889748545556) (lf 16980549821) (lf 16980549821))) (node (node (lf 188431) (lf 927848737299611694) (lf 7969885233938512265236) (lf 188431)) (node (lf 106115557187757) (lf 981870486713958428) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852564549) (lf 7084387493895012302902) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 1044940128319766570) (lf 3457297) (lf 3457297))) (node (node (lf 96218610196615) (lf 1135014320964337722) (lf 8560262117887677497380) (lf 96218610196615)) (node (lf 12175328513094792527882) (lf 8264925063722461151272) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1135039063198040236) (lf 8265123242996786741326) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3490121) (lf 115455096930378) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 118753631895640) (lf 1204363)) (node (lf 11342766245) (lf 981897979403911246) (lf 1044926379994988582) (lf 11342766245)) (node (lf 1974497) (lf 8855274917277769089064) (lf 1974497) (lf 1974497)) (node (lf 16175194345) (lf 9150566962934502342742) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956875) (lf 878301992559493136) (lf 7969840191345168711688) (lf 9731956875)) (node (lf 7583834159) (lf 8264898028930557345808) (lf 1098981670956793916) (lf 7583834159)) (node (lf 47834326425623) (lf 8855274919476792344620) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554793) (lf 12818350092) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319061) (lf 963862690173468712) (lf 1098987168514752524) (lf 1319061)) (node (lf 1531963) (lf 9150548910053085855760) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 8855419035764380090414) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 90166329425956) (lf 2056383) (lf 2056383))) (node (node (lf 4362346525) (lf 116561319460916) (lf 7969741127546529169444) (lf 4362346525)) (node (lf 1581247) (lf 9298023790048298139676) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 7896134307331279798330) (lf 16577781927) (lf 16577781927)) (node (lf 3211559) (lf 122608163569724) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 738665108095467528) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 1135023665269669972) (lf 8560136020396645777450) (lf 90068884532266470469812234)) (node (lf 120410953392339) (lf 8265105207707556298792) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 122608163479612) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 1116982327450206224) (lf 972852292208902152) (lf 1204243)) (node (lf 32439284424723) (lf 9297933711458680799248) (lf 127550328897604) (lf 32439284424723)) (node (lf 53332287348821) (lf 7896161321232462676012) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360920) (lf 14966030348) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12550627475) (lf 107213926858796) (lf 8560027921910960783380) (lf 12550627475)) (node (lf 138001260109979) (lf 8043537106642709839900) (lf 138001260109979) (lf 138001260109979)) (node (lf 1153045214564909216) (lf 927847081589604404) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657969249) (lf 91265841004582) (lf 8657969249) (lf 8657969249))) (node (node (lf 352291) (lf 927848737836482614) (lf 7305712384087305895972) (lf 352291)) (node (lf 11953940565910645915652) (lf 8265123215508996046876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1080992019110461608) (lf 9150512907644345892928) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359031) (lf 115455096930372) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 8559955857719852957704) (lf 7305658333200028598407)) (node (lf 33538124898317) (lf 1135026965952036954) (lf 7969840214434912895026) (lf 33538124898317)) (node (lf 64327403610195) (lf 6862972516317008347180) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664576213) (lf 105012487815176) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220629) (lf 864780749122306076) (lf 1098959680723648524) (lf 1220629)) (node (lf 64324987412501) (lf 963849490866274320) (lf 1098993765584617546) (lf 64324987412501)) (node (lf 136904298930389) (lf 9150666019036560490540) (lf 136904298930389) (lf 136904298930389)) (node (lf 68727329235005) (lf 105013293121556) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 846764701413228692) (lf 1116987276527599660) (lf 846758098772656148) (lf 846764701413228692)) (node (lf 68723570860077) (lf 9297933718055750565916) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892515) (lf 1008923970718318644) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 1099000915765919782) (lf 3227907) (lf 3227907))) (node (node (lf 1026913085091496068) (lf 954865386523361338) (lf 90166128050212) (lf 1026913085091496068)) (node (lf 4765294601) (lf 8043555127638289121320) (lf 4765294601) (lf 4765294601)) (node (lf 2072811) (lf 9150593972437638709312) (lf 2072811) (lf 2072811)) (node (lf 3522881) (lf 122608834658374) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11476787339) (lf 3441023) (lf 9002758780282980319240) (lf 11476787339)) (node (lf 131403384971431) (lf 6862891436130552741904) (lf 103359059623996) (lf 131403384971431)) (node (lf 64327672045589) (lf 1080958476085526572) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 1099000913752653832) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 1135014318951071772) (lf 93463052107788) (lf 5838921751)) (node (lf 16577388723) (lf 7896071233846752313360) (lf 16577388723) (lf 16577388723)) (node (lf 137453853434010) (lf 7600923345159537033262) (lf 137453853434010) (lf 137453853434010)) (node (lf 1056879) (lf 1044940126843371540) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 963877534318641198) (lf 1044916484390338580) (lf 1319063)) (node (lf 139100906021037) (lf 1134992876326256668) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443580645) (lf 9150449851752004452406) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 891817741525762098) (lf 3326229) (lf 3326229))) (node (node (lf 6715398561535624495238) (lf 963875884313002048) (lf 9003056033251550101540) (lf 6715398561535624495238)) (node (lf 61028197556295) (lf 819747494782468136) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960527) (lf 8265105231896812109908) (lf 7449960527) (lf 7449960527)) (node (lf 3260747) (lf 6376095818) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 155659) (lf 3457359) (lf 134148203995210) (lf 155659)) (node (lf 1384489) (lf 1008913531800387648) (lf 9002812839971183280166) (lf 1384489)) (node (lf 12322920488879339913230) (lf 963862685005807656) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194287) (lf 8855419056655101018196) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887580933094851559428) (lf 734172510832263184) (lf 8560054936911655288840) (lf 9887580933094851559428)) (node (lf 1071961176664260750) (lf 9150287701274697891856) (lf 1098981670956597308) (lf 1071961176664260750)) (node (lf 134704738771093) (lf 7600878308063751618604) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781943) (lf 90166329114636) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 92369915904040) (lf 103358656905228) (lf 12282159251)) (node (lf 12953510057) (lf 9298023783451228373008) (lf 12953510057) (lf 12953510057)) (node (lf 51133398294557) (lf 9150449847353957941294) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 860278799299035172) (lf 974959) (lf 974959))) (node (node (lf 1269903) (lf 1080959579020197934) (lf 972858889547218964) (lf 1269903)) (node (lf 139100905906333) (lf 8264979100320919928860) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892455) (lf 8265105215404137693238) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 972882534818578482) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3178845) (lf 1099000919121363032) (lf 1089541)) (node (lf 11342749833) (lf 1135020368882270286) (lf 1044926379995136038) (lf 11342749833)) (node (lf 1728595) (lf 8265006128515753967656) (lf 1728595) (lf 1728595)) (node (lf 2105585) (lf 9150666042126304673878) (lf 2105585) (lf 2105585))) (node (node (lf 13892706443) (lf 927831143100301328) (lf 74771757301768) (lf 13892706443)) (node (lf 4362444817) (lf 774698304234946576) (lf 1044943972181000260) (lf 4362444817)) (node (lf 135804250415303) (lf 7896071249239915102252) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130777) (lf 12818399244) (lf 16712130777) (lf 16712130777))) (node (node (lf 1777825) (lf 1008898686447255592) (lf 127550328897548) (lf 1777825)) (node (lf 94905178124558541550665754) (lf 9150666003643397701648) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 864791188308672564) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 90166329573412) (lf 1958079) (lf 1958079))) (node (node (lf 1319069) (lf 131952334995508) (lf 6936741473815424745508) (lf 1319069)) (node (lf 11806492703664705601568) (lf 8855364982673246896156) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258153) (lf 8855401027962940342330) (lf 7047258153) (lf 7047258153)) (node (lf 3309867) (lf 122608163717180) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 891787497707765768) (lf 4764803079)) (node (lf 102816082649227) (lf 1080981569252753494) (lf 1044928579018194986) (lf 102816082649227)) (node (lf 133605361377491) (lf 8855419032465845207080) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 122604673400840) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 878294296783290396) (lf 9002956938666584981512) (lf 5570453523)) (node (lf 133603213598867) (lf 7600842263873569800208) (lf 7969939304621831503942) (lf 133603213598867)) (node (lf 8120901719) (lf 9298113870836938735660) (lf 8120901719) (lf 8120901719)) (node (lf 16980599027) (lf 134148203995148) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 878307491996762156) (lf 9002758786880050085908) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 6420241642551826022428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 1080969471201902644) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 945860936248999974) (lf 17249050849) (lf 17249050849))) (node (node (lf 1466531) (lf 981891933365026870) (lf 846766894463025188) (lf 1466531)) (node (lf 47834057990151) (lf 9150666010240467468316) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255266891) (lf 9150539929242110165056) (lf 8255266891) (lf 8255266891)) (node (lf 3359035) (lf 6174572607) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 6936714436824497684488) (lf 92918464454791)) (node (lf 103915460059301) (lf 1117024659922944112) (lf 1098976173398458418) (lf 103915460059301)) (node (lf 64327135158341) (lf 8264925065921484406828) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863588) (lf 74773166637064) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182981059645083369476) (lf 954870333855924252) (lf 90164517175308) (lf 10182981059645083369476)) (node (lf 11363716799950764785700) (lf 1134986279256490000) (lf 1099005860212703306) (lf 11363716799950764785700)) (node (lf 1794139) (lf 864786790262145070) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675216444) (lf 1004411578487455764) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 103364831715476) (lf 107214061076526) (lf 9002857866071852417044) (lf 103364831715476)) (node (lf 35738221912093) (lf 7822203199355556839452) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990819) (lf 1117012562409111604) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 93464864309290) (lf 3326211) (lf 3326211))) (node (node (lf 56628540153895) (lf 981891933633462330) (lf 9002902910864219226148) (lf 56628540153895)) (node (lf 5973254153) (lf 783718697629237288) (lf 5973254153) (lf 5973254153)) (node (lf 2072817) (lf 7896161339924160348238) (lf 2072817) (lf 2072817)) (node (lf 3293509) (lf 108858027245638) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 1004421478253002834) (lf 1204357)) (node (lf 2751782921) (lf 1116999922857476160) (lf 91264431718438) (lf 2751782921)) (node (lf 1071978770998018190) (lf 1134999473396023336) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911023) (lf 9150593983432754987092) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652997286160605188) (lf 774708755769425936) (lf 7969795155348894924808) (lf 9887652997286160605188)) (node (lf 4362461229) (lf 756683905725431824) (lf 1044938474622894140) (lf 4362461229)) (node (lf 134154714497172) (lf 8855256905078282829868) (lf 134154714497172) (lf 134154714497172)) (node (lf 66528306077785) (lf 105014769303564) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10134659209) (lf 837761900606865448) (lf 1098981670956531724) (lf 10134659209)) (node (lf 16711606441) (lf 8265096187314162008080) (lf 16711606441) (lf 16711606441)) (node (lf 68725987057693) (lf 8265096203806836424750) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 1004406082002976804) (lf 2105591) (lf 2105591))) (node (node (lf 1564823) (lf 1135002774548742190) (lf 1098959680724238356) (lf 1564823)) (node (lf 9298023808194401632412) (lf 7600923335263932383260) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16040927463) (lf 9150666024534118629430) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 1044940128856637490) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 134148203970623) (lf 1409392645)) (node (lf 1044928033423917192) (lf 981901280086278228) (lf 7748434245155675324458) (lf 1044928033423917192)) (node (lf 50033618214931) (lf 7896134297435675148328) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896979) (lf 9150593986731289870426) (lf 7986896979) (lf 7986896979))) (node (node (lf 7600842263877932630150) (lf 963877532305375248) (lf 1044909887320522760) (lf 7600842263877932630150)) (node (lf 7583834153) (lf 7600833256674315042832) (lf 972892974139195460) (lf 7583834153)) (node (lf 135804116066455) (lf 9150449846254446313516) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641238745) (lf 115455096930316) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3959660571) (lf 1116985077504344104) (lf 6567779561946705330196) (lf 3959660571)) (node (lf 103916399648923) (lf 6420223628153316507676) (lf 103916399648923) (lf 103916399648923)) (node (lf 12987084341976450695256) (lf 864793387331960884) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658067577) (lf 1098968476817285156) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319057) (lf 138549404860468) (lf 7748398213060121411620) (lf 1319057)) (node (lf 1597507) (lf 8855392004271011168284) (lf 1597507) (lf 1597507)) (node (lf 8121032745) (lf 8855446063959214129210) (lf 8121032745) (lf 8121032745)) (node (lf 3211569) (lf 108864469516356) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 6051198663690790535176) (lf 11208302727)) (node (lf 8633913990596238000266) (lf 1135024766928781398) (lf 972870983906574378) (lf 8633913990596238000266)) (node (lf 8043744303020015894674) (lf 9150593959243499175976) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528306044981) (lf 1004392885984198664) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14161191059) (lf 878297595318222876) (lf 1044909887320719368) (lf 14161191059)) (node (lf 1089973376418857106) (lf 8264925050528321617936) (lf 972886377337913414) (lf 1089973376418857106)) (node (lf 8120967257) (lf 9150548925446248644652) (lf 8120967257) (lf 8120967257)) (node (lf 16846315739) (lf 1004392886789505044) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 963877534184423468) (lf 801722102096216084) (lf 51129237020685)) (node (lf 35738222026797) (lf 7084324429206577840156) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925349) (lf 1080977167783411764) (lf 1925349) (lf 1925349)) (node (lf 17249018049) (lf 105014501277734) (lf 17249018049) (lf 17249018049))) (node (node (lf 88255274378863047984037892) (lf 1116992774085738550) (lf 7969840206738331500580) (lf 88255274378863047984037892)) (node (lf 1035945575865442498) (lf 774711498374479912) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2056427) (lf 8855401031261475225664) (lf 2056427) (lf 2056427)) (node (lf 3522875) (lf 127556167467076) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11342520453) (lf 3416479) (lf 738665111853760520) (lf 11342520453)) (node (lf 103365704237220) (lf 1135043456478969976) (lf 9002902918560800620594) (lf 103365704237220)) (node (lf 64327672078421) (lf 819749693805723692) (lf 64327672078421) (lf 64327672078421)) (node (lf 1135043461982748884) (lf 74773166784520) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 117108525670547) (lf 981874339434151964) (lf 972867685371379724) (lf 117108525670547)) (node (lf 65424633258007) (lf 8855256889685120040976) (lf 1044950569250947154) (lf 65424633258007)) (node (lf 67626206978123) (lf 1080959575597154350) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980598973) (lf 945837291984273428) (lf 16980598973) (lf 16980598973))) (node (node (lf 778273) (lf 878304193596047406) (lf 81370035027988) (lf 778273)) (node (lf 68723570810925) (lf 837755296490618908) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852597349) (lf 1117024657037197364) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 1004421475568648234) (lf 3244301) (lf 3244301))) (node (node (lf 88859811084653856798556166) (lf 1080971125435793466) (lf 945846087875969060) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 7822203205952626606120) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980418733) (lf 8043744299713359953998) (lf 16980418733) (lf 16980418733)) (node (lf 3375433) (lf 1098987173548294214) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1098993765584724050) (lf 1204359)) (node (lf 7046766629) (lf 954876383787122766) (lf 1098969576328691750) (lf 7046766629)) (node (lf 16175079631) (lf 7822257249148155150376) (lf 16175079631) (lf 16175079631)) (node (lf 7584211049) (lf 9298276022413756923988) (lf 7584211049) (lf 7584211049))) (node (node (lf 5301723147) (lf 89619861766160) (lf 7305757404690416893960) (lf 5301723147)) (node (lf 3154452497) (lf 7600815242275805528080) (lf 8560262131081817030716) (lf 3154452497)) (node (lf 65426915254355) (lf 7600896322462261133356) (lf 65426915254355) (lf 65426915254355)) (node (lf 13872496543863466164312) (lf 97862910623756) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563860617) (lf 927848736896958504) (lf 127550328700940) (lf 14563860617)) (node (lf 2040001) (lf 8043744265628499492880) (lf 2040001) (lf 2040001)) (node (lf 12839492374438441861148) (lf 8855401021365870575662) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056439) (lf 891817740586237988) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627507527822) (lf 105564055535668) (lf 747687702660694052) (lf 8191210140627507527822)) (node (lf 516155) (lf 8265006121918684200988) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 8855301948771138011194) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 122608163520572) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 1099005860212703327) (lf 4630683653)) (node (lf 58827831877675) (lf 1080980471888609364) (lf 846770192997908522) (lf 58827831877675)) (node (lf 102158438002440724053245970) (lf 8855392010868080934952) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 9298276029010826690656) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956873) (lf 1008913528579162128) (lf 891787499184635912) (lf 9731956873)) (node (lf 1466419) (lf 8264916043329066860560) (lf 118753430536260) (lf 1466419)) (node (lf 9076798002144061472918) (lf 8265069181109560524844) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018089) (lf 122610042732556) (lf 17249018089) (lf 17249018089))) (node (node (lf 10537361547) (lf 783720904101576748) (lf 7748371182666264117268) (lf 10537361547)) (node (lf 138001394393243) (lf 7600815248872875294748) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450662432) (lf 1080966172666970164) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658034801) (lf 1004400584578973734) (lf 8658034801) (lf 8658034801))) (node (node (lf 15101075617) (lf 864791194952532022) (lf 9002776810074652622884) (lf 15101075617)) (node (lf 680003) (lf 8265105201110486532124) (lf 680003) (lf 680003)) (node (lf 136905372803241) (lf 7896134310629814681664) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375413) (lf 6375948356) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 7305577260705321746440) (lf 11208417415)) (node (lf 4094009387) (lf 1080983770423492698) (lf 1098971775352143914) (lf 4094009387)) (node (lf 1744981) (lf 9298275998224501112872) (lf 1744981) (lf 1744981)) (node (lf 112434528969722038816768052) (lf 1004400582565707784) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161240211) (lf 878301993364799516) (lf 846758097832804364) (lf 14161240211)) (node (lf 64325524299827) (lf 837748699420852240) (lf 1098987168514932806) (lf 64325524299827)) (node (lf 136904298930391) (lf 8855446056262632734764) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846119099) (lf 1004400583371014164) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280076) (lf 1008913530458210348) (lf 9002812830075578630164) (lf 85837127663781805736280076)) (node (lf 33539064504349) (lf 8264916049926136627228) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925351) (lf 1008922871206674484) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 1044957720237375526) (lf 3162371) (lf 3162371))) (node (node (lf 774711505958748292) (lf 878307492936286266) (lf 891802890871013412) (lf 774711505958748292)) (node (lf 8486466157489704943750) (lf 7600833269868454576168) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980517099) (lf 8855419045659984740416) (lf 16980517099) (lf 16980517099)) (node (lf 3440961) (lf 134148203995204) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2885787659) (lf 3359103) (lf 7969741112153366380552) (lf 2885787659)) (node (lf 3154436111) (lf 6420169578360718196752) (lf 1098976173398655026) (lf 3154436111)) (node (lf 64327403610133) (lf 954857684640104492) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 1044957718224109576) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670533) (lf 1080971123422527516) (lf 972868784883023884) (lf 117108525670533)) (node (lf 11437512784544503480342) (lf 8855274904083629555728) (lf 1098997064119582808) (lf 11437512784544503480342)) (node (lf 137453853434066) (lf 8855256906177794457646) (lf 137453853434066) (lf 137453853434066)) (node (lf 1153060609606975676) (lf 1004421474092253204) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 778263) (lf 954858789453594670) (lf 891794096254402580) (lf 778263)) (node (lf 106115557187741) (lf 1008892084880834588) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564517) (lf 7896071254737473241142) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 1044957720505810986) (lf 3178773) (lf 3178773))) (node (node (lf 127005338443943) (lf 927847087293972544) (lf 9002983975657512042532) (lf 127005338443943)) (node (lf 12175328519691862294538) (lf 8855220874082240544808) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 8855446074954330406990) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 122609640030282) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597579) (lf 3539287) (lf 122610042765400) (lf 1597579)) (node (lf 92919941079177) (lf 981897981551394894) (lf 8560235097389424853030) (lf 92919941079177)) (node (lf 1843345) (lf 7600923341861002149928) (lf 1843345) (lf 1843345)) (node (lf 1974511) (lf 9298140915524447191126) (lf 1974511) (lf 1974511))) (node (node (lf 9731956871) (lf 837759150552727568) (lf 846751502910849032) (lf 9731956871)) (node (lf 7583686673) (lf 8855193839290336739344) (lf 9003056046445689634876) (lf 7583686673)) (node (lf 65426780905495) (lf 9150422824656682041388) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554777) (lf 6375899148) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1220745) (lf 963862685005930536) (lf 127550328750092) (lf 1220745)) (node (lf 33539064487979) (lf 8265123208911926280208) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 8855446057362144362542) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 122606552956964) (lf 2023663) (lf 2023663))) (node (node (lf 6509830173) (lf 117658683621428) (lf 747687704271306788) (lf 6509830173)) (node (lf 1564859) (lf 7822347314543632957468) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 8043735281518988918842) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 1004418178241675324) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 747672307484426248) (lf 11074183301)) (node (lf 102816082665643) (lf 1135023667417153620) (lf 9002857878166480322602) (lf 102816082665643)) (node (lf 133605092925651) (lf 8855401018067335692328) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 14965882943) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 1116999919636250640) (lf 74772965310472) (lf 3422724115)) (node (lf 92487031301390908245950482) (lf 783705503489703952) (lf 134148203970628) (lf 92487031301390908245950482)) (node (lf 5973401685) (lf 8043735273822407524396) (lf 5973401685) (lf 5973401685)) (node (lf 2056315) (lf 127556167467020) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 819749701120606252) (lf 9002749779680795328532) (lf 14698111123)) (node (lf 138001260044443) (lf 8264898035527627112476) (lf 138001260044443) (lf 138001260044443)) (node (lf 843877) (lf 954868679756480564) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 122606687125542) (lf 8657969217) (lf 8657969217))) (node (node (lf 417827) (lf 954863187500105782) (lf 7969795170742057713700) (lf 417827)) (node (lf 1630279) (lf 9150566931048665137180) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425576) (lf 7896161332227578953792) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408183) (lf 122609640030276) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3424633) (lf 9002677715489687502856) (lf 1122313)) (node (lf 4094009381) (lf 1080987066810892384) (lf 846774592655032370) (lf 4094009381)) (node (lf 48933972369429) (lf 7084333445201925619756) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104933028069) (lf 74773166587912) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 29139004465171) (lf 878307490923020316) (lf 747687700647411724) (lf 29139004465171)) (node (lf 33538661720085) (lf 981863889644191760) (lf 118753430536266) (lf 33538661720085)) (node (lf 15101272277) (lf 9298239971626505338924) (lf 15101272277) (lf 15101272277)) (node (lf 14020102025499227619420) (lf 81370236354580) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 87971467575444) (lf 1116999921515298860) (lf 7748479269057321205780) (lf 87971467575444)) (node (lf 68723570860061) (lf 783712100559470620) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 1080981565829988404) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 860290894329774122) (lf 3260675) (lf 3260675))) (node (node (lf 1026915284114751620) (lf 954870335869190202) (lf 1044925280483311652) (lf 1026915284114751620)) (node (lf 7047159879) (lf 8264916056523206393896) (lf 7047159879) (lf 7047159879)) (node (lf 1925293) (lf 9298167925027583557696) (lf 1925293) (lf 1925293)) (node (lf 3547567) (lf 945864786217418822) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11476885643) (lf 3506559) (lf 6936741458422261956616) (lf 11476885643)) (node (lf 131403384971407) (lf 7084252365015470014480) (lf 945859281344299068) (lf 131403384971407)) (node (lf 64327135043605) (lf 1116987273641361452) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 105013292728332) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237139) (lf 774711505823563816) (lf 891806189405683724) (lf 1237139)) (node (lf 12282290327) (lf 8043645186436697161744) (lf 12282290327) (lf 12282290327)) (node (lf 53332555817045) (lf 7822284274044454305838) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056863) (lf 1044916484390510612) (lf 1056863) (lf 1056863))) (node (node (lf 1319055) (lf 981880387217866798) (lf 1098959680724090900) (lf 1319055)) (node (lf 139100906021021) (lf 7084369465202851627036) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638241445) (lf 9298023804341949300790) (lf 15638241445) (lf 15638241445)) (node (lf 3375389) (lf 1004411580500721714) (lf 3375389) (lf 3375389))) (node (node (lf 8486322024707362447522) (lf 963877535526600768) (lf 6936741474914936373286) (lf 8486322024707362447522)) (node (lf 43435743043599) (lf 837761893560385576) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 8855401042256591503444) (lf 7449731119) (lf 7449731119)) (node (lf 3293515) (lf 14966030410) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p37557 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80e0e1820283ff070c0ff420583860812127c1c5049d0b260e382c8859b071c166445587761152227c3bb089d07f60e181fc87ab0ee41ea44b98a5212e225bc529096d12d629484b48cdf0e7c33742d1838e0b42165c1c705950b3e0e382ce84a3071412843d787720f5a1e9c3b907a50f3e1dc83ce87a30ee41e844538776114a258c529096112ce29484b28a7b149429e44fb8a4e13ea27cc52709f113f629384fca79f0ee4a0553c587764f122b4c569279d50762c29378a71b06ac9c6533d8a524cf29aec1c726b94cb60e1932c850f07f41018599050d1e263c48178a83715f42dd94198ab2199a910c105244204aaa0bc7c3103b20e440e47c190c21f02429c853057d485e90b8656a82b04e40ae52178fce215a8a0d141242d504e0d583aca82306c41d6540f8bae17842b5540d8e560a040cb540b80b6167c1eb54098152029401254078026154c0ed54058ab6006c10054038a3a1d04299521185460a945815143a286117423b847322d5450e8a1846b08ce45b28a1d18108fe4aba228c3bb08a145068a0914308fe48428a0c46b08ce4502a00c3a301424cd29ffc46b25614ace23f846b25654ff60a1809d032d4fee39c852127e210a4410882310f221bc4178817272205ac25053f98af616fa9fbc739099614349ef93f5833e4fce41d81550f0b1f7c3c253f182661b1421484f2a7df1b341a1513ba2764764899846523b914de28e8536a7db14a429284e4a7d716542df53e98c0618042b553e7826a00929f2c19f0a1a4f8e28e873927221a449f0c83310bf218442f53df8a3a067c2868532a7bb37146e784291bad4f669ec905ba0b605440a9903aa0b7416c0a6904aa7b716542dd53d9a0a6410c0a7909ea7af45cc95d845f25694f568c792bf08d24bc2228c64308a136661dd848c971736645cd8b8b069e2d6a9e9c13702b948862949319278e1a1425b5217a28e48842349216a7a33c1480c84691fb14a4e8b3929308d24a1a228c0d908a136666cc8caf06a2327a9e7c55b0036080a1a2c39f06891ea63e887a8a79b033c22953cba7864f1a9e4d3c908c211648ed53c9a3da11b48ec53c7809e080a9e2c5270a5211329e1c59d0b321caa15fc1bf057d4f0614f8d069b330d6c1b38d98a77f0eec0678450a3df1b341a2513ba3de44dc230913aa3df11ec23491eea6bf1d149af53bd877611429ddc3b90b260f4a9dcc1c30b2a07fa9dbc1a906fe4eca1a3c39f068d4ed61cf86cd068d4ece09c8162a7631cbc32686e285130e8c14441df838216140ef4239837a01dc11c53af850a4eb6307860b0ad54eae0de807704794ea69d492b907c64a8a9d4c3e907ba4b429d3c7a10ed54e9608284b4a74705ec0c2812aa7430e7c31a863906854e7e0de807b04794e76334863709151f9e41687e6a7371614333533f818200d4172846b267e4e6699b80e68ef720b43bd53578b021bd433350d18762053c9a193570fd21df63e8877ca18b4314868846721594e5e2ab85590db14c662cf9318a72b038c0aa53938af616543635391899614ca9c7c753036e0eb29c6c38527171d241d653898e6a0e9a9c3c51d0e7a14d29c2c1b507594e0e3d0878ea7031b1c3a1872aa6ff0ee4295852907ad4df635286b70e554dee03d823a8f67219c3d95379838200fc0ee537785320abc562537581b2115217ac39905e94dce2bf81daa6e30ee402a80ad07ad4dbe17c9318971f067c0d28b8ea63b14a498e8025026a065a3d5c8790f554db6418936b90de1e02363c6c90d8e15aa0edc1c103b508060e18200a633070c98c53698afa1ac42dd5367826213d29b2c7db106f20e441b53638d8a04cc1935361873e1b549afc6010e554d7632180d905994d6e0509359836a02ea0b3c6330ad619ec335416582ca05ec0b3535785ba11fc05f80e8a6ab15cc0e8535380fe15742ad855704a24d4609e80248f231e443b4c8690ed14d3e366872aa69b085c12a930ea697154c2a683d2a6930ccc0cb47658fce1d943cb9347842e4c3a3fbc7f710ce1f829a2c14f0119073e01981bd04b615e40e7411b8236043c0cb53438aea00dc23f83bca683188c30e872aa67f15dc17281d2a67b1a2408684b4a677067c0bc85330f0e21e4417533981d24cde3ca8779908a1de2354c7f710ce1daa34ec69d0d521caa99ac60705114cce3de887910b54cc62bf81d8a65f16e435186b50e554cb62ca822305fe015c101532b823a4ca608881968193032c064819690a71ecc4338852a64f0e8c14353178a5618442074811838e4c5a3f5c8670fed1d663ac87ea8f43219c3d047ed820a065a3b0c76110211d6e3ad87ec8f6b1fec42c880e8f3b1e7443487b4a64b1ffc3d3532390d21e72141c3a305051ffe3b287fea6431e7443487a28f37219c3cd47a590b21e9298fc1c103bd1dd641a884f0ee94c76084810b00494c6e08080ff00490eb61ce83aca633016c101466f86ee06ac1d6406d819a0b32033c06700da0092334c66f0aa219a26c8c3551b214c5e066863905994c560be818502c54c4e0bf818702c54c461ed83e907ca42d2987c1b9039d4c3638a870d02720d12985d30714162294984c29f12e54c1e9838989053622ea561c29d05662b0a983c29d05662252982c7150e264c0e0298057032d4c0614e82b315a54bfe97f84cb0982386297fce2f097a387297ec1a5074d) (ReplayFast.packedGroup 6 0x359e09681311acd52660328024a71706d49c5549782724ed2a4ac6810e55524e3688345292318f4395548f835652363a883aca91706ac9d95489807e077aa43c03f263d52161898c0ca8f71f6c41b8536a8f304e4a3c54578daa0d1a9c8c8750a024e440b1544d8336520c9e5c35f28ad2b96a3d8ae5289a4f2aa41c50f0e6614d2a26cc0d054651329e5d47b27963032a40c749282151fea08947d847e1c343888347030e50baa3dcae5062635241598d6f054e5132a3cc23f285e51de38c8346a8eb1b0c19454538ba2092a43ac8750842514a3f6c5290fd951ce372946390aa1f523f9c7f31069514e57294531a920a9ca318c7ea8df03c40758024a8c717ac43a546184660ca2a05c8190945359e27e8d6690eb35bca31946110ea0e0463f940b0526517aa31cd6f15ca518ca37546d887a4e92a31c875070251b2a19c0f702bd4e1e39e93e3270d21d643a94332816518c63f82a906263522a38c2830512182c127546f85663522a36c2ab18fd51ae3cc87e8a8d306cc29e546390ea17a443a838328c635baa30d4611a91503604d840690eb502ca068874a8ab1b5c27d45e58bca15aaa06d4552819519e2619465878219dc07e84a2a8af1b0c287873327c551565bd8d7328aa35aca2b94639a920acc5729461a8160a74a2fccf128bb0284a2dc07128b306bc05d545786ea34e4361850f0e66067c1a5944ea8ab502ca2a8d6f0bd621d2a2ad4531a92107c1598ae4a8a70c4ca0542c78da204f41638348a86b0284a17c23f264d1dfe410877e90eb0c4c1c947858f0a21d2a05d43528163524a178c0d055a108457244f5826613d2a28c17f031a04aaa27d3e30a69502ea278d6b1ae61ccc606945115ca068c1518c7f07022dec287940aa8a31084a17544f883a50baa26c5eb18fd512e2c181d8a89304ec27e54418d8213d2a17cc0d1ade50bca2054478dea1242a20cd6f181a51046b95445834e03cc0af5443828a1b5c27e54418e620ac415282af15ca31fc6a4838116f6107c6b5850f033e502ea058534a87f0ca41189326a87b0284993543b807a07729b6d36d02ad50e60509426a86f4d9429a5435981a50bca19c5e71add50c62fc83c1080d4ebe01e93aea85f0abc1528d49070631faa16c3c107d950ae0268072a85304c4360842909e5509e3039326a84b1844993542389be14f2a10c03d0b060772a0fc595278d50362f58d6ea81720c442a834b06ea34e49fec6c30dc94fee3b087e4a7e31b0427953e590aa210a9f1c6e527af215441853cb9ade0ac457253af8afe07729c9c83d105d4e4609d8d66809b012c02681968f171d8c3c553898af616ea9bdc17910814dde01e81d6a6cf181c142535f86521f3c41d535581b2190c167534d8016005c07c533f90aa1ba299dc3a328194bf628e933a850f070c143522183864882908c67327f5434626593e291030e8c9d7487f83864f2a43ec4cb27c921ee8a193d690f31ce49c8487785424842437c52727f921b628f93f08d931b249af486985624dda433c1c3272521861ca938890b306e499f484f806e434241cc5c926f520b628f9366904b06e49aa47df8ae64d320e6c1b9039908f60de823c847706f411d43f9876a0fe229ac51d0a690bde1cc82f683e306ec0f841ed837607b20f7c1bb03dd07ae0dd81ea87eb0ed41fa42f387320bca178c39905e10c961cb832484f30e6c13c41d1837207420e9c1b903a50b060df82c0877b0e5497e43a7872a0e9a1d8c3b1077910de1db843687930ecc1e44433876e10ca21dc3b7087510d61db843489eb147c27a44058a4610123c3c7df0f0d1f763ef87dc8f9f1f7c3e747c58fbe1f120bcc83902f11e0e41c8782901320e440447f5907220923e8c8390fe900263e880088f331f443cc47738fa21dca3b1c82d0ec51dc64168770909b213c4264807909e201a3f9c84f0fe51eee43087ba9033218440c47f190c21fc242ac86f10d9208e43788228f9321bc3e447b990de1ee241ec87910791d9e43c8766904321e4410481590f22052401c87910051f1e43c87c68f7b21e43de4845908a2152415c845105520a642c88288ff721643fd47b190b21ec23b7c8590edd1ebe43487ae8f1b219c3c6475790ce1d5a406c86710191c2e440870a908721ec385484190fe1c2a41fc87d0e1520f643b870a8b97210c2e5454b907e152a3c6c83d0a951e2e420854a82f31e2c0bc47878f1a05e23b3c78702f100263b380088ec71d8c004475f8ebe00223aec75d00111d5e3ab80088f03067c28e8535106221bc3c0812f02aa21b436186e3105e21e43e382dd064d0cae1cb832a86470e5c1914327872e0c9a194c397065113ce28f84f28943148425044a38a42128a201c523080510062918400880f148c20343f3876a0fca1fbc3b507ed0fc61da83f088730edc21c45338a3a14ca297c51d0a5d14c628e8530a8070694a0153ef873e4fba9e3c1c3278d4e9629493a4a3df0e7c8f753cd87764f329b7c59f26dd4e1e0d19386a73f17249cf53758c864dd29a1c3b126854d2e028934aa6c70e5c9b1533183824cc299ac3a326690a161d1828485170e8c14541dd838207720ebc1c103ad07660e081d8881f14ac2074249838a0922126c1c50499092e0e2824a89ef149c27b406d838e01b2182c3a1060911361dd844c86930e7c1a44343873e0d0a1a0c39f0681)) (q (ReplayFast.packedGroup 6 0x2227a1cf3b1e0e00fc2c2931f1d1609a479980771e86094c3bc8089016639461138e509e873cec783803f0b0a4c7c12983a1073e52f479a876b0f423d2c79c82691e660c7c9cf8f429e973cec783803f0b0a09b498f4f478ede1e4a79dd5331e6a3d1c16c8ed1023e39440918f4b07ce3cea7a3cf3b0ef23d541168e510056081c2bc81d10f2e1dec7a383e71e953d1e35d81231da254fc073846908ae11fc7a38f590c6e551e2be866a9eab3d5479d83e507d23d2c0948e50aa8b057c1c4533796e22dbc1a98b7c904b039c99b88249e9f00d47a75541894a4efaa9ec631018e10daa9cc0f3071954ce3bc8207073e0e8416582c926ba52f431c80bd1e8e3b447ac846b05ca00d42bb8f4fa73207423bcd5331e0e54e41d08779073a349c5fe83a31e9d54de1cf83a105960b24a97c5512a5b003c0ee4f4f852a338a42bc55927f11de6a9b95331e0e54f47a58f4f023e3b4442b87790ae615dca97485788ea3cea3bccf4f023e3b44a9f95331e0e00d4a9b868d2a5a039c3bc877b0f2a215c0e895411e6a55147ac862d0cad5516a998f072a6e1ac410b8f54aa871bd41c55541873e0e8416586290c72195c7ac553f873e0e8405e80bf05923cd27a7d5331e0e394410a83a1073e0604a9e818f025652f479a95371ca254fc7aa86b11eb218b4a998f070aee00ac7a5868d2a5a07443ca88450cae11bc7a7553faa7a0fac7a5553daa663c1ca9b952d09761aec09484db1eaa394410c83e3180e19dc07e9501282e128aa9dc637279954cea9b953b283a16140ee803d031e0604a99553b9e7654dc38a87232a6a54ec7aa86bd02520fa4728553b831e060435d857f287604aaa9bc3a1073a0c6aa9ac3a1073a00fc0ee857f06361c543919536aa5b1c541d08723073a54b479a95391e0e54d47ac82dd1da24de418d857f2a6d54e6a968f3507420e7416c82db1da23d6418d86b3023e1ac47a58e5107d63d52a9bc1230d7954d60c7818107420e74a0e858503ba00f418d95338d6604aaa98c03d0b0a0772a96c39f074254b2a97cf550d623d62a96c2cb059252f42a88639001e3b440ee8f5905ca3c1aa95c3a1074654a602781fcaa4f0d944305525872e1b0c41e552382fe061c0ae552186a603f433b82b905ea21843de87d2aa3f07140e182848897112c25c54918c825242a8ec67505720bca121d3270512090c0fb856aaa3706cc082853d0e1e12daa59c1050255206e28086c10e66067ca4183712965201e0d481628dfb025440d8815100e20bc20386fd2a0551560a29454a96b1ccca5a5519813a027c01255178e9a542aa8ac137026a52660359498aa27134ca3f5511825e1b0c193550f8d0e0c12a86c7330a0214d2a85c1ad0a7954263a6853caa0f1d04a81550587020eb2982c711260a0a22a81c1a30a6d540633b80fd05ed53fe14494710e2219baa7ec7c10f9553ee3e48842a9f3143c61d54f7a7ae1ba2a7ac833106a217c42686990e0e186a9b6c19f0262140c9b68532a9e719d417b4b5596aa33542818b5c96ab14042878b549c5716a462b4e1d899e130c70e85011c5553c608684b8a9df1b04a2740d78ce61a52069c0d701a6065aa76c163276604dc12754eb844616faa74c39f0272065aa73c139068d5396079812aa98750cca618024a94703f4a5154e38ba20932a4bc37f292d538609c91eea9bf18e433554dd835a4eca2e1c1310a0e4e522e0c5c10a9a170aa6dc0fd0cee05e43e182f4a9b302a40fc8288a9af03b407a8024a9ab10f425a54c9a99204fc16454d38b02199aa53c611294d534614194cf831a0c12a64d35d29920b2aa66c5d5049d532e36086e48f9b1f340aa54c98c8213eaa63c807106953161bd93b2a98704d4077815ea9830ae49b154bf8166428aa58c0fd296152f606682c8a977043425b54b9820a12daa5bc2b105562f8aa5ac53329674f5c37154b18a420e5c33b82b905ea52be3e2870aa89f1ccca2754ada8120a22a55c3bb09f152a60798164a94f02b414454a5830a5112a51c67705e952860a184fca93f194c071918ea817502c402549d827e065aa4dc4d5096d524e36784f6a90b1e140ab47cd8f061f323c0c50f0f0151fe21e933ca8fb167c02d83d4a8eb0dd4a3f5425815a5092a2fc0890ee61fa29f3c39f2925013601d804d00494e4694c916108fe4a026b9d3d70a6535be2cd83d49ad71fd409886c102f212642794d678276058a6b0c58503b135460eb81d9001a153c1264d49807a34e62c1931e99e320644194c7f834e058a606c82310612dee3a8941095cb15fc114937883332b942108198935b1d449c2419995ca107c0cc49ab825e51d243ac135026e00920cccd6b1ade2b9443a89ad135634e40cc819f034a2dec6a483ad06261c446068299054a33c463f80a126b64c9c08f806b00ca09049f3815c9a732b946b78d6715ca34e45bd81a91ad61cf49c68d73272214d441788351006213443a8ae503520eb438884151aa217e46b5873d1ac2024404d80bb19e20a241108c0d0b5a186a6b0c87515ca06a41d6870f082a35442fc9431080e35841df8165262a048c25b4d3995ca34e46b3cd49055e0a74a2f8c0c9a732b946b58875271635cca418d6718fe34e44174d67854a521269cc7c710ea4e2c6b981b5075a1c443868d67293633c4050947d264e34e4118947586be51d2a4dc2992909) (q (ReplayFast.packedGroup 6 0x14a41898309062e2f6c6458ccf053219d42678c650d320a24431885b03c220dc3de82f72b4f05ac29b55a585620aac1598bdb0626329aad1c0b1084956860d287410d8214041b2952728c61b8a3ecc1910a4a14a40c185270a56568426384cf099a30f46f88dfd1c3204ac06e80f306262edc6ae8dcd026206741b1873b074e1f6c3ec8783109a05542848e250bce38842d485f90c3556868108e6d07d23f12ac9d5931d85567e0678454a6f3160c9bc559b8a52149cacd559d8c6e4f12acdc0cf089d03a63f481510efa03a2accc3bb26e93a96136944a9d1b3a949e78e8cab2f09b4acac583290d564e294852b07d20f6c7238ea52b2301441e8558fa03e40b41f28fccab1b1ccc374558b8e8e542aac4c5011755561e36b8145068d561628084fb172921e628e850b0c9621e4ac1d3e10d294d3e3a2934eab03034c24093bcaaff01240f7557d8f920c9a828d05105b60b748275051a0a20b94832557b8a9210e2ab9c2652ae555e62e4807704b60fdc40087a90ee61e6411d8089052e4c3aabbc2e104ca074aabac6cb09ed55ce16f814d2672074aab8c079011155a60938119032d550e09d84faa9e30be410154dd85f20b32783c68929e13ae601c81d29d2b0dfca6e4e7f806200ac822479da7f60ec22a3c209261d150e01c85790761039e22b80e6846f0e7c1ce954283cf079c74e42358aee18b40e882bf0f661e3a0f6c2350f1e07442a1853f057e1e740f642358f361ecc2a341e5846e08d40f2478b9ec209cc1d941e79d0a39fc0f3847b1d71079e7218e9505b215e401c83b31cc63c1a0f2c1bb03ca079c3c55559818e18c421c554b9cc6074aa9cc5810cd954de1a98c72aa671acc33553b98d7616e27e0c7dd10c936b66d68db10a062e32756c55f0cc9151e0f68547057d390e7568e851d3a54dc11382291c860fa475f4ec58f3607ba756c2b71d5a15e42bb955a9d5b3b1474e8f171cfe394475680391f824e6610483b29fd74fec21b4ec59f923b127f2ce63261d3f061728fc103a13f7e2bd95649f930e7c1d095329f8311ac06093989e2f0e7c1d094bc9e0f08240e84ee388d20ec2731cf070f2d1de603c84e907ed0ece78b87790766094ca9f8e6304aa3a3a731c2611e2d0ecea9c87792a960ecc02f8feb2ab10eceab483b32ad23c5ca9c85730ef2552c1d083a30f2e1f9c7e083b11cc60f6c02782050ab2115c3bc954b0e3a062427e8fe508c211ec7ef93cd1dc53f063cb87710ef254e4aa58faf1d3a3974ab5808d1f92053c76e812107be3f021d9cf172a7215cc0e493b907661de2ab4cf17006200e474e55398ef254e4ab4556f82a640a2ab4d3b92ad239ca1d9c3b303a555a69dc8feb1f9d5536aa6802d00523a72aa6ce5d0066390a7f7c291054e341278bcf1727723fbc7e7954d0ef13fbe7888f17a7721de4aa595691fde3c5aab4d3b90ef2552cab48feba7721de4aa583e907ba3faa9dcc3a10ef20e8c11193b8aadb1abc2dc556b80f23ed2ab3c26f0ba20942ab2c6250b715536aa58faf1fde553211ec7a10479398e1ed83e91cc554fe1cf83a10746092ca9f8248aac73dd4aafc26915ad55667d7954d87c639727f7c21f2a553eee7dd85730ae23c427ddcfcf0af23caa7ccc3a3073a3df65e6829b17a93b4e159829f19fd39e62af86668767552c1cf839d2abe3b4c7d78f111ef2558c1d981b905a60b647ea8f931cf23b742c086f52a72559c1c58e5d090a094c135802b008e3eec74e954d1ec13b4eaa58ed31e2f3cac1ed8f169da70e7c1ce80391efa556416982d91cf23fbcab28f990716094c135930f0f2e1dc476995392a9655a673983db1cc53b4e1cf839d0716094c1c681492ad239fc76980b300ee0212ab4d54b02460f9c9d4556787420e8c33686690ab20c640ff4f99aa963e62ab2d54b0dea3e667d483db1f3154e6110952a9fdf552c7f783db206939e61d083a3040e07fca95854d0ab254e481a82191cf154e61cf839d042e3ea477e86f52a7219b2aacd55f2a965594aac4f7daabe552c16d8f7d2acb0f6c7c755639e22558616d8f78aabf0e7c1d083a32abb0b2c1648559002e0812aadc39f07423f54a998f78aab30e7c1d08f7d2a663fbaaabc0770111555610e93789da315bc16e8ed0aaa7098498755518f224c3aaa7c523013605e2412c0bf05b22092768c62d1da1553603b80c7261e1d8e3b18796aa970e841d195498b3e016c102553f8aae00541024e8b80f23a2a7acc4a51e7701441ea4f3980f617241fb4f3580f20232783c7e707613b4634784770cad3a2e3cb8771011939461cf83a101b2190c1684ad7873e0e8ca29477995ae3cec78387791d1600a47284ad795ae3b42799cd47053633ba768cf3b1e0e0e7c1ce8f331da209b41c54ed19e663a2c768839f030206241ce8f3902ba053499b839f07423cd2799ced11e763c1c1cf83a11e863ce47998f3585c60b547ac8f352a6718e41654f339e763c1c7458ed11e863ce40a68181031205741ce8f3316e13d0e1cf818103120e7413695449e673b441cf818103120e8c79c8f3302ba2d7c5b7834f169217a414e8b789e6705347454d3986a234ea56bcf3b1e0e00fc69c8f431eb20e841cf94bd1e6a3cec7838779032606041d1839d2a663ccc1368f3905ae0c7c6978ce505362b5c11380baaa673cec1348f069eab01dc0464f4b8166) (ReplayFast.packedGroup 6 0x1c6c0c5831d068e4eacacb825b1e3d1ea638d818b0b922fc47df84e90ef220043fe87a90ec255647bd8d87063a0d1c9d5959704b63c525f8c5c90ae200cc1d887e10fd21e843f587990ef22fc46c38f851b261f7c7904d93a912565c1298f9f063e4e7a6c3c6391aef03341674bf18e36062c18e83472756565c12d8f20977f3d941f28f6e8ecb121422b80990306062c2938765176a3c547948f211e3e15c401983b109d201e43f087e90fca20343b9882b2ab23c2c31c80cd059e0cb40b18f0f02a6023428c836f16e92ed613494888ecb121c2428457013215cc0188261176a09acac78bbf0eca0ec25dfc5250a52149c7e28fbf1f7213a466884c319912ed622b8485090e098438d87130a4a14a40c1818b0a4e058c5f88fc51f7e3ee47e68f9709d2054c5da8bbd177e19845ba8bc1075a0d94ac24bf1806215cc1d88789806215cc3f087e90fd620343b987991d724c3c10682191aee01e40468bf11f4e3e7c27487889aef3e741698c428f13191caac878918873d147c18c1985f220423c4d55900f20fcc04683f7011215240cd80950872030c062878917e3054c08f8e708f13146c71e82e90f721e225ddc22728752ede2bc8eb8974700f498f4b098d22217c41f475f8ec21d7a476d3e10d311e96241959a8edf01449bf43c58d664fb21e1c5290a56564204ccec3200a1dbc8168fd30132567480a84e9176e11845f88f0081333f4c0199005205a01e41da83c30a52149c22b8099202a0eec9ba848509023e447809021037e02fc0a780e50eee1d5c58483c51fd902667e983c30132121c3d24099a05a4014274818b288a115c7e9803300f20ed41e185290a4e14ac780814f018223b45d180e50eee0f043ab80991fd92ede0c1818b0a4e03740a7815f09d211945d5476f8ede40b23d2d021092a2c247f6477d8626512a3b7d039200a01e43b78f7717761df45db8f01029e02343b987e90f492ede5dd877d200a40e403c85271fa615d423c83b10fd21dcc04681531f5609ac5db901509d2310c65f4bbb80663f4a3bec253207214a4293877d1832405406784550aa2521c5dd4c19884e3064621c123091130be2ac82cc9833401427490391fa611e45f8c3c30a4a149c70284c3024640825dfc5250a4e2ef42628bbe8efb3c043be8fd297770984796477d88fa053c42793431f221fa4575877d202a0304072476fa00a40e45f88259200a1dbc3f187a51e02565c5dd80311e592fc611890390e361c4c29281830316149c7d5834702c61bdc0a986dd1b5a2f0418f84e91f222bac80a4bbb976e565c80a8f2d09d215dcabc47a5a6863f4a3b7c5c900f214a429387a50ede1fec9cf8779202a0eec9ba8f91063e3eac5db8f01005e4d125dbc5290a4e0eec9ba8f912b36565c22b8fd31e5a00cc2ba82db2a952cee29285271766382c2818e10963b372470a829d1a252c5e24e849b07fe0ff49bd4b098a5214ac1f383d100a239da04cc04307a1025e04b80990ead2bce42f869895d714a4293959895bb00e47f24a9b80160f4248fc5e708491d7605d842487870f0c3ae902d0a4a14a4293891f1c3237f428285e71c49247e816891d0bce246a48ec5290a4e14042858dfa923714a42938e0309fe387a3aec3c30a52062c293875d0bce5114816891b1c3e140c5dd491b8a52149c280850f17691d761e1875d0a4a14a458c85250a52062c2f58ccb1d8651140418bb68ebb10841e1c1950e26149429481830e42149cad483c31c42386c3ae8dcf12362c6c05d8129204213242678dff1c4e1af46af86470cc25684714491b8a52149c70d8725032a0a6c1568d17187e4c9c144942f03e60c6411881e11b4e36247138d5f2a3a04cc362834d0f7e1f24194475d8a4a14a4710871303060c5c1d683752a0a357c713834b0706369c5dc87390f0238a21e1ce410e26060c6c383c306260eb41ba950506960e0c3ae82b11c82361c1e1831303061c4c1d683752a0a0d2c1c1875d05320c5c184873d032a14a42938add017604a48108e1d20591d7639e8529180e306459d878118850f0e1298e410e4a065429481830a562bac5798b09055e0a746178a9b123a248448d891f17e202ec993828904823b0c08f93cf29323c047f680bd200a00bc1e1807901121dbc3ae4b098a5239045758af31b0e1cf439281950e26060c0c5872115fa308c4fe89ff01760a647618129023e019468090211e024c9ca1a82410992133c6c98dbf1ba2530c35e8b931a8219840a687811ba52bce15882b318452bae6c3873d0e4a0654294851b0a4e14ac18c830d28b62bac14f82b31a0236dc6e58dd11a8235dc144942f0bf219d40f08da51b252bae2948add053a2bf256ec725032a14a428d85270a562c2456e8b1715962bac58e85f9051250bc33a81e115e63696a8e86c5295d361e0ca85250a52361c6e682af056630f4a2d8b189b0f14ac29285291be217e42938e190e26060c28d8309062e0eb41ba8d5d1b0e388c1a58da50cea1cdca7dc6c529f65302ad4c5250a5256a46658e21054a0aa461e83131b9956a629495a9199a14a42938e1b0306062c761826104c63cb47d5959702be40b42818bb8ab5314a4ad28195030656a415282a92b560c4c18b8a9b1882133c8108129017556ae0ca852915fa516c61155a98a5256940ca8ab32b52329c157945b17b556a639e8725032a)))) (q (q (ReplayFast.packedGroup 6 0x14a42958bbe878f16241e342bf85d60be47bf80bf057d16262c4858b188610141f481291475364e1e18f410442013ca784d77823e1ea2621c3e5078d2efe7bf93cf1e6d2ed6294852b1e924f3c7f04a3b8a5214ac73293cf1ca528c6294852b1d1928b611093c69027083410c8e5290171214acd47d9842e02623d4c0091d051e261ef83db1f891d96004875fab263a8232ac153011917f63288e148b97179c1c945c7829202322a4c0310ae609849a344eb80ea10e4275452d8246403a275c07900ee3da224ccd97053e33e224ac58b008a084c0f744398ba2093a218cf09279e3c62004c09900123b842188ee707860fa4725443187b63b82217ce091c1e140c5d84009824600221e3c5290a56162c2c480c39e7e4f3c7d94097876a2fc4063875e8013002408f80991f8a0fac73040098e42002438986bd012e02641e380c30d1e10bc08f8e6d04261f62217c099080a047c216c3e31cd91016294852b1e9a4f3c7f143c7878e0262201c5290a563d749e78ff28187030c1e3c3e5204d0f1629485272b3d030e01985710e361c4c292852708f20ec43f28845018612247048e0f0a02140c32a8e17176218a4316862b0dee0dfc6bb8f84818711e42b885290a4e0eec9ba80cf08aa18a42a886550cae1b741e280c305b60f947c543c5a90e0f941368fa281870f94792409781323f3404b90130f4a0f9480f40978012025c21384890132030c7e643b787863fa204bc09700663f3204bd03301323f341e2959b202618ac04b856f1ffe01e41da852708ce0ec43f087e90ee61e643c685c9078e3dcc1db8f290806098465f44038a4e094c2f9826b011a310c70583711f4d0f1eacd9013076a14a429583c707de379a1e2c1b9037a3ca47b983b78b0609a4a4340978a5214ac2c585891ea64f3c7f4400981321d94ace83c50012404c7e6809708b6407c061c12107d239c204bc76501320f1404b80091f9a00cc2b8959d202601e40c1818b0a4e0ec43f087eb101a030c1fb95590b923e347b98d87176a0cb46aa8f2902c63e9c3c4836d1755030e0618581013215c4ace9013076a14a429583c71456379c51483ef076e031c2188f8d0f1a18e42c3866d0bba15aa1dbc0990eae0edc1ed8fe8878f10bc3ab83b71fd21254023901f024239c21dbc0430a5214ac1e840c3837206f47948bb51ee5002604b8009076e030c23084591f8a100c09087a91cc200a4230840300f20f1c046440384a652241308f14878f118422c8fc50ed61dc43f587970ef215042e48f65176a3c54aa9821902523982061d59d01850edeace84e901873efc236900f07d204847354009812e01e4ace800909d23efc2b8803307621fa43b980c3011a05240a985091f3e1bd459d40c384a6522406140c58ba217d2004c09700f256740048fbf0ae200cc1d887e10fd21fac3b983f70b920edc7b5808d176a030e1308f208013025c0c1818b0a4e030c00481631f2e054c5d540098a4e14a46fd8a2d0a5637a42c08079076a565c37a8f150cda00c42ac86391ef62fc406388130012010c1e3937f1f65030e29585271bd214947028581012e01e432381830316146c2b8803307621f843f487e50fd620343b9882b0ef22fc42a485c70872030c06283b71756146404381630db61ccc04a81a306961b8433688730c7238ec0bc43b78a4a149c702814902a62efc2878b3b04a61bd4a4482611e1d025eace8ff71ffe3ee42b8803308c20ec43f0880d0b02025caac8f830c7219b437a8d9302a63e7204bcfff2b3a3fdc23080330ae20ec43f083b70a4a14a429584eb080637f46f58a31085a10bc04b84991fba16241e3878d0eae17f403b84051012172a24cc5290a560f4402883e91cd1100eace8ff71ffe13b41db8e3f0a52146c29585010a06364c7018a3b1bda10bc04b86690d663fec24c84950a5a1e1c40584029b27060c0c585f30dea52240b18f9d1e3e09945a84bbf8a4a149c3d48e05197e143c2f98e0a8f531494293850d0a2233442f98e30878b56740c1818b0a4e3bec776815f1de213a43d483c517551ea67768efb2b3a3bc427485250a4e054c76d87a91c0a143c37a8e0a8f53567477883c588b20f1477b47658132060c0c584570eca3bec776815f00f21ea4770857100660ec43f087e90ee61e6404681531db62efc135826d1daa1f7c7674c438ae600c40e947a98eca3bb404c8d930fc23bec0c1818b02be02646d286f504a6160422b83910f523bc46218ed7065a096476a4c4389d2094caac880f0ff61de42a08c43263e009c1d88ee09b27364c6d2c2631db5364e12981830316057c7768bbf1df5310e1308ece97e313a4aac4bbf8dea20343f5845707221ea477884e90ef255642e48ed7065a3b523d4c4811dc20f9477b47658132115c24284870eca2efc03b81bd0f52407c8098fff1f9a0edc2e4857100660ec43f087e90f4220345f88d871f1a031c318843700121e3424a80430b0e4dfc7f44bf18e36062c18e83472756565c12d8f288f53026422b8485090e1d945df8077037a062c38d87a91fee3fec7dc857100660ec43f087e9101a1e645f885491b263e0c6c383472b2e3c7c0e7820d1885364e2428ff7076e121c7fd84570a5214ac06384370012125402183d11fb92fc640687a1076e01dc0de8bf11b0e3e0c0638631086e00243c684950086161c9bf8fdc97e3) (q (ReplayFast.packedGroup 6 0x51eaae9c33328e157463e09500ab271944ac955cf89b252e2ae6d06d23b60f748f155cb878250b425188150fdd5726657829d18d5571eadf82af19460f0465355bfab7e2f5a3f9c7f30a6d536e39b94daab8b216c43287bd0fba0bdc0b583a6ab870ccc03f9470ab830ccc12755bf87822f6a894d1290166434aadec7dd074d56ee64282af17a156e697c918905ba49caadbc1a52a7556d60cf953aab670acc25d95b30d3205b40d28863156e202426c9431156556ce1d387d710be0acc25d947b0d361a6455b86510ce6564c2688ab2ab630f0425155af86f20b3aa5bd4b7157556b6ad6829d055e2f32ad6cbd50532317aad5c6750d2956a60d284cf28f5567e55382b318e5564e55882b3194954cea99958f831a02ea9b2d40326ca0ef2a3dc74128f60ef2ac2c4dd0849560665782af17c555ee657957985662aeaab9c6c52725556663b8cc70c9a3312aa9d553053e0a74556555398be0acc55255519962553e1598abcaa970ac42d58abaaa830284a2c553b899e23b64768536aa6b0ac453a55338a9e15343939417017639dc0508612aa5f04a48fa551b8cea1a62579c67515e5023e33a8c928117023c000808aaa2301449dd5509854e0a8c6145505aa0a2ab41578a8aaa0b0ac41598bd4a9df4f8429b54e597ca0ac455e54db8cea52ee30d869910be212aa4fc0a10505527641a884d0c35520e14d8c68a8f3314c1548c2aa87f50fc1b2834d194150fe64a835919614dd69ba8be0a86b15442a7854d0e324b0c17c82cd002e04f4102827d068d4b8663e92e1193950a603c8096a83b1ef4982541782f6061c05d52e186ae0d349708b58a7a306a40ae462d80a20f4a160c62d017e0b029e2c6111e114ebe08f8164a73f1024784537f985a0dcc59a53758b522f8a9b9c03f03ad001e003808ca6db06a405d534f833e20929a3cbe5165a0dac5ea534585f22efca785339855a32b2982c85b0d294b86a098caca5871c641a1834504fa3ae603f824c837f00ac75c4097837e025a15fc2bf2b0149be26e950884874eb412152118a42536a720c4611c81369e27f8da69dc700dc77148798e5e21e2412c50129dd00d601a8824a2a31cc437450398a22527a7e9c4c524211e061ac878090ff54ac43f4fa79fa63e9a741c0d51d05392e0cf8e4a9b9715e46e5468f85ba1a3a816c39f269d247601983b09237247448d50218736553a80ac0a9260940161bd94789fff141ca144e7f807239fa225c68108953fde26c951a9fe70d7ca884fed890655026b3c1ad1acd20e60cf9482837b06f441c43bd8e820ef27b4c03d1ed13f9606e87649eaf1214a9d477b8ef63d5a7e9c297052223fa7d5cfab051e0a5447f4fab92260a344a24fa791160a344474f9f87163e761c9813906913e462bc847b1b953e3634494ba9f0b163c2c8872a9f07143c9c34f7f8356541243cc4cb10f13dde33a82f49ee714d4a6384069ed710f4aa14f6984564dca7b2d2e125ea13a49754f5da59e4b1c27492c29e93069ca724f458e3e1c6432293e89e6f156c2a985b89e5b01641e84f0f830a05f40af4f098b2e0f4a085c7270e3e14a408584b71e0301540cb4eed9dda454c16991389ddb0b7c16a91be9dcf06a404f81969db711e423f918c9daf3b5c16d82d922f53b5e8a882e524dd3b5676a927905ca455276ac2db05b24642768c22b275d3b0ea0e95349d73082caa880629d1b4f0c98182029d07062c0c49491059d39de29580a3032d398e07e867705721284a0b94a29ca7070c1dc859f0d8d392e2818532988713146214e4189d22fc428c8e3f9052203a71ed06d211e0b4c84e4e3b85720ba2714c3832715388e304856a9c3b025470dc5f9080d37b60db87530a79372e01c954a9b6f1d0c35e486f835e21bca4c8527293936b60968187287d369e25e886d181a14c26d2c2a905662ada621c73901ad2ed617282dd1e1502f605e878901851dbe31b8454846b217c34a40bd8186168c3b780bd0f520f8c0908e60817b1dbc2c082351e2a15cc15f8fbf176a02f406080351d4255cc7cb86f5188635dc16c8f7b0d66364e31c86669aef00d499c81d09887053c7e642358ede1dec0618c4304692ed63b7877b176a310c10d8e60976b1dbc10b8f1494771ce49b6421f843e01ca3bdc77b018528c6006931e90a713a4abd87788ef70f6c79f468f817e18b44298ed08b130f6c11ac3e31cc102f606183db08ae02f4ace85891f7d02f6347803508ae030c29485270ede3cfc7ec82e508d63efc1dd9375089e4f147bd80bd0ab20f8c7308a2d05d6085c11a476f87b6030a347c68f0ede1dec78a847f1e611dee22b80dd0a52149c518847f27a21dec7ae4a3188ae14a42938f3f1f7e1dee10e844f2a5e4f123b7c68f08ae56747df84572b3a11ec809468f88d216262328fcc88631614a9940e7843a3a92061c0c301ce0fa451d44058a5214ac21840c38a5214ac0614403819a03e215fc4812b39039e1e180e71e3215cc2d18a311fd23ecc004802f0a9211ec73140e787863d04073854d043e50ea073c0e71b261622073c76f1e8228b46bb80e71e32310c20182dd1e8204a4188840518860664347840281cf35dc05f82eb1e8215cc16c8035042e074411a878f0f2e100c3d9877b057e18c45da80e72b3935de2d18d769887087ca98458b8b161d925dfc0170599162e06e812a8b13) (ReplayFast.packedGroup 6 0x375e038828185024ce420f8dd7268e0a0499c95b3054231340d287192bda2d041b385ed18aa505c27e8825188d56ce6eb934705024ce42bd85810e221c7cad986bd0976335caf68b592cf65752ad9d3470502375c99c8cdd2cfa335a6ebc2812672107c6eb5437a3be08548574dd7a68e0a0465693391bb61c64af68b990bda067ca0b84fd1bc6375c1b98824a68f0a0499c841f286e0aa414082af17be069499c857b0b021c442fb871f2bda5874ac086bd09764d1ca3d543785024ce420f857b0b021c4438f95b30d7a12eca1b566d89fa13dc09f93bca68f17b49a3543785024ce438c85f72bda50dc1528c27166a067c2f68c2d26fe505c41284fd184950de5ea8cab169e16b4a1b561d8b520694b3655b385024ce42fb95ed2c3a0a948de8c27166a16a4ad9561d97aa56046558b4f0b5a56ce2679437833e599a970caef054e35ea88ec3612ba9398e3a0943707790a0618c8280977310a47314ba7974e0f045dc4281ace2160c2bd822f03ea184478495b325c207cc0f085810e220a04b0e84250bda06cc7fb95f70a7a12ec26f85fd2c064474153873b06c22bbc58d86752b8a035a88ecb031b76373c05983c1223956ce97096710b0615ec11781f503e6184415482ab050256cc57455d190aa2172ad9c2a905562be42c1857b045e07842c087110bee1c7c78484250bda2c1c39895b32c421af426e84d715b2588c57e86530782580c95483e925b156ce2d4861b1fee212cae88afca26b1cf429b4d7f8e7a14ba6baced522791e066bc8d7f1aea2dfc39e87809daf3b5c89a514ba296095489f55518b5259b2970d6710502554418c8cad0b0615ec1178cdd03e6323c33a873b03ea078430887111e1210942f68cdf03663fdc63e92e10a7a333432695c50976035aaa8c3192ce2160c2bd822f03e60a0430887112d025944abd86750e6e595421285a90bda06ccacf95510a7a0d94ad95681850255ec556857b0b0216a42f6959f22521934aa8567f8ca21a52b3ed5ed2b522d64b3dc36b0bda337ab3cc3632ba959de0ba8406850359c42c1857b045e0a04a2d567587823b5a988d3a9262159c6ad696712c833fbcaa98ab92907520c65655adac8257c4ad68cad052a31a2b39c3e907c6475ab38c54d0a9e184c051945aacdf570c0cb566d899e599ab35c039076159a615482930b52341ab33c73d293a14daa1ac0d5032d4b861a58711286a4b82b32c36326c9598e655829d18cd59862c683c8acbf09cc0de565d828a04f422941bf808a06fab2dd04121fe0f8c881565980720742762cec50f1d595e3e88850acab328c1598aaeaca70acc6518775194d02d639c80b48eeb0f0470e40b58346133c29b8775016955fe2c6957eaca332141598aa8ac9f1ef417b56378e2258dab26d18905b249caafdc0d52bf5592e0ce964986d62182b23c1750945591641187d4ac87154c2a887270e4a1c7c082886f096e12e426a80d308a55906af895ad17c158f6018963d2aad58fe018808b2c7b3d1c987548582625214a65563b8a1e30b2828c1c920a2417c16c9092ac730c5c5ad5637aba60eb2b1ac6bb0b8152bea57951cac67038c9fb562bac56302aaecc2e52bb158c643586e0ac5f137c6f651518a1e20e49eb9150ac5b31f41518ae2ac572f3c1558a8eabb311fc6e55535abb20a94a9a55d994e60aac5965505aa1257645f08ab9052e31a299cc8772a0a2f8499c8ab8ac53378c6ed8d471732365cb13c7330f0158961e980a905054f16b0b805b2789588e15482ab15f5588615482ab1609587e09e8066a8f32a841558c52a3cf0aac1528a989fdf3fbc15482ab05262b128ded47905420a946f0512d85ba44b289ad1e7226a0b748de561d964e0a9c6f0561ba6aa0c12affc1290d795426aff82ab05260a945464877aa1221dc15482ab1529586639c953aabe357c41548293054a2faaaf8d5f118520a3c5fb561780b60802830d061042241c217fc05705fd4676836820f233958563dc87beac2730dc1518b10ac234144839560f874e3f0434c560d9b8a5754706560ba19a4be41f492baab071934ac156098cea1944ac1d5830a6d17f632685fcac0f19d443c5605854e376c6dd8de10346025439c8407298e14da988d0cb262242aaae1c1872b860a0ab01d0bb21a60f6c8585601828a04ec1c855ffabfe2a7c1468ad0abff0a441518bf6abfb016425483d4abf70cbc16755f99b8a375c2828de2abef351cafac2a715c557ce6b48bc31c1a40e471a53719bb60a3c68f53499a8e0a3c6774fef9fde2c0c1478ad08217042c9a49370abe30a841468d04aa13542443b8a9eabbf0ae432880e322ad4dc630887270e4a0f5c9b880152bbd042e308810aa6931844393872509523c2400a80a9269157be8b88edb232157b60d49532abbb1cbc3268694aba70ea405095dd2ba557ae8fa8211233957a689e82112255579e55b82b117bd57968d1912b05ba464aaf1cbd905622ac2aecd5d905320ac455255e1979e0a6462c532186264c82aefc059269351c49a48282a6430c5c2e0410b9e120f3c00a80a9021651c4199828283df4c840f755d38e4e1c94a4f8115032e01fcae955dd8e321c94388830910fd574eae9949eab4b569455955db84e62f3217fc2ff04055766545829f17995736ae695d920d20f6483555d987c20f9c8eb55d78252045425b55d5834a))) (q (ReplayFast.packedGroup 6 0x578c66156e9852a318ab73d6b517bd5b9655d829b18d55a8eb518ab6adc75aa41488d02adc3131ca0556df877e0f04653810509b612daa4dd49b194d5b761a58365287e0d8c5f28b5d29ce5b6e126807d28b55b5e41b852f27be13fc53f944915fd5b4632687392da159fe39c86750d2a218c42d883710121ef429b816d02d6101cabf82f68f73133cb5e47b790be59fa173c2b90cea0b9c3dc87b702e25b5a3dcc2e70f6e1ee43e3885d064e1be4349524d84e64932b6cc6752a360ae4a9d885b02d65b5e3de8f76a9370414a4d56d5adaa0a8c1468ad2adab2fe41488aa0aba719443268c3aa0fb04a483e55598ca255627b5c7190bee574c7b58bdcada72f445e986750d86549443593b0ab6b1ce4ada408f9066217c32886950e02023ab68c52f0e0320cc418885f10aa1a5438093b0ad9f147438885f718c631ac62d8c590996194439c83990cea1a54431885b106e20f49ef8b470cde4e3462e86c318d95b3603e824cad975b2cb66828f051a30b2b66cd0905422feab65cc6d17ca0a5465856c98136502e07e940aad8f1b0409896c58dc65b0e3c28154ad83194c0cc56bf8c9a192c60256bd86d257526b9cd7327f95a2e42f88550c9a5a2aa05c3c10cee502ab5dc36526c95ae65f18caf052a31aab5bd06d042e432ab5acc67052a32aab59c2172d63082483d56af8c9a192c63b56ad8436083c10a91a0ad57143c285850114fe2bec7b58afead532c04b53c28f159d5a96636829b19615a8e655829b18cd48d611982b924694c16a929304ad4319d428f94faa7e71ce429b42f18f7a0bc27beccc5193e143409793f30a610c9600b80ae85e31f1c178827306492a967be96a1154a0a841468ac4954b2ab414a8aa4ad433df45458a8d051e2a527becf7d05460ab414b8c5e9efb3df4153829117d55a7e08683048503178c140566dacda0a8c1468abeacdb2a3c1488be6abdb2fec1488aa2aba72f945e98bd117be2f6c3618733296156366b9958ca9772a9c5e7829718b144ee5f18abb052e31aa423c7390c9a53da140c2812276153c2a695d30626211a89dc2810e2206c41d68317062652ec2c1857b0b0215442a687192c5a5414b4f96892bda042c29e85ed09b2137c09481232d2a584c2fe96032cda113489d93d5042a141462355ed85020c4caf6569f8e2206c41d68317062615ec2c0854d157233745f0969f021614f42f6806109be04a42fe9602ad3f0c5c66e8309191e19d41898be11572335cb4ec1a30e7216bca9d569bac223b5c1f19050a9770a0418994baad2f03f4250515186da4542a7bc50f10720dc4a7b54bb85025a5ca5d82a50556107c0db87110bee0c5c184853d28f22a4425d94daa9770a04b4b841f036e1c442fb83170a7a51e425d84d90b5252ecad25699899e536ab4bc2812bda153c2a688472ba7105430948478e2206d41d695d3108d57b6af69504a2a319348a85691ad2258aab47d68f16815a5662a82a316515a4e89f826121b953ee1cc94faa7eb4fd429a569185622a9a8dbd1b704b243d2b47cb5905462a12b46cb210546335a54bca9705562f5aa3cd4b7054a51e2b40cc53051a348a6bac21b042a35d2b08ced51aeb35d4b4091fcabc35784152829317cd41468289610ad171b843808694ad13314c1518b2682174f14085562dac5a58aab43c8552b195a1612c90e6a9b716a4a6d568185ba0b948e15643a0e2571e16d9090908f06d4a994281ab8e4ce420f96810a9a0a04ae395ad0c2218b499c80a1108e15542fb9685054230c462681a50e8206bcb218c3f0782130c29b8833105e20644019467080e304c0ba95b10ce60c448de5685ad02153414095c72b5a184431693390142211c02f855517c232e466b81a50e8206bcb218ccd0782130c29b88330fe220641f694670b5e323cb41c31119b95a062a682812b8e56b4308862d2672028442385830af630a46dd9681083e376ab40c555035e590c6e783c1098604a48f1821725a159f6399850b0a65571e14095c70e22595cb3e540ba816101ab3ed67d0c2201c4212567d80e23fbab3dc25f04c643baae3c847195a0a042bd85810a9a1c4438f807115720a6c63486110c5a571c25d86bd19ba133ca348cd6ab8f1c44ae39657836657fe094853cab8f1c7c1868c8f1572184465c8cd72a0e20cc40c94672bae33326ebc50f06d64d92423c2810af61604388871f2bfe375c1548847055e4ce42fb95812c3a107c5ef4dd7908e4ce4ad680a10c220a04ae38dd6a24b098489255c7854a307c02f857b0b0215542a687110bee1c7c31681af2c86308cad995ff237956ce39b85a9098e186cb2b942ca97719cca5d4dd78af61604388871f2bfe2f542d6854d0c5a017c2aa85f72b021cdc30d884b0fe206bcb2195c7194e131c1f64847ab66211c1549347108e56ccb3882810e7e0acc15486110a9a17dc38f862d0b52186c425885f061a5944a8d84bb098e52e455948478632211a428c64d253d211e2a682812b6659c4308862d1bae1c642fb85ed10a20aacb108af9160e1cdc2d48523061a186c5748847073219d441e95250d822bc457f814509f9214630885f7155a55ec39b85a90c3621444048ff72ca559c67f79552ab67107c6eb54bb8e6e52ea6ebd5b31bae3fbcaf6c611084956ce6eb85f72b663694b0e9346ab6717dc6558aad034655449a3c3192af5) (q (ReplayFast.packedGroup 6 0x54741398322ada7067c39b84cf2dd5552eaa5841f2859552e1898711285a06d41d696ff0cde4e340ba8317069617dcac9954b2ca25a44af083090e6e147428596cf05325b4ab7fc3130e2250b40da83ad02ea0c5cb7f83790696564caa596512dbe578418480e32d9e4fdc14c812f17a55bfe18996feae03067cb7556ffab26552cb2896df2d221cdc265819f2dd657829cac12f06ae4e52b7ec29918b95bee22184f6ad5f316c14e8c84aab35abcaac8c80adf3316c14c8bd0addb17342fa53e1a7c21a5ab75c3710a1e1934380c7010a655b7e5968299168d5a465f2829918d95a0ea9286c306be21ac371567f8a423ffc3608823108559c62d48698acab163c2dd47cd9fe60d7c09787ccaca7163c2dc565197be0a6463355bb98e60a7462c559398d60a645f1554b98c60a645ec542d8c2a05d4b38934786265412711c60d1c4525260d2954a82eb4d1c3038949050225644ad93ad02ea1c4438f942d06260c346568c8f10fa333418c8cdd2b26335cacfc1b32845564e55c81a12a971d042628537226a20ca43ec4d510f950b630389491572552ca16871128d155ee397864b0d2950b64a48175097618443038cb9012a17dc18684d9285a323aaa5c94902ea0c643038cd71572330c66e84cb03461ce429b883310be0c3464786750d2a194463e52d192ae15aa4a4c175063225226d2c371169d25266d2841f1b4a1c444a484bb28d125266d281750c0e182c307861105021c7c2dc894925a255ec186959f2ca219d439b85a92caa546c431881d1012552cb238ab309b221f4ac995baac8f03f4ad855bb89b24e9431b92f8aa97594c70e83bf2b9d44d642f954b0c8e035a6d2c175129244d4655945d1b4944d689a93478142516c0ba5135929205d489a84cf268d44d60ba8319129256ec0d291351066217c39e81752af616a4a8d830d2ca156ee4a486112caa1cf438f8aad2a0620bc4018e1d2dbe252455685f703465544abd547b8c8e1912968d6ed05662a5e4a289470ad5255e1dd83b90961252618981748f5b25744af856a8d3725544ab856a887f25244a5856a82eb181c54b869b26720a0465687ad0c0e184465c85f70e82069421f8ccd09860f0429b8833105e20644019467080e323c0ba95b10ce65a0a21fc1a50e82181cb04895b275a183c2de81052b023374b7884cf0a6e54ec419867510be323cb3f843f19865bd463e4a978c0e1a6c54b841f26712a5ea3d86070502183c2de869b0c221c7c54b82af0b5a32ac65195bb195e5b7cac083cf194e130c96886b3024631cc0ec92d922f20b948f255bb8c221a6c54b82af194632ac2d695bb194e19cc267873d2a761a640b688632bcf2024a1855bb8d362a5c1578cab099e1cf42d6947b0c0e4ce40d780a10e4e1c9408287ed2bce56ec33a951b2a76216c0b5819f0f7a2d3c17b94e9026e0784a3855e7820a181c140860f0b7a1a6c99c967f1f1a3c1c32186370252048c63981d91aeb35d48284a978d3651ec30382810c1e16f43088bd517be2f5c0d28a972b022f6c261913510662064a3383112b755606388871f020a136c35e863709692a5e5ef869b17aa069439f861117ae51ec30382810c1e16f499c96090bee5604b7884cf226a20cc417881910be200c410951b2b76040cb3f8a97087e56fc5ed84070ce6591a54bcbdf034a181c3088bd9152e1394af3547b8c0e1a6c99c96090c16183c14096eb0ad60abc4a34a978c160434b3f8a97069651eab3fc60b0c1e184438f93c507a6527c1828015058a093aaa5c67701fa1c6438f88190f82552a961c2dd237d2a5e38f810d1e0e109c3218447060a2f7496184ff17a61b1409984f28d371a6cb178a96abcf2f8c5ed95bf2de2131c9684a978d360a040ec8309062e181c30785bd0c2217dc54b8cb917c233746478cd72de219d426787392a765bbc0b684d5285b502c6664a978c22181c140860f0b7a0c5c38881b1075a042c0ec8425061217dc38f942d0b5a2a5ca5c96ef2bc7569466c84c3199d569626784c7199550b65ef8be32d322f423d6c41f19ad1a6e34d841f0f591f463e884c7097e33123e8ccbd099a333a3d6c69b01620a0438881b103b20c2430783ad02160c5c30385bd074a184413885f70e3e1f443d68a97297257aca1684c3098e3362a16cccb099232f254bc12926b51eb65ef8bd7056a2f3c5ec8be317a213243d686510f3659fa3e8c69b00be4d6a3bad1e507ba477a34dc2810e2206c40ec83090c1e0eb408583170c0e16f430885f70e3e52dcaf184cd0eea2ae465c8be1191e0254030869b281657acaf384d919991dd618b94b7099a5bc418496910d365bd4af3886310b61f4440487bd2b9e56943ba8a97056250b45574a978eea0184107950115511dd654b877515155bde40a885b0d315bd6b7886510d2d10fe78383bb087e4eb2b79c09528155bc62d485af17c15bbeaf596b7842a47d2b04c1c50386527aaf5c7190e4a1c44b5b887f244757ac10b9222aa971284a518427056e1912911c2092445539697c821723ed21f621f93a48d3752dc39c84cb10fa2ae463e869b191d21f6a5b960909961ce4158954b2d222aa4a8d86510cea218c43e88372a6a35fc9c6850b29c958262658739151658ac5e8869b8346582234bc69b0df61a5ab76c891111e15aab75c8ff12024eb2af3d5e719ad52dea5b8cdcabc7) (ReplayFast.packedGroup 6 0x333c3028cbb02ea31ac2fb831306122f8c64881e32a021f0c40483c12819252603387112b3e2522641d6f72c8d319ea63940c98cb180c302871f10fa041426a8957096e4fa462dc01907a5252630f8948969b329c5ed829518c925265a680671ed605d4140871f18d2335cad68cad29062ae403884cf061a323c4a48ccd020a1354a6a8f4919a62d6463e85032cc92526267895b12b217dcb648cb90c1a18244a4856a969b019cb17806705021c7c5a686010c06316c26795a510fa1a6a62dcb4d0c061814300831305020764184806702ea17dc38f8c5b0b7e023c5e888ff1202322c2b5887d17b5316e0ba831306122d3430181ff0c0a0a040ec80670bee135409485bf079e319c6418c5b19172f34b648bd699072f6c63296ad0b5e078c83d4c67990e2f4464583c12d5a16bc85c4c5bad5a16bcb589070969b3dac66b8739099e05d47b58c6906262f841848c8f03c60a04b2a81d900ce023c26a8ccd2de25404999951a811f5bbc10d95ea80cf3dac0ba8067011e33745a684232d5d2d3604780671ed633740ba8313084644ea43cc1b3087f1c4426c853c85ef06741b183a684f3317c6518ca72d923212047c08f083a019a047c0671ed605d4661808f2906107c55c408f82ea3dac634828106260c24b2a8be103b2323c63e81e3099a5bd4b78885b2dde1ef426c95011999019e033808f05ee336466284c902ea1804b5796b9087e2d6cb6d8caf03325aec13c94972baa0d3464f443f833232bc286966485ef023c03382f7099a10fa3d5cc5b052a2f42322c6450ad63eac49b464592720a54480443f80ce023c17b86030c0a18040ba82810e3217dc38f843f18ce32dc34d8c7b2d4632acb5a96e70736148c328873b061a323433a869510c6216c432881d0f7a20f43ee85e70cea31ec655873b0cd25b7466d83a70d8205acb238cd11eee332c15b84470c8910fe033808f05ee05d421f8c7318b2069414a8bcf061a31bc33a85e710f2320221fc43f00ce023c17b87ab2d76179c13cc2070c0205d438c82792d491eae3288739061a321433a869510c620dc2f387391962142c297443f80ce023c18d817505ee10fcb5d85e72d9510fe0ba86030c020a0438c8945128e15ac2f396cb0a165b441a58eb9287d0bde0ba8cc12d8a5ba426786010e3231dc2f38ca504f35b74aea408f80ce180c300817505021c44189830903fe07640478cd9198a13246358be303620c2464881e3033233141d6827916b64e343378ce10cd2092c32991a324aa085483e4279833233141a5819f01c609e41bc8f7c85e7085483b42798332331467086690ca6451a047c7110612019c189860502ea17dc21f808f271a19bc13c84cb18ce32dc5ef8c8d18f6336c64d839b0a4619d40f1872f242109e60d88711011e4e34aac866f00ce10fc1d6834b061218140ba85f705e609e4640850b27c90bce65b8c8d19b6326c29186750e5e4c1213cc1b10e2205d4337938d2ab20c4c18483ad0e725b3c13c8be51926328433a81e3283a547213cc34b0a165b42047c067087e0c4c14081b10e2207640ba8603061207fc1d686050bee1334184808f16ae2d1c5968b4b16921ce40f186750ca21a5442d87bd2a3a0bdc5a6816b06f221e45ae408f8612023c63d8c5918ea2f3c637851d0e724f7c0cf839b0136078c33a8833105e21e43e087ab107a598c1798279064231c2047c34b06121944071808f06f2320c6338bdf191a326c0f18e3b2c2a5472641c6510e724f7cb198833025e217cad58c82811f038c3288669011e319c5ef8c8d03c6451e8a381232449023e39c93df0a1a023a21fc71106120c4c0ba85f71982318c5ec8c8918ee147439c839b03c619d421f938d0cde331c64c92118d8652ba21fc17518c606c4388830919120c4c5ec81e30c0a32cc04d82810c06180421f83ad16a2133c0cf8c890cea05d4631839b0e72147463b834b0e3217dc38f96eb198e0de464c812f29f60ae4a8e9211197e1ef465e885b088e1a54a64947a80cf3dac0ba871118d2337466b8cc32dfe56b4656948315725c045ac8cdd1986132c4ad895900ce5c0e1a595d4ad77142cb5d57018e2231a4b7f8cad09961434b328c7cadff132c39c831306122f846478c7d03c619d4328869510c6216c41b87bd27be54745ac866f19394f963978c5918ea31c4637839b0a461b0c33a93e50dc55bf62ac855f0c255be6b628bd8add33294631829b15615a96b528abc8f0b05543c293b0adcb3c2425c4067900e04dc09a8067282d5b4eb698b4906a231c2b6fc36311955b4e1b1834d16993ae616283431d720d12b62d6e91949576e0a0824ca28f44fc1049146a4ab49548fb92250412576ab57d6e5195d5a466eb8abcacc70de4640565182f60eb2af0c0fb0971572628896c4a85b1cbcb804f6ba85a107c0ba8f6b0c2a56b418c81751ed61854ad696632b9217dc18696992d5d564e18c95acaa970a04b764f6ba85a107c1898175062e564cb2884cf02ea50b438883172b260c24b7c8675036a0eb4b6995e1271a5a4432696510a3a1cdc337954b069617dcb6886950a02216c7b595252df95b4e18996d286470ae4419882f0f821f1c19156d382ea50b43888317036a0eb41a595932ca25b7c18496f92bc25b4cb488379099e067c39b85370e6e20cc41787c110be1f1ca8d85ab179a2f4c09782b90647))))) (q (q (q (ReplayFast.packedGroup 6 0x42a57cc7270e4a09f413f966e82170a0438880670c0e21dc0d881d9075a183c308871f02165bb49c686f515f22c3629e842495f3252409184252b9e137c0ba86512d26038ca9a8ba6958b002c00680ae90f3035419782c88c1301541e943238862023c033861f2a11023e2188067011e0e9430483230c0e46f403386070e760aa41508611186217dc43c8c3f098e107c62681a50a6e20cc41788191006128a43cc0651e121c7caeb44a38ce60f04b3b84a28c13019c04783a508620c8c30391bd0c0e019c15082a9083e0284626936d16820d9cad443238862023c1d284212b59076e2d78c28811f107c218808f0c2a019c15281af0646076c30880a12c1258dc8de8c67183e309c02f81af0e4e17dcaa895b3033e308c59a95150fd90c8e04781af103e076e218861500ce0a9414985f72b5a2fe45fa8309099e536c5f4408f835e10c41408421064601ac03281db011e184478496370e3e10c403391bd050259546148d471bb616bc0e58ac72a5d023e14084312caa019c43c96810e2256b408a8129061206bc1d6828100d6076c03287270bee1ce4267808f17ee24ac4968c13073619d45628609014639dc43795150bea311c5a0837919423072562c5f70e3e3c24a5c8ac4864710840d78323103f028405d43238862019cb408067086221e438881af2b5a0eb41a5830905020764b2a8739099e207c2ab85590b3217d49ab938d06f20b2c57c8bf71682302c6098c1d033e04bc191853695f30a3404796ad19de048c8284ac597ee30c461f96c9182521e6626828d1a3d207e0d78879014602ea3dbc0bb014256b2300cc4f0986310221fc07f032d10c63008067158a0aa421882a7164e0c4c7f7830d15de18443db86750e762c340d985f715c610fc1b08b1b098e207a562c7b700ce18041898431061a2b14155962115d20aac33a87371fde184457c81b3087e16a457e84c719052b163db80670c020c4c218830d1bc24b845818fef0c2236ec04a81b30bee10fcb708dce8f6f019c300831308621edc15382a9164e2b8c64683612b511ede033831308620c342fb87b705565884574969916011ede3008067062610c47f7830d0c2231ac14085f71bc2376c97095f7160636ec39c84cf0cea5814a8183c110661edc562481fa816591c0b695bd103d36fe25f8dc6997337442668dbe8863107c2184c65a7860812218d45d08612b1e25d94b9099e130c713443180ce10c4154860106264dc403382a9051e180469184cf223a33ba218c30d08612b1638f8a0b1b8a373c43e93ac902b351c6f1942d173110c62188313102a51746834815a8ba10c41898d03082a133c189860119fa205443cc5cd0c2520561898cf319ce1804682881500e206bc03382810e3215642c78599045e4c7ca43945b282e003c048818d059a04ac1a48cf9057221e468084d52cd233fc335865124f121e62fb940a88630c3421848158ba65b6a218c06705261804189827126e20c4c3008067052637846bd8271269220542e68415020a0c4c6bd827100e21c6438f86132db615642c785970b3212e4a5c822f26ba135421894170692371465c8d96902b1054189860100ce0a4c6f08dcf098a17dcb648dba8c030c4c03382810c0e31947be8cbb061a1802301c5e70715180643c86070626180430186050bee2b141ca82a7051e1cec560907b158e224c56586750ad6148c26380fd2c8e44d440f8815107e1f1442d82f501ae0adc3238f450bce2b54360957b159a110c5644ac58c0e18142fb913b158a33cc67e8d01012a5b8289dc6050bee0a4457c8ae915fa026cb70507d942627e44ff89fb11be275c397864b0a4619ccb414f7d88463196303831300ce108465d830d0626019c140913b0c0e3df42678c65054e447455f4c65899e1ce430386050bee2b146738cf320fa540c33a8c6510661edc67f513b8c0e0c4c033828105220a3cb548ad915d219d439c860515f21c642fb84cf2d922bf46328afb0ca25b5c4318694a0fb2b1467e907d19e5342e6858cf52816345283ed6f31a0141ee4b982a711293df656782a72dc53dae26280fd193d3ae624584910c6e199a678c3bb091133861f4904899a7191c34b4cbb99762b4c1538d0699770a441478b049973194491a4ca18a3a55cc72547858d82142409887848e03193439c8700993f140c09892fc9937068cb034c93802a02a4a384c8d9bb60a9c5904ba796822e9c2d781cb23c9322e6c18deb1b42381433a852329f531ae63588b9054e2822635c2a90556228a633cc6714160a844964c67854a0aa448a4c61911a0aac4964b4d838a070c0e394d0929358ac152962c8f5754d4b474645a8f25a2213cd695054a0aac5514175a3ce584a033c06706322524301860100ce05d414087110e3e0c5c32282792df2138432d86210d7909e60ba8067062e252455284232dce0a0403381751292180c18883170c02191430285f7099231ac6338b4d04f21eac14a81a50e8219dc630853719e2591a635c17500ce0c5c4a482810c02180c32284c90c0a0c442fb8bd119162d34633c6212b012a5e37a866c8c8b191454b494980ce05d418b95928f870f04633853680cf3dac0ba82810bee1c7c033894918d633744ae895f0c0a4fa465d887d199e1f0cb5796b9061a32442118cd909865b223e1c94900ce1c7c140895d1ed633744af93e910fa) (ReplayFast.packedGroup 6 0x2b02982c5f31b9d3776085831316024c2c6dc808f0bee3744b4c88b916062b4483d85f31bb938ee3dd8e3aa5a321f426a92d09eef1ce4ac142f18fa61f1c19382f09da71ce426294ef188533ce1ee91128f7f19d439784bb09b2577457e885b0a423f0467947819a121e041b88d0a82ef36e47138df715820ae43e2817702e61efc7bb47cf9da637123e2c3970cea0ae438587c50f9e48467bb832782e20c9a83dc7190e4a069c09c837b29ce05741a2824501e203aca37931b260a53a268ec64d05360accad08b69285a41ec68e4d09a4220acc6844acb82160c4c5808db926660c4c6fb8ac30d860d6439c851d06261c642fb830d158219d4a589525159621acb5593b0a6670c4c5618df70e7214742fb81a52a4e1f4ca928675061a2b02982c0ab061a5bf41664af195e22a1257bc64b0996142ca5a4ac395862bda980c4b913fd4bf60e281c104dd4b867199039960e0dc456c4d97809207c257fc3651b2d2b3657f829d15992bc681c8a7e95872b0c5785235a46a29fc1af8af08f7f55f43df4cf3aa4a1262560ccf3158149561ab8359173948d61a9836b14f93f06326872f0342549c7e080d6a44b0f6c95d51e79da6479c6e252119a120a6c69251e7853634428decafb16220a7456451478a022e5289dc1a50a6d43de14d967916d1373e6e78b069b2f0d646cb4cf790aa1b7a679ccf3056633da864c7391a165bac68448ed8e7219cc26288eca0f712ec26284cb163651b46885039853a29da6bdc0d908a533ce6798d7a9a172e6414f8b629a13378c14f8d0895df19d46854ae980925982560cae915822bba679c29f19e53dce3998f729efb19343288b149e8b068cb0c4f338e7656da719ce3306ca0dac53c4e3395120d8c5734e278e761cdc5814dff91720a744514cf7853633da560c29d158137de6fb8abe9bf33ccc159829f19cd37de571829d15b137766e7829d1bae2a126e9ca09053e25c26e7cad5053a2ca26dfc3dd25a536f620495ce9a2f06746de4d0186d6342a5e5c61d17952bf658d8acb95fa2b2a580cd0116012c6e58d829f0536373a680cddd056636fa58dcd010566345a580cb0116412bf657e829d163537466dc8dd11ba6133c6eecddb0536347a6e9c2b3053e133c6814dd19ba2133c5904dd1899e2c026dccdb91ba2378414d8d229ba34c049e04db99b722c9a6e6cb0315c60bdc5424dbf853e340a6dec3631a152c06567829d160136e69808b049b1f033c2444d8d9b1a02cc842827320ed363687b82732201362684e80b3221535f624584910c6e4e6a085c071021535ce2878d729af31c9c39280d12869020612280809ad30504b0f47f38fe60fb26b2c5a92c21357e2ae85630c25353e39d83a69a432e5c6ca835f1bbd334e66996109a3318e41664407880e351c6cb83571731343639c873b1bb5342e39d960e99f7027c02e4cf58ce619d46c44ceda56e43241ee92ce99d759348fa4ce999d20f941f5909499d34a141f390a099c74a5c94083e9213932e62cb83ce82fb05f4ac74c659bc62e641af8d96988f49b493283dd21212e3e4cc8a0f0c9a284a563c34d06c60d945c6410b8c3e042c0d783130e3e516ca99809f0146594c78494b92622107c5c78c65158e130c68c829d1ba12e3e26784c7171e3452620cc41188e298a620c4cf1881320e26684c71a1a0a746ff4c6b9972131c6df4c478986292a620c4c71489308e1a28250972703345c94bcb8af6594a5c9cb932a312e9e1b1836517952e4e2b282cc82170c3408548159b86377c6a29039172d11261b1834d16c1101e2038b7906a234da203c363069a2e22085d45b013e10840d795332ca6308c5d394170246057404781d501465bf404e818d0626042c335841f011e17cc78481c9038212ec38c871f09ca12e49ae834504d2101c0cc84490f0257546204781990633ea224cddd1bca37846e38b9b0e62194ca7b44079e121c7c27284b907760094224935d084e12ec2fb84070f023104af98c83188d1e0639d95d5034a14dc41788212c3a33ec6ac8d6516f235c409886c109fe13ca203d62918d65a643c08d268217516c04f8421035e54ccb298c23174e505c091815d011e0704051809109760c4c2fb84df09aa2e4c2f984070332042c67a881519070a7467648159ba236f4a058d7c880f516c0518091062617dc40a8c83080e0a746768ce919d6502c6714ced86c60d945b54c83990633b467dc36306ca2f22611c7270e321c943888c2299eb37e4713940b1b1d33b66a78d5f281634b2646d2bf25f60f6c96b4c8b8b52433c96a83dd2579320e6dd8dcf281635ea620cf090e3217dc38f84e509720eec9ae8025069211246328c411b8635e46ca8d451bb619442d482e698d7370c5cb8d791b2a577c6a24c659c66377414e8d2098833104623cd69053a33b2620c73b19161944620829d0b5233d41738cfa9883363471696a11b5d308e117830d18c92e9e136808e9727342c5c78b93053a3634a058df6972736e4a058d78971f388414e8dcc902b516c051809d013e0244a0b81af062617dc5c786130ac220525c7c5f70ab62056a6195d5102a101e5c986730e7216a42038b8f2a752e4e6e98b93285a3502218c6392735101e1e08407100a200c40c882f2b4e56c2191c50f2cc9042eaea8d071ba236f4b648d7c811f10c404780670646181c32282812caa)) (q (ReplayFast.packedGroup 6 0x2b9c1588d70a25306642d795b295bf333c8948adeabaf05940c38139264e09ac1c55305823e4c12ad8c999056626a2ad3d51f004a50240278288a60b06b4ad395fea5674c1495995eea5e719a497995bd2ba656c2adec1991872194c62b55b798562a841598c52ab6716a460555b1981e5afc97955a7835a057c0c3813702720594388932704d610e2ad2c1c305155686008801900e5564e18682c8987f3f0461f52f3a5e6464466792fb08ca30ca3b7c4910ede122aaacc1ad083e104429e87150e1a1c3c3f695cf274a182402a8559015e52849e64d338cd20664a418d331a8735c457382b31a9534ce266864b2ab24a646a183531a65556632584cd0a0a4bda973c3b912ae55627a3cf471ea9333e97392fb09d24bca648cccf2816324293fc42907824b2284dd27f25220fa484d53dda7ba378cafc864b25e1551e2be85b90ab2551aac7c81d1012128a756c5811d5a17d2ac0c5610aa617d2226c637089955f62ac85b899875604abe82b3054e330aac0d58115f5560e59382a719b936466c8958318ee0d3464c558386c20d3c6984d91994a364469f558196220aa4558557d994a588c6e25305a60a4b02ab9ccaf2c423782ab6d18b24ea0b648fb4c5b8aba316aaacc5530aca3cdc333931119e236d2a9bc4bf147154ce33984c72b6153dea7b952faa5e351c1558ad8aa5f0aa4afa54f798e62a9c1598c7ca9df15643044d538a9a155c2fa4d4d954e31f41588bce9a5335346948d531ab22b6ca70c5f92de531c6a1f8c712a6e3202a68c05100e553261c09384a90b066c1b9808329090c9e2e785f485eb1f5c3e987c10f8e0c9c17a54c787065202a61c10d1f1a4cf4225961aa963040c18254af817a02623c8c0b304c21e4403154839ab234fc1598adaa8f7164c2de54798af6155c2e7937d0b751d8e0dc820b008a1d8c0e6546d844658d2a24cb2f16820a7459a4d21a5f20f8c969458f8b1e55b260acb35185a0d7c60a4bc986a62f2242ec85d1a4150d628684ff1729431e6228c510a122cfa6bcc50d218d340e6818d78a83b2fe414e8c2a9fa713fc7e94d0d8e6e3432a06c6cb09f94fa62ff940ca7cb1b2ca24487d8d0221f2225c59f2c2d0426084844aa78b0dfca704b178a462c5a6b5c51f1ad516662cc93c49fd718ac0608fea9b6318746d853c18e7214ca9cdca4914ae10a451b537180a23c229a4c115032d184e2c78612a67f21ec8a1847508b64612999cdc31722140c6e048298a261f8e41487e2a60b4bcc23491909ba744dc6e9913ea26f119c23f9136a5c305345a752d1a53e483410691d4a1ef096c6e54d11852a0abc6885075a1ee41d410c820b244d347e2cc81fe9a07340c14a82af1a3d35e66bc8c26a3e3165c204861299c733a467151d982fa04aa8c1c1a5033e2cd2823d04707b64132827d04f20dd44d61f483dd25b1117e22f847125e143de83c906f041a433a827d07320d240f4827884f20c94326879820b21f1431e27f8b3ca07f40fc106904ca0f743cc10990dea0eb47e4109919e9b9b45041058dcca0c35ab4b59906097df2fbc610829d186d1e463c881cca0b315d48fe4e2785320abc4b84ddd8b3208026edcddb20aa4164233905e9bb7376c23f8469218d376e858846b2151374e23491f09ba337448509067041a41d26e8cdd123a6084c8ca4dd1841608649054dcda282084c8fe92b3227936f68ec913308d647826dacdb5147212fc5254db5898e13345154db18b1e35ee2bd85bc9a07376c14c8d029af3313414e8bf4987b139408284b88c03180426384cf1879347687383dd21d1342e3218d7a970f1054b7e4aef833a2bba58dc73b19ea1a52578d18308ce45ba566c3dd22352b2e12d963c95874fbcaed91ee90bb21741a9836b170d21766d8835117891f3e06c848c8f7f08fc09c837b068d17be361812f0bdd183638c813d1af20d222f7d6c30dc912661b2834d1b6905de32686511b920a6c689410b861a023c2f581770bde0c4c085808f1b722b042f98711062637e498581b30b9a17dc38f8d090932184c2cb95cf0a7a2bf43df90f70f9d12661898df91a1219343978675261617dc3068afd0a42131c06b8fc110b6374c3e7952520f612623e7cd090e5e193426380d710ba21547e087110f02342c37485112b3e1f3a306c71f1b7905de186808f0bd617bc0d985cd0e220c4c085808f0e321c7c6dc930b1c4e2b0433a8df70c1a184c2cb95cf15fa03f40bb9423237a1944260869510c6216c432881d0f7a1f7425094a308520adc15c8ac321ee0df41a28dcd028a2b320bbc10b0e220c4c38f85ef0b9a183430985972b9e2bf40478df71b722b0433a8e27261617dc6e7864d02ee567c56184c7237a43dcaee8af110ba4b84288933e82ef37dc361835902ed183620885ef811e17ac189810b011e17dc2f7860d0be637e45658d0895ff16046c94acb9b722c040d187391ba2540caa8883310622bfcb45460d8bde042c189808f15964c122f7c30d02160c4c6dc8b0126161734047871f1bba37e487b85ef0c26165c30685f30346342468e90c88c1b12ec26294b9163517be30685eea1ef1c6483d837b038a539a2f7c10b06262b046dc8ddd160237e40d186750e724c2c2e6808f0bee1c7c6e896992a063ddc4198d0910be0df42f7869525fa15ac328907b226a43dc58d92d10f9d377608583131bba) (q (ReplayFast.packedGroup 6 0x38fe0a784351c7e1452981c14f0a2910d628f8521018210d2413c3f30fd6209a923c26929c54906131831f04e608e28dbc4611b95151e2bc8546a0e3136c0894e63834a398a10fc03d009e087a2f2c3a10cfe1caa2edc5db0bc916d602d90708b6316d42d8856aa20b46dc13082552209453e9818204a26744cc17282db229d4206920924707c64202912d11322320f6c8914775a44a59cc3ba52f38252048cb4d50718b3e0f4a0e9d071218241348438577006206f49c181d2a49b489410b95c6a44b41c483483db20d5479eb0883df1dad12de34284b6a3770cd4a665133a2660b748dd4da98c0e4cd46d48284a37b5244165508ba11e42341ec908aa34b469451f8a710ca226c28d2cfc1147219344ce512d850a4c9c05482029f83192cb60463b8c7e18ec39546c98d92093a6d4c0a5049d35f611493309acf18d4319872a9a67088c9f5415783360dcc04181569a531b3cb7d4cb58d9a0d22659c6c10a0a1b7a64bc0ef01ee5022643c57b0b71320e33d86790ad531a634484d9298530fe33e84d30d7930a639e9502951b44b48d247e38352057a256c6591b6d04de256805907a9044e33e84b6815f1f8c28c4055951a2fdc54f829b1851012e20e81ad0a4a564c57c804b083e015408284d91fee320ca748ded0a7a562c0c4813b026e1c3c20884b518b602bc08993a31e9205649e685590aa216e4ac08db9099a2ee68f391bc82270ee4028806f263902be0d6805509b214f43878ded0a4a012c08294e915f2564ca61831a80ab104420f8af9035a564c20e852500aa562c3a38e95271a12ec26f812302ca057c1c38189027604dc09a844f1a521bbc2f686f502ee2ee405781d901ce0c3457e8fef1b7237dc661955302264504328924d18d102be0b28d67097604a40574bb9879e32e424cc59b0e5502be7f780ae82ef3e142dc40afa6720c34b4d80ae82270f046438cb5192e2ee465940af98f231bc62c8aa718fa31d404985fb281501560bb80af00960154699813907164eba02ac04b035a149402a813929d204440af4055822610440bb80af071606b40b280f30a72107c57c9593083a12642a683cf0af6015224cc41d022610440bb80af071606b40b280f30a72564c20f8af91aa60f3c2dc8054822705dc057804b035a149429e94d9027253a4089815e82ef02bc20f8af9083a4d1a057c0af0ea63dfa057c1ad298a012c57c8525093205dc057853d27461c540888197026e0564ab34adfaba656f2057c1ad1bf2137c25d8177093206b4a62841f15f2564c20e813b026e04d4227956702b202bc164830d05f2170483092f3225256dc2d48c29153e30fc62a40af835a2be4a628499026e559c29c84df026a04ec2278189097605dc24c81ad298a104420f8af92b261074292834b02b202bc1868adf1fbe4e5c7c24adf845e0784a3e8ade815f19a42e080ae9acf3a0cb7e95fa82ef012c6998499026e06b4a628af91ace177c128826f02b2104409a841f083a04a4ac986692b2235f4116830d05922bf46dc8df702ee131c76b92252b7135f633485c115fa36e46fb8177098e53947e04d67809634cc09a813b09be03cc3b74499835a564c24c84df01e635f224cc4992842012c24c8d33007a070420f8af9083a01a498588749a6706b4292815f0236048438a853c893306b4ac9841d093208a42e04499893209b46b3405580aa4c4224cc1ad298a012c20f8af92b26107429295590a7a1c549d18111032e0564ac08c6b19d234cc1b28499069a131c6d455818cd234cc6dc81772c154e8e9d1815eaab309b46a154d98716350e0918164815f2bf46dc8df71f8216bcb08404b8822061c641804b015e00541e84c83a88a06b40af8af909b25562057c187035a057c20f930515f2564c20e8ff729b2562ca22815f023e560202acc6b190636e2025c41f15f202bc02a8ff72626350c1c381ad030e057c98294450326063457c9593083a14940258ee729b256063348afd1b7237dc26381771b7f4aec6df90cca9b3061c0d68df98246057a0bbc1771ef937de6fc8df69f832a346058c29153e3f0462a4a8da9b20acc14e8a8ca9b32fac14f8a949a8706b40c3815f1a864c160918dec9a87061c6a181ad02be4c4c1c581232b15350e20e81ad030e057c989837b06ee3a54ac0930501d6064c57c95930a4a354caca85f5083e3f7c2aa80af009a014c6a1530581e203ac0c98187035a564c29285570a9e158ca43804d28de546402985b91a8708bc99c4af995f2048c6a152e7a8fa0a243088cb89a8706b4ac98d43038a2be407880eb260a10742928ded0a7a562c38787112b660a2408892e7163653640fa831aab670714989940904d65602ac9c74d09c614f26a1c1ad260a2be407880eb083a048c29e958b0e1e1c44a8f932725ce5022428c5a910a12c6e07880eb074650240cb813728dd2be658d8611035a057c98293a309b232e426f84e3083a2be46a1808ea7bb16acb084d4382ca061c14180e7026a04ec09c834b07020e1c9d18187050651b40f0844f0976505c6a181f32b262b7a6a1c31b05f256ca57ccb1b035a3c3c0b2826b15f12c6e0d6815f026e04e40c38165264e10e41c08387163534a61c385dd049d2c6e0d695d702bd2b7e334969b033234a46a1872f0c962b7c2d48d2d27ba33d4ae28b1aab6719a4b4d8199290644a49798adf0c96) (ReplayFast.packedGroup 6 0x3e862e88fa09f9f09aca714fcd85aa470a7dacfb5232e08448ef4fb5842e082490a4b039606085c104921c960747ac108919a95a30844879486990d22c0c5684faf82fe0a22581c297052a2c0a568cad1055a341205fc263017d3e8621c824b00fa0a227c9c0a105113e1e082867d09b612d258bc39b162e4fa27bcc19f0a0614d27b6c1a327e5076e2d481da9ed71a24b4f42e985d247825b5c5a916d53d861ac82b9298253f4a514f478e8e14f2794c125032d3c8e2ac85510b713c5e16d82e105ca4532779cef305b20b7c9314ef3a2ce0b4c8ab4eb383e60a22728c673098e59c2721ce4315460acc6164e43855e0ac45834cf9a73a199a0ddc1bb000933960a88655a66e2b1c92a8b82889301e432a41bb88923bcc7598e43030206247a18fa102ba06ec0a68f871f923944811848d22860b8c5b941bb9c8611247a18fa12abe3db418f84491de63acc1cf818103123e840ae81ba8893390caaf8f6d07660e7c0c0818907460e74acb8f171f423e1c18f827319ca33e40b184489c873acc7218ebd1eda3ca437a8f2300720ecc1cf839d04b60e340a48f470a8d390e7d08eb320363c8c7218f8705a63ca438e818904ca46dc7c8900b1de613f47ab4f299e52408a7a9c47912393ca67918eb31e5211e480d4f299c863e1c16d8f291d7a43dc7b64e439ca2402c7e490231c860e7c1d083a3297a0b2c1648ef30abe00741288f6d04b62162794cfa104ca372a788c38307593beea578d669dbb14a4a4a4ec587065232761d49105a13a762878e5d86be4ff2726c5772aed2ed637a939d26ad2dfe2bc891c96d7133c39e96d896c30ecc1078e4c96bf2d7c23e847123ed2d7e8fd847723e521b639c8f6a8f63354c9c447a39d9e2ed479847938e9206d41bc83ac8f2315342ac866c8f170d643bb443f849201f421f47638e321c943888f8526d1171e2fc940a8b7715742aa85b8892b255c25a8197019e5462174c1c92266499c16c9172857b15c482c423b8aae153c2dd423790da4a8a0f7c55d0aaa16ea0f6c5570a9e16e20f5c1c52b4907a61b2864d05d1073643a815c83770b540a68b6e817f00bc0a6808c800b0e7c1d1839d03de001456b8f610f16095c042cc5f18ba0d3462c400583de0d2c0c08189074600141348f610f163a740428f791f923c5c7ea8edd02ba0b8c0a68b5e810b3a741a583b3073e06040c483a3063e49043d19323010a3b0c76e815d029a2d82042c3b3044e08a472e84951f9d00160f7839f07463c44002878b0ba2094474e808505c20b4caad40859e2200c400e83b30412094c0e6878f0f2e1dc42e38f79010a047c72e80450f2102167da8079076a094c1a583b3037606041d0839d1dba4f4c0a680bf010a1d5c14d81e916fd0016788825303de0e7c1d182371ec217447da82511d3a0ed403c800500620ecc104825306960e7c0c083a3073a3b749e982df029a07345b18b6106a608ec5b582b30bd22da2002ce9d006200741d982090b8e3de416982bd039a07b43c780050f3607aa2e3c39f07420b2215ece9d073e0e8c1698ce5076600c416982bd0ec6047c72e423b8f261ec43cb8771056a0d440424237869608c413741ef87663e4c75e8f610f1607bc72e8045041e08dc129826d1d3a553411d8f10846f3e4c75e8f61046e09542e38f10846f0ecc0f78e5d041e01147c98ebd0f163d8411b8fd50b8e3c440158ec50476079a2e3c39f030206241ce95972a8907be7c98ebd0f163d841d983a30b8e07bc7b48f11041209541168bcc83df3af43c58f610766094c1368e9d1e2255ac01882091f6a07bc0de80490f423ebc3c78593261e15dc7ef86b11fa9171e7c98fcf1df6094c1368e9d1e2200c42a487970ee217cc74e956b073e0e742e3838c9df73a746a48f931d7a1e2c1d18f6104b23c4411b8fd51d8a3b741728c589d8b0e7c1d083a318b252f4ab04ebd84d62b5a0f7cf6107661e2c10481ee9ce3040c1d0872b060a0cf474147d98bfe5b223d2c4cf0e7216bc0f1951b2a76216c0b5964e876f3f343d280991d8a0edc73847a59f9a1e947948ed10fb138ee294852b2b6d1f667628e70876f0f6c1db47a59d7a3fa47388fcd0f4a38ec80987d9040e18947a985bd0afa40cc6e582e5023e3bea7a9d0130fb216541048f52a0273f347f48e711d7a00c471d8579261e1e5c3f383b10f4b1494390852b08ae1e94819959d202611a422d8009203e54443578c3c8f4b11cc23f8467203e3bec3d290129fd33f34762c5290a560fa41ee80992b6e3fa271dc2611d7936de399958c90db4b4c23392c68a7f19846db423b80ee07be43685410a7e07bc11d486da61e21b43c785450f4208ea436cec5261d1dde15c86c30e5e1934436963081cb1ddc072486d8f7a1f1c90848239c761f2a40bc44b015a16d23bfc50f033e52d237dc50510d9170e28385c30efe21b2250c6fb0df210a425084f30cc7208c40b465b8cc6196c2b555b98746183c39555b78b260f3a09fc143027d56ce0d3812a9db33e947ca847b1db1562e2c08664ab03051436b8344aab318dca9c413f827e0092a39d473074d554e36786d30ad51a062c886810ad553967f685591eb1536623c901ca99b4c749f5c14f0ffa0fe6415851480f7148c28f807b0b920fe29d1c74b0cfa1af298ec5230a3e4c72219c51f0a4218ac2195383845a01ca98ec07907e5)))) (q (q (ReplayFast.packedGroup 6 0xe741d98005154a21a410882091e563b2c094859303763cec23a8ac910fa176a0edc16d03b60c5c32f8aa4953f4e5c36c8f3b0c7e3e1a0edc16d03b6408cb6a8c530bd62f8a0edc05102da01cc0ed808f2a0a20145524a918c76114a402c1b10ea250441ce83c300a2104cac883d3158a166c3f685e70e561e96b008337272d0c8e5398a95151e133c19141db83b605b432fc5eb00a9079e1bd941483b701440b68073007a00ec00681b103b60e043d2815c83b705b4a6381b103b620141ba81e70cbe3142402d48d271e1fc690e8c4c83cf076c0f38c1b0cbf04a46f641e782da076c0f3830900a201cc006803d2ace0d2c32f877717ce0a7c2f58c0a8cbf05b40ed81e717d20a7c2f5865e83cf531c5518a9d151e4e3c1ba830915261e2c54841db82da531c0d8805f077e079ca63805f077e068c2f581db18aa2d044238c0a8fdf102c56241e795462a3c539962703ce2a4c54f837529191e9609c95668f1b166c3448f3a8adb1bbc6a944018252488a1f6c6750f49046e08d815e82db10540b641e7833e076a040c1410101076e39e85a9099e1fca0b6c0b700a20f4c2cd8f092b22316c210840103ce0f0c02f83bf0772076c20f878d0ada1fc468683f7099e16bc0b683ed0fde200c4028d0527d236ea402c2991c3633f23f8cde10532341a2b6c54d00d606bc2b6478d8a9a01ac0d78d030adb0e743f693530ad9076e02883d30b3656447848c5b0842100403581af03ce0f0c02f83bf0772076c1ce87ed26a60e742a6856d8ada1e341d5943b04de354a2d3c19f0a064fd22b6c39d0e924e2c377872a83b72fac2b68c1f03b64fa440287f107da133c2d3478d820a01ac0d7872b0fda21bc9cb933726a1100620f83a503ce017c1df84211a0606943a084010ada133c29b87f3105e16a44018bf727d21054618461986a64ff22b6d41d18a510063a081a5055e0a5469183f7899e16bc3f943f589aa4e921dac59327f1079e0f384152a21079ea10831703cd0aee287819f289d079e15d84010842244cad683f507ee10ac05b80b900a24e7c05883c3077201ac08f811502521af42b683b50376079c2d3c41f1a05079e26481e7000a3eec03c9013123915b605b80b9016209bc37a856d073e079c0dd80051f760e341f281492c7e3caa2b6c6f50e56065c4378d67242a0cdc36c44018842244cad680b701720f0c02883b90e2a1d343a18d03248201ac08a83b5032e21bc1378875069651248c188250a1e398c61243f588420fd21fbc2bb016e02e41fb8ea7223e01ac08a83b508010fde15d842b084202dc05c83f7080201ac18b811f022a04a41da87151e363ba435e8fc91f020b6499143b5838a0f0c1da81968857166c33e8f3a880310842258115025210ac2b6827317ee2f9c30b8619080206ec1f2800488030c5c5f58421122601ac05b80b9078601441df83b9032e21bc43a944917e60bdc3ed883710123de42008bf508322fb22b6d20f07ca486a215d24307ca493a1fbc2bb084202dc05c83c300a20ee4800806b062e047c08a891322fa065c43a9449029e4b8a1dac3c300a20ee49a9807f1e7600940698f86857710842258ad107ea0ed415d8b0287eb0c5caf843b5806200bc08f95e88577112c568807901623ed415d80890a8a161c3b5862d0fd60fec1fa42bb95a201e405880890ed61dcc3f587e905760ed41fb82090af20ec4215922908f2489a215c6b3244611b491343f780a22b441da81c500f202dc05c939f07860ee4795842b123a15042b682bd0ba20fdc1fa86ad1ace1a8427383fb0e5615acac886eb272e0cfc3f6442ba016488c09086b3227a11fc8fe43b58422085c2b883e5076a0ec215dc079016202243b887970ee61fa43b587a10b4e0aec108821707ca0ed691181210d6644ac23f91a285771fac3d08079076a437c0dc8209176e15e490085c927561e341fb831d057610ac9029355243d169e48e85a70af2437e8da965f23412b4686f820915a1437e87c821721bd4cde3f6872b02824e5a899cbeb27d2307a302c60526e10ba689982e8a6474c8c60049139256240c14e8912a647302c14e8be6a4c7143cb24836b2d0e1f52920cbfb18aa0a74616521d953a0a7c5fa52158b9a173c395519ba33656b2908c2a7184d47e6489888b0536240a8f5cc01151e0a6c5f34faf9f5e0eb28cdd339011e3e4a8a9cc73154e0ab45e74dc5a336351c6e28ae2a273462c89c82db22a546de60282b115b5466e8cd8ad9056230028cdc2af05662a3a8abc5f10bbe15aa322c645296d45361b38a8895f70abc57d4db3a75a15ac2e8932698570a8c1538c2a960b2c1455082a115752d7e5af913898cb17342e8943c9793473c130910a971331945e48b8906d636ca5e4c3511791197e184865e9cf3153c73c5033a3760eac395465fa066531c18d46598cb2197c2b54dc5855a302a61bd5732b065884abc4b119622371461b50f7a72243dc8ac847322cd43de23a8477250d37161568dc498430ac41598c20a0b30dc46cd50339816315460e8c530f16304a811cbf9053e2a8280fd17308de45ba133c2671a910f5e2cd867d07ad406e1139530a02700cca2f500b88ea047c89e4d11a4463ed42368d11042208248fc4d11a33e085c9134cff9a2233fc14c8dc495932b2414b829515f52b2667f82ad15913fa614493352a953f5616f811f2289) (q (ReplayFast.packedGroup 6 0x252a223ca370556252a0edc3b9012602540ed442b815a4c5a20bd30d28250cfe4e08f071455076e50b931712f105b60258a32821b0b848df40b5825e067c39c84c51c9620cc417883110be1f1c9b5936302aa0b7406b405f80a20f0c0b683a3088e18142cc8a9f0a7e0cfc05a805f0e961cac35f85d5021a529c32f94011b5254440c3817f014a01cc81686d7066a2fb426d803b02ba10749d1864703b6105c6138c2d26fe30948c18824882f0a9c7198a9d15460aec53941db95162f545ef8b2d17ca0684931405f82da111c302853f0b320f0c1dc805f014250040ed931880bf05b405a812500bd0c8eb3d91ce816b166c3c6862d2632529a02fc05100e6003419f816d088e181429f8a9f07460f0c02f80b5205a1b2205aca8b07860e8c302853f00a201cc0068bed007616645f280b5083a2f7a05acbd517c6133ca8380b5030e176a05ac83b0fba20bc3e3810507461fb405a8bd329d2592c59640b586a61ee202fc3c302da0e8c2238605153e14fc0288073001a2fb4215833f17ee017ca5380ad021a105c3958745016a309c267832308711ee63618dac86470e8c2cc87ed00a201cc01e81050c0a14fc1e194e906664dfc19140b5888e18140b683a307862a7c02f94a7021a1cac3a28599015a105c19f853f00a201cc0068bed17ee04141538a9d016a2a8a191c129239d02d62e8824f29d20c8a02fc33f078605b41d184470c0a2a7c29f805100e600345f68bf70076017c1e985b50aae197c6d48091030e40b420e80b5054e2a743dc8aa2816b309c54a80b50106057c59a442b867e05b422386050a7e2a7c1d183c300a2017c21594a70cbe50041e98091030e05fc05280730aae166c01d8da9205a10745f68bf317aa2f945f185db17bd2fce12f826117ee2fcc9088a9c97ef30ac5504bf3816a56a454a4beda06652322edc4cf2b52375c1a5815d165910ae223860502da0e8c1e193190f1a2a7c08686270e550ed60d394e8821b181429f85d502190cfe0b684470c0a14fc54f859907460f0c9bb83b517da174419f842b0e960824395810d294e3e84a8883352416136c12f8fd51f6a34446e5410d8c0a14fc2cc83a30786043229fd367102e4c9a19fc4470c0a05b41d183c3076a10ac3a5872b242a2a7c2cc85db021b205c98c810d0a7e093c19f8f288bb72fb4223860502da0e8c1e183b508561d2c3958a9f26ee0144a53865f28023e84a88818702fe02940398335007605742ed8ad097db0ed454f93770b46084410b83112632465c1f28400876b2a7c9bb816d088e1814a8f83a3078601441dc83b50a9a155c2ac85930b36167c4408da90cbe5004123818702fe047c094840115a23ed4688815f07ca40b42ed820904c245146e582e50cce48a22edd02d227a176ca4691d304c605345f5cb4f0d1f0ab453a45dba066176a1daca9f02da1664223860507460f0c31694a7015a509498c85d1021a14fc1278bed02da111c302862d153e529c98c878d0b3202b4a8f810d05d64ddc1dc8beb042e2fdc5f9811f26de04a486a90e3096a43bc1da868f21e92fde2cc862d294e4c64086878d05d602b4302951f0772047c9b78129226246e425a91cf076a1a3c8ea4bf3888e0f0c302816d0c5a529c98c878d153e50942cc80ad2a3e04349bb80510772098c0ed830900e600ec17c8129096a0ed45628c73055a2a9a5f5ca9f27f24ddc5f98beb17ee474a5f5c26117d52fde02883b9078605b422386050c5a02b42cc94a7263250940ed807300762a7c2e8853f049e04349fc937704c62fac89e814d26de04948e194e905aa2d225f9d3f9153e4ddc879910d04be2faa5f6c3331e512fae10b8a9f02da18b4a5393190f1a166405684470c0a547c08693f90772047c9b78129096a0ed476a8beb055a0c246394beb8c5a5094a5393190f1a166405686052a3e04349fc83c30772047c9b78129096a0ed476a81db154d2ede1b58654958f19545638d38976b104c2da4b039606313c2668c349607133c2648c3895930d4c57b4a9f8bd6111a2ccd47d294e5642223c16d088e1704a8894a70622507a29fc3c3077200340ed94d0888f05b41d183c300a2111ca53865f2b220f4c784818702fe0634050854d0aae15642cd82852856003c2cc823f059e3dac5648b032b720c6c26d8f870d7a14fc54f94d50cd914fe365853f08a52c0e18d874d08492b26564875308492b2613594108b330f0c028816d0cbe0284a538f09050a0f4c2cd80a526721664adc91bb2821166699c87491aa5111e0b68ac900a201cca3e93190b6a50942cc859f102e070c1e183b9061200ec007800d07464ce4a178b0304d6455c0b28147088e524a581c10d1e512b26a3e931902da16d4a128599102e0f0c1dc81da958b2b141708ef2958b2b1489f82d7225d2b1616a82e3238920166bc90c683b704340ed81292679197ea538f090511176e1358392876b18dc2c08db283b70e8c0d7806b032e034c03f95a682db0f0c028844b02da01cc01d803d03b6176c32f950510d20c5c1da8309080204a408a88690362003c006939f0fde065c7da8869062e531c6888ac5271e559c13783390be233e44024ac59a223ed4434831706ea0eac7618ded176a201624883e52c2206642678d568cbf01440b680730c0a197c2f588048cbf05b42f58aa48bb7076c028816d00e600f401d95a10772) (ReplayFast.packedGroup 6 0x19d445d841d116e1ce454a88a90a46159401183b9271a30c444488b30a062dec1a595af06f2226445082b929f649ac1fe92708eef22ec3a8941111860c5c45f88bb083a22dc3a885650046154c00983bb06961ddca2a94750cde22cc24d888911320b34333931f033e19343c291fb05b249da3bbc34b113a22843bb8898924b0eec97a92eb08c24ae245dca95124a22fc79b88bb115658bc21248bb917616a445483b9126a0f044578ff7084924d61dc83bb25aa4a9c23092ca924b2a542128605836e564a26ec12d0c0a137248ac91514c61cf453449158e6e1ce4530491183961dd2269c4d305dd181618989110f7206ac2b2801b003e15842ad938d0c0a181c3a8866f049e1b646d482ff264e080c0c381951229181648885530ac21812488c3131efe1c441c0801b0ab64c4c6bc828889bb1374096490198c22992463c70d09ed137618984dd118e240415188ca9203231c2f582b111ed13765f983130036154c2ad8013033634e449a890128ea17ac488892d06be1b0c7c1892900e616f46f6873128ea2444361835f025e0ee49c7826b121236b468289251232142426e8c8b1261240649a85530ac20eec2fa8901083a0dcc49488250576249435f84f69a730c4c00d855b002634e42f58625280e01cc8308d798612080a69ccbf3062615940118553003e15842fa94751af209ac1368dad0db2051c69c801b0aa6156c0098525036e1d4c03985bd20c2080c17f89149b5b0eeca5584f7030e1c649934d79a71e34e61588a6d135227bcb138a609a0f1c341d64c618a0629725f9c3130be6179c5f989010562256a5f9c2a318c12456180933a90731b0c15d47bfa79620e23b3c74906f259448f7449b893614242878a52893723cc28088f086570cac288850f14650cae473850b11e504b654a83bb114a27e409687190c0e282c155894709ee280c24d88df122a281c2f98a130e621b04284832b1a0e1b9224dc3bb025a1c6427b8a030c0e282c45282ab128e2a544fc85f70e3e02543df85f313ae284c1cb86c502661cc43b38a070346126a3b3c12d0c0e282c45282ab128e17cc50987112a161d9c26f89fa8937148c1dc83bb2a1a14047b98825105e0d2c410883d262a13cc24d930089f7041425942ef8cfa255a0abc3b9077619d433989b91e0e27fa096c2ef114a107450381a30bd6179c4a38a130e6613ec4188855025a237c3dc8a030a02055a096c50f025913ee41c950d17e5055ea65836f133104b60d187330a6a20c49b583bb06e6055ca4282bb025a280c35f84fa9a230eec26784c3141e2be67c389fe85df22942b283bb14160aac4a382ef0be6284c3b389fb09be1224a6981b324dd1d9e57c8a0b0e622a544fc88a507760cac2888d070dca532c3b34d07914a02541dc8873101250c47fb89fe9a0b038c32995c899e34a4494d846125092fb62b280230aa6004c1dd80f90cd64aca177ca0b114a33c450381a30e7a0bbc46f8d05142620e4418885506562fb44128a029a0b282c15585f3128d2fb61dd94551d3a275a48ac1a314160aac4a383bb0be6284c287832b270e20943b3c6bf17d90cae1b895b085df068c50582ab128e245454a89f9012a0bbc3dc8a030be6140450942ef8e7a2a544fc85f90a6a20bc3e38a9513f2148c2f98a130f72280c360882506964c4ca178289264e275c0f98231072e04cca92832b13720bbc3b34cfd8366564a678ca0b05622292676cc3114052be657c88de98ff19846784c31877655d254ac6111529307e4eb86c128aa280a5f9ca030f72237a5f6c4f714051bf61e0946709861bf254ac3b9015a103a29fc53f055a0a5444a453f911a0a6c482410f883a14fc0878b35152a15942a985e717e62fb433284e518552fb61dc83bb183e30ac61890c517da1aec3c6846707ba4b225f6c3b917d930c6090816498570eec5fb4c278776306c958846b22dd307e2b285530cd9306e1dc83bb18360f6c964846922ed306e977846923192fce2f383bb1f0e2a545f94bf7a5d24adc23392f697e715942a9866507720eec08284b317e646949ea4bf38aca154c33283b90776048486291a517db4b5c1ee92be966b0eec26484cd097e298c7c38a44953f0eec97492b708d2461a54ac7b9152a294c28285e714c92a563dc850b09fe179c52e410f883a14fc1dd88f3021e142c27f88fd2aea23c2087c53f083a23cc26483b907762a7c20988e3152a4ba49678ced08d20f048c388eb021e12ca54ac53f153e107447984211112068c2648531105e008c00983b907762a54964846901f245da54ac41311c60ee41dd83db078223ac78388d70c4a0e649778a9525c52a7e20e88f30a7e108444481a3099214c441783b907764adc95892a5255a3f1c54a841311c52a56479851d07720eec1e083fd11d63c1c26d88d711f230f439c86750e2e20f427b84f111e1252e38b8c3c8f7304eca55478d87724af485685db87c64a9229fc8e702db05b463f813b145e04e44ef85db1156068c29f89fb271a28fc412835913391b261dc85f70bf2103c50b453f98fe176c455813b145e04e44ef86c90a7e17cc51f46c9834a0d4c41245db8bb6252c0b28c7f030e05ec2f58a370d92047c40f46c992f21b2414e89fa8d93047c9ac45db98fe04e42a9801f0ac2094c12785db13f626b4302d38d0be9176e147897928720aa451b453f854e))) (q (ReplayFast.packedGroup 6 0x47c8b642b580560eec08f9180837315043bc91f280c70eec9e491f2805b256c159829f025a24e2015c3b9262200b415a91db222600b4855802b0372081c1dc92a3008e4aac13080b300f202243b6876900c50ad611481b9805a42ac2a98013037208540ee91da83730ee401692a30aa6156c98885bd0b7e104c17781b8805b0ee49888625077200b498885530ab608a42de41b992420f0448b402d805a0ee4ae68497075e0bcc0dc83dd20ee0ad43cd878f0a8e098482441b983720ee4988855b1fbd06e61dc95cd075e3f8c1dd92c705e6125c98885650046154c2ad86b10d6e4b4c31581b905b60b849349289059a0b3c18783310b7a18842f243af87724c442a9855b0446074631285bc80930a744d4402d87724c4400d855b05d60ebc1dc856505d6008c16684d32b9a00b48458579092e4c442ad804905b6074486644d387724c442a9801304520772016c3bb07720f74963856505d6008c16692690c6200b4988855b042a06e416d92d303a31ac47ef41b98af20ee498883bb0c4a074479b87950d1a1ac442281b8875f088c10141b9846e195c96940498776430c06390bd077242d40dc83af05e641dc0e880490f1e1d5c03c9048893b1d34a344497805a00e483642f3a33a082417943ff8af24c3a1f7c5fb0bf2289454a898c856b16346cb416b8776450c95d8169a31611a4976415793a63c1c527409b825a25cc04d8a1302ae108450585f30526251a0abc12d2616026c2f38a12821f12ec99f409b82d6281c399809b11be18bc096897307360ffc3dc8a030a02043c4fd82b502ae283c26989ff07de1b7c43988370fea14d42978169092e13ca1f7c10f13f6026c46f83bb0c8e03cc24742b58e6614741dd8841107a20dc435852f0dbe12ec3238488821f05ac503809b11be1ee4501850107fe1ccc28e862f025a25cc1cd810f108220f441b87f510d614d429786df02d21174279410f88ae05ac503809b11be1ee45018501056a282c399862f0ce20fbc297883110aa1b941a5810e87df12ec25e895713fd0ad630a82b50db6026c46f816b140e1ee4501850103521ccc31785530ac217d4a628d1113ae2664297835927c50ad60968615261505ae04d804b11bd026e2a58a070136066c1f7409b82d60ad4507872f0c5e0ffc09689730736055c2a58a070f5e210c3e48ff3056e1c2c097809b07761e1c07d882d13fe03f44dc849d140613dc38b8305061a501224ec12d12e60e6c15a8a0f02ae1cbc31783ff0a96281c3d7870b02d604bc04d8787106a20b44ff88410fea0c740a486db077214242798d6b20fa127426f92ce906b152c2088a068f5f148c3d7416b8a96281c0b589ff10430414630416b906a05ac41082b5141e1cbc1ff812d12e60e6c31781570776275ca2a8a030a3e20fc40c9532906b208431783bb13ae5154501850902620ad4507872f02ae04b44b9839b07fe147c42087f509e65104404870b0a96281c04d8787105a2c5c4ff482d81f63182410c54b140e1ebe20889f88c5f0eec3618c1e8a970ffc15a8a0f0e5e055c096897307360eec28e819f0a1e3444299882f106e2104a928c1e87ff04b44b985fb0bfe282c20989f8856b026c15a8a070e660ffc2a58a031a22134c4ff812d12e60e6c64f80fd062226e204dc12d12e6024c04d88a5082a27e22a5c2b5140e0eeca2a89d72c4e26621ffc2b5140e067c39983bb13f60ffca2a89d7025e0d7c3618d0513310ffe4fd82b5140e0eec5018af90a1e067c39984bd1ffe303429942b5883a282c15a83ef883e229215ad309025b04b415a854b133204b415a83ff0a96237c1dd862f28aa280c0988a130d820fbc503873306e2067c68289fb0a124fd440d80dd0c8e2e3c2708d988c5f0fbc09682b507fe152c4eb8a1311be589c50345a591b623f43c588d68a97008c2a59475036a02841d1801b003e156c1dd83090626080c14487250e324d6c08a819709ee051a2b4ced705d20f6cb08454b862613d405082890036156c6bc449b8936240447e44f5862e023a1ffc2b5025a0ffc61884f1a7160de400f85611c52093ca1e8725014251c40da83a30046156c0a3819706260bfa1ffcced056a237c1f78a07152a27e409681310a06067c29183b907763444298882f107613d42f985e7128e282c2fc873d2cce319c2a592b11f8e4a9427883ff078220f43c389ff0ce257822a5c50307720fa41ed8071216d13d6281819f1a2214c4417882107724ab4962882d07b61c0c97196670c4a282a1f7c41f02590ad615a85f31b750ad609685691b76028480289d704a62a544fc8523110a02c413883af14261b0c6f08a0b0bf21cc43dc8a030266107c50385011a2214bc4178831106a2084a928855109a13d427986df0c360fbc317856f0b4a16b42a587af05693786210812c9b7704b4210812d0ad236eca2e812c9b77319c4a3456981421594011801f0ac236eca7f8de1059a15a420b83151c3537866dd801f0ac20c1c1858de106ee386e127808f28793786050801f1b7653fc0d4801b0ac2156c1d6871129e250f420b824e9b77156c18480a129924db43888a2d0511105e1bb84169b5b3c5c7794d39823e5842630c3b9077613642594bf3a0f6086486448bb93923c1c522489d8ce220f23c2c37929011dde44e8f07115d137639c84cf0a5d04b609684dd061222743bb8317117e) (q (ReplayFast.packedGroup 6 0x2d402488b70036154c00983b9134a4c7c153809b13320c4c0398911125107c64b987c9016a298402488b7084a2a5414f8984816b01244b987c9186207c405a84a30bce109454a88350522259c4c08503065120d615588f6894702d40d188ca86530ebc041966506da0a440968a3b130102d60248973186222cc0f88253075e226419488890a0602d4b3288a1025a211404d4329809225cc44c8553002607c4129931f0036156c1dd814901e6210c245812d01362664422838511420c24189812906aa08146e8888c83e301244b981f10be622420f8c973005b17cc2f3802c809301244b987c9094607c419489a48f931d1cacf43298ce60ebc4798d170b52108453041f1894601244b98c31075e15940118553003e15842ad8013025a026c3a48e291332567c98f869b049a21144d288f314a626141b682cf13d604c4362823306521f2c42f87c903e2121c4fc47c9875e334c2d783131251128e0248973077603cc4d0848b0c8e137c22f8673075e1cec34a8863103a20242108a6111be128c41a8a95144101264b987c9034a012442188d3119726843238ed290870ebc39c913b1066217c4b9911d140e394432389a1119617a447b4049875e1ce489d883b0fba30c402482f7134501261d78739227620bc40188331032140cb32804912ce2a544cd84a30bf2179c4d44049834a1ce41d787c31336106c02447c98e7219cc4b98c31075e04b404d8e29108a280c9c687c91346234c4ca8967137232823e4ca030e7219cc2908a0b11e2232c46d88cf02661b141aa823306521f2442185f70bfe24f44714a0b8e720ebc0cf8a0b016a26043e18415143d02d61ab85030169282e0cf83af12de1f0c20a89da908b1594011856106f221145614a07834a3b4a49ec3b91279280e1cb839b12dd27fe0db8f1082af0ee41dd867302ad27ee1bb862a93f30eec4fc89ff140613a44fd4a03a4a60b6c91749ffa4a20b6c91649fba4660b6c92b49f9877646bc8d684e92365275e41d87dd139a274e184809a939b0d941de4901877620f4a9286c1120126f61dd86c30d822654a2a89a2937317ec2ff89a90836266a4d0c0f30776123a4ccc5530ab60c4c2df49738aca154c33383bb0912048c2474953aba257723e1c5ff0f85251e1d785af0532546c4e6479d89aa1e7245dc83f12320ebc46f85a9161120fe1dc83bb0ce619d445d48238a42147c52147cd87720eec4de8f0714351dde1dc83bb0eed1ebe1f192a08f2b1ce41d783b907761a5462181578cea055a330c5a9139912fe1dc83bb12d63c1c4be449d87720eec4908f071219126e67b8830875f12ec3ce83ae88bf4e3404d43af89760eec1d787950f9a1274479845f0912122c330864701ba26945328371097e126c52987af0f0621cc2e484d28f5f1ebc26944bf8f2a12ec3e6849d08be198453283af11e626941b883bb09160374244864728aa27ac18889c90572208c7f9445f8f2a12ec3e6849d146612fc22f47cd907e36d23cac4c308bd198625d8c7e88bf0ebc25d83bb11d6117c51584890916191c06e89a10f2a29140cf89470cc2293c287873306e25b1c521945513c61f3418882b91385251e22f8a2b107f31043cac3bb097612242b285530366564c7a3866688bf0ebc47584bb0aca154c1dd8457099229146f681b30a7a026cac9872d0e1a1d1c0ce8a4b09ee293c3328a4306d61444325845f2d8d0ebe25d8947075e545c41f84bf0976545c1d78794928f0ebc4a98946875f12ec1dd83ae928f251c0258a4492af229445b4953898e54da41ac8351309251e51584cb149524f6051840e9273531c04d4919872a0e6c09689849203294ca2a89ea91bf17e42fd8a21152a2612452c2b3053e04b404d831713192216159829f025a25f2426ca9512f1211618482cc907f2cd45154835853a2982416c9e328aa290a3d7c19d026205522e4c6c10e6a1b8a11ec079006215e412d85c9076208f43f0479d87720eec27d4795898628ca3bcc25504c244023b6c18b0e551da601c85790f3a2fc23abc5792cb1195e04482530aa6004c98f462f825a25e2315c139068102260448553002607740448227005510ee94483db252d0bbe8f183db23e908de1dc83bb046e0f6c975846725f10ad6290851f087507c608f802a811300ac1dd862b01124aac95784e9056a07c432b42b587764abc015846505dd0226315808908c211ec15a40898026006c015808900e6081c1dd862f0e1647b2317c013003600ac0448073040e18bc38591e88c5f18bc315470b8af22b72317c02b09d2195c1dd81f1823e122a0dcc2cd05d607c2044c62b077602c431791db23d247b49e490ef006601e4044876b0ee61fac3f481b91239195e1dd8a2f186252ac3dc84f7147e05ec386853d065518be315802b0aca154c1dc83bb023e122c317865725464b1c8ba8f5d08c2216451792d3186219b232bc3b9077600ac08a84b3023e122c32b892507b64abc232916c8caf01c448c8a2b0782285c54a9405080118be1dc83bb00560454259811f00e2159401185530ab616f42df841b0d620c440b582cd133a28acb3a8a168c5700ac1dc91f3256e4b3c96f857900720f6c97a862b0162448403c80890ee61fa41d8811f153d18ae015801b00264e0a310d6df127916363a793848a972edc56344d3862e026a24bc5f312a50ebe079848a85df) (ReplayFast.packedGroup 6 0x8d21f7c09301ae23f43dc83ee893b024c06b87b911f90fbe04980d711fa0fbc24bc04b14c90fbe0498a5d0a3e035c47e816b016a055c0248a3f072e1ce427f81db105e20ec41e832b0fba0ef4096432b865626420edc7390f3905ae1dd86bf0d8a550c52e40d781ae024c05a81db14ca067c1d78739072e012451f816b0a6620c49b5939513610cae2ff85fb144e104c53641db816a024c06b83ef03b61cdc19543ef87761afc36284f714b9076e04980d703b6104451341db8126035c0ed832b883a29b211ac5eb12c5076e04980d703b6107c46141db8a4602d404980d702ae0e5c2fc8841101202544109431149d05ae0ab83af07720eec283850d14ba2994a5584f7082210740c287170d7e289c53684b90a4617e439b8a4f2b1e210206bc149072e02d402483b907761b0c39780d706561424288841f083a28bc19f88ab146e52ac27b8411030a061c38b8a1703b61b2425c85231082579c51540d786be02d439786c3012601241d780d7067e4694371823510e1035e02485650aa6024c33286c3016a1cbc1af864b0dc621c442f8149063a0eec1f79293071a0e9409683af02d6154c00983bb02520c4c34a869701ae376c0ee94050cea168c6e6849c87df01240a48530812730c40248093083e10741f78447915628dc22382b312710fbe04983ef092e1074119c5071e6e01242b285530cd608ca24bc497012602d4024841d1e6e137402588e711ee23ac2d483c1126913764108092892f024c24b84110947012c471449787de024c05a8049075e0ee41dd8497142e141c20e8a231e6e16a46458f65257a048460d44978822024a22fc42914350cfe05a804907720eec19f43ef816a179c52b8049145e024c2088f37143e16a449a83c11042290a049c5e7016a01241d783b9077624540498a3714c2295c7e984ff14923c1c297883310be0fbc096809b1312251c189892c87df0ebc9b2834f0be6256a049c9150092024c5178a53075e0fbc478819f0a1a4f7c418936b272a268a1f7c45f0552125a049c6c50126147c48a80b5009228cc45d816d8ca2269207dc4292d2d024e48a80b500920ebc04980fb082a05b42fc85fb142e25d47e984ff025a1f34a0188330c2e2bca0b6c915016a01241dc83bb07de05b419fc6730cea0cfa0b6c6c50a3e0e5c1d7883d194220bc473913b02da0e1404d43ef922a1b1428f8397075e13fc297882f107a19c405a8049075e0ee41dd8f37187a16a449240fb8d8a147c1cb80b5009222ac7e984ff0eee19d407d883d105e137207dc5f90bf622a454a8894812704cc362851f072e02d402483af034630a441780930ce6369c07d4093875e30a4417851f016a01241dc83bb012628ac78389c10cea03ee41e85f90bf6213450b40938a3e13fc44283af185220ec41781a307720eec1f7869b107a19c425c80fb0f0e024c04a84a28d3717e42fd84a38f9a2a5425f43ef875e30a44178675107a17ec1f782b302590fbe33a81a30b5243443288966816b1eb44c680b514c614743e1882f0946245453483ef10861a6c41e867100920ebc1dc83bb05261e323d6c4a314d204b415480b514c614743e1882f0946245453483ef10861a6c41e867100920ebc1dc83bb0f191a6e44e812d0d3629643608a71094629a42b285530ac2156c15485f30f5922762518a69131a227414e809a913b263434d8a590d8a27c43608a71094629a41bc829f271622fa421c395073604b44c647c3816a298c0248a390d36296427f84a3122a1e761d7852e8d371a6c3dc88f88d3702d45318c3114e20eeca2a89f1094624541d7869a8f1b30f4044469b833e0d7c6b944a3816a298c2518c3114e2012451c850b0aca154c33283bb075e0ee427b894b1855128e2098a25094604b44c685ff073629642f38a710d8202d45318733009228e427f83af0aca154c3328c2b0a3a0ee41dd852f187a227441744a38bce29c405a8a63009228e452c84ff075e17ac251895e8a63008c00980f889471ccc1b4940327ae532a0f8c1a702b902d620e8049147215942a98f3703e2199453880b514b21ee447c851104670ebc1dc83bb191a30ac6138121218a1e341f483dd126907c66188a59016b1044512804914720ee41dd882114960f0421492c90a0e012c47c4049809225cc6188a59075e1f2453180b5025a026c4c6819903e222fc714938d12be211447c89f1033e04c4281836d0d8a08cc9af853083e302d404d8313009202d4096898d052e24c205ac5610aa61594024855b03e21eb41d789730f92298c3a0913b106620640d2879d1496128c05a8931055e17a453440b5875e02d44c6810b0f8624f451240b5952a0c3405a44a38ac2154c2b280490ab607c43d688bf114a17ac53441f1875e01244b987c914c61d0489d883310321e74525825305420a3c0478931131a07c415388be83e324f40508eb3016b2894a3389d0809302d4024879d12e60c3449089d3055e0a8452485e9129d02d602481f1016a1e744b989c30cea1a6c2518071124216bc1f6897d1e6604b2251c97300921e744e184a30d3722bc44285e71491128e3ce80490cea25cc6188a4303e202d41dc842114923cdc2d48c8b0a0623ac799845e86530ebc34a86970cea19820f8c7c912e502d6024879d148901264b981f1016a1f242b285530ac2156c02485e90d35012612989730f92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2484494809b0dfa05ac48b4233a802241420d89170bfe007c1d783bb1f0e5b2449041db8aa6004c35d816d83ba41820b5ca95083614fa0abc311003d04ce11285bc80c7007c1d7801b0026108c03140d7881e109205ac2a10bd62242049c4d3003d018e03984e30055012638c86f6805b0fa492540238e6614ca00fc01f005a05ac01180b500c6179c48a8a6111be16a430d80b502d620fc0248a33075e212c42f816d0d21018e01185e71e6e018c0b5804907720eec0998c3c80c7008c2f3809300920ebc1dc80890cae489406b826100c628da099c0230be604cc618815709e221120abc3b9077601240b584e51e0e1c3c01185e7016a1ce436683af013644ec419883b10be1f7419486470dee0d2c1de4133882a05ac04989eb11b6276c0cf809302d627ac01180b50bce27bc2fc9550805b007c0b58023012602d402483af27ca10549db842113be27ac4f389ef13b6245427f8d7f0b5217e4a4e401f82d601241d783b9077600b400f808909ca3c1c01180930be6055c4a1401f84a608cc0b58023003e15842128a950266125a016c1db1112008c01688890046179c41a42338bce008a0edc0230bce008c618816b0092109454a81db04660c7a0edc0931302105c14f8a5682d720840b581db004630c405a80490776104420e8a170946287c5118f370a0e16a497741db82d6008c61880490822285c22f8a1e82d7008c618804902d6107c20e939b1e6e012c22380b50b5201245f6416b8046024c05a804902d60f04515832b13c617cc20f841d129e22bc74a8f37149223ac2d485070106449a0b5c3bb07724b240118c31016a012420e804b1e6e4b2c2d48a3714ae141c47b4023812602d41dc83bb05d608dc0b5802313ea2994a2a8a5d03b6293c214841d14da3cdc2d483c12595076e011816b10422992011c2eb01260b44288849d0046076c16882eb0a22012c47842d18046076c17580b50c9615942a980490cca0cfc4108394804702d411b85230e5e1b041d785650aa6012433282eb0c96076c282902f196621ac19f92e507fa20f433a802325ee0b441f741db85d602d4325872f02d608dc29185650aa60124332809307720eec4f58919107e5154529850519664b5c435890107fa076a24ec3bb28aa1ee446d4417877622cca2a88a087df02d41dd841d1e6e19846674395846e024c1e0832b877620b2011c32b05d602d432582eb0aca154c02486650046004c1dd804b01f24f5219fc3b925ad0cae17580b50c961cbc0b58093075e0eec4f5883f28aa294c360832a85a30b444e9836506d6012c46942d187720eec783804909c905ae1ca83af016a0bac19f850b02d620c442a82d10e7226f436f4395875e02d4175833f0a1605ac41d87dd1066217c16880930aca008c1dd89cd01360e5416683ef136a51544e3881b082e235a1f7c6752af50e561d780b505d60cfc28589d702d50cfe16882eb012602d41d783bb13ea515452e84ff02d620cc42f8794846f0bac05a82370c9612745134237867e0e5454a8237130a105420988b7053e298211bc395067e0bac2b285530092199405a83af093a142c0b5883310be104c1f78f37046e4aea24eca951322105420988c3053e29b224bc09313de25bc14f88a087df02d402483af07720eec61e86712af50e5619f82eb012602d41d783bb144e276c510872f28aa142c0b58a1f10622154659433f85d615942a980490cca024c05a83bb083a10445118f37144e276c2d4864b28aa333c50f42eb80920bac50b8a95082a104c18fc97911560a7c51b42eb85d6012420e841f146e22ac159829f0c5d0bae02482eb147e0eec04989df28aa28bc360851f016a1cbc19f83af146614040b5882f10761f7441e85ff12f204b44e6899c85d70e541cd862e85a301248d241db87764ab496d846725c905ae39c852e82af159401182cd278904ce126949681af0aa414982ab025a026c44a879312dd024e049804b0265024e0ab80b50092035c473864b0aca154c0498665063a008c00983bb01f2234c1ac85a525260c241c6413382ae035c049831d016a012409988f311ce0bac04d88d306121692099c15700921ee40998a3314a614140b541338f72055c05a804903b628bc280813313821e2c4ce41db8f7202d40ab872f0d8615942a980490126199418e83af0046007c2b0864b0a160bac099812d05a2094493b9257063e1b8c0ed887286571b8c438885f2af50bae36181a5159108d61a9936482d7055c05a813313921e2c4d240fb81f6198c37d4133816a055c39786c3072e01241d783b907763c1c4118133067e28cc0b58a1703b61f6c42085ff12f204b41a983bc83b720dc297416b875e2a5420a841312f222ac51b8c290bf64e4a099c3b907763c1c41180b502ae1cbc36185650aa601240498665072e192c0998a45107e294c37d84290fea4b74966884107fa237c510841314c104ce0ab80b50c960ee41dd8f0705d61cbc361816b148604cc0ed835d15ee1b8c0d2886b025a1f1ca3084be83b701241d784e5011105ae4118157016a3f4c0b58359134505ae7e986730c961cbc3618af70dc6068c0d2886b116604b4a928415130217fc50f41578126035c47e849707de024c06b88fd02d602d40ab8049147e0e5c28e8739093a297427f81db105e20f411a8a27152a0caa11ac5ff0bf22644536812d069e) (ReplayFast.packedGroup 6 0x106c2f585670aaa0c5c18481ef0cce078c499892f120e193400c811f0655078e2aa85670cce071c0e0842303c6047c53793dd14d5078e00881c70382070c08f8ac525a2193478b81e3139d108e0088299134d106e7d3801083c7078c8ca44178022159c0e381c10aaa070c4b0831712ba199c49d83090c9a24fc0f19207241a0b4c8d143fd8aaa15742de4019838e07141ac8371121e27ec46240118022070c0e2949f00310fbe1f783fd12820db446c43fd86aa0d5c46443ef9276264c1ad88d08773041483840218382070c83040198022008400c83b908490eee1898a048773070c0e29366875f132cb3e4395996a0e221bec8a3113e0d44443433f86a62502194c32911920d444a04329869e0d9c46c41d383a6434a173c94514220d744ea41eb92b228241a789ec81f72fcc81f903c804302b430881ea8033012c00896092a3e070ca5381c526ce0a0c048817f0e3e2d34173818d030e1c6438885670042006429e84fd0976114c19480fb114e22e444d85c7115903ee008951f0e2207140e1828302fe0064a538719030e4e7c29e84bb09fa024438f8b4d05ce071c1a485f701f6148419f819b06fa26ec50a89d9143a0e6433b80fd025e141c36284a126f50df62b3802108a6502c4e289bf0a0e49fa19fc8e12816235207dc0112a3e070ca5381c526ce0a0c048817f0e3e2d3417387110e32061c00c818d0a7a159c01084fd08a60ca425d81c7069217dc50c8a2911d2291c520850701f617cc155894c81f70cfc1be88d511b223bc47280fb11f50df61be89e5136627744f689f3073219dc398967e86fb07042aa8563038a17d4137834b06fa272c52a8a6b01f628d21bec19b06fa28f452d85c3135d0df609783970336148c36187311cba21cc435880902f220f424f8e1c81f719dc07d433f945229344f088e9148e2904360835f0e6204bc0cd8d05133d0ca638f96e485cf1c44a1140df845a16f2008c0df126e00444b882a70552224c2108986841707040e2815503cb439412c91a682ab095413090fa81bf17ac06f4145a53a474416d925e81c3071c0e2837d27dd037e2f98011131e03844668965028a25fc03180de828b00444b8819d028a1f5442a87db0fea1e0c3eb87c106d604c428486c103ca4ec40aa84f313160b7421383111f0e25a4a51897a81c3082c3ea8855131e2594070896d0d8600444b88353130e1cfc15789030dc2193418c898a8417263c008897101c225b41a983bd0096260a0f2c5090b910516008952712e103860e381c506f618aa06fc38d25f90046008830912d1004618b898b0362038406f801112da071c0e081c30626259448182b90f16263c0a289871d8a24dc0e582e70422464a0a2c01112da262c3c5898f0572240c07080df038e18542d581ef05ce49840e58383126d037e06f80e1802225b44b2835706b203844c740df92ca037c0a2898e81bf037c070d38d1199037e06f8329131e25940d88317002225b40e381c103860c24189896912060ae407081cb126e0e0c7628f1703de047c6e840e1838e07040e1912f2326047c107906481bf0c5c4c58329131e25943278649002225b444181c70382070c0e280dd01be0b9407082dd23722a348c9838306120c4c49b896903ca240a0bdc34102f6341c1a14011838e07144fd88cd0ace15544b2801127de263c1b8832904160cac18b86668657071c0e08ef323a9082e4c78329119a25941b88567038215540e1811f062e0c4c3338903241a475410590a2865305144b2401186ea24dc1bc898f12ca071c0e289fb119a159c01081c10aaa004419489770cda03e4071865322950ca6194962f13050ca61bc898f06520516326814486530de44c781c7038a27ec466806312fe1b041a5877f099e051618b898a80c70514031431f8aaa159c33642eb862e19a2168c13907160592161c6e90df21b9a150c2c3069108de39c951a8467165411293c683b71a7c355872a82db187c3138d66806b083401a416b8e3e1c4435e41698cf61682087d14310f6043c0b4415782fe061c0af412d80261b4436a85b0816b11cc22e92b0813711bc23684592569024e28385110a1a38c2044c35f1a95018e0e381c50dae0d2202ac86900a900ae015836506c62eca015cd5b06d62dca00fcb1118422bec54c401b803642541f1928480370f741ed90a08027007c015812d0026006c44c829f12cd00ae015801f8036007c1578092803f004c00f806301360c54484406380360a74009890928ba259a015c01300360acc44c40138026006c00f82a909a5004e1d78089003e138c1d78089003e00ac00984e11465004e094801f0632018c00d86150aa6156c2de89290aa6004c0ee81af003e0eec40f86b3024650146e68dda80c7006c00f868d12ad00ae00d86150056109454a9307012500ae049801b075e575414e836506c60d3401585f3132223f44fa80a1200900ae3108963276e250a00dc01f06320ebc0ab8063005602d40b68c67011204a40ab8063005602d400d855b0406154c2de816a816b076c05a809283b7007c00d855b04060ebc1dd841b280205b404d829512d625d42118985034a1d0429b883310323e1ca33897c82db0c5c00f402b8026006c058807300c6055c2ad8203075e00ac0ed801e82d7004c0b640638036055c2ad8203125a2434119888d003e0eec7c38063062e)) (q (ReplayFast.packedGroup 6 0xb9e44786150d350a36008829f01c105e6070801102f20a7c0088293111d05e6070861500320dd413a40e18032004434f817905ce0bc407089e906ea0a6c50240e18022006414680e106ea0c4c14b890e81c3068c00c834b13aa018c0708a01104a2842178c2e707360044178829b12890e6e173869f00220e6c148895487370b9c0bc801107360a444a0806312a10e6e0d1801906960bc44a08379104a2582178c29100210b9e0bc82f10d3e00641a58887116a227c0cf806311620e6c44782e706f22094460439b80c622c4281801906960dd473188a282f30bc434f801107360a5c14d841b02f20eec493441b91ba0c4c462417980220e6c14b81790d56106c2f485ff2c4e0c4c49945ffa89a26ba20dc01107360a6c0bc86ab0bd21efc508439b82f20bc4355869f110e22d42f488972c4e23020bcc41b02f2223c18982e682f30044148829b02f10bc634f801900221b0417382f105361a544fb8945140a148c2ff837b070e275450889970d861ccc1cd89b70f160c64506439b80220e6c0e381c31ed60c3c4fe8a0d098a19cc9c98f6c85e30b9c00c8011038e070c45a88a3111e0a541bd83871116227c46088970d860bc444d8f6b061e22b445e86c78c9a281a178c0190696004415c82f107791b0600c83810626106a355c019002222e435588f504ea0a441c089588d571a7c52f88b90032004413a829112b20e0c1ba8a6b134e589c4f6469f8022107445c869f14d609d414b86ab12560c5418389ed14ce272c3c589a68d57006400883750d551a7e20e88b900221a7c355c29112b11a7e20e869b80320e0c13a4695802209c414b91f88d230f6488d468186325682331c581152d19862bd85f48cb7016478046598a125212026c04d02bd195e2d2815e8c9f07849e18595295d19268ea82dd237102ae05580248c5f04c49f896452c950cde19b838c8c57339c69e8d270fb235022cbc3e9222904ce2ca81328933165c24c4445888a18e406d4013802636ca310c0130cb1186600991568bef004ca5645ef8026196a2e4c0132aa5171e0098680827f004c09f41cd802607322e1c0132b4d16c60098c968b4b004c43a458f8026320a2b5c013163515960098d688ac7004c7114561802621ba2adc0132931154e00995148a97004ca8c42438026090a2a3c01328dd14fe00994d68a67004c9d6404d80260132298c013281d13ce009888089e3004c43344e380264e020b3c01302cd137600986c689a7004c98d40258026009225fc0130ad512b61b5964b28c60b0a251c1890ed90a3e0cf828e816b11bc05a44a188c21da224fc7350c31127633a969c874b0e942a5449786962b1222fc3b31df511763938762888f00e42a344178afa163a1ffc4c30fb10a8609e82a087df00e41ff437d8e8244ea1a6d39916c10cfe0188e4c865315d47a942bd8af20af2190c67909590bb600982710022502215fc35f0bdd0a3e3998d7284ef071c5c9420b84a625220f5c637057d04be1a69254803300642f392fd03d604bc4ac41eb83d6082a13ac01104ea0a6c14f8a0884eb37fc00841eba5fa07ac13a812f825e0064008938d053a251213ac011052607ae97e8275038e071400c93ef04ee4e2c0f54277884209d613a828f04ee0d3c1a685eb127509de13b828f04ea17ac4a28355132d0a3e0e381c500324fbc44f828f051a2752147c275291e04ba13ac12f00324e3413a427780324e34097427584ea00441388277069a37da13bc275038e071400c93ef00220a6c44f4275838e071400c93ef13aa265c1aa8446825f04bc13a92fd04162322097c1c7038a00649f7827511b204bc3a383ef11a20d344ff88dc84eb4bf413b81c7038a00649f78275051e223c1be820a851f107c0974277825e4e3c13b428d8536004213bc01105364bf40e381c500324fbc4ea8417128909d69c7812fa5fa04bc13a825704aa127213ac011025e09d40e381c500324fbc4a089550a3a09dc447938b128a3eac194874108be0c841868319127e24ec3e2895c84ef0044058829b1f4e05e61898944825f0064a40828d051e0064008812f12aa28142f4829d14bd04be97e828f067e14740e381c500324fbc008839b038625144648329034a1d0409791ff245609dc17681790fb60e9a176c2ed061a24fa19fc28f038e071400c93ef25fa2502147c1c7038a00649f7828f08ba0cfc4ea445d838e071400c93ef0022125c148889e851f006422e938b0032004414782930bce282224bd38b003111760088417110e0a7c47a85e70031105e1ad820a867f0a3c00842e780220a3c14888a280330064105833e8033105c19f82530032071c0e2836906e60b9c31588dc882f0cfc0088019051e284219fc019038e071422e92fd12c2105c19f836b068204e44644417882e4bf418c85670aaa24ec333849f092d127600881c10386071424e44978022070c0e28496893f117c00881c10386071416d849da34e09cc8ca4497a41a09cc91f445f8022071c0e181c5245609cc901445d8032111e97e8944867f0cfc4a24423888e108c504801104e2389a223c01104e2244a211c2950021105e00c828da5fa3eac0084019a5fa0c4c00c841711fd00661958313003226b497e801112560a344ac432b8526004200cc313083600640f185eb0382070c18b81ef20c1078e20d85eb0022222c14f892a8033) (q (ReplayFast.packedGroup 6 0x140c6c14385870a13040c881830b150e16275842f098202641d383850f1213be1e18fe289d7130404394af0132084418c83bc885f0e9c0f485250a4e10ba260c0870afa1ac43358559054a179c64343bd874e07a42928527077911660f088130426393a1decb39186a140c61943a7874e118422c84651dc2048c7e243a7810e56747df847b08da3bc480781211cd60e9c17ac3e901310a960f482a509822cea152c5250a4e024c15284ff0a0a2f12152c5270a4a024c5e0850b1779021e1528086855313fc2828507178a179c5e142a5854a0bd4acd82a908fa0ef2154cf0508f63f62152c46308c23f62043c1e90a4a149c2608b3b0be6179c04384eb175e2d441549333054a0c4c59c44eb83d2130459d85e70be6149429384eb0a0632fc70382a926660a941898c3289d71494294852b1bd637f41e081e909822cec38d87130dee14942f38e0d0be633042938e0509de12f4274834b09d60264154933306f236842ff852b0a4a37ac2fc851b062a0c1c7078d830e6e1f122ffc52519824cc461a81cb0d023c82275c1e909822cec29285e71c1a17cc66080c303c21c940ca852505260a24687408783d213040438b3a898307a42928527098256245d644c18a4a149c28785091c09021e804871b0e261bdc04385290a4a37f42958deb03d22eb4755814f07820024adb8fdc810f179c29485270a56021c281819f1bf637a470385f91d56053c26180090b46599a043c5e70be607a4292852716a22ebc7558fb9065200cc3f487730556021c275837905524cca25ec1e90a4a149c6ab8d550a062dca0f4c183031607a40af44298aea485cb3543bd9e0a11e477043858a4a14a426782b9898e37f20f4c62f057215ec1c283bd123612f40f482530d56065429281830a5610a426085d902421d721c2c57b070a13042bd81950306155c2ec852d01bf037c05d452d8a4a14ac21244c183d2094c31285f4870b19dc1c2837f03d2094c355959b0a4e179c2608dc10552381a260c2530e4a06540c18cc3017604cc7d0869f04c2095474944299d6e098479242b9857214946ab8525057219dc2608dc306ee36842148e110a5214946fe85271c0a3d841848d828983149415c81e9055238341538421161d10a629282b90cee07a41c28dc30bce0aa470642b9ab3619dc06e82b9077a002475884630dea3b221dec677077a1164231846108523f6435793ec88531bd481343bdab3619dc1d3900f08de1bd480c43a7ab360ef49f642b9ab36037415c83a6877b1abc17ad01908f23efa15cc5270a4a14146b186532b3603741de869b01ba048c75b85ff204d07a60f481830316057a0f4c2f503d219dc06e959b05720e1c2148eb1001214942948ccb0982336435886bb203211bc80744c1898214b215cd59b01ba07a415c850505ea0e9e1d38eb1001214b429485251c4a13042378e370d62406215cc2f503d219dc29281830316149c66894c5070e057c29385251ac638c4329959b01ba0ef415c869b88b23ac480c85ff8d62002215cc5270a4a358c6d58311024652f46c582b91f150ef629285290a4e4bfc3348123204d0bd60f486770a4e142c27f83bd05ea17fc66a83811bb117fe1c3838519510ef629485271c3e0e1c66442f583d212f4b81867683d319dc29285290306149c0f48e05197e37eca628381070e367c6aa8dc11c160694a908d810d8e0c4470441e98cee0d2c2928183031607a436485ff198e53141c0815f1b4637242948e031ab61d0436281a505ea36140c88721077a1f4c3e39363056e0c1418886c1098a385a2ffc1830316057c33b838706960e14652852503d21b241bf8c9901ba14a465e8c770e821b140d282f519120ef43eb87d310be1f1c9b18311061a33142ff84c518860b6c34d46c999820e1c70841e98cee0d2c29285290306062c2808cc11bfa53141c0815f1b42355c6e180dd1ec2360c0f485290a564f3cacd86c91fc213a47ee46c98a5214946fe852b078237aa0f4c1910a4a1c8418282b726c61f2c3dd81e90622383a360c2f91fca2b940918f2509421ac433446778306062c0b144298a4a14a42938ccb19a210a466043a78a4a14a42938e251c6210a470842f58cee0ae417a83a68d57521c2bf8fe48d3f3c7c2748f2089431284813469b9e4a048c76746959ff613a480746818a52149cacd8aeb089a1e8a2ffc18303164cc42ff462f8306062c2ffcfe502bd02be27480ae89430b6c7c544379e4a3f147c5900f09423fea20dcf8b05b23c921e2c491078a12221ddc56f0ae63cc21cdc4cb27bd0cae1cf85250e8e1b3424c42f18cee5a5a173c5d90bc612fa148c07f024a4d2213ac0c108d210da0f1c57d0d62364a0bccb770a12358a070c1790022038414b889682f3078c008817905360384189899682f3225c070c0e1082605e413a88b905ce22f4178888b03de0a42178c27511720b9c45e8179038e07040e182f1045e047c6b242f185ce16ea148c1c70382070c2d58d3920c109d6148801104ea0a7c18489ca85230b9c00c801104ea0a7c1488a6712b20e0c1ba8a6b0f1627b2173c31704e905e600c856726ae05e400882e711160a5418b88a282f305e417383170d290b9e34081c103861ac4117428d8a1218ba0bcc0190ace4d5a070c0e10c2a05e4146889f06560b9c46082750022225c184889b0f1622f418a82991115) (ReplayFast.packedGroup 6 0x18942c4c57b28f50b0e32585110585161626a947e80af015c02981968aff036432194dc8ad715ac2bf918508f245aa2bfc46108c645ca2b5caf1231d14b6199807f087114ae03f819689e315ec27883268a531214aac42f58cca149c319863505e9149eabe8664800f001c32d4499800e1262148c00705210136003804c82db001c0b641db800e076a292c0072379046e003811a8a37001c90a4519800e2a421dac007076913be003903289db001cab4443f800e10fa24ac007092913ae0038ec289c7001c7384177800e05da262c0070ad5130e003863a8983001c6b344bd800e453a250c007285511660039478886f001c2f24431800e3a32216c0071dcd10a60038f848837001c8164405800e52421e3c00729d1034e00380d2878b001c9f343c3800e4f0a1dec00710fd0eee003937c876f001c27143a7800e1a7217ac00726810bc60039360854b001c997420d800e4caa0f4c0072651032600380c883c7001c3954197800e065a0e8c0070cb60f4a0e4c5d104d6510c12541b986d6398a0cac5590aa216f20c8c4c31c0104c609885a6830713140cc41798d7604aa061ca9b263d02f61899640813315c4771408785120152021c01d049d001e00383b6806b1fac4068852801305e4287850116e9001e00381e10012010c06180990446165401a81b903a1010e0048191023e010c05e80988087001c01a80090322047c021808709122bac0c181e30941060e0038035001206543468191023e010c0e4818303c70f841ec8e608373021c2a883c4832b001c11180350012021c42b83c48323021c0038009032a064404c4195892215f43588d32832300243c4418b8b2a16f205ec3df0859010e02180bd031500d60f087290e361c4c01a418b8012021c78a849115ca3f9205ec087000e0784004804309220f142a89555080a0f6479240438086001c0f081c30e521c6c389864f295e18dc2be86b1044612fc2ec93da8087002400381e1010e1ca438d8713091200d632794af0afa1ac4a7540098252001c0f08009013216240614009800e1aec111859527f1001e00481290316001c00483c31e323c941ec8f148013001c0c58e4f1e2a0bd478a8e4f1c760f7478c4007806a026471d80070d6214942948009017a0f9c1ec8e6500863d0205ece3b1e7e3ecc292852907c23984021c22d04121802004c0350132010c0f48007006a02640c5808708ae3d347e285792cd600e43f087e90fca1fac3cc882b017a122c21b869503c6361c1048f390db600249878f6f0a320cb41b68fa2817b15e4043845715d6202c7c58ef705b20642021c03501323fec71d81291f723f741ee8e68806b0bc42b98007017a08340c5808708ae149429485270a560a9424086b3025200d40218fbf032a3984060863907c63d3c7d982df079e0f447cb854d002e3ee433395af059a13a41868c45184a56a462440438ae602f410683c7010e115c294852b07b659ac1f487e11cca395c3cd83d10c72010c00b81b8854b03742b9808708ae122c1528aeb00120f9420d42f18b46001c04387a9090e1e2415283e907ca13bc73642a58f1214a42958fc51f660facac88e60832b3c5401a8f7a81bf174437a826b0be9001e00382a505e215ec0438123078a156406f4183810e0f143148457204e3f142148f2481bf06540c1842101bd0bc62968625000d0a8e5928c510546336a152c007010e12440f4c1950a4a060c29581290c4a1d720c8c209001359aca358756800f062c04c83bb0ef6021c0c88211000e3c54744800901ba213c2478aeb1e15001e0f480071d4107a604c808708ae59ac3f487990a921d7a003c2610132021c22b80090062053c2a482e50f2e35dc3b88006832302641dd8f311fb2021c22b966b0fd21e642a48ec8831706540c181e90452089c04c8191054a02ec0c583e91fb1062e04c87651fca021c2478aeb0316060c0af875f029e0fa47bd80b305ba29e2152cfe5010e123c57587651cfa398472b884f1c8d06460f482290eca3f9404c82270322060c0ca80bb010e115c1528e611c8e0e143f087eb101a0e9c24082f0874f39841f28e6c85e3021c22b8e6b0182214c73442a58316060c0af83e90a4a149c750814f01662a2454085011505064637a819103d2089c0c182291fca04ac0f4871303060eb40c582291fca05843b28099044e1c6c359830d054a0d141788ce51cb60fa47cb42f18b0a070404387250a521c84295865d0be6177498f84bf00160f442d042a58b0a10c431c82cd001e17cc98f41e9810e064429487210a4e07a41528fe505e216140ee944b001e1dbc1de86b3060a17cc21842f1810e07a43908191054a3f941d38305077a0bc2217c5a90b5a2d0a1dec4e106350e9e04385290a4e566424743858ae200dc1d842f1854a3f94248808683d307a4152cae50afe021c294852703ba003c3b786bb0c4a17020f4cfe5010e14a429381e909221dbc2c2952c83d3512c09481950a4a14ac2f593590849021e1528087077a16140f485f303b107a604384c1295e07843908191070a1acc1de858529be0c1427583a7097a10bc25d864703d21c940ca85250a52149c295831326660a2439d95ab10c6219440e87dd05ee2eb45d48b9f17562d9c0d280fd05e213b481043bd870a021c09484c1295e078404c8459045e0ef2275c3a703d214942938b811b02)))) (q (q (ReplayFast.packedGroup 6 0x3e840c3817f0b3252342df80e9054e10743139443078a0b9c278830d059a0d1438b85a102aa0f42278d05b09e2412a0aac18d02fe094c2c1931f001656541138229063204ac33284a509aa055440a8597256516fe3a285bf0835159604c82530b064c7c0058227043a08a413182570ef6529c3058f092cb609fc2b2477b8132094c2c1931f001e087426994a707460a24142818702fe16547d086cd23de10947a385390eef1d5c0f144d39f2602843058564895f0e8c269862e80b301642574665881618241e8849909aa1bac33247699d3209647af4765a20e096491b475da21a096491e473fa212096491c472b8e564a141ef927a8e570f641f2928a8e53001472c83e91f5100b68408729005a420a394c3db07ba421a278cb97228e2e7200dc01b09e249ea2cbd4350b2d18a68918ce122251886a0b93d08b7f1d5c8f74323864648ea2d9d07f04b2410a2ccc18702fe56540ae45958b0603120f2c54d040503a60f280e8895311e494f4417876e17d2191c259221509d600b85c282ab05541b48367176507961b4914c82ab37241b98b9081d329fc1b98b068133026421085b3013202840aa81e50ba20064129856504be1cac13a90e701d20fa481e40e982aa094c0f285d104ea439c00c85b3013202842b2825f0e560e8c05c83e507b60c8c874805f0b3212a4074819684eb094c0aa81e50ba200642d980990142159412f872b04c6105c13a456580323fa414487110e32023c30786210ded105e0aa8263238e026405c85b3014207941d1801904a60f6c39491c9032e017c074c07f0aca10e2057c0510b6a197a04cc15503ca17442d983a30032094c04c8263015e15ec31285f521ce097ca5384250e8e03a487783e707b240f4a8890e881d315ec2e886250bea03a47d086cd08520a92074c719082e1bda057c09904c60554879876902aa026413190f30b66439c1f283db064643a42cc90eb0242129486a90ed08d20304074838521e20db41b780ae81d300dc1c280e921e102660aa81e50ba216cc00c82530132529c8ca85950af618942fa84250eca1d1c8e391d1040e16fc8e4859309ba3f7c35886f68b7f05542bd81e50ba2094c2fa90e50b660e8c13883d92afe0c8c3cf87e70652475435786eb02ed16560aa827502aa474c8e383db239201442d98099294e0f440aa91cb23a643942b883e5064604842529131239a03042348ee30fc200d48e8409982aa07942d9801904a60264312825f8af6174412f409982aa474c04c91c907b6471a04cc15523a6167ca3e8493013209d639f91c6813305548e3815503ca174400c8595097e18a41f2832302423d6489891cd01324fec13a459582aa16048ea91c707ca0c8c0908f592262473489b8feb268513c694583e9212d08ce0d387ec82ab0554312875c844b16541198225062216fa12fc7770be905562d984f1014205542e8801904a6097c2bd85f50eee0a24a2d8db08eef0e8c13e85950ed9097e12f8261221a16cc27880a128b6098412f877720860fa4883477784c2097c02f910907b6441a3b6c5b9076f163c1db472789a60ed2278c1550ba2098412f85b304a613c43ae857b0bea1d94883857b04c2097c116904307ba0f9c884876d0e4d1d966d888770e923eba278c15504c2097c2d983a304a609f43b2910d0af613c42ca83bb0b711d96130825f220e16cc3b281f703e6098412f83e9145a410a3b2c26104be0f6c1f4910900be410a3b1c6f10981055612f81548eaf0bf436245b38b6618943b145b38ec616cc2bd876503ca094c3ab938b01891d963b282630ec657c411682532c8216cc0f2903d29c6005420a93bb1a391db62c993b88ecb16cc3b195f1045a419c129964103ca538c00a8415238e4eec1ee91c883cb079412b826321c11d8e2d9872b0ec61d941318769a07a0fa487347658b66419c1f491c68ec716cc129876304ae098c8708e8505211d8e2d982531e1a439412c91a70523538c03e82908e57474c13190f28b6716cc3ae82530af61cac0da89ad27160eb46a986b70b711cae2d9875d04c2097c129815529c60054395822d2086105488393bb07ba44223afc413079d16ce3ae85b30af6097c0aa86250eaf094c2e8824b29c60074a848757018916ce3ae825f04a62a94b20822302aa1874a7185d11f4201fc2d9475d84be0984883910d07d20f9482181290e4d1d5e18a8307011e0e743a486c50ecd1cfe83383e923a51ca61ed83e523921ca41914731a20e410c1f4910c8e571894af847298b3e57f2311c3c3040916ce00c85b30af6188c1e284be8e4f59ec5e447258b4a065a390d5bb18f91c6e37784288e2752e4af146fd850a590237dc5c909ed1be66dc84c715f9192657386491a951ba614b82ad19cd1b9e38e84fc8dbf00c4ab8468d8d1a066236ac31700a91b262f580548d8b101416646c1980e300c5fe8c090dfa2a3a355c5c909f91a7e26184548d3b1b2c0a3469bacda52ea096c39f025a078a34acc81169231cc6eb8c7a8d1b133c2638d5c8d0344e417282d924e900a60148f4a895f12bc6b74677a13a0f74944465d9812301464d8bfc8cb7069c0328553032e02742a3815e8c9f0e8408181968c930acc1538d710bd63202321cf9d068518ee053809d084918be0d780a1032d18066d68649226117fe26a8f8c8bcb091c0a09477264d169e13d81968b17) (q (ReplayFast.packedGroup 6 0x1a0c2ce8202820f01342f3804504a614b406f83a32672028408381a902364db2083c0df009a179c129933901420114296827100220e2412381af095e01ac05d404d809a094c022852d074606c4083837702be10e408880a5032d041e0ba804d03620c2418b8413008a178c3a880df04a6076420e81070a5a0e8c1c88335288610c47f480a90eba082c8308fb515a204a413082ee841701141a5820b04f20a8c1558c49189e4d3c5a142ab8e5e0aac59f865918890aae42381a3104a2cf2151ca9d14e6211c5504279951e0664360866509aa1972105c0450696094c5a282a31546312c62b8083099e28ea0bac04d04a6011429680df0746354c0628281036205d41bb84391f42029417f819682eb037c08382790416094c02683170c8a19340d880c50b020a042ca80450a5a0e8c1c887ab066a0c240ba82ab039647f410883ab0862468a0bac253062e1914022834b2c5e1d4c0ba81e305861334338895285571934022834b05561e4c28784cf1b6d041e210825301423fa4022852d074601340da819701be354c17f404d8ba20114129838b066a037c2968393048e01342f181070c0e0cb4138801107461e6c0f1868306351e6e0d3870f0636193c081827b0609041e303827100220e8c3a5858f03c5013613880110746354c99c80a103523fa405d8057032e080c083804c8f2b0f0c10142ab953a0aac6264793833e066c54e478da222445c1f190448c075a148d445c3a1d209648d540df8626037a173c2e723ba11f48f042e788f611fc8fd40df85ce037c02282530c0514c623d856a864715ac23f93d485cf037c191936703ee509c0c3860704e200441d182e70e8a32d4202853085cf037c191936703ee509c052860704e200443c6806f0b860b1c173478d81be0c8c9b381f7284e014c052818d02fe09c4008804504a60e4c2a3812b06321e342bf942526ce16d40bf818704e2004420e82e7058e18f4176943318791e3619180df26ce09c4008825303ee190c36882e68f13173c3c3c6d1097d0c8e06f85e706260c8a13ac00b04e91e0e76e8685097d1dfe33a8f768ed31cbc32c42ef8ef60bba191c253008a0e2c1c9832300d2091c13880110a8e011412987688d23584417483e50d0344e434092c323ed1996332877b04c21a4488883df222d1a461f286908ef71dec8eb83df23bd1dee1f283d923c90c8e18983228ef305b49ab432381be179c12980450646565c3b4c52d07261a2e0d3815e86470c4c06f85e7045e09ec0fa804504a60e4c1c5832300821a2a3b2cbb11c1e375c70b432ba1b640ec1f490d881bf0cac022825301be1da42c18a310ec91da610e8315011e0a123b2c59506f210e2393c47f08fa4ada34fc47508ee11c495f40df81be509419582530b064c7c007800b1a920114acb827100220874ae1949f050a13cca97808f2dda3c2419095850dea1094a06872681bf0114129832b0b2a1bcc2c1931f001a46ec06f852d001e002c6a4959707460874a53945d2a5e1d74212940d0e4e123c248958509a2023c34f47278e7e094c66183191fee30dc22786512566376c3938c8c8ebb12641e9473f8e7e45c482e83dd22f11cfe39f83e907b6415a39fd05507c645a2393c3e908ca4ad2343c38907261bcc3628cb48d071a1c34184be8d4f1a8435681e286570c4c195468b84e2004413d82470e4d1996912826109a747d48ed83db23c50cae18c804504a6134c11095c3294e023c7c98289050a16640bf80a90ba20cb408f812906561bcc586432baa5e01141298d530bea0e4c1e98581288a479c340832b23ed134e189831909a5182ea1285b50bfb1dd412a802c89a708bc0fa804504a6517461b952f09a61bd42fe8565220a1f243288cc28bfb54bc1d1804504a614b413d832309da124466184cd0ca244945af44d3aa5e094c61b83a3008a0e2c1c98139288a3ab4269832b198609ec19684cd064613b4ab645bf85d241441f496108b671a2c0f145999f420a122cbc5d1097d1596a12842489e346d412c90f289d31de487782592361117e22f935689a7094c756910506570cac2698b130556384a269c3c5055617f46ac43c59efa2b6a195cfc106562cac1558e38865719447e08d7105562b9a191c27100220e8c088811d098a065c131c3330711095e199819682ab1bbc37981e281331a9c35c81e2812f2ed400d404584a60264a25804504a6026400c8583263e002c006803d248e025c12b87690eca16cc1ee83e70e7e05541914257808a02641298583263e00349238097007a002c00c825704c63a3c82090fd07ba0f9c87f910102ab18942c9939f01d3321c15285cf082d025e022809904a6160c98f800d248e00f404b87650b660fa43ae4097808a02641298583263e0034923803d04ae098c82090fd07d2440a022c09904a6160c98f803d004e002caca80e9074608a410e94a702aa181c9b393351f4205fc2cc948d19d2338c00d83d307a2166c313841d094a510c0f1909b06761cc40229095213e42249ec909909d239045ca96bd1779011604b83e924164a6c947926119e20114a144097a41249f48ac928324b2011403c8465012d055604c821d294e08a41298583263e00f400580e909a6006c78483d3084a0a147d0832b1aa503a6129809904c608a410e822709a6529c1d180190b06565498f800b001e15943039367266a) (ReplayFast.packedGroup 6 0xd941b18b5c827b04f42ad468789761c4a1cac395072519960f081ff07870ecc1e1418398f6060c63c465d998a133c66046439e5a112ca8783ce8b4b0624373456da9f22ce227fc04516e20da45be435b86b62dc2228c451021d13d61a7836716dd13a61668f9e855313a41548093177913a67088e050a0214241548bac87ff510c229436d8eca371a19cc39f032d0b0e27f8bc081930324069848c854f0a9c1618b8306ba2e72183c39f06720c1a178cc0717fa2f9c60483ff18050b0e1a7836917190a9e1b3837306b6366a02ec05d0b4901161b0836d06de2e72005c253008a002c178856d054e542443b84e909ea0c2c6d882c289eb0a9c178856d04a6011400584e910ee1d3ca8483a30af603842e880c50b1e13d2153c643074615b415346438ada002c178804504a659041ce831704ad182e34082e907ce41420c6c18d265a0a22301c07f2b8117f6a6793348bb311f485642f18016011412982f10ada15ec27485d92be20e8c2fe45d98af60e743a786a50a3617642fa45fd98ca17d437985d98dde10a42de44e98af61ec49ed86f323360e7427445c380fe093a2b6c625001513a627487b0841f0854107919e89eb1bbc6d881e289e315ec1de44e98e364e2221fc7390e5e38d2181c69f231d0bc6038842105260a9e18c800b008a094c12b42919dae0ba41ee905084b34124679911884af15ec6438d530de61bbc0bb42558b2612da08bc39f03c60bc43c340598da20d22026d085248a0f74924400b8016016402f804d04a6045c552839d26ee0a4412a420584ae10fa08bc11700b2094c005937700be199208bc1af00b2094c005937700be0134022811704aa538c2968ad7013a065a047c58f0d790166189831900b20c0c12c804d1976133c20e82a680b313d40dd804d008a094c27884e9040a538c296807d0632023c12c800b0c4e078c3328059024a065a27ac129001513c600582531a910ef628d85f4840b17541024307832e0344362425984a6013418180bc84ab0c1c12c83db04a9098628d86d884ab170c12a826121fd0c0e038800a85df179ca82424b8b0205b4336420b8b0239e42fa41c98bda177434140e78982534a005c0e70bce0134177825300162a9418b80e7009a0bbc129800b154a01140e4839d0ef1072e27c86d88393002c02682ef008a3a94b6a81c9220a59b40e583bc8393039c02682ef04a6002c552808f082610742ec804507521d44752839d29c6092c1028303039200541bb81fd0eba418410543bd8c9a57b2181c52d2d9a08140cb830303c5002e189800a84b3180c12a826121f9081619a824a8017039c2f3804d05de0114129839301ce08142c1931f001a3f3c12c838b0272002cacb8f4308261fbc11983d0840b08bc07385e304090c1e278825504c2440a093c1271bf10816073861f0c4e07841d982ef01c2013402282530bb2104c2da825929c6092c00a83350786078c3418204854f5b8c15396a685df108407342938302064c05d41df801e077a073c0e7009a0ef4a8440e781ce06d4a0b80bb082a0274149938d09e90a4e07381b50176027c20a817d073a0134022825305260c1c2fe82ef0ad917f6129944a8adb105407381b501760274a0b84f581ce0e74026804504a63f3c6a981d104b10c1e18380e68527107c20a82530526512c1dec31301cd0a4e07381b50176027c0be839d009a011412983bd03fa418414982ef8e920de421f85fd0dde1d72149c2ef062e01141a58293189a2d046298c55099e067c2878700877b06d405d809f073a094c1178205075615b41e1430180ae07f2149c29317f22cbc5fa915117f50bbe5f382931815039e0268fef077a039c1d0804504a6160c27a931f0dde1bcc005800d29c610543ae825881cf0ef41d0804d1fde57c40228253045e0c3c18080e70716107c20a82ef0b6a0cd42fe43bd809a3fbca0b95f1008a094c1de86430c15196632c931f0016003c61783d28cb315342a88bbf07a5190e2c195971e864c7c3f1800d001e0e24a718cb50d0e2e1c166460b809a57c41de8fef008a094c27ad4172b2e1f8c1c943bd809a08bcaa4877504c205d2073c04504a61bbc37980e685df023c3aa81e285031c5c198830484ef0f0c25e41d7807e09da073c1e107660c04187808f03c5037ea9f817f2d9a155c25e404d81be0134073805f03ae4d9ca1c82ee83af037c073805f009a094c14081d7062e023c14282ef843e04a4332428181be039c0268271002201141299339287a527c38887190502023c1de853305de04a419041d7a87a527c047860f061628b2073c0df04a6013432c80e70e920114a1283a30dde13d415581d70c1e0ea430595c303a217f2305c25301be190a073c65d009a037c02282532672527c073860a8cb3196432ec04d284a4d9c2da8259805a09640ba465981be0134129954b050a190ea25804d0c15072e0e584f1043640f412c906289eb1d2402683a3008a094c377830b011e0a1418081e2895f1a0c0f142ef87160b1432142c3808a094c15187490dde0aae1d18285264e014c3ca41d783b2075c2a682810016080c14242a39aa6552c896427980a6080a13ac01504e9079629f812a82eb1e3482383e91599046e00383d0820f075c0ec800b03c90136022804d0dde1bcc12985d101be17b408383790872005405284f504e200441d181e30512))) (q (ReplayFast.packedGroup 6 0x103616485250596034420696fc917b2e141ac8bb2865705440a9832a9147130c9df47aba13e4a0c1f4929a816b38ac62a409b813602d2254c4a925091d0e6ab8b730a1e17cc6ad409b81361d0c23c88a28e87026c3a192ba821b0434236846f0f5647822b6c56d1869116e22d846d08de4a1a22dd29908f24a021a1d5871a160d0a05acbf7016a4afc22d92f091774a5494e8473250518fe31f850d0a1617cc5be463f96ee14442f98d6c86870d0c1a0863f2cb916ae2d587f491731c5c38f8782916f01b416680ff025522d661c8c35182230ec423878b113e4ecc60b47db962a344c14f8e14828b1f6c0a248b3a0e647f410991a2916341cc16b9064915f2a8c1af8a92915b16042f98cf891571234454d35d092d1f6e3ed91fb05a649da391c723021b22a416b810c915349d416991f68e474a6492e82db239d0ce638b871f0e461e0a15cc339059906460c882b8914f223c452d3190855228e23192ae9143114424b489f975e2d9c14c8b38913b126425f469d96f235c41af8d36878707fc1e186cd03c20ecc0ff81fd06020f0c00a80170d3913aeb01913525520f8c96040438baa0cec02184ea913302a42a3478785362f32376cb070a1e29fa314d0950166441a295c07d0a550816b6682048b4318a42d0904d07ca41122d0c3e707d6445a02ed31502c64c4c02e41db8dda076a24dc5a1179e1e1c5ea40238e66126c01147cd86762262147ca9d14e62a8c1478a928f8738cc81c8a7e8b431f0c6168361181d0c9603e8324822f168408b47c386de0da4600479f966e4fa459745c784aa12fc2e387c28d1b1a343cf87cc8cef19dc940489b8c0e17da0a3c017028d16b62d68cdc9133175436c489787d6429244ac1051f1a12dc1014893885212fa447c611111d224683683e323c5223e056828a828f00540a38056911b056402b47cb81a20b3a161c0930a160b0a015c02b0f9634fa445c2d924b10c0e181869e908b157c422460188ca1802444cdd31b7917ee2fd85f916c9221e5bb8d631a8a0a346b6488585f60cbc0cb47ab85a6499a300cd3f1a62356c6ab8b73074a1b0c28787aa892f125c300426184c20572441c883222a054486c488382a605348b748818de21bac257456b801615aa3ddc4212b5a019c7c947938e461c5435e477b8a9a50622b5c01111fe0a644ac40d181a21eea232c7930ad611f423244d38ef6134a43fc74d0e8e19a243dc67f0d7921deb0882170422579243ac3d90413082490c42e985d21a02411c823264521ce1c0816490e3002c6a648658b02146c37585f482d307ec0b441c98be60724375806703c50ce606a80d106720b2a411c865055e0a64673481dabde208c40e486f84d613ca260d6fd098121b6033943d2b5921a6359820a90cf46dc6ac4815902a3f348e948659a8e0a5467743738dda212a1b3c37306ce352a3e7c0cd0f9d218e4318c0b151e0a7c5f3486390c60a5c1588cee90c72b8c14c8abe90af0e8433f851a904757bc76d847b25f512be1d084ae9043208c41082af2891214e2ab854f0b79213e67f8bee909b01449cf484b8e2e1c3435e482390462e623a1c46125d9110e22186fa8b1f1d0c2c748458aa217d2421d2f5256e0f6c967484182a64b7a217c42f178e16bc5a04825905a209241fc29f17d120de41b829905622b5241bcb29052e349241acb4118aa31341478c1c905b20b414c82b115a520b66918297164d20968118c529047512414a8b689043512414c8b62903b4b0423e92bc903754ac027952901420a1a228c45708a1205640a82df05a6455240ad26105b24592404c1bd264a3ce2360d21304224ae2096c74b0259004e4048012839b00640e644c5834e131227ac4f52da5011602286c089eb0d8427a472788ee1c9a06fc27b01bd17dea8f85f69027002c7cc42439012090a279c80909e50cc63208330887f1cdc21f459584d216520a1c14309f1179605285e48c5f0e8c317480bab2e3d0a223c00b088d14b6135852c9013582407043c383c20f0a1fbc73907ed1fd639b94f489df0e742774399873221b2344c689298511662e6845880cf002c03347ef994a2f641568ab0860711b4181469f8fde1a7c80f47efa56e4aec23e916c860711cc18147d3801e12823e6c7cd0fa60d941b58b768fb70b8416b91c08f3f1e7c1b18371099e37923ecc0190a8e07c23ebd6b721951196232853125691f4e6a28371172d1f365e28ddf06c635b23e5cdc906e22e423e2d09f04364a6a3e1c4c309691eee06a819685730ae470747b98b421e223d8cd451a5606645778b768f5706743d547ada6ba123a3d5c73528e51ea67769161239e0b6492e472fa3ce1a02349c72f0c9a1a4a3d1cc0918a20dc459f4089811234ba097c12f20b11e7e2678ba717351e7626186fa8f3701fc1284793a7aa0c8c9ff856a8edf122c069876e8323132426781908f1b0e9460a451981a614623c3c36517c902e605c80b7032d1e0e3c181e28d2b1b0434a4779908e2f7a373cc810dce31ca360c6c11b4a32c2147c35f051d1d963ba873f05be006a174ced707b20ba238dd5e30d0e1c5c3c1458f8b1e023c37581e286630cc4165420f841e41e4104906e8e33473c6e592808e27086c10b906c84c304ec13047018ad231da1cdc7390ca24f841cd465d8cba13242668cd88dcf0dac5a442618312128c09c82608d83) (q (ReplayFast.packedGroup 6 0x520a05ad287251a0f74851407780ba109403b85c10b1236c435b88db081e05fc1d6805480ef0174990805d045209bc21285df0be60c6411194a7045215ec2dc8bcb0eaa164c2c8877b081e064c03e81e304a20cec5808df71b72133c24b81230e45017603b80b5271e015418c805c86e334246e7405d816a01dc9c783711bee17cc31d8db9078a0174334848702c9017605a81ad003601dc9c780e109d60b84328821d00ba2ee21e2d3111fee1be21b8c31906e2350c05a83710be601dc9c788d704d2195426f812310fe37dc1a187ab1b722ee432884a9250e0fa485143718be602d403b938f00961862163ce53095d07e6a1284c280ef02d416385f300ee012c0fc4077858e09c4129831d047e17c4137888d26f2077400d8175005a1cfc0138077047205349d3808c83f34e3c04481f900361364195d2e7015202b41e842c7858e012c05a42c7816a17cc9c7832b0be20dc4446826f003608740ea808909e60b1c477437184d208fc11780890b6a006a195d38f284a529c11f808919c6006c26c947c83f31e3467140b583f202d418b82d78632015205ac0b5262a059421280e111b6529c14bc05b098907e62ef80b502ca0a5c9bc826f03f201540d588dc83f302d40b29315084a038448094a703f2131214bc0b5262a05942f9842501c20a5c16b832b04de08740b294a90626048c33488e51b720f14b05432b884a02d40708165262a0a5c1898df685af109405a931301c2059498a82970216103c13488d6852f529c0cfc1f5098905ee1958882816b02d40bd83190aca1b520bdc5f3016a195413785df0be2167c9bc84e30612504439685650be605ec3988ce9033e02cc85093d9085d067e0cf87ac82f7218c412829705ae05ec3a1935d08ca227c1b887da852f218c35c883706b20dc414b8a7c89c710942b280e10eaa186431d831b23e2102c473868309c613b22cfc3130b3d16ae31f888316e50f1632883c48b3f02d42f986550bbe15943aa863b23e2039c6dc8b011bee1e04ad487310f561bb4684864d297d130e44685b50a9a589205ac2690be6130c05a83170c760c3c02a40b584d217cc261859f00aa180483087f10612209426788630156067c41f81a30cea16ac05a8f448d7310fc3d188af099e20d2300c3091071167e26185f10be609a411783130c761d54300859e8c771e0400d46018ba247c430046198f02338a2cfc75503c20ecc2e882510f36200c04480150c76006c9cf820d1bee039c2df44c38be608fc261859f01120c5418589008b3f130c1d1826901c2338c00d86b90d6610943d594a70c22167ca3e80990c3230fc32081230b7e18fa261c4c3120624161848900906b540c41a85a90fe9240e18984c3847e0e8c2f885f30ba209a407080890eaa338c00d84250816529c30892e70b3e039c3c186190c82130c0f981230b7e3712261c4d5098524062128839294d23f60d6826f2626090c46e47c38f0243da34cc381100d044e12a8113190d0c16419885f0fea33d434c42c58f120c1416283488c933f043e186510c9123ee1648641068d23e63c6845b003d23de2bd877b0b7123d641987f510be08dc69648f38dd61bc40bb48f19b1e1242472cb011b72132c5dc48e1a0c21a04b05853f15bd20e698c842511b6014a3e2cb311812303c41c8bfe8f5b2a745918ae111ca51d447045aba85a3ddc33a8b32833f23c43d685ab033e2a1c5398a7b150a1e2c14c8a7d28ea29da2d5c5370f8a16ac54247c5908e143c1b887c5154116ae54385ab14e51eb63d6819891e32a8c5958a89165216ac47547ad951e2b8c2d58a7911d62b823a1c17b05ae1eb231fc63f0e8523be1768282878b0f143268d8d1a250a5e158829691d7067c29b42e7903a085c17348e9a6b64e14386826f26b2505c2e8807d1845239e446844a907f20fc60948e5964a2bb43c58af491c70b7492f48e1959e0a64590429796d20a5c5a041e58366137c0f2487f90fe22eca9c48df8436085c83447c39c7237941598b2a8f0337dc3c087c291bb058c9d9879a91b710ac21246018ba207142cf95490f1212ba187c22f061e5522261c7550cd214942618123092e0594300480385f255723cfd1830a6a20bc40191330f3e0d8c41148d98de2130433548d7845e0c34aa448d5a2b245941f490528c4708bc186862291a7085c10d904e916334fcaea8d568f1b2e243c68e43056248d2446d4250b6a13cca778282868700ac044834308c9222623c91588cab084c3944305830a0cbc18244a395fe4d7424643a583c207f41d9888d26990cf6176932685f7152ca2c42d7a742534a10cc2fb05fa0cf4251819684270e741cf8088825f222410c82d71162464c10991c28113022432a83a5025d234615e8aca80a7112c0fe8d1f00a6103a044c3a501121952467c371185922a6454848e815710fc399873d1c71029e05380aa80bb017407b8164919b146c8f881e280931c4402448af915e29ca465d4b1063522ee20884c0916700140dd83e707ca39ca170c4eb05c21dd2444cdd1043222ca0dfc12303e105166ed888922820af40df410d88b604340a2445b88b622ea461c4dd0ded2306a5e806d0c82539a19ec197067a1f2a45fc8bf0c9a371c70982b31625220e9ec87ab11060fa48c6814d224d0af615e85770ae64b0245fcdc91c2a0acc58a421985a60b84849821924f1) (ReplayFast.packedGroup 6 0xceca2180270976048c02084970a96066406d8d0d084e221c01584d50c7e23d4297402b8c560c141be40278af616e43bd85930ab20064089802702561a3429f845b0321009eae682590cee009c3b88797067e534c6df40278dbe2104045400780ba02c40138007073a38a40da858d062a0c2c3a7826d04d60dd40be941726b64d6473b8301013e41842ef802b02ea1dd40168035159500ae0e883d107ae1d742ac86d909f2129421e87910d79001e2f9802b04d609b4013805d0162094c00381750eea00b473f80352aae2b2c3b58773042e08543d087eb0fd242bc867828f1e72150c0de850505320a546f140358eea15e415e85730d664ae485783e1254d001ea0b817d052609ac13681f9061e108c20a800703524db40af842d013a151a003c30f0846505c14981af28b2001c0e8838d013a0f442ac944309b63e1ca59853f279900ae015805d282e05f4317803526f21884410817b0e6223540a78882806b0c64013402b80ba107c2f98027063201740158823006a4184225801b0eea0b8416f82d3042e085439f8c19212100d66819417100e208403b8ce92baa58ec3d5402baa820172013c05d00560e740da8027069609b4135837507560e040be941726b639dc184840d010e107c9ac809f06264d6c18481fd20c202740da839d02fa505c73b8e2901621f1401a81750eea2344016408789824d5a01ad0610c12316c3bd85bf024614fc58188e0804f017401593850e1a1cb49c781b51c520e740be941726b639dc2f8869906260c24013801b02ea00d4134937903ba0d1c095873f001e12ec0a682c9015210bc16a8c46806b006ca0b81b5073a4d6c180817d1cee4e14387938f1c5223a48308d9326ba0b8425c82f0804f0c4ca0b81b5073a4e1438684fd0d324d6404f817d1cee4e3c714860907a215643bd8493010e09a49bc81dd068e04ac0078027059e135425284650b5602ac39887ab213623540608035029e0392055c17b1179021e1899417036a0e749ad830906021a649c78e290162094c4749061116e4d7403684d5028a021c4418b38806b203401a953d24b502a60cc869d0b521fd4054814b11d6054c69a8d6d029a0afa054cb6d0bf6536a043c8050ad900ae02e80b104a617cc015826d04d605f4a0b94590c5e027c04e808702ea1dd40168e7f0156108c18d88230be2177c20f95570d061d543b88797015241844658acb1b260af2054c31b0eea39fc0f08ddd05f2117cb4d92f3057a02a429f93111f1a4c3c14a8c6a8157505c149817d035e18bc0588207061a08bc25e877b11a1021e02e9459013e505c149817d035e39dc317826d11ae205c3048c5b273e15342ab841f0eaa126418d8281016901de1b188ce8057021c02e81af003217cc0be9417103e516404f809d0fb202ac00d8077005502aea0b9459013a027c3ec8821035e0a4c0be8e77077e112c1e8841f1a0602ac0df8ce3025616840a99379041e1e7a0dfcd031042048c25284d5110613e4161884e821707e4aa4408780ba06bc00c85f302fa505c40f94590216027c04e87d9010e006c0ba80890056048c39f814d037e160c134821d068e1c5c3dc41bf82ea01740d7881f282e0a4c18682070162094c1178775097a1dec15e963e805704ac988853f0cd200ac2758fc1099a37945d38198810f0174a0b9459013a027c3ec81af052605f473b881f003217cc0e888d707a2166c3bd826903aa107c04384bb0246129426a84650686583458e836d10a222c2043c1af092a04aa03bc1230e7e006ca0b81bf02ea0534410405d80ee4c8403b81e500ba09ac04382d683cb01dc99080770af616e42ac805d26ae16442c985c104d6021c2d1826d1bee36e42f98239061a2b040f284bb0246046434b829110b60adc9ae87bd294612e457e41e5a9721be46df40878af6051ca1280870506109435d86b702fe14f20a3c2230315021e2bd8bcb1a660a1203bc08700ee1b5418c80878be6017413680e100ee021c2f8824100aa20941ce837507520eac1c08863047a193427593570cd21dec45d844303ca41840a3820084830174043826d00ee17cc117810b03c20ecc1898240851f42cc86083db214d090611c84eb26ae039c31b86330eaa14e425886f9262108f641b8bfb18aa0a7c55142399b7237dc3268370810f17c404341cb832e0cdc0f1408780ee17cc02e826b04da03842ef91f1010e239c8308055073a0dd41d483ab0702039c0f28411016a103498285bf10c502d625780b50c824d5474181ca83cb20943f8843f099e20d414740b59ed6190a043c07700ba09b446b40778be60174135826d04a609c42b285f1111a05d43ba802d00ee0c4cb17930505d61cfc275808705ce0b9443340a9805a1dd40ba84eb010e418410a821705f249340e940878eea00c427582bd261e2b2c3c7879701661e843f381bd217e0ca4853407784e205d43ba802d00ee0c74025838c80ef00c411c87a70f421dc43ff878f1eaa555c3ef80b3218242bc867823d0a0e3ce202ec05d0af601dc9c780a90b8236c40c5874d0d7614f40bf808681530c642f9805d0452088c03b938f0af607b42dc8bcb0ab2164c2c8877b082223f413780a903660c34ae780b50a72048c6fb829105960b341928306831b12244788454816b1be43c0867681534e3c070818d0512090411f80a9011202d40f28649117e))))) (q (q (q (ReplayFast.packedGroup 6 0x479213cc0712a524f1c40d862f0aae170a0a0c07100d606bc2208f8d0a96156c3f6814100fe07e4344412796aa049a09ec141027906f600595e2836b06f40da42598752065a12ac7330a6d09465ee8bdf0a022f92122c8df286d09064229538847f002c0ea423d80ce3accb20423b86ce13fa11cc5dd0f05084e03396410746078a072c04501c9014602886c4841f146c44e4201a84e09e414241e5991233146638c770f1632620c1ca99167230e461d8769186503ee639818300a7575463d4009a0ea03ec6e880530012054c5be41dd97a62f945e8878b17c5075665295d51981074628e85210a4637c20e6c5eb000d072e3c486d8837f458c471929c837b1ba48f541b5951e2b6414a8abe835312ec18141698c1e05a20c8c531064503de07b943e83170ddca4540df830e037a054c5d3015105ee0e2859682af0384210895882970384210892a828f1c3c3ab41458afa0bd2097c4cb0735049e66d8cd10a122d5a08dd4430d96528421c41139962553c66f404980925bb2087c2890b32061c8f740139aa62114009410d99022d242878c7a81cb1a5407284fe81ef0d841aa836f1b3503be07b80ef004903961b3869481ab2d3c5ac82b314e9010e02181e281a7019c37e40c9956e335c1598caa81830b3416580d5276902d627a8d2f06b631ca054c27f2d99022e299932680db1c3c19c405d81a20b22029c12f1ba1013e2ac85a50f39013698c842b00a500d669090cc800f001c01a822d0af651ec08f811502523b4402685c1032a36c40c5932102261ac41888f9310460ba422882cd0f9e213a026c0352642038401a857b000e08b402686b108ba0c6c11d88812835013600380351da208b40948115023e15eca3d85c1032a062c089831100aa21bc6e288a11156007a01ac007023e04a40268317115a001c02e804f009a50841848317073a04a40928115023e00d42f980b900da0d2c1358375070221e440d86912252020420f87c48103134c91188751f6901b605b806500d60e7400c938f270a09bc0e6813f0e1e01fca5c855b0192034c068810f092e06446ad80091085013e003804d062e04a408f88ad000e0174092804d073a0c24027837500da5084094811f0d22218c6f6890080db21e43e982c8809f001c02683170252047c456800700ba00d4094804d024a0eb438794b9271e50841848317023e17cc41c890110c612444508191244622d2026c00700ba04a40928115023e17cc027808b00d60194036826b016e22b421186ad0d42195c1c6804d010218342ad406d800e17cc01a805d023e04540928129284201b4045c04f000e0174094811f006a01544568cfd11b5013e02e8007284204a408a811f006a17cc027808b04d602a4a4f80ab0172108c41185530ad20cbc1c640ab87421e4c18d40a9811609ac027805d000e50840948115023e17cc0e1881b05f202a43488822815309ac050862f0aa60cdc1c682a10102156a045c00700ba013ca108129024a045408f80350be601b600c806500d609bc0e6806d010f1cac21d928080db084c04480b9048a04f2027c05d000e50840948125023e17cc070808b04d617c4055804f00aa021c279828305fa15640ab806c809f013c039800f015102ae3488dc4815353742ac94f08117017400394210252047c2f9805504de0594248823f11f1021e14287110a7a240202ec05d000e047c0038129063222b202ec00700e20c4c02e8007044e00d42f9811f02520c641868df70e5e128c9ae810f17710176003822100ba09aca4f828302fe0a1438894a72bfe109202ec007006a17cc2f8831900b901de23e888880bb4ebc113826f047e094c02e871100e20884a5396570849017611094a7044e3e4c212938f01121cac03b811f02523ae402e871880ef04a422d406f8b524aca036c26b058a0e3202ec8bf253100d60038129006901461cf82c8806b001c4268007006a01c402f4035800e00d418c805e809b0e341cf81ca806b001c2f98035023e045409285f1082237b402588ad177614f475c862d2b221c3c3868559096a014406c804c80a30144135838d2cba0d22028c26f092e37dc11f808908b6520a026c3ff059d00d6003805f0be6001c08f85f11d7233e40928115084a102c2ef80e100a2088403783130512195c3aa8035071a0e7c0158197066e233201ac7c3177100ae38788b91add009e73b811a800f017405880070af6051c013826d04d60a4c0be949f0be6177c20f8415006a1aec35886b7009a33ec08981af26420c6418894590256108c6818195013a14fc036884f0992573412c82f31b7e0bc42bb82db005501362c98c5b23e2171c1e7403580ba505c0be829304d609b41a5857b028e168c2e085b91796164c67d8035097601340bb86bf26420c3409381230ef60cc414881990f6256a46a582bb16e101361d58754806b164c2e082070b7605f414980b104aa573401a81af26425164095877b0eaa027429f88a30136064201ac2590ef636fc2bb8acb009900ae5659230804f001c2f9802b00ba009c2c686b10d7600642bd814702fa505c67d81af06320c44a2c862f0256208c0ca809d15ca14fc036810d109d00ae01383190b11009e00c857b028e168c02e80b104a617040f685b9179608a42c98f9304de107c20a829302fa505c67d8807035e4c84a2c830d0ef61d5404e817704a2) (q (ReplayFast.packedGroup 6 0x33ac5e740af8176036c0328115017202d400c813d001602bc031c31100c502be9bb811f016e010401084210636009c068865d0fa2106463480af1f1903468fa929701a24622031c4210ad6018a05ac2630169019605d80db00ca108499081de821312641ea40c1864222da032c0db0176030420f8041035e05f40959373062e0192060c1af01b60a6405dc41f082a03040d78071103e0c641898041061a008421094170176027c06d8109021a0a3c005865d0e421c8caa39310821b010403881af0176514400c8d7d007e521c2a5854d019e182427d81408183036c18983930de60304189839307121b3418c8041061a01c40d78421282e05f43178277045e3c8c0f688b7040a0e52060c31300820c3403881af282e02ec0be862f28a2075ca4380c107290426a2888b7019a157cb6682948083036c02040c18a9e5b32020c129008102d6210886c80df0d8c63b4041835e010418b82990632010620f804080cb002c03240418246108402085c100de07642a681af0176028c05080210c12077c184800b00d604c405a80e30e7d02d65ec8175198101be005804103be01962108027035e02ec050802106120aec035813120c22f7c5ec812f17c501060d780bb01420a4c02096cd0152155c2af85d5061a019426c85390b6501960d780bb008202a414980a12d9a155c2ea84210a9e0a942af809d0492505c25d802102460c3418980df0cd608bc98f800f059a0d141a58393035e02ec051941700421824a068453001607546ed92b30e7e13ac1f4846b0475010620f804080930a04286850b16b901060d782830176028c050809f02fa505c14980210842048c186831300820704114858303ba4c7c0078065009201bc9ae8659028e30f2037d41704ba0a4c0d780bb0142077425d802108420afc252846500de08fa032c393072a1bcc37785dd26ba0192037cd91171601bc203404186260c3409181af050602ec05180a1013e0a4c210828f0542002c0ee8041021a07bc05a810903da030433040b5816a0a4409f42a1835e02ec04f80a101460a3c189830d0506505c149802107260e241ca86cd26ba30f438786851fbe188a147d3bb11ad0a0e01084e4816b046424b80b48503336c2888b56816b4fbc05a425d872a0d0211dc7af215105d66318c8907da3312016c01b005a09740ba41dd804219a42108581082a2362035c19905422f3a032c4e50eba01b425c402180ca077408a8129004203cc1ce8317271a196c2aa8eb880cb00840ee8065035e01ac038842101e60a3a0f7c7650e4107760109417288904660228118837b07745e7414b9116471a09fc13f033105060de9310827f31ecad48c72823308ec37340d185be02d2013d3752de216b2010c021004e01c4a1040278842001c013813f271e009c09f94110612008408c831729021dec516842100161c3c990839d00e2045408f8129035e02e4068814124461ea4141414180be1a1a09fc021084201c42b58027073a008408a811f025202e409e944707210466010811f02521242013c02100e204542108281004e006408c80210252047c0358065030e04fc1d081af091605043b74131968e2cb45ab8b5b07da2d2a08cc021004e01c408a8421050200640388063827a09e43dd4027804204a408f94470725008620f8119004e03b407a80dd0042006417d4021862e0c4c184842106960bec0f78021124e24bc483814b118a242c39e81311246018c5b5890e8517070417d4119804e03b407a810d8842505c17d81c5038e0064003839481cb08bc0e182fa80a751f4145888f1971009e0d791d90842001c029877d03be043408c84df09aa12ec02981af045202ec1499417013a028401382bf0586039400d42c3a48e4ed215fc17500361cfc00584f525c104362108007021909fe1898ea4821b014c0868ea483bf06bc14c410d80a606bc189830d0176505c04e80a1021a491c1ca410da6ba123c0ef8d1880a706bc8ec805301b7108400340538842014c06d83130ad5036e0298019038e0714a0b839481a306240c380d0812304344418b4880a7046427084df09aa01040d7842100a6120413f85c101760a4ca0b82fb0122028422280db057e0c04165906128aa002c5968bd117b62f8c5ef839917b909fe02984810232138402081af08420c3405d941705f60274050844501b6082ca719357018103ee38b870d10c903460688d1880a7105408c84e109aa01040d7842100a602ec149941705f6027c050802701f6036415f85c103fa418413f40fb852604640d784d5282e009c05d80a1013e108427085c109be03ec15fc309053103ee0fe906105220bc2029c4e109be13540d7842106260c3402981ed0176505c04e80a1049a123c9ae83951152002c1a080b501f5014e1868313082a046426f84d5097606bc05d8293282e08bc050802701be014c2bf848e80a70a441ca862b00160d0427a8052851f108c32b4035851e00d215ec7130fad0a3e15f82c507c20b0a01ac035051e0af48fa428f851e0b6c84783e324d10b3ea2a824f0da613da162d64321a50b0e8f292d905b649b215fc3df07d60a3c84682db21750af616d927285770e74a0b935b06010a8662c8c6f07da31ea13fc00b26ea56fc13f429988421eda14ac8fb116d0a3e44883eb07be41aa141c00b179d0a0631795ac84ff4b64965917910b2) (ReplayFast.packedGroup 6 0x47c01a84eb013219345f14095aa0a0e7413d809506660bfc12c409d862e2f8a04ac00b17c22a2c9c78bdf034650443a78be3004e0274aa8404d873a019c3a48021012a01343b386cd080a0be43ca801729b90256010874900ce02547d083791f5e0bba04ac067050a0bba026c5e700162a2c03380b12a0a166499c87491026002c5f088ff0bba17b40268bd7012a17e4ad1938f1bda1bbc04084bb095e026464894db17a1013621582c70099014e029842a81df1894077414380623a2c0154137a37602a40f140ef8d76095a04dcaa700c22f3a004c54f0aa215542c085e3004206bc0e38ded084a18442158009092212240779443013606342559425048e13ba077c0ad074650942e1820c8137510c0c683cd0922179429f4009835e00842f181c71bda109421580ad0bda0e8c07785830b0215ec2a8854f0a9a002409b809b2cba06c40cb409b8626184418488a7009a3e82004cded013600240a182cf284900260568009061206c415c4009828e06c405683a3269a047c1848313062e044410188a7032e180c004818317b1071e07785810af617b41c98119038e124408f8ce2838f160401080ef0bda0e4c08c845b0bc6330a0d7c0210bc64d1cb20418baa0a017c215417d80424ce20bac457277a026a09ac153015503be01085830b0215ec2a880ef035e05d41ce81ab03161f2c0be813b026a047c24884530136051e005814682eb03bc0ba81af830e05fc0bec11f02bd05d607785ed023e04540be816481df06bc2f185ed0b0616042bd85550aa2071c077804b084903be077931502ca08bc0ba82972c8103be117838b288605d4b2094f700b607e419682470c1603bc9e6809b1985071e0d785e3267106be2f1854f035606bc6f68425085602b40e3947d039253b4a1241c9873a07e42968232838f37b40dfd4a7084906be0d785e30b0615ec1179504835f178c6f6842506260c24026417d876a0e2a0bac42b2c81051e3488c76828b086415c414180162a9c1f283d907ce0ab485c8c7306124c6209ec5510a9a4d12098c11919c504be3a2857d0dd6175c30e8763112504ae010803d0456534206ac56929ed02ae0558b51025e2d5c06a841d16b102ae0108a7502562d3c09e80ab16b6107409840ab804202ac095d639025658bc5ab413d85662d62098cb570257133c095412f899204ae09e8b4b02562d740108a75034604c45a78317025e2d6a055c319015504f61848b4f0263008453a81a302562d7412a883b0fba27345a4412b826204ac1848b4e825704ac59680210d1d04c65a5812b165a008453a82ad169e0c5c24e8b5a825703545ac8313169e0df441d87dd10661f040108a750346019c464829b168e04ac5ad85d70bc2353c1a5813100da1a0c5a98b4b2946540415b81e1021d04c61d1874503c6106c26e81f71b510356010861501aa0c4c0109534825f1dfc5a4412b8b6e0e8c2eb85e10b1e0264aea86cd09e9047622c8660822f019c20b410d8afa149a039c02100e503962bd876c81b7180c088811d0b4e0812068c4610a85030e32593e12cf902ee0f182fd0a4900ae018930e802b09ac033826b1d7a02ec0e2808102aa030c2e881c529c65b3400a802b081d030e195842a8177104c06240b98d5e0512048c2dd05810176134944b04d2160c02e931f001a02e421c405d843a4cd40bf948d04d25654a9185d11b52181c11382290b060e8c98f800f00ba189c048810f0232039c3598ce280bb09a42c1931f001e08742e88da90c0e0e8c313805d01230cec3bb405d8c4e087499a817f291a5654a9181871b52181c30a94a7044e08a42c18019021e0d14ac081190e2e107408b800b012206fc5aa82a919c6017424740b984d2160c06286cd043a529c98f800f004210943a386f7074600640e480671a32043a05bc00f002e01ca05ac5e9000d02be1f380ae8157002c055404382f6167402140af87b242e2055cbeb1659028e3a385ed118502862ea824c813f251414e8156813b1c1cb0c40818de61bbc11c406ba81a354c355406586ae0d8c64a405d894a030a020c4050f9a078a010c021023e0172010c041004206243f1405d85260086020842100ba00841fe80650aa6047c3f140658842008402e83fd00820194035936c80e305640f4406b8082027404f854728a1019621080212c6a01760388021008210849b6809d013e01742a383190b750176020807100c90086010811500e2010421080b90aa6001c2b5402180ba010403580eb01e202049b68041004210840c3809d013e0284051854b0fb215542b38d5f063e19ac1b986a681030174020806b01d603c4020802108424db417d80a101464c4c2aa85671abe19b40ed866a80bb010403580eb01e20174020936d05f6028c2ae860880bb0174040804100d603ac07882fb038607040e39061006a241a02ec04100d603ac078805c8103048c035c04100cb505c3f1405d85160392020c0db00ba0e8c1ce84212b5a010402e80db0376008418c841f00161972031c39d203602aa02ec0bb0842036c0328115017201742e0932100c5017603281150172047c05b80db0176010401081af015e0c2418b9377010200649c79411290204f438882eb00ba09e400586911f2601aa040c3170612045408f83ab10f2002c210802726ee00840d7805f00ce15ac2b0813d0a3209e427d80810fa2))) (q (ReplayFast.packedGroup 6 0xe7c0c0818907460e7400582730282022462e8c5f06a2058405540898282051407f839f030206241ce815d0be602220a0c14701fe05020a3c145046203fc1d9839f030206241d1839d0016057413780ab04e6317462f8351028d051611880ff028a002c13783b3073e06040c483a3073a09cc62e8c5f02ae0d440b180aa82af0e8c1ce81479f5200840a3414182823ea20a2c0ff00161c7438a81cd29121bdc07f83b3073e0e8c1ce827318be31746368353028a3ea207fc0ff02ab073401083a3073a051e3129640828b0ecc0f083a3073a08a404d41418452050207fc0ff000a202c7958efd0016051481a8fc91f1e0b647c89028828b00144058f2b1dfa002caec4141831e06041d0839d15ca3b440bc831a827b45648b1915f08c21c2a08dc69f0e4e06a423d92f680fb064c03e4053815a014a045c5f30235010e10185590386153404581fc806b010c18b85e706260c242f5800b006a06f2021c3130bce17ac02140e595ae04dc2f68747082203940e2825f0d7605dcb2986cd0b3104de0d9813681cb2b5c2e881c528a6184c366842901c904de7a38009018904d6253832a81df12d4259859b07a5025600587ee807304dc0038038809b1374152403981de04dc01c8095009a05f2077c13d227e085410b8140807300848b9813d227e00e42bc800b040e4c3c3cb87710f1e1fac09b8f0321ba1c2c8c78135035245fc8c5807902861b7c0778507016646441f9905f07b60fec8bd8145084904f609e905f22e60554114814682ab04dc003944a828f0fa48c84135a31e43748b381650269051642680e1026e3c0c208918f269618b4ac88d530102012c8b3813584ca04d209bc13720be18948c883e922e504de8b98137232204a41f2918a8283417c09b9190827b089c09b919100be45ec1ed917280e709d40394137a2e608b431285c1032a008405b805f062e45ec1dc83d9231613849de8191003d04be1c48391073a0552096c11f069903fe08f8123116503de2c0812f11e503062bd8d53028e16e2054cc75154e31bc63e94e118f1028607b80a11a9632041a78d3a81431b6c638835d06d234ba02cc0590142008407081570d4a05d4033812c80b304f409c802106320c5c06080ff00b2212c1a493390e961af433d86790bc605ea02cc0ff018202840548115076a04e41cf86a10d5a07c403e8059288a198a03ec07d026d040618b814481ff0284054811502820ed2060c021034e04f4050831706320384060855f0aa218e4047874b03ce05f2060c319062202a401080b7059902a609e81a7062202a406093c4815305ac09e80a1062256cc07f80a902020c640bf8791040641820bfc13d01cd05ae0508157062e0c640109339027a212c07f80a90632069c1888139073e1d2c218906081ff04f405081572b6603fca28831706320c4409c816a815304f405081572b6603fca28831706320c4409c80a902d7041c0ec8d610aa207c4425816b06fe13a41448d50815304f4050815728a20c5c18c81a7073e00840bf816b015204743a59338815305fc00580a882ff04f405081572b6603fc18b831906220e7c01086471a324f1424d817500162f545458be503421cd443087d510aa05fc35386070f0d05fe5f286bf0dae1b8c67e825082eb0c6418b80a102fa055e0d381e681530c64050813d0272212c1a2837b179e4144b0883eb0d01028601080eb01e20c6418b8111076a0bb455280a1027a04e4079837b01524f141a286d12a72212a054c311023e069c45b88110c7a1af43a58006814304441da815701e203ac176839f0142189400340a180fa02a405083ba82af0c6418880f101d604441da82ed00420c5c0ab837b1549055e09c88c10681051e35a86a309e105160108319267105061bd9522827b048c09c868a823b10140a241098062096caab40e781e65294ad940df8b020c9cb7686a70415036e2c980cf1fda129422785510d9e56dc20482a480bb0174923409d813a434c85883e52199027604e83e707d24be204ed2c107d64aea04dc7bb154901463c181088087025421080670ea20c24021809b016e014204dc39d012a1d440338043062e039c0948115023e017c184944b001618540ab84210c4a178c05b809b145a100443b869b083a027438d409b8ab212dc24881750e01010e02186250129010e18480950ea20e74a25842100ce41840218b7b062e039c04d85d101be14b406d84ed048a35d40a082bc81370e7404a875100ce0c24a25906100860c5c073931901361c5c155866481371084a25800b083a1a1c15e81231aea234c34d809b04e2074a021c751073a019c202813d00a2010c00b82870f2a05fc198948c813b155c2e882008133068caa8409580420254a8289052671025604a950526724e3c6f6887100960e4418488691d4a0e8c08e82a30252048c1968d74812b4ce401a8095271e012c1c8409580162f9499c803517a61b0c5458bdf012a068c0558099289e0d645e7409997be2f94128850b027651145ec409580162f943df8bde806b002c04e800b006a1d443378bcf083a002c055877917c900d601a80212a0a0c2415140358042354c0058be100ce2a2ca828095294e2f5c2fc8035271e3ebc5ef874f034655445f14035801654145f28d530b2a1744330884502f6160404a94a71fd20e7419a832d10e2019c00586090ad2) (q (ReplayFast.packedGroup 6 0x3f4431281171e45000e06784831fda129404885590abe15442b383cf089e1024027812f0a721392000c02b006607340468575000205ac22b846708f2034480880031fce3fb425280910ab20f3c2f3841102021392001c3dd02650006015803300ea07340468e81000211e475d40019d76148c28f85210a3a00043f087e50eb21fac406882b07e60fc421985130006151475786db0792024475140018aea148c28f854307623a1c000959707e63a6c3fe86dd1056036a015c03300ea07340468009005615d4062816b1d6a3aec1f28ec10c4a060c1f385431c8a3da474340c588e65362015c0090a3e147474f8edf1f863f2c237931d10021ff43cc882b0a2a144c0a986db1f2a565c7898577005615247e8402b8c4a03142fa8f6310a6096c103802a806701d40e6808d1d523edc7758ffd08f205447ed83dd1cce0484019415182da1b747cd95971e3a11e419487e1101a10cc7fa87e90f321b6c04880091ff20f9480186250b2616f40628207039e3d9a048cfed094a15643af884480eb0734046851f0a3a01d40488fb708fe05e2048c08d039a01d40be856f02ee05fc0be856f00ea05dc0bd407b8a3e147498140758a46147c28e8e9f1d5211fc9a18ebb0fc21f943d987eb105601ec1f983f10a2a3a4403a85c502a2093c74d831d065a024474b417d830205f474f8ea91d8215ec31293431d76060e3f087e50fd620ac03d80db1d221b6c062417d8302147c28e817d1f6e05e69a18ffd02f21f920c0c47f02ff11f47e5417d82f615d40b5417b8a3e147498e93eb1f9505e60a783f882ef11fc0b541758a3e147473394cd1cdd05b628f851d065211e4414402980f24c74354802882d74c743fb891c806715d401983b10fc21fac98e8ff907b23f6a0b1c1211cbd04ce0908e6e81b7147c28e851281a311e423f8ef8811b3f5c04681331cf63f5c8038ec7263a1fac3f083e9206e18941ee8ff120622dfc06883e708ae01dc80b80db204904ce7eb813302c63cbc80390311d8e4c743f587e116fe03442368077202e5394812408d811a3cba0b1cfd7011b002c8188ec7200e01e4019931d10021dcc0468449029e3eb4acb803882673fc47eb85230a423b1c803931d0ff20f6c3ad90370af618940998ae91eb502be988816307ca02ba0b1c16307c20f7c8574163912e4a9a07bc6f5003203da0aec067264e5902060c0ab033a066c5564005800a0302026c005009903de00280f681b7001406d4157800a14aa028c00500a1037e00280de822f001408b40b9800a02e208ec005023901c60028070808300140204155800a083a0a3c005077903ee00280fa828b00141254143800a1e0a0a0c005060104f60028762825f00141db412d800a105a02bc00500ad049e0028498821b00140b640ff800a146a074c00509d903660028428817700141d340b7800a0832054c6af0902043203bc47b00ed020620e9321271e0e0c0338005271e0de43a980810dde02ea040c005016e4e3c30281b71e8e104420f80e1083a17742f6808104fe048c070804b07060de4097868309760c4c00580a9004e584205bc6f5271d026e1c980590715022615682af157a108466f4085800a069c39240738a1e06e2021c005094a07aa01ec64f0085007e0028207010a0084044811f024a03fc04d91711f6a4b0401e8bbb0aa2007c01a8073036a0b74171926501d24a12039c03d0042049a00fc09b040e021409486c10112047c8b880ff258211dc7da9377007a0494010801f062e531c06c80b700e623bc3888267282103661038863105a193441b401f800a4b046e2801f00aa0b74171848d24ca4a149aa935d01b20bb44424127816e226a074d5fb0941026e04282070112017c04d840107b203a207fc207010a017c044901b01d210041ec8fb481d308248f240bf878e324a044c211042e081c042805f0112026e1039421010902268cc83df080102168308207039a512a03bc4790071012603b85eb00ee179c042806722b2458c00586250826459486b816522ba15c41ed8127009224748ad84e728861f842da87eb1f423ce48a44085883a01de8ac8089271e001c0338077013644c420f84112c820214142821f20a5026e03b9149000e02248ac938f22c6002c20f816522ba4ce4b2080ab040e09c43858507101101de002800700ce02249c7915922c6002c00c80210ba24ce41038411010a414c6a49131027a1c2c22b846d00ee458401c85390b0203ec2fa878301161132044c02122b2458c005842521ae05948ae83fb00f2001c055808907e6140c2838ab719ae02cc82982b100161c2c6a491308113457403c800b10021fac3b987990fc200a419490530072062c2c0820707de2e8c898408587d20f741f3916522b645842c995b709ae3f7a031c0050c4a03a2002c0050526018c04483b30b460784042955f045d018e04485a3076607841d1839d00c6001411781cd01350016044800502520f940dd4085876607841d1839d0d92026a031c0890b460014031808507d23952042c3b304e6021440580be80c7089c0948062817f02242d1858317761ca2042c00b073e0e8c1ce81cd0109022607f81551d7e40047d4800b017e02240968f2b1f7655bc0a1408981120554ab140bf81fe02240aa8f7520023afc03c8fa9000a0ecc77e80bf0ee21e5c223955f1e5502260a280ff0766) (ReplayFast.packedGroup 6 0x55c21c402d956e0ab45ef402b8bce4ce2008c0110016027a014c1a90d3e046c03b9186802b03bc1e84003823a125a000c02d0006000400a847508da3be200ac037002a4c743f587e10ff21d6c3fe882b000200b400180430a860f641f380291d9a3b940958e48805300ac014806302e9005600084bb005a000c01b851f0a3a3ff47758031029e145441587e5070a150c1ec83e720063c747ed812b02e9000601680370006000428f851d002a3ff47758ff9029e11ec017851510561f941c290030d5e189407b80a8802b00dc000931d0ffa20ac019801500861abc31280f711ed010e001803702d615c4016902b00f63bfa00ac0150a7600b4001800108ae011c77c84611dde013477f83e91c920f6c0218ee4809b02c4000404788ae000c000847b08d2404402380b12055011e00a853b000600041f48e6f07b63f9c021c4a52b22102c0214033805a000c01b901d1dea11ec03d4031805a000c0188eea802b147428f8033002a2ef401b85231bea013420a8b1f010633442098e2d005a011c76c85f304d6024c7b88ffd053e2022026c0030066147c28e8015177a00dc2918df5082a2c7c04184131c5a0ac43858cd1005a0144766826d008e0132028c51f0a3a00540198bbd006e05340a780010e0a1bfc02880531f4a212437a88550dca38c2029c51f0a3a00cc2918df50e121bfc209861b1c59014600180370ae205ac7fe40338066108400a80370a4614742098ba51616020c2f58cb680670054000803304a60144a21841501c2160407d806b294213dc0c384390c6e158c207806d00a610f42558ead028e1d3c153838f0099014e290851d16323884029829f1a2901b62c086f10bba049c25f40518066005401b85230a3a2e940418021161500ce01080150002148428e80330b0201440558ccb01f6011c27b804d0c6e10f437a958b0bea19f43a780fe80a300cc2f9800100a234a418b94d280a354e4aac863509ed013601680371f36012476c802b1f49011e0168037029a054c77c40338a3a032400a80010c8e1c1437f851d288616042f9842510ba00cc0268e35008e36ba026d44301c20004290851d009a0acc1578b0116322a7421580ad0796090c31b86fa809b000432387050dfe14746ca8ddf008f1b8443587c7135608c402640338a3a2a0c5e182b3172d005601680010a3a00cc20a84130b02059400a80470276057c0d5804da84a2c02023c02d0066104c20a851f0a3a38b458f82b31baa21cc0058cd08067147c28e85231bea04ec0e8800127ca13e421e9558806311d47fc402d805a00042948050805b00040288637009a4efc02380330a461474365940d030a160401886f10be61774045801900da12fc0a1815501b212dc2b18121005a32da028c047009a0004aba84f70c6a54e2026c04700660004242848709ee13e438b818529aa074420981cd01f5011e01980010a46147c290851d14a23d5c70c8df5009a16047c383f5008e21f4333871f079a0142026c0330a3e147470285231bea148470c80011eae294401b80211f0e2c7c71780750242104c71682b10b52311414f80b31a3639d430894a703ee15f402680b880eb00cc28e851f0a4238640008f571f0e38bc01b933d102213347fc900d1f124c743da807880670004291851f0a4206cc20880331eae37bc7c384d9274a1c3c7a3959f0cd100ce0008075036600cc31b93bf09b233f47a386688067000403a841101ba5154025957509ee00cc38b84d9274901d624288c72b3d00ce00086470e0a148c0b9816f0dfe14846f38ba11be600cc6ce404f80964d32019c35f2b9100c624286370cc500be28f851d1ffa3bac71f8ff480533c9c0158f1c800701d479e8037005e3f44001882b000215f47e58fb7263a00a440087f91cbe1dcc3ad86250062013c0198fb10b26213464380bb0c6a173c2e481ca80eb00dc0178fd1000215f47db8029044a397a001c7fd000500be01b802f1cbe00a47db40318002147c28e86db0dea145c0a98f948053002c014402f80623f2c01b81211dbe00bc0a78fb7001601d2018cfcb006e00047e183eb1cbe406c789803100163edc03a814f023e3b7a028c5810de21774375805080eb4c743548f34806f3a7c01b808d1d7600dc23683e507ce3b0403a8e4480f318c406382b4806f3ad401b81231d0100de00085230a3e01e422b8e9f006e3aa40488eb509023abc21a880f0ec21fec3f283f10a820ec2048ce9f1d760f947608e9f00f2115c1f383d91c8a01d47514079800201e40488ec1016302e435780f68123024475183db1d3d02460488e4507d23a7a048c0791d76148428e8e9f08f60e143f0880d086a3abc2529591082237f203cceb51d3e01e41f28ec080f33ad474f8ebb08e201e403a808d87b23a8a03cceb51d3e0f9c7224075800215f40958ea91d0e150c3f486250b161e640c1820704a60fba031c12b0042087c7f380331ea1011e26a84fa8067148c2908ae8805701e4291851f104e01ea001d31d1f6d0006000808d039a00cc0158e9f00ea3b7c7e5931d10021ff43fc87730ec21d6c02780031f7a118c219400380063ec40488046809f07140e080e11ec63c4c0588108808f000c7d8804f008e018a048c57b0121018e0018fb1097e1734031809182423f441f18e5e808f148c29085870792011c0b1404f82c615442af855907c6)))) (q (q (ReplayFast.packedGroup 6 0xb601687c9007100b62ee85ed29ee002c01780c1015659040008067001e037400c80f90806330c065810f23de07840fb8065025a12fc61b813d0082028c0244027aa9202ba007c1cd01ea048c0298021004e002c01d800f005a00dc55d8caf033203c4055803f06c636242398628801f003c01380f10b9500de0078053004e00b402c80f100161074209813f009e0462016c02d004e002c01d80f1015600dc67140598ca200fe007803b005a014c2f386690139003e01380f1007206cc0078f470725003e01f800e805b008401380010c4a088c01680d280a70c64000400f800e00041898007001a003c21c800100a6088c01080d280a7003421c8001007608bc010812301ea0c3418c94f7198652f40858c37099a4ea471e400f800e009c007802d8072048c09b400f800e009c000803b001e00b41a38341276a515c368866129ba08ba016c187282e057200ec00d003a01fc123808501d202dc1c482c90059013e010891e809b000418980398042000401c8319186d00e601094f7009a00e401a404d809a0d9401095a900910136010804900162ab40d18001061a3214267877e8073008400094f7061a002c01c8049005e02ac06084cf0a6e20cc41d885f0fba0bdc6428cad0b5208da024c00b0191010628684cb27824fdc9b2883302e232143e094f280731cec39b8cac806b002c089402d809220543d483e5029500ae2bd8d7b06325592013c3130001008e2ab854f2ac900562058014802f005c9de401fad222ab2008c5eb0003004418b80230c2a002c00f80210c8a009c5ef84cf004e0044005800117a600b4013800b00422a2c00f8bdf0346008c30a864510e21dfc015402d8f0a2f92000c0230042002c0138a8b003e2f7c30a864500021c0c04c4001805a0e5c01180210016009c545801f17be30a441786150c8a1cdc00086170fe900b6013800b0046185401086450cea00ae0168bd0804f008400580230562185432295050ad600445538027157a00ac055803506122aa201ac1b100161e2c555866f06ee04e480a803302c100ae0058023056200840138abd154e1854322801f108e2ada013c0110016008c1588021154e1854322801f156e1e14555830916d62aa200fc02300560ac4008938f0ea606dc30a800b0b82009c00f80210c8a0c2455481072632014c55780351fee2aca01ac675098e03f4ae583c1009900ae008962f001600ac5f28be300222f3c326804b01562f6433480e3260a00e2015c0810021008e0058023002200d45f0402380220c24008804107520c5c00580230056337463e837919be323c33a802100b25a342e08027003e1a4c0f0931910b61ef4a808ccd09b2488444a962f009d016600580230056004418b804119ba31f41bb80ab06f2211c66f40418022002c015938f19ae0c5c66e802d191e12740108ab8805b0c240084023802200d4008800b004602ac017831719ba327466f8c7d0f160c24647402b806a0042011c011006a008400883170016191464e802319ae133c01540238292008c008402b8022002c55c819b062e191466b87390a6e20cc3e0885f00220c5c322800b061221c4647823704225472011d38f01020e42008c02100564ce431280590046025499c802d0e962a94008806700be19fc43d88570bde05a40fd832b03f217f4a89804080bf016499c802d0e96019c0048023012a2a94008800b00c2156433d91530136019c031805f023e049404382610089018e073813080c31d2c10085d10bde023a02cc023012a13840164023a672002c01180750992008c016800b00c22f942858741034a14dc41888550e82002c24f8bd300b202ac1b594cb28862f72030c0230e82069429b883b0fba00b40058071055a142cb258235015601645554023805a4ce40058cb117aa2ab40398cab0e66068c2858535106620643e084c900c2008c64280630b46084400f950126320ee4653406380161fcc1df83b90826329ca328ca28047002c55684c90346019c99c874b086e1afc285800b0046194c8a9402da672002c03180790016018c6578cb1005a2ab40d18bd50b5e01b2031c00b00de2f94016933900ea002c5f18a8b0342018c1d74073883a4ce2037d339001601d40378071005a002c26596bb22a500b618d8077012a4ce4005802d17c62f9403d8073015501ee0058be5010601ec5ed40838206002c26a8585267a3e340418bdc805b0c6c0818077012a002c0378071055a00b455984d50b0a4cf47c68ab50107109c02f828d1e9202aa016c00b005a19cc005804b015603042d784c71a0101ee025802d805a1b1c8a94077812a002c657807700162ab40258cab03462f5403085af07ee12741df8c850bfe23b4653407780164ce403b8079883a32aa03bc00b155a2f54030800b015603046578bd5012a16bc1fb83bf2b6a23b4338949a80e701cc03ac41d005901c60058089196101be0058b05055a32ba036c4cb0185018e41d87dd139a454a029c8a500a600bc1e1405383fe05043d2866480a31d1ca34404d842a086c8f240478c4a08ba01bc06f194900ce08884c48003000441e402f806600dc78785e7070e00849c681a702be00bc0c3815c806f0594019c033006200da021c0f1010900de2ee85e7004202d4019938d034e53b40ae4033804202d4070938d0bce590405288988063056c038402f86fe) (q (ReplayFast.packedGroup 4 0xb440af4015a6ba005200bc3cf07a2156400b401d834e008c00e8381291a001a00ec0230bd6007407580f1004200941768054804b00c4012804b004200b4013827d01ad009e0188023004e09bc00e81a702b2015c01e402d804600c4013801d01e6069c016826f02b2193c1d2402d84d600b2018c0230bd6008400e80f1006203ac4778054806303ac078804b004200c444d81be806300c413580228063069c016c5d111b9009e00e93788047000400ec3130042007401396410046009e003801d8042069c02580f30632048c1868313003a104c48f85eb028a4ecc050800b08b60792011c11101d603c40d3802101c20bb40198023017d0076acb80eb01e200c4176811f061a048c00e8027045d0096a3e810501d603c401080e100b616d4053804280470084070819e803b1894003802f0c4a0c640118660800b189435d85c128da019c0028021017a013407282848037002cb51401981664f62009c3cf0035003e0168035001653dc0078cc30482194c00980ab008a047c28884ad21462ab4059910e8027012c026400f805a59040338019001e16c400993270a9e53b40d6804c801f03b4a7b802d008a5654b20800100ce003c00c833d05da17dc2e8823d03ea19840128111003900b60009641006e07cc016403780ce003c2fb80cd021d) (ReplayFast.packedGroup 3 0x3840b382128013037c002c0010626009c0098009000e00ac01284650052005c002881d09d61cfc23f847d0bb600b2013c001044e009a016c4eb0bb21cfa012c009004900ae0918050802f10443a38017094a51a2013c0130e8e003c0048007000208b4110811f004a1194014935d2c82034c03380d504ea197c087813500f900960038cc28027001c6a9804b00560e4c08c8411004a13640948012804b021c3168ce2801f0c34000400989be001c01280091bda003c2484025800e1f244224009800e00242688ded00961f241c94009800e038426f80091bda0634a21806b02760e22008c3130003004400380008047))) (q (ReplayFast.packedGroup 2 0x45424b8003002a021a004c001000a043418c94d2800f00141c98001000e160c10e9595263e003402e936700120014210811907261894005801b01561cc46748019003d002620e8004800f0014000804702320e4c3128096800b004400281cd00710016010800700121f2400485dd01021d1c00280fb0b02) (q (ReplayFast.packedGroup 1 0x4189801d034e008a001c0050bd600142f380010626001420e8001000e089c007800502320e4c30f86270c4a002c0048319027e047c094812500d2) (ReplayFast.packedGroup 0 0xe68003005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37557 : (runProg 6 (evenMask 217) (s37557,get4 s37557 0) p37557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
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
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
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
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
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
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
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
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h100 h102 h104 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u110 := (R u118 (R u104 (R u102 Z1964 102) 104) 118)
  have u70 := (R u118 (R u104 (R u102 Z1966 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37557 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R Z6618 u101 101),(R u1 Z4 1)⟩,⟨Z966,Z4534,Z7304,Z966⟩,⟨(R Z1998 u40 40),(R Z5224 u90 90),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2834 127),Z5841,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u101 101),Z3886,(R Z6783 u98 98),(R (R Z244 u70 70) u101 101)⟩,⟨Z1174,Z4763,(R Z7692 u98 98),Z1174⟩,⟨Z2165,(R Z5339 u90 90),Z2165,Z2165⟩,⟨(R u127 Z3056 127),(R Z6031 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4192,(R Z6941 u70 70),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u92 Z1376 92),Z4855,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2351,Z5458,Z2351,Z2351⟩,⟨(R u63 Z3237 63),Z6160,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4352,Z7158,(R u79 Z745 79)⟩,⟨Z1540,Z5120,Z1540,Z1540⟩,⟨(R u118 (R u113 Z2572 113) 118),Z5633,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3452,(R Z6418 u101 101),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z6680,(R u65 Z31 65)⟩,⟨(R u92 Z1004 92),Z4636,Z7387,(R u92 Z1004 92)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5261,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u104 Z2891 104),Z5857,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z334 79),Z4004,Z6836,(R u79 Z334 79)⟩,⟨(R u24 Z1193 24),Z4782,(R Z7735 u98 98),(R u24 Z1193 24)⟩,⟨Z2212,Z5362,Z2212,Z2212⟩,⟨(R u92 Z3101 92),(R (R Z6064 u70 70) u98 98),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u76 Z606 76),Z4232,(R (R Z7027 u70 70) u110 110),(R u76 Z606 76)⟩,⟨Z1465,Z4898,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5504,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),Z6212,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4400 u90 90),Z7185,(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5166,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,Z5689,Z2645,Z2645⟩,⟨Z3517,Z6514,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3773,(R Z6716 u70 70),(R (R Z87 u70 70) u98 98)⟩,⟨Z1052,Z4674,(R Z7444 u98 98),Z1052⟩,⟨Z2113,Z5301,Z2113,Z2113⟩,⟨(R u113 Z2956 113),Z5942,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4046,(R Z6860 u101 101),(R u1 Z415 1)⟩,⟨Z1260,Z4800,(R Z7767 u98 98),Z1260⟩,⟨Z2245,Z5399,Z2245,Z2245⟩,⟨(R u63 Z3127 63),(R Z6091 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4266,(R Z7058 u98 98),(R u79 Z658 79)⟩,⟨Z1494,Z5070,Z1494,Z1494⟩,⟨(R u49 Z2510 49),(R Z5536 u90 90),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3274 63),Z6260,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4444,(R Z7223 u110 110),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1770 36),Z5186,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2698 u100 100),Z5733,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3575,(R Z6550 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3861,Z6748,(R u36 Z160 36)⟩,⟨(R u24 Z1088 24),Z4712,Z7585,(R u24 Z1088 24)⟩,⟨Z2141,Z5319,Z2141,Z2141⟩,⟨Z3003,(R Z5992 u98 98),Z3003,Z3003⟩⟩,⟨⟨Z476,Z4158,(R Z6902 u70 70),Z476⟩,⟨Z1306,(R Z4822 u90 90),(R Z7809 u101 101),Z1306⟩,⟨(R u76 Z2284 76),Z5417,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3199 u54 54),(R Z6132 u98 98),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R Z720 u110 110),Z4310,Z7123,(R Z720 u110 110)⟩,⟨Z1511,Z5090,Z1511,Z1511⟩,⟨(R u113 Z2535 113),(R Z5575 u90 90),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R Z6310 u98 98),Z3324,Z3324⟩⟩,⟨⟨Z917,Z4490,(R Z7256 u98 98),Z917⟩,⟨(R u36 Z1827 36),Z5205,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u118 Z2790 118),Z5750,(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3632,Z6580,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R Z6628 u101 101),(R u1 Z18 1)⟩,⟨(R u24 Z971 24),Z4542,(R Z7343 u98 98),(R u24 Z971 24)⟩,⟨(R u104 Z2009 104),(R Z5231 u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2846 127),Z5845,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3980,Z6807,(R Z270 u38 38)⟩,⟨(R Z1180 u88 88),Z4767,Z7700,(R Z1180 u88 88)⟩,⟨(R (R Z2183 u98 98) u110 110),Z5345,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u127 Z3063 127),(R Z6036 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4200 u90 90),(R Z6983 u70 70),(R u79 Z551 79)⟩,⟨(R u92 (R u76 Z1426 76) 92),Z4877,(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨Z2358,Z5463,Z2358,Z2358⟩,⟨(R u63 Z3244 63),Z6172,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4360,Z7164,(R u79 Z749 79)⟩,⟨(R Z1547 u90 90),Z5135,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2597 49),Z5640,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,Z6431,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3745,(R Z6690 u110 110),(R u1 Z36 1)⟩,⟨(R u92 Z1011 92),Z4650,Z7396,(R u92 Z1011 92)⟩,⟨Z2084,Z5265,Z2084,Z2084⟩,⟨Z2912,Z5861,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),Z4020,(R Z6842 u98 98),(R u79 Z343 79)⟩,⟨(R u24 Z1197 24),Z4786,(R Z7740 u98 98),(R u24 Z1197 24)⟩,⟨Z2224,Z5368,Z2224,Z2224⟩,⟨Z3108,(R (R Z6071 u70 70) u101 101),Z3108,Z3108⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4240,(R Z7035 u70 70),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1471,Z4902,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5514 u90 90),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3262 127),(R Z6220 u110 110),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4412 u90 90),(R Z7192 u98 98),(R u79 Z786 79)⟩,⟨(R u92 Z1644 92),Z5172,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u36 Z2664 36),Z5697,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3525,Z6522,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R Z6726 u70 70),(R u1 Z104 1)⟩,⟨Z1070,Z4684,Z7456,Z1070⟩,⟨Z2122,Z5305,Z2122,Z2122⟩,⟨Z2969,Z5959,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z434 65),Z4126,(R Z6874 u110 110),(R u65 Z434 65)⟩,⟨(R Z1282 u90 90),Z4806,(R Z7783 u110 110),(R Z1282 u90 90)⟩,⟨(R u36 Z2253 36),Z5403,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3152 127),(R Z6100 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,Z4286,Z7071,Z671⟩,⟨Z1499,(R Z5074 u90 90),Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R Z5540 u90 90),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),Z6272,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z864,Z4456,Z7239,Z864⟩,⟨Z1791,Z5191,Z1791,Z1791⟩,⟨(R u49 Z2719 49),Z5737,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R (R Z6554 u98 98) u110 110),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3868,(R Z6754 u98 98),(R u76 Z175 76)⟩,⟨(R u118 Z1109 118),Z4724,Z7600,(R u118 Z1109 118)⟩,⟨Z2145,Z5324,Z2145,Z2145⟩,⟨(R Z3014 u90 90),(R Z6000 u101 101),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z484,Z4166,(R Z6908 u70 70),Z484⟩,⟨(R Z1311 u28 28),Z4827,(R Z7833 u110 110),(R Z1311 u28 28)⟩,⟨Z2300,(R Z5423 u90 90),Z2300,Z2300⟩,⟨(R Z3203 u54 54),(R Z6138 u101 101),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z726 15),Z4318,(R Z7128 u98 98),(R u15 Z726 15)⟩,⟨Z1515,Z5099,Z1515,Z1515⟩,⟨(R u113 Z2539 113),(R Z5581 u90 90),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3352,(R Z6320 u101 101),Z3352,Z3352⟩⟩,⟨⟨Z934,Z4498,(R Z7267 u101 101),Z934⟩,⟨(R u36 Z1834 36),Z5209,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u118 Z2794 118),Z5818,(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3641,(R Z6588 u110 110),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R Z6659 u110 110),(R u65 Z22 65)⟩,⟨(R u24 Z977 24),Z4550,(R Z7356 u98 98),(R u24 Z977 24)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5240,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2852 127),Z5849,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,Z3988,Z6815,Z300⟩,⟨(R u24 Z1185 24),Z4771,Z7720,(R u24 Z1185 24)⟩,⟨(R (R Z2188 u98 98) u110 110),Z5350,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z3092,(R Z6043 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4208,(R (R Z6992 u70 70) u98 98),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u92 (R u76 Z1430 76) 92),Z4886,(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨Z2367,Z5491,Z2367,Z2367⟩,⟨(R u127 Z3250 127),(R Z6194 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4368,Z7171,(R u79 Z753 79)⟩,⟨(R Z1551 u90 90),Z5141,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2622 113),Z5656,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,Z6440,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R Z6699 u110 110),(R u1 Z41 1)⟩,⟨Z1023,Z4657,Z7418,Z1023⟩,⟨Z2102,Z5289,Z2102,Z2102⟩,⟨(R u49 Z2932 49),Z5865,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z4030,(R Z6847 u98 98),Z353⟩,⟨(R u24 Z1201 24),Z4792,(R (R Z7755 u98 98) u110 110),(R u24 Z1201 24)⟩,⟨Z2236,Z5372,Z2236,Z2236⟩,⟨(R u92 Z3112 92),(R Z6080 u70 70),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u15 Z622 15),Z4248,Z7042,(R u15 Z622 15)⟩,⟨Z1480,(R Z5059 u90 90),Z1480,Z1480⟩,⟨(R Z2476 u40 40),(R Z5525 u90 90),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3266 63),Z6232,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4420 u90 90),Z7197,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5176,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2678,Z5704,Z2678,Z2678⟩,⟨Z3547,(R Z6535 u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,Z6735,(R u65 Z118 65)⟩,⟨Z1075,Z4694,(R Z7467 u101 101),Z1075⟩,⟨Z2133,Z5309,Z2133,Z2133⟩,⟨Z2981,Z5966,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z446 65),(R Z4134 u90 90),(R Z6880 u110 110),(R u65 Z446 65)⟩,⟨Z1287,Z4810,Z7788,Z1287⟩,⟨Z2269,Z5408,Z2269,Z2269⟩,⟨(R u127 Z3163 127),Z6106,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,Z4294,Z7098,Z690⟩,⟨Z1503,Z5081,Z1503,Z1503⟩,⟨(R u113 Z2527 113),(R Z5564 u90 90),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3299 127),(R Z6279 u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z888,Z4464,(R Z7244 u110 110),Z888⟩,⟨(R Z1813 u100 100),Z5195,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z5741,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3613,(R Z6559 u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3876,Z6761,(R u76 Z184 76)⟩,⟨Z1129,Z4732,(R (R Z7608 u101 101) u110 110),Z1129⟩,⟨Z2149,(R Z5328 u90 90),Z2149,Z2149⟩,⟨Z3018,(R Z6016 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z496 76),Z4172,(R (R Z6913 u70 70) u110 110),(R u76 Z496 76)⟩,⟨(R Z1362 u28 28),Z4838,(R Z7839 u110 110),(R Z1362 u28 28)⟩,⟨Z2312,(R Z5429 u90 90),Z2312,Z2312⟩,⟨(R u118 Z3214 118),Z6148,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z731 15),Z4326,(R Z7134 u98 98),(R u15 Z731 15)⟩,⟨Z1519,(R Z5104 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2544 49),(R Z5585 u90 90),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,(R Z6335 u110 110),Z3378,Z3378⟩⟩,⟨⟨Z941,Z4508,Z7282,Z941⟩,⟨(R Z1892 u38 38),Z5216,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u118 (R u102 Z2798 102) 118),Z5824,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,⟨Z3654,Z6599,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,Z6672,(R u65 Z26 65)⟩,⟨Z986,Z4626,Z7367,Z986⟩,⟨(R u104 Z2065 104),Z5252,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u24 Z2877 24),Z5853,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3996 u90 90),(R Z6831 u101 101),(R u15 Z318 15)⟩,⟨(R u24 Z1189 24),Z4777,Z7726,(R u24 Z1189 24)⟩,⟨Z2193,Z5356,Z2193,Z2193⟩,⟨(R Z3096 u28 28),(R Z6058 u70 70),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4228,(R Z7004 u70 70),(R u92 (R u76 Z601 76) 92)⟩,⟨(R u92 (R u76 Z1440 76) 92),Z4890,(R u92 (R u76 Z1440 76) 92),(R u92 (R u76 Z1440 76) 92)⟩,⟨(R Z2373 u38 38),Z5497,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3254 127),Z6200,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z758,(R Z4380 u90 90),Z7179,Z758⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5145,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z5661,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,Z6498,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,Z6708,(R u1 Z45 1)⟩,⟨Z1044,Z4668,Z7435,Z1044⟩,⟨Z2108,Z5296,Z2108,Z2108⟩,⟨(R u113 Z2947 113),Z5872,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 Z397 104),Z4038,Z6853,(R u104 Z397 104)⟩,⟨Z1236,Z4796,(R Z7760 u98 98),Z1236⟩,⟨Z2241,Z5394,Z2241,Z2241⟩,⟨(R u92 Z3116 92),(R (R Z6086 u70 70) u110 110),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u79 Z647 79),Z4256,Z7048,(R u79 Z647 79)⟩,⟨Z1490,Z5066,Z1490,Z1490⟩,⟨(R u104 Z2497 104),(R Z5530 u90 90),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3270 63),Z6250,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4428,Z7216,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5180,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2694 u100 100),Z5728,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3564,(R (R Z6540 u98 98) u101 101),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,Z6742,(R u65 Z129 65)⟩,⟨(R u24 Z1079 24),Z4704,(R Z7578 u98 98),(R u24 Z1079 24)⟩,⟨Z2137,(R Z5313 u90 90),Z2137,Z2137⟩,⟨Z2992,Z5986,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),Z4142,(R (R Z6891 u70 70) u98 98),(R u65 Z452 65)⟩,⟨Z1296,(R Z4815 u90 90),Z7795,Z1296⟩,⟨(R u76 Z2275 76),Z5413,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3175,Z6127,Z3175,Z3175⟩⟩,⟨⟨Z703,Z4302,(R Z7118 u98 98),Z703⟩,⟨Z1507,Z5085,Z1507,Z1507⟩,⟨(R u113 Z2531 113),(R Z5569 u90 90),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3318,Z6290,Z3318,Z3318⟩⟩,⟨⟨(R Z912 u90 90),Z4482,(R Z7251 u98 98),(R Z912 u90 90)⟩,⟨(R u36 Z1820 36),Z5201,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u118 (R u102 Z2782 102) 118),Z5746,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,⟨Z3617,(R Z6568 u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3881,(R Z6775 u110 110),(R u1 Z201 1)⟩,⟨Z1155,(R Z4754 u90 90),Z7631,Z1155⟩,⟨Z2153,(R Z5334 u90 90),Z2153,Z2153⟩,⟨(R u127 Z3045 127),Z6026,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4184,(R Z6929 u70 70),(R Z510 u90 90)⟩,⟨(R u92 Z1369 92),Z4851,Z7847,(R u92 Z1369 92)⟩,⟨(R (R Z2343 u101 101) u110 110),Z5443,(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,⟨(R u63 Z3232 63),(R Z6155 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4344,Z7142,(R u15 Z741 15)⟩,⟨Z1530,(R Z5112 u90 90),Z1530,Z1530⟩,⟨(R u49 Z2551 49),Z5604,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,(R Z6410 u98 98),Z3417,Z3417⟩⟩,⟨⟨Z960,Z4524,(R Z7287 u110 110),Z960⟩,⟨Z1897,Z5220,Z1897,Z1897⟩,⟨(R u63 Z2814 63),Z5835,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3663,(R Z6611 u101 101),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R Z6619 u101 101),(R u1 Z8 1)⟩,⟨Z967,Z4536,Z7321,Z967⟩,⟨(R Z1999 u40 40),(R Z5227 u90 90),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2837 127),Z5842,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z261,Z3915,Z6784,Z261⟩,⟨(R Z1176 u88 88),Z4764,(R (R Z7693 u98 98) u110 110),(R Z1176 u88 88)⟩,⟨Z2166,Z5340,Z2166,Z2166⟩,⟨(R u127 Z3057 127),(R Z6032 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4194,(R Z6943 u70 70),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u92 Z1377 92),Z4856,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2352,Z5460,Z2352,Z2352⟩,⟨(R u63 Z3238 63),Z6166,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4354,(R Z7159 u110 110),(R u79 Z746 79)⟩,⟨Z1541,Z5127,Z1541,Z1541⟩,⟨(R u118 (R u113 Z2574 113) 118),Z5634,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3456,(R Z6420 u101 101),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,Z6686,(R u65 Z32 65)⟩,⟨(R u92 Z1005 92),Z4640,Z7389,(R u92 Z1005 92)⟩,⟨(R u104 Z2076 104),Z5262,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u118 Z2896 118),Z5858,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z335 79),Z4006,Z6838,(R u79 Z335 79)⟩,⟨(R u24 Z1194 24),Z4783,(R Z7736 u98 98),(R u24 Z1194 24)⟩,⟨Z2214,Z5365,Z2214,Z2214⟩,⟨Z3105,(R Z6067 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4234,(R Z7028 u70 70),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1468,Z4899,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5506,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z6214,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4404 u90 90),Z7187,(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5167,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,Z5692,Z2647,Z2647⟩,⟨Z3519,Z6516,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3808,(R Z6720 u70 70),Z88⟩,⟨Z1053,Z4676,(R (R Z7445 u98 98) u101 101),Z1053⟩,⟨Z2115,Z5302,Z2115,Z2115⟩,⟨(R u113 Z2958 113),(R Z5954 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4048,Z6869,(R u1 Z421 1)⟩,⟨Z1273,Z4801,(R Z7771 u101 101),Z1273⟩,⟨(R u36 Z2247 36),Z5400,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3128 63),(R Z6092 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4268,Z7062,(R u79 Z659 79)⟩,⟨Z1495,Z5071,Z1495,Z1495⟩,⟨(R u49 Z2511 49),(R Z5537 u90 90),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3291 127),(R Z6262 u101 101),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4448,Z7224,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1772 36),Z5187,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2699 u100 100),Z5734,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3578,(R Z6551 u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3863,Z6749,(R Z162 u12 12)⟩,⟨(R u24 Z1090 24),Z4716,Z7587,(R u24 Z1090 24)⟩,⟨Z2142,Z5320,Z2142,Z2142⟩,⟨Z3005,Z5994,Z3005,Z3005⟩⟩,⟨⟨Z478,Z4160,(R Z6904 u70 70),Z478⟩,⟨Z1307,(R Z4823 u90 90),(R (R Z7812 u101 101) u110 110),Z1307⟩,⟨(R u76 Z2287 76),(R Z5418 u90 90),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3200,Z6134,Z3200,Z3200⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4312,(R Z7124 u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1512,Z5091,Z1512,Z1512⟩,⟨(R u113 Z2536 113),(R Z5577 u90 90),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,(R Z6311 u98 98),Z3325,Z3325⟩⟩,⟨⟨Z922,Z4492,Z7260,Z922⟩,⟨(R u36 Z1828 36),Z5206,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u118 (R u102 Z2791 102) 118),Z5751,(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,⟨Z3635,Z6584,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,Z6654,(R u65 Z19 65)⟩,⟨Z973,Z4544,Z7350,Z973⟩,⟨(R u104 Z2010 104),(R Z5232 u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2847 127),Z5846,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3982,(R Z6808 u98 98),(R Z271 u38 38)⟩,⟨Z1181,Z4768,Z7702,Z1181⟩,⟨(R (R Z2184 u98 98) u110 110),Z5346,(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,⟨Z3068,(R Z6038 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),Z4202,(R Z6987 u70 70),(R u79 Z556 79)⟩,⟨(R u92 Z1427 92),Z4879,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2360,Z5484,Z2360,Z2360⟩,⟨(R u63 Z3247 63),Z6184,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4362,Z7166,(R u79 Z750 79)⟩,⟨(R Z1548 u90 90),Z5136,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2598 49),Z5643,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z6432,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3746,(R Z6691 u110 110),(R u1 Z38 1)⟩,⟨Z1012,Z4652,Z7412,Z1012⟩,⟨Z2089,Z5266,Z2089,Z2089⟩,⟨(R u49 Z2920 49),Z5862,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4024,(R Z6843 u98 98),(R u79 Z344 79)⟩,⟨(R u24 Z1198 24),Z4787,(R (R Z7743 u98 98) u101 101),(R u24 Z1198 24)⟩,⟨Z2229,Z5369,Z2229,Z2229⟩,⟨Z3109,(R (R Z6072 u70 70) u101 101),Z3109,Z3109⟩⟩,⟨⟨(R u76 Z613 76),Z4242,Z7037,(R u76 Z613 76)⟩,⟨Z1473,Z4903,Z1473,Z1473⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5517 u90 90),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),Z6222,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4414 u90 90),Z7193,(R u79 Z787 79)⟩,⟨(R u92 Z1645 92),Z5173,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨Z2665,Z5698,Z2665,Z2665⟩,⟨Z3536,Z6524,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R (R Z6727 u70 70) u110 110),(R u65 Z115 65)⟩,⟨Z1071,Z4688,Z7458,Z1071⟩,⟨Z2125,Z5306,Z2125,Z2125⟩,⟨Z2977,Z5960,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z437 65),Z4128,Z6875,(R u65 Z437 65)⟩,⟨(R Z1283 u90 90),Z4807,Z7784,(R Z1283 u90 90)⟩,⟨Z2254,Z5404,Z2254,Z2254⟩,⟨(R u127 Z3153 127),Z6102,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z685,Z4288,Z7081,Z685⟩,⟨Z1500,Z5075,Z1500,Z1500⟩,⟨(R u49 Z2524 49),(R Z5541 u90 90),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),Z6274,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z875,Z4458,(R Z7240 u101 101),Z875⟩,⟨Z1808,Z5192,Z1808,Z1808⟩,⟨(R Z2724 u54 54),Z5738,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3593,(R (R Z6555 u98 98) u110 110),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3873,Z6755,(R u76 Z178 76)⟩,⟨(R u118 Z1111 118),Z4726,(R Z7601 u110 110),(R u118 Z1111 118)⟩,⟨Z2146,Z5325,Z2146,Z2146⟩,⟨(R Z3015 u90 90),Z6008,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u76 Z486 76),Z4168,(R (R Z6909 u70 70) u101 101),(R u76 Z486 76)⟩,⟨Z1341,Z4832,Z7834,Z1341⟩,⟨Z2301,(R Z5425 u90 90),Z2301,Z2301⟩,⟨(R u118 Z3208 118),(R Z6139 u101 101),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z727 15),Z4320,(R Z7131 u98 98),(R u15 Z727 15)⟩,⟨Z1516,Z5101,Z1516,Z1516⟩,⟨(R u113 Z2540 113),(R Z5582 u90 90),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3372,Z6328,Z3372,Z3372⟩⟩,⟨⟨Z938,Z4500,(R Z7269 u101 101),Z938⟩,⟨(R u36 Z1838 36),Z5211,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u118 (R u102 Z2795 102) 118),Z5819,(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩,⟨Z3642,Z6590,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R Z6660 u110 110),(R u65 Z23 65)⟩,⟨Z980,Z4552,(R Z7357 u98 98),Z980⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5244,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2855,Z5850,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z308 15),Z3990,Z6817,(R u15 Z308 15)⟩,⟨(R u24 Z1186 24),Z4772,Z7722,(R u24 Z1186 24)⟩,⟨Z2189,Z5351,Z2189,Z2189⟩,⟨(R Z3093 u28 28),(R Z6044 u70 70),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u76 Z595 76),Z4210,(R (R Z6996 u70 70) u98 98),(R u76 Z595 76)⟩,⟨(R u92 (R u76 Z1437 76) 92),Z4887,(R u92 (R u76 Z1437 76) 92),(R u92 (R u76 Z1437 76) 92)⟩,⟨(R Z2369 u38 38),Z5493,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3251 127),(R Z6195 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4374 u90 90),Z7175,(R u79 Z754 79)⟩,⟨(R Z1552 u90 90),Z5142,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2623 113),Z5657,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,(R Z6494 u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R Z6700 u110 110),(R u1 Z42 1)⟩,⟨Z1025,Z4660,(R Z7419 u110 110),Z1025⟩,⟨Z2104,Z5293,Z2104,Z2104⟩,⟨(R u113 Z2940 113),Z5869,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4032,(R Z6848 u101 101),(R u24 Z365 24)⟩,⟨(R u24 Z1202 24),Z4793,(R Z7756 u98 98),(R u24 Z1202 24)⟩,⟨Z2237,Z5390,Z2237,Z2237⟩,⟨(R u92 Z3113 92),(R Z6082 u70 70),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u15 Z634 15),Z4250,(R Z7043 u98 98),(R u15 Z634 15)⟩,⟨Z1481,Z5060,Z1481,Z1481⟩,⟨Z2477,(R Z5527 u90 90),Z2477,Z2477⟩,⟨(R u63 Z3267 63),Z6234,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4422,(R Z7198 u110 110),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5177,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2680,Z5706,Z2680,Z2680⟩,⟨Z3553,(R Z6536 u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,Z6737,(R u65 Z126 65)⟩,⟨Z1076,Z4696,Z7478,Z1076⟩,⟨Z2134,Z5310,Z2134,Z2134⟩,⟨Z2984,Z5968,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z447 65),(R Z4136 u90 90),Z6882,(R u65 Z447 65)⟩,⟨Z1293,Z4811,Z7790,Z1293⟩,⟨Z2271,Z5409,Z2271,Z2271⟩,⟨(R u127 Z3164 127),Z6110,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z691,Z4296,Z7102,Z691⟩,⟨Z1504,Z5082,Z1504,Z1504⟩,⟨(R u113 Z2528 113),(R Z5566 u90 90),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3300 127),(R Z6280 u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z889,Z4468,Z7245,Z889⟩,⟨(R Z1814 u100 100),Z5196,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2739 113),Z5742,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3614,(R Z6560 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3878,Z6763,(R Z190 u100 100)⟩,⟨(R u24 Z1130 24),Z4751,Z7624,(R u24 Z1130 24)⟩,⟨Z2150,(R Z5329 u90 90),Z2150,Z2150⟩,⟨(R u63 Z3024 63),Z6018,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z498 76),Z4176,(R Z6914 u70 70),(R u76 Z498 76)⟩,⟨(R Z1363 u28 28),Z4843,Z7841,(R Z1363 u28 28)⟩,⟨Z2318,Z5432,Z2318,Z2318⟩,⟨(R u118 Z3218 118),Z6150,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z734 15),Z4328,(R Z7136 u98 98),(R u15 Z734 15)⟩,⟨Z1520,(R Z5108 u90 90),Z1520,Z1520⟩,⟨(R u49 Z2545 49),(R Z5586 u90 90),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3380,(R Z6336 u110 110),Z3380,Z3380⟩⟩,⟨⟨Z948,Z4510,(R Z7283 u110 110),Z948⟩,⟨(R Z1893 u38 38),Z5217,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u118 (R u102 Z2799 102) 118),Z5827,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,⟨Z3656,Z6600,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R Z6674 u110 110),(R u65 Z27 65)⟩,⟨(R u24 Z989 24),Z4628,(R Z7372 u101 101),(R u24 Z989 24)⟩,⟨(R u104 Z2066 104),Z5254,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2880 u40 40) u54 54),Z5854,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u15 Z320 15),Z3998,Z6833,(R u15 Z320 15)⟩,⟨(R u24 Z1190 24),Z4778,(R Z7727 u110 110),(R u24 Z1190 24)⟩,⟨Z2203,Z5359,Z2203,Z2203⟩,⟨(R Z3097 u28 28),(R Z6059 u70 70),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u76 Z602 76),Z4229,(R Z7006 u70 70),(R u76 Z602 76)⟩,⟨(R u92 (R Z1442 u90 90) 92),Z4891,(R u92 (R Z1442 u90 90) 92),(R u92 (R Z1442 u90 90) 92)⟩,⟨Z2401,Z5499,Z2401,Z2401⟩,⟨(R u127 Z3255 127),(R Z6202 u101 101),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4392 u90 90),(R Z7180 u101 101),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5146,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),Z5662,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,(R Z6503 u101 101),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R Z6713 u70 70),(R u65 Z63 65)⟩,⟨Z1046,Z4669,Z7439,Z1046⟩,⟨Z2109,Z5297,Z2109,Z2109⟩,⟨(R u113 Z2952 113),Z5902,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4040,Z6855,(R (R Z400 u70 70) u88 88)⟩,⟨Z1242,Z4797,(R Z7762 u98 98),Z1242⟩,⟨Z2242,Z5395,Z2242,Z2242⟩,⟨(R u92 Z3117 92),(R (R Z6087 u70 70) u110 110),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4258 u90 90),(R Z7049 u110 110),(R u79 Z648 79)⟩,⟨Z1491,Z5067,Z1491,Z1491⟩,⟨(R u104 Z2498 104),(R Z5531 u90 90),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3271 63),(R Z6254 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4438,(R Z7217 u98 98),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5182,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2695,Z5729,Z2695,Z2695⟩,⟨Z3566,(R Z6546 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R Z6744 u110 110),(R u65 Z130 65)⟩,⟨Z1082,Z4706,(R Z7580 u101 101),Z1082⟩,⟨Z2138,Z5314,Z2138,Z2138⟩,⟨Z2994,Z5988,Z2994,Z2994⟩⟩,⟨⟨Z455,Z4144,(R Z6898 u70 70),Z455⟩,⟨Z1297,(R Z4819 u90 90),(R (R Z7804 u101 101) u110 110),Z1297⟩,⟨(R u76 Z2278 76),Z5414,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3177,Z6128,Z3177,Z3177⟩⟩,⟨⟨Z709,Z4304,Z7119,Z709⟩,⟨Z1508,Z5086,Z1508,Z1508⟩,⟨(R u113 Z2532 113),(R Z5571 u90 90),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,Z6291,Z3320,Z3320⟩⟩,⟨⟨Z913,Z4484,(R Z7252 u98 98),Z913⟩,⟨(R u36 Z1821 36),Z5202,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u118 Z2783 118),Z5747,(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨Z3618,(R Z6571 u101 101),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3882,Z6776,(R u1 Z213 1)⟩,⟨Z1167,Z4755,(R Z7688 u98 98),Z1167⟩,⟨Z2154,(R Z5336 u90 90),Z2154,Z2154⟩,⟨(R u127 Z3049 127),Z6027,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,Z4186,(R Z6935 u70 70),Z512⟩,⟨(R u92 Z1370 92),Z4852,(R Z7850 u110 110),(R u92 Z1370 92)⟩,⟨(R Z2344 u110 110),Z5450,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3233 63),(R Z6156 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4346,Z7144,(R u79 Z742 79)⟩,⟨Z1534,(R Z5113 u90 90),Z1534,Z1534⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5605,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3418,(R Z6412 u98 98),Z3418,Z3418⟩⟩,⟨⟨Z961,Z4528,(R Z7289 u110 110),Z961⟩,⟨Z1977,Z5221,Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z5838,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3665,(R Z6612 u101 101),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3683,(R Z6620 u101 101),(R u1 Z9 1)⟩,⟨Z969,Z4538,Z7329,Z969⟩,⟨(R Z2001 u40 40),(R Z5228 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2840 127),Z5843,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z268,Z3930,Z6788,Z268⟩,⟨(R Z1177 u88 88),Z4765,(R Z7694 u98 98),(R Z1177 u88 88)⟩,⟨Z2172,Z5341,Z2172,Z2172⟩,⟨(R u127 Z3061 127),(R Z6034 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4196,(R Z6945 u70 70),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1393,Z4857,Z1393,Z1393⟩,⟨Z2354,Z5461,Z2354,Z2354⟩,⟨(R u63 Z3239 63),Z6168,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4356,Z7162,(R u79 Z747 79)⟩,⟨Z1542,Z5131,Z1542,Z1542⟩,⟨(R u113 Z2576 113),Z5637,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3458,Z6428,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,Z6687,(R u65 Z34 65)⟩,⟨Z1006,Z4644,Z7391,Z1006⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5263,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u118 (R u104 Z2897 104) 118),Z5859,(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z4008,(R Z6839 u98 98),(R u79 Z340 79)⟩,⟨(R u24 Z1195 24),Z4784,(R (R Z7737 u98 98) u110 110),(R u24 Z1195 24)⟩,⟨Z2217,Z5366,Z2217,Z2217⟩,⟨(R u92 Z3106 92),(R Z6068 u70 70),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4236,(R Z7030 u70 70),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1469,Z4900,Z1469,Z1469⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5507,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),Z6216,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4408 u90 90),Z7189,(R u15 Z768 15)⟩,⟨Z1606,Z5168,Z1606,Z1606⟩,⟨(R u36 Z2653 36),Z5694,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3521,(R Z6519 u110 110),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R (R Z6721 u70 70) u98 98),(R u1 Z91 1)⟩,⟨Z1057,Z4680,(R Z7448 u98 98),Z1057⟩,⟨Z2119,Z5303,Z2119,Z2119⟩,⟨Z2961,(R Z5955 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z424 1),Z4122,(R Z6870 u110 110),(R u1 Z424 1)⟩,⟨Z1274,Z4802,(R (R Z7772 u101 101) u110 110),Z1274⟩,⟨Z2248,Z5401,Z2248,Z2248⟩,⟨(R u63 Z3140 63),(R Z6098 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4270,Z7065,(R u79 Z660 79)⟩,⟨Z1496,Z5072,Z1496,Z1496⟩,⟨(R u49 Z2514 49),(R Z5538 u90 90),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),(R Z6264 u101 101),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4450,Z7226,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1774 36),Z5189,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2700,Z5735,Z2700,Z2700⟩,⟨Z3579,(R Z6552 u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3864,Z6751,(R u76 Z172 76)⟩,⟨Z1093,Z4720,(R Z7594 u98 98),Z1093⟩,⟨Z2143,Z5321,Z2143,Z2143⟩,⟨Z3012,Z5996,Z3012,Z3012⟩⟩,⟨⟨(R Z481 u12 12),Z4162,(R Z6906 u70 70),(R Z481 u12 12)⟩,⟨Z1308,(R Z4824 u90 90),(R (R Z7814 u101 101) u110 110),Z1308⟩,⟨(R Z2289 u100 100),(R Z5419 u90 90),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R Z3201 u54 54),Z6135,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z4314 u90 90),Z7125,(R (R Z722 u70 70) u110 110)⟩,⟨Z1513,Z5094,Z1513,Z1513⟩,⟨(R u113 Z2537 113),(R Z5578 u90 90),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R Z6312 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z925,Z4494,Z7262,Z925⟩,⟨(R u36 Z1832 36),Z5207,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u118 Z2792 118),Z5752,(R u118 Z2792 118),(R u118 Z2792 118)⟩,⟨Z3637,(R Z6586 u110 110),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,Z6655,(R u65 Z20 65)⟩,⟨Z974,Z4546,Z7352,Z974⟩,⟨(R u104 Z2013 104),(R Z5233 u90 90),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2849 127),Z5847,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3984,Z6809,(R Z272 u38 38)⟩,⟨(R u24 Z1183 24),Z4769,Z7704,(R u24 Z1183 24)⟩,⟨(R Z2186 u98 98),Z5348,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3071,(R Z6040 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),Z4204,(R Z6989 u70 70),(R u79 Z557 79)⟩,⟨(R u92 (R u76 Z1428 76) 92),Z4880,(R u92 (R u76 Z1428 76) 92),(R u92 (R u76 Z1428 76) 92)⟩,⟨Z2361,Z5488,Z2361,Z2361⟩,⟨(R u127 Z3248 127),Z6190,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4364,(R Z7167 u110 110),(R u79 Z751 79)⟩,⟨(R Z1549 u90 90),Z5137,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2610 49),Z5647,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R Z6436 u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R Z6692 u110 110),(R u1 Z39 1)⟩,⟨(R u92 Z1016 92),Z4653,(R Z7415 u101 101),(R u92 Z1016 92)⟩,⟨Z2095,Z5267,Z2095,Z2095⟩,⟨(R u49 Z2921 49),Z5863,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4026,(R (R Z6844 u98 98) u110 110),(R u79 Z346 79)⟩,⟨(R u24 Z1199 24),Z4788,(R (R (R Z7744 u98 98) u101 101) u110 110),(R u24 Z1199 24)⟩,⟨Z2230,Z5370,Z2230,Z2230⟩,⟨(R u92 Z3110 92),(R Z6078 u70 70),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z618,Z4244,Z7038,Z618⟩,⟨Z1478,Z5057,Z1478,Z1478⟩,⟨Z2467,(R Z5518 u90 90),Z2467,Z2467⟩,⟨Z3264,Z6224,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z788 79),(R Z4416 u90 90),(R Z7194 u101 101),(R u79 Z788 79)⟩,⟨(R Z1656 u88 88),Z5174,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u36 Z2666 36),Z5701,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3545,Z6531,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R Z6728 u70 70),(R u65 Z116 65)⟩,⟨Z1072,Z4690,Z7460,Z1072⟩,⟨Z2130,Z5307,Z2130,Z2130⟩,⟨Z2978,Z5962,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z440 65),Z4130,Z6877,(R u65 Z440 65)⟩,⟨(R Z1285 u90 90),Z4808,Z7786,(R Z1285 u90 90)⟩,⟨(R u36 Z2256 36),Z5405,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3154 127),Z6103,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,Z4290,Z7096,Z688⟩,⟨Z1501,Z5076,Z1501,Z1501⟩,⟨(R u113 Z2525 113),(R Z5559 u90 90),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),Z6276,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z885,Z4460,Z7242,Z885⟩,⟨Z1809,Z5193,Z1809,Z1809⟩,⟨(R u118 (R u113 Z2727 113) 118),Z5739,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3595,(R (R Z6556 u98 98) u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z179,Z3874,Z6759,Z179⟩,⟨(R u118 Z1120 118),Z4728,Z7602,(R u118 Z1120 118)⟩,⟨Z2147,Z5326,Z2147,Z2147⟩,⟨(R Z3016 u90 90),Z6012,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u76 Z489 76),Z4169,(R Z6911 u70 70),(R u76 Z489 76)⟩,⟨Z1355,Z4834,Z7836,Z1355⟩,⟨Z2302,(R Z5427 u90 90),Z2302,Z2302⟩,⟨Z3210,(R Z6140 u101 101),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z728 15),Z4322,(R Z7132 u98 98),(R u15 Z728 15)⟩,⟨Z1517,(R Z5102 u90 90),Z1517,Z1517⟩,⟨Z2541,(R Z5583 u90 90),Z2541,Z2541⟩,⟨Z3373,Z6330,Z3373,Z3373⟩⟩,⟨⟨Z939,Z4502,Z7278,Z939⟩,⟨(R (R u36 Z1843 36) u40 40),Z5214,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u118 (R u102 Z2796 102) 118),Z5822,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,⟨Z3644,Z6592,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z6664,(R u65 Z24 65)⟩,⟨(R u24 Z982 24),Z4622,(R Z7359 u98 98),(R u24 Z982 24)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5247,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2859,Z5851,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z309 15),Z3992,(R Z6829 u98 98),(R u15 Z309 15)⟩,⟨(R u24 Z1187 24),Z4773,(R Z7723 u110 110),(R u24 Z1187 24)⟩,⟨Z2191,Z5352,Z2191,Z2191⟩,⟨(R Z3094 u28 28),(R Z6050 u70 70),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4212,(R (R (R Z6997 u70 70) u98 98) u110 110),(R u92 (R u76 Z599 76) 92)⟩,⟨(R u92 Z1438 92),Z4888,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R Z2370 u38 38),Z5495,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3252 127),(R Z6196 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4376 u90 90),Z7177,(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5143,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),Z5659,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,(R Z6495 u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,Z6706,(R u1 Z43 1)⟩,⟨Z1031,Z4662,Z7422,Z1031⟩,⟨Z2105,Z5294,Z2105,Z2105⟩,⟨(R u113 Z2943 113),Z5870,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z375 u40 40),Z4034,Z6851,(R Z375 u40 40)⟩,⟨(R u24 Z1203 24),Z4794,(R Z7758 u98 98),(R u24 Z1203 24)⟩,⟨Z2238,Z5392,Z2238,Z2238⟩,⟨Z3114,(R Z6083 u70 70),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z645 79),Z4252,Z7044,(R u79 Z645 79)⟩,⟨Z1482,Z5062,Z1482,Z1482⟩,⟨(R Z2478 u40 40),(R Z5528 u90 90),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3268 63),Z6242,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4424,Z7199,(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5178,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,Z5707,Z2684,Z2684⟩,⟨Z3555,(R (R Z6538 u98 98) u101 101),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R Z6738 u98 98),(R u65 Z127 65)⟩,⟨(R u24 Z1077 24),Z4698,Z7482,(R u24 Z1077 24)⟩,⟨Z2135,Z5311,Z2135,Z2135⟩,⟨Z2986,Z5970,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z449 65),Z4138,(R Z6884 u70 70),(R u65 Z449 65)⟩,⟨Z1294,Z4812,(R Z7791 u110 110),Z1294⟩,⟨(R u76 Z2272 76),Z5411,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u127 Z3165 127),Z6112,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,Z4298,Z7104,Z694⟩,⟨Z1505,Z5083,Z1505,Z1505⟩,⟨(R u113 Z2529 113),(R Z5567 u90 90),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3316,Z6282,Z3316,Z3316⟩⟩,⟨⟨Z902,Z4470,Z7247,Z902⟩,⟨(R Z1815 u100 100),Z5197,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2744 113),Z5743,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3615,(R Z6566 u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z194,Z3879,Z6768,Z194⟩,⟨(R u24 Z1133 24),Z4752,Z7626,(R u24 Z1133 24)⟩,⟨Z2151,(R Z5332 u90 90),Z2151,Z2151⟩,⟨(R u63 Z3025 63),Z6019,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z500 76),Z4178,(R Z6916 u70 70),(R u76 Z500 76)⟩,⟨(R Z1364 u28 28),Z4845,(R Z7843 u110 110),(R Z1364 u28 28)⟩,⟨Z2319,Z5439,Z2319,Z2319⟩,⟨(R u118 Z3221 118),Z6151,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z735 15),Z4340,Z7140,(R u15 Z735 15)⟩,⟨Z1528,(R Z5110 u90 90),Z1528,Z1528⟩,⟨(R u49 Z2549 49),Z5587,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,Z6338,Z3395,Z3395⟩⟩,⟨⟨Z949,Z4512,Z7284,Z949⟩,⟨(R Z1894 u38 38),Z5218,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u118 Z2801 118),Z5828,(R u118 Z2801 118),(R u118 Z2801 118)⟩,⟨Z3658,(R Z6607 u101 101),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R Z6675 u110 110),(R u65 Z28 65)⟩,⟨(R u92 Z998 92),Z4630,(R Z7374 u101 101),(R u92 Z998 92)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5255,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u118 Z2886 118),Z5855,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 Z328 79),Z4000,Z6834,(R u79 Z328 79)⟩,⟨(R u24 Z1191 24),Z4780,(R Z7729 u110 110),(R u24 Z1191 24)⟩,⟨Z2204,Z5360,Z2204,Z2204⟩,⟨Z3099,(R (R Z6062 u70 70) u98 98),Z3099,Z3099⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4230,(R Z7008 u70 70),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1447,Z4892,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5500,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),(R Z6203 u101 101),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4396 u90 90),Z7183,(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5147,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),Z5681,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3500,(R Z6504 u101 101),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R Z6714 u70 70),(R u65 Z64 65)⟩,⟨Z1048,Z4670,Z7441,Z1048⟩,⟨Z2110,Z5299,Z2110,Z2110⟩,⟨(R u113 Z2953 113),Z5910,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,Z4042,(R Z6858 u101 101),Z406⟩,⟨Z1247,Z4798,(R (R Z7763 u98 98) u110 110),Z1247⟩,⟨Z2243,Z5397,Z2243,Z2243⟩,⟨Z3118,(R (R Z6088 u70 70) u110 110),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z656 79),(R Z4260 u90 90),Z7050,(R u79 Z656 79)⟩,⟨Z1492,Z5068,Z1492,Z1492⟩,⟨(R Z2503 u110 110),(R Z5534 u90 90),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u63 Z3272 63),(R Z6255 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4440,Z7218,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1737 u38 38),Z5183,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2696 u100 100),Z5730,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3572,(R Z6547 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3859,Z6745,Z139⟩,⟨Z1084,Z4708,Z7583,Z1084⟩,⟨Z2139,Z5315,Z2139,Z2139⟩,⟨Z2997,(R Z5990 u98 98),Z2997,Z2997⟩⟩,⟨⟨Z459,Z4146,(R Z6900 u70 70),Z459⟩,⟨Z1298,(R Z4820 u90 90),(R Z7807 u101 101),Z1298⟩,⟨Z2280,Z5415,Z2280,Z2280⟩,⟨Z3196,(R Z6130 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R Z718 u70 70),Z4306,(R Z7120 u101 101),(R Z718 u70 70)⟩,⟨Z1509,Z5087,Z1509,Z1509⟩,⟨(R u113 Z2533 113),(R Z5573 u90 90),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,Z6292,Z3321,Z3321⟩⟩,⟨⟨(R Z914 u90 90),Z4486,(R (R Z7253 u98 98) u110 110),(R Z914 u90 90)⟩,⟨(R u36 Z1822 36),Z5203,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z5748,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,⟨Z3619,(R Z6572 u101 101),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3883,Z6778,(R u65 Z232 65)⟩,⟨Z1168,Z4756,(R (R Z7689 u98 98) u101 101),Z1168⟩,⟨Z2155,(R Z5337 u90 90),Z2155,Z2155⟩,⟨(R u127 Z3050 127),Z6028,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4188,(R (R Z6936 u70 70) u98 98),(R u15 Z531 15)⟩,⟨(R u92 Z1371 92),Z4853,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R (R Z2345 u101 101) u110 110),Z5456,(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨(R u63 Z3234 63),Z6158,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4348,(R Z7149 u101 101),(R u79 Z743 79)⟩,⟨Z1535,(R Z5114 u90 90),Z1535,Z1535⟩,⟨(R u113 Z2569 113),Z5606,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,Z6414,Z3420,Z3420⟩⟩,⟨⟨Z964,Z4530,Z7291,Z964⟩,⟨Z1989,(R Z5222 u90 90),Z1989,Z1989⟩,⟨(R u63 Z2820 63),Z5839,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3666,(R (R Z6615 u101 101) u110 110),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R Z6627 u101 101),(R u1 Z12 1)⟩,⟨Z970,Z4540,Z7331,Z970⟩,⟨(R Z2002 u40 40),(R Z5229 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2841 127),Z5844,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3978,Z6790,(R Z269 u38 38)⟩,⟨(R Z1179 u88 88),Z4766,(R Z7696 u98 98),(R Z1179 u88 88)⟩,⟨Z2178,Z5344,Z2178,Z2178⟩,⟨(R u127 Z3062 127),(R Z6035 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4198 u90 90),(R (R Z6982 u70 70) u98 98),(R u79 Z550 79)⟩,⟨(R u92 Z1425 92),Z4858,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2355,Z5462,Z2355,Z2355⟩,⟨(R u63 Z3241 63),Z6170,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4358,(R Z7163 u110 110),(R u79 Z748 79)⟩,⟨Z1546,Z5134,Z1546,Z1546⟩,⟨Z2594,Z5639,Z2594,Z2594⟩,⟨Z3460,Z6430,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3742,Z6688,Z35⟩,⟨(R u92 Z1010 92),Z4648,(R Z7392 u110 110),(R u92 Z1010 92)⟩,⟨Z2083,Z5264,Z2083,Z2083⟩,⟨(R u118 (R u104 Z2899 104) 118),Z5860,(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4018,(R (R Z6840 u98 98) u101 101),(R u79 Z341 79)⟩,⟨(R u24 Z1196 24),(R Z4785 u90 90),(R Z7738 u98 98),(R u24 Z1196 24)⟩,⟨Z2223,Z5367,Z2223,Z2223⟩,⟨(R u92 Z3107 92),(R (R Z6070 u70 70) u101 101),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4238,(R (R Z7031 u70 70) u110 110),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1470,Z4901,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5510 u90 90),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R Z6219 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4410 u90 90),Z7191,(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1629 u28 28),Z5169,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u36 Z2663 36),Z5695,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3524,(R Z6520 u110 110),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,(R Z6722 u70 70),(R u1 Z92 1)⟩,⟨Z1063,Z4682,(R Z7450 u98 98),Z1063⟩,⟨Z2121,Z5304,Z2121,Z2121⟩,⟨Z2965,(R Z5956 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z4124,Z6873,(R u1 Z426 1)⟩,⟨Z1280,Z4805,Z7782,Z1280⟩,⟨(R u36 Z2250 36),Z5402,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3151 127),(R Z6099 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,Z4272,Z7067,Z669⟩,⟨Z1497,Z5073,Z1497,Z1497⟩,⟨(R u49 Z2515 49),(R Z5539 u90 90),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),Z6270,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4452,(R Z7238 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1783,Z5190,Z1783,Z1783⟩,⟨(R u49 Z2717 49),Z5736,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3589,(R (R Z6553 u98 98) u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z173,Z3866,Z6753,Z173⟩,⟨Z1107,Z4722,(R Z7596 u98 98),Z1107⟩,⟨Z2144,Z5323,Z2144,Z2144⟩,⟨(R Z3013 u90 90),(R Z5999 u101 101),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z483 u12 12),Z4164,(R (R Z6907 u70 70) u98 98),(R Z483 u12 12)⟩,⟨(R Z1310 u28 28),(R Z4825 u90 90),(R Z7816 u101 101),(R Z1310 u28 28)⟩,⟨Z2295,(R Z5420 u90 90),Z2295,Z2295⟩,⟨(R Z3202 u54 54),Z6136,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z4316 u90 90),Z7127,(R (R Z723 u70 70) u110 110)⟩,⟨Z1514,Z5095,Z1514,Z1514⟩,⟨(R u113 Z2538 113),(R Z5579 u90 90),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,(R Z6319 u101 101),Z3327,Z3327⟩⟩,⟨⟨Z926,Z4496,Z7264,Z926⟩,⟨(R u36 Z1833 36),(R Z5208 u90 90),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u118 (R u102 Z2793 102) 118),Z5817,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,⟨Z3639,(R Z6587 u110 110),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,Z6656,(R u65 Z21 65)⟩,⟨(R u24 Z976 24),Z4548,(R (R Z7354 u98 98) u101 101),(R u24 Z976 24)⟩,⟨(R Z2029 u101 101),(R Z5234 u90 90),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u127 Z2850 127),Z5848,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3986,Z6813,(R Z273 u38 38)⟩,⟨(R u24 Z1184 24),(R Z4770 u90 90),(R Z7709 u101 101),(R u24 Z1184 24)⟩,⟨(R (R Z2187 u98 98) u110 110),Z5349,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3085,(R Z6042 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z593 76),Z4206,(R Z6991 u70 70),(R u76 Z593 76)⟩,⟨(R u92 Z1429 92),Z4885,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2364,Z5490,Z2364,Z2364⟩,⟨(R u127 Z3249 127),Z6192,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4366,(R Z7169 u110 110),(R u79 Z752 79)⟩,⟨Z1550,Z5140,Z1550,Z1550⟩,⟨(R u113 Z2621 113),Z5650,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,Z6438,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R Z6697 u110 110),(R u1 Z40 1)⟩,⟨(R Z1019 u88 88),Z4656,Z7417,(R Z1019 u88 88)⟩,⟨Z2096,Z5286,Z2096,Z2096⟩,⟨(R u49 Z2926 49),Z5864,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z349,Z4028,(R Z6845 u98 98),Z349⟩,⟨(R u24 Z1200 24),Z4791,(R Z7754 u98 98),(R u24 Z1200 24)⟩,⟨Z2235,Z5371,Z2235,Z2235⟩,⟨Z3111,(R Z6079 u70 70),Z3111,Z3111⟩⟩,⟨⟨(R u15 Z621 15),Z4246,Z7040,(R u15 Z621 15)⟩,⟨Z1479,Z5058,Z1479,Z1479⟩,⟨(R Z2475 u40 40),(R Z5521 u90 90),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3265 63),Z6231,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4418 u90 90),Z7196,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1659,Z5175,Z1659,Z1659⟩,⟨(R u36 Z2667 36),Z5702,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3546,(R Z6534 u98 98),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,Z6731,(R u65 Z117 65)⟩,⟨Z1074,Z4692,(R Z7463 u101 101),Z1074⟩,⟨Z2131,Z5308,Z2131,Z2131⟩,⟨Z2980,Z5964,Z2980,Z2980⟩⟩,⟨⟨(R u65 Z441 65),Z4132,(R Z6878 u110 110),(R u65 Z441 65)⟩,⟨(R Z1286 u90 90),Z4809,(R Z7787 u110 110),(R Z1286 u90 90)⟩,⟨(R u36 Z2259 36),Z5406,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3162 127),Z6104,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,Z4292,(R Z7097 u98 98),Z689⟩,⟨Z1502,Z5077,Z1502,Z1502⟩,⟨(R u113 Z2526 113),(R Z5563 u90 90),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3297 127),(R Z6278 u110 110),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z887,Z4462,Z7243,Z887⟩,⟨(R Z1812 u100 100),(R Z5194 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z5740,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3596,(R Z6558 u98 98),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3875,(R Z6760 u110 110),(R u76 Z181 76)⟩,⟨(R (R Z1123 u70 70) u88 88),Z4730,Z7604,(R (R Z1123 u70 70) u88 88)⟩,⟨Z2148,(R Z5327 u90 90),Z2148,Z2148⟩,⟨(R Z3017 u90 90),(R Z6015 u110 110),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z492,Z4170,(R Z6912 u70 70),Z492⟩,⟨Z1357,Z4835,(R Z7837 u110 110),Z1357⟩,⟨Z2303,(R Z5428 u90 90),Z2303,Z2303⟩,⟨(R u118 Z3212 118),Z6147,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z730 15),Z4324,(R (R Z7133 u98 98) u110 110),(R u15 Z730 15)⟩,⟨Z1518,(R Z5103 u90 90),Z1518,Z1518⟩,⟨(R u49 Z2543 49),(R Z5584 u90 90),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,Z6332,Z3375,Z3375⟩⟩,⟨⟨Z940,Z4504,(R Z7279 u110 110),Z940⟩,⟨Z1885,Z5215,Z1885,Z1885⟩,⟨(R u118 Z2797 118),Z5823,(R u118 Z2797 118),(R u118 Z2797 118)⟩,⟨Z3652,Z6598,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,Z6671,(R u65 Z25 65)⟩,⟨(R u24 Z983 24),Z4624,(R Z7361 u98 98),(R u24 Z983 24)⟩,⟨(R u104 Z2064 104),Z5251,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u24 Z2866 24),Z5852,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3994 u90 90),Z6830,(R u15 Z315 15)⟩,⟨(R u24 Z1188 24),Z4776,Z7724,(R u24 Z1188 24)⟩,⟨Z2192,Z5355,Z2192,Z2192⟩,⟨(R Z3095 u28 28),(R Z6051 u70 70),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u76 Z600 76),Z4224,(R (R Z6998 u70 70) u98 98),(R u76 Z600 76)⟩,⟨(R u92 (R u76 Z1439 76) 92),Z4889,(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨(R Z2372 u38 38),Z5496,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3253 127),Z6198,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4378 u90 90),(R Z7178 u98 98),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5144,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),Z5660,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,(R Z6496 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,Z6707,(R u1 Z44 1)⟩,⟨Z1032,Z4664,(R Z7434 u98 98),Z1032⟩,⟨Z2107,Z5295,Z2107,Z2107⟩,⟨(R u113 Z2946 113),Z5871,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4036,(R Z6852 u110 110),(R u104 Z386 104)⟩,⟨Z1235,Z4795,(R (R Z7759 u98 98) u110 110),Z1235⟩,⟨Z2240,Z5393,Z2240,Z2240⟩,⟨(R u92 Z3115 92),(R Z6084 u70 70),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u79 Z646 79),Z4254,Z7047,(R u79 Z646 79)⟩,⟨Z1483,Z5065,Z1483,Z1483⟩,⟨(R Z2479 u40 40),(R Z5529 u90 90),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3269 63),Z6244,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4426,Z7201,(R u79 Z794 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5179,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2691,Z5726,Z2691,Z2691⟩,⟨Z3563,(R (R Z6539 u98 98) u101 101),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,Z6739,(R u65 Z128 65)⟩,⟨(R u24 Z1078 24),Z4700,(R Z7485 u110 110),(R u24 Z1078 24)⟩,⟨Z2136,Z5312,Z2136,Z2136⟩,⟨Z2989,Z5980,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z450 65),Z4140,(R Z6890 u70 70),(R u65 Z450 65)⟩,⟨Z1295,(R Z4814 u90 90),(R Z7793 u110 110),Z1295⟩,⟨Z2274,Z5412,Z2274,Z2274⟩,⟨(R u127 Z3166 127),Z6120,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z695,Z4300,Z7106,Z695⟩,⟨Z1506,Z5084,Z1506,Z1506⟩,⟨(R u113 Z2530 113),(R Z5568 u90 90),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3317,Z6284,Z3317,Z3317⟩⟩,⟨⟨(R Z911 u90 90),Z4472,(R Z7248 u98 98),(R Z911 u90 90)⟩,⟨Z1817,Z5200,Z1817,Z1817⟩,⟨(R u118 Z2781 118),Z5744,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3616,(R Z6567 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3880,Z6774,(R u1 Z200 1)⟩,⟨(R u24 Z1135 24),Z4753,(R Z7629 u110 110),(R u24 Z1135 24)⟩,⟨Z2152,(R Z5333 u90 90),Z2152,Z2152⟩,⟨(R u63 Z3037 63),Z6020,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z503,Z4180,(R Z6927 u70 70),Z503⟩,⟨(R Z1366 u28 28),Z4846,(R Z7845 u110 110),(R Z1366 u28 28)⟩,⟨(R (R Z2342 u101 101) u110 110),Z5440,(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨(R Z3226 u110 110),Z6152,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z737 15),Z4342,(R Z7141 u110 110),(R u15 Z737 15)⟩,⟨Z1529,(R Z5111 u90 90),Z1529,Z1529⟩,⟨(R u49 Z2550 49),Z5602,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,Z6340,Z3412,Z3412⟩⟩,⟨⟨Z950,Z4522,Z7286,Z950⟩,⟨(R Z1896 u38 38),Z5219,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,Z5832,Z2806,Z2806⟩,⟨Z3661,(R Z6608 u101 101),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3724,(R Z6676 u110 110),(R u65 Z30 65)⟩,⟨Z999,Z4632,Z7385,Z999⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5260,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u118 (R u104 Z2888 104) 118),Z5856,(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩⟩,⟨⟨(R u79 Z331 79),Z4002,(R Z6835 u110 110),(R u79 Z331 79)⟩,⟨(R u24 Z1192 24),Z4781,Z7731,(R u24 Z1192 24)⟩,⟨Z2209,Z5361,Z2209,Z2209⟩,⟨Z3100,(R (R Z6063 u70 70) u98 98),Z3100,Z3100⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4231,(R (R Z7013 u70 70) u101 101),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1452,Z4894,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5503,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6204 u101 101),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4398 u90 90),(R Z7184 u110 110),(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5165,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),Z5688,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,Z6512,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R Z6715 u70 70),(R u65 Z69 65)⟩,⟨Z1051,Z4672,Z7443,Z1051⟩,⟨Z2112,Z5300,Z2112,Z2112⟩,⟨(R u113 Z2955 113),(R Z5922 u101 101),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4044,(R (R Z6859 u101 101) u110 110),(R u1 Z414 1)⟩,⟨Z1259,(R Z4799 u90 90),(R (R Z7765 u98 98) u110 110),Z1259⟩,⟨(R u36 Z2244 36),Z5398,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3124,(R Z6090 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),Z4262,Z7052,(R u79 Z657 79)⟩,⟨Z1493,Z5069,Z1493,Z1493⟩,⟨(R u49 Z2509 49),(R Z5535 u90 90),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),(R Z6256 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4442,Z7222,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,Z5185,Z1765,Z1765⟩,⟨(R Z2697 u100 100),Z5732,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3574,(R Z6548 u98 98),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z6747,Z141⟩,⟨(R u24 Z1087 24),Z4710,(R Z7584 u110 110),(R u24 Z1087 24)⟩,⟨Z2140,Z5316,Z2140,Z2140⟩,⟨Z3002,(R Z5991 u98 98),Z3002,Z3002⟩⟩,⟨⟨Z465,Z4148,(R Z6901 u70 70),Z465⟩,⟨Z1305,(R Z4821 u90 90),(R (R Z7808 u101 101) u110 110),Z1305⟩,⟨(R u76 Z2281 76),Z5416,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3198 u54 54),(R Z6131 u98 98),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4308,Z7122,(R (R Z719 u70 70) u110 110)⟩,⟨Z1510,(R Z5088 u90 90),Z1510,Z1510⟩,⟨(R u113 Z2534 113),(R Z5574 u90 90),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,Z6306,Z3323,Z3323⟩⟩,⟨⟨(R Z915 u90 90),Z4488,(R Z7254 u98 98),(R Z915 u90 90)⟩,⟨(R u36 Z1826 36),Z5204,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u118 (R u102 Z2789 102) 118),Z5749,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,⟨Z3620,Z6578,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3885,Z6782,(R u65 Z237 65)⟩,⟨Z1171,Z4757,(R Z7691 u98 98),Z1171⟩,⟨Z2156,(R Z5338 u90 90),Z2156,Z2156⟩,⟨(R u127 Z3051 127),(R Z6030 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4190,(R Z6937 u70 70),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u92 Z1375 92),Z4854,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2349,Z5457,Z2349,Z2349⟩,⟨(R u63 Z3235 63),Z6159,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4350,(R Z7151 u101 101),(R u79 Z744 79)⟩,⟨Z1536,Z5116,Z1536,Z1536⟩,⟨(R u113 Z2571 113),Z5607,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3451,Z6416,Z3451,Z3451⟩⟩,⟨⟨Z965,Z4532,Z7296,Z965⟩,⟨Z1990,(R Z5223 u90 90),Z1990,Z1990⟩,⟨(R u63 Z2826 63),Z5840,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3668,(R (R Z6616 u101 101) u110 110),Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37557 ok37557)
