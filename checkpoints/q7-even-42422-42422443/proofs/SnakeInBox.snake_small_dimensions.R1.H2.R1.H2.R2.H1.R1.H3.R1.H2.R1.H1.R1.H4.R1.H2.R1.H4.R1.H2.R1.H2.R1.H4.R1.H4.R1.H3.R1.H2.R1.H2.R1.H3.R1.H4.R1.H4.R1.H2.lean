import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s29098 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 2214830097) (lf 1080943083460100112) (lf 2214830097) (lf 2214830097)) (node (lf 9298023808194401632412) (lf 981897976518230094) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16980517093) (lf 8560036922513145774088) (lf 16980517093) (lf 16980517093))) (node (node (lf 79174032212100) (lf 138546787147800) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816082649227) (lf 138546787303448) (lf 102816082649227) (lf 102816082649227)) (node (lf 129207314800843) (lf 1004411577950584844) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 8117504218126684389388) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907356971112272592904) (lf 131954482479156) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 32439284441139) (lf 783720899605282860) (lf 32439284441139) (lf 32439284441139)) (node (lf 134155184259220) (lf 1004423674323501094) (lf 134155184259220) (lf 134155184259220)) (node (lf 8658067577) (lf 8117369123332002562084) (lf 8658067577) (lf 8658067577))) (node (node (lf 85232590957988797898440714) (lf 702640710196887568) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 66524816023605) (lf 9298023799943902789678) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876163) (lf 1004413780866187334) (lf 1876163) (lf 1876163)) (node (lf 3408193) (lf 8560136024794692288562) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 837764092583575576) (lf 1351843) (lf 1351843)) (node (lf 869299194305118368) (lf 131949449314400) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175194343) (lf 9002902895471056437256) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 1080971123422527516) (lf 13624369291) (lf 13624369291)) (node (lf 4094009357) (lf 774704903586414620) (lf 4094009357) (lf 4094009357)) (node (lf 61028197556239) (lf 122605479165972) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980599027) (lf 8560036929110215540756) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570224147) (lf 981890282822516800) (lf 5570224147) (lf 5570224147)) (node (lf 33538661834789) (lf 819749696624312364) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003542139091) (lf 1004403883919212594) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227907) (lf 8117414159328276348964) (lf 3227907) (lf 3227907))) (node (node (lf 51129237020685) (lf 8043555114444149587984) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 1080963973643681844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 1099000918181838922) (lf 7852564549) (lf 7852564549)) (node (lf 3244363) (lf 8560226100085774745656) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 878304191582781456) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 1080959575597105176) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1459221259480481796) (lf 1004393985495842824) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1153054011731804368) (lf 6789140486433576091660) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 95118293082253) (lf 107213927219244) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049810471) (lf 85769960456220) (lf 61026049810471) (lf 61026049810471)) (node (lf 1513271053890756624) (lf 1004403882979688484) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 114852675792889672658288700) (lf 8560136008302017871892) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944596496389) (lf 119859854393430) (lf 15944596496389) (lf 15944596496389)) (node (lf 93091568007182266614972436) (lf 927836087681400876) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1567320846489067548) (lf 1004413779926663224) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3408153) (lf 6936741474914936373286) (lf 3408153) (lf 3408153))) (node (node (lf 103914386137229) (lf 864770297587728400) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026797) (lf 6443155508) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638257863) (lf 1099005860212703327) (lf 15638257863) (lf 15638257863)) (node (lf 3293523) (lf 990906273405468740) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9597689991) (lf 94568939094040) (lf 9597689991) (lf 9597689991)) (node (lf 303113) (lf 102260353220632) (lf 303113) (lf 303113)) (node (lf 1908945) (lf 1044940126038065160) (lf 1908945) (lf 1908945)) (node (lf 16309182643) (lf 9002776796880513089548) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 95668451147822) (lf 13892722831) (lf 13892722831)) (node (lf 925743) (lf 1080949679992782876) (lf 925743) (lf 925743)) (node (lf 12470512451469747699730) (lf 1098968476817285156) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2105595) (lf 7674593222366639472676) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 1135039060579942512) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 864786790262145070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 70925010313297) (lf 1099000917242314812) (lf 70925010313297) (lf 70925010313297)) (node (lf 3162411) (lf 8560118005998136262698) (lf 3162411) (lf 3162411))) (node (node (lf 1319067) (lf 8855301925681393827856) (lf 1319067) (lf 1319067)) (node (lf 68723570810925) (lf 1135009369001033786) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449960523) (lf 8559955857719852957704) (lf 7449960523) (lf 7449960523)) (lf 3473761)))) (node (node (node (node (lf 90119) (lf 3449251) (lf 90119) (lf 90119)) (node (lf 4362346521) (lf 85765396856856) (lf 4362346521) (lf 4362346521)) (node (lf 516155) (lf 1080977168320561230) (lf 516155) (lf 516155)) (node (lf 16980517037) (lf 8117369107938839773192) (lf 16980517037) (lf 16980517037))) (node (node (lf 5033271307) (lf 783715955829489692) (lf 5033271307) (lf 5033271307)) (node (lf 8633859947400709554314) (lf 1135026961187029016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1810635) (lf 1004423672578670604) (lf 1810635) (lf 1810635)) (node (lf 66528440393785) (lf 9003056020057410568204) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 114908697043081) (lf 1080971125167358006) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816619585683) (lf 819749693805723692) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248672278) (lf 1099000915765919782) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8658034801) (lf 828752495953510436) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698127515) (lf 702640712478588944) (lf 14698127515) (lf 14698127515)) (node (lf 4362543129) (lf 1080959575597432878) (lf 4362543129) (lf 4362543129)) (node (lf 1892547) (lf 1004423676470984774) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 8560226096787239862322) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 981879282806915096) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119008) (lf 122605479125012) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943791) (lf 8560280116893024223240) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957921293) (lf 1135014318951071772) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234469) (lf 774704905868115996) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092566125297806) (lf 1004417076045676564) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315739) (lf 9002776801278559600660) (lf 16846315739) (lf 16846315739))) (node (node (lf 10134659219) (lf 1080969474624847936) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412517) (lf 837764095133827116) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191345281055680184474) (lf 1004413779524010034) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326211) (lf 990882084149559332) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280084) (lf 9297933711458680799248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001394393267) (lf 102261024309300) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443580645) (lf 1004423677142073424) (lf 16443580645) (lf 16443580645)) (node (lf 3457359) (lf 1044938474622844988) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074084997) (lf 927831143100301328) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 105557411659800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504854511682) (lf 1004403881100640264) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986896979) (lf 7453223273088327909388) (lf 7986896979) (lf 7986896979))) (node (node (lf 11610988677) (lf 107213927415852) (lf 11610988677) (lf 11610988677)) (node (lf 131403384938639) (lf 837755300651417628) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948559) (lf 891802892548751396) (lf 16174948559) (lf 16174948559)) (node (lf 16980599005) (lf 8117477200926966628372) (lf 16980599005) (lf 16980599005))) (node (node (lf 10182836931263069331474) (lf 13087211606) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 93696104730989123407855654) (lf 1080958476085805100) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853149) (lf 1044957721445335096) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 8560118003799113007142) (lf 3391773) (lf 3391773))) (node (node (lf 6936696433977169445004) (lf 1080943082922737680) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 33539064504349) (lf 1135026961187029044) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781959) (lf 6124949611188743929864) (lf 16577781959) (lf 16577781959)) (node (lf 3539287) (lf 9003002008747719229510) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208351879) (lf 13086654488) (lf 11208351879) (lf 11208351879)) (node (lf 7046733833) (lf 105558888153112) (lf 7046733833) (lf 7046733833)) (node (lf 127557309087880) (lf 1098953083654496264) (lf 127557309087880) (lf 127557309087880)) (node (lf 68727597867109) (lf 6936804511016068513804) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892706439) (lf 95668451344430) (lf 13892706439) (lf 13892706439)) (node (lf 532525) (lf 981870488727535644) (lf 532525) (lf 532525)) (node (lf 14698569875) (lf 860285396503117862) (lf 14698569875) (lf 14698569875)) (node (lf 2105535) (lf 6789167521225479897124) (lf 2105535) (lf 2105535))) (node (node (lf 18143619751945) (lf 783705503086870544) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737953558581) (lf 1080959575597154350) (lf 35737953558581) (lf 35737953558581)) (node (lf 106390194929471084095471648) (lf 122609103093828) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3309875) (lf 7453331375972059414570) (lf 3309875) (lf 3309875))) (node (node (lf 1826977) (lf 8855364976076177129488) (lf 1826977) (lf 1826977)) (node (lf 106115557187757) (lf 927847082797678656) (lf 106115557187757) (lf 106115557187757)) (node (lf 1958123) (lf 6567779555349635563528) (lf 1958123) (lf 1958123)) (lf 3162467)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 981870486713761816) (lf 10805813393) (lf 10805813393)) (node (lf 1564859) (lf 8053850198) (lf 1564859) (lf 1564859)) (node (lf 2072749) (lf 8117396129536604045320) (lf 2072749) (lf 2072749))) (node (node (lf 5033385995) (lf 837759151358033948) (lf 5033385995) (lf 5033385995)) (node (lf 3020251173) (lf 131949449314328) (lf 3020251173) (lf 3020251173)) (node (lf 1810573) (lf 1004392886789505044) (lf 1810573) (lf 1810573)) (node (lf 13872496543863466164280) (lf 6936714443421567451156) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 936828446616682632) (lf 107214866743354) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 837769598262853778) (lf 94563771777068) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398278171) (lf 122606955561002) (lf 51133398278171) (lf 51133398278171)) (node (lf 8657838145) (lf 8117396144929766834212) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698111115) (lf 9297861653864642740240) (lf 14698111115) (lf 14698111115)) (node (lf 12886417590) (lf 1080959575597514798) (lf 12886417590) (lf 12886417590)) (node (lf 1925283) (lf 1099000917913403462) (lf 1925283) (lf 1925283)) (node (lf 3260741) (lf 846777889579302968) (lf 3260741) (lf 3260741)))) (node (node (node (lf 872488965) (lf 878287698908119056) (lf 872488965) (lf 872488965)) (node (lf 125355869642914) (lf 1135001672419213336) (lf 125355869642914) (lf 125355869642914)) (node (lf 614467) (lf 14965833791) (lf 614467) (lf 614467)) (node (lf 8855513644349823500462) (lf 6936642381429482881036) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887652997285959254020) (lf 107213926858796) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103915460010125) (lf 783712105122873372) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192783) (lf 1044957719029415956) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846119099) (lf 7674647256766074994708) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013723795) (lf 1135012670153392192) (lf 12013723795) (lf 12013723795)) (node (lf 64325524332597) (lf 7600923344060025405484) (lf 64325524332597) (lf 64325524332597)) (node (lf 1810525) (lf 1044957721042681906) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 8560181053094384680996) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186389) (lf 7600842263873569800208) (lf 103914386186389) (lf 103914386186389)) (node (lf 102816351084699) (lf 1080969471201902644) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443547813) (lf 1099000918584492112) (lf 16443547813) (lf 16443547813)) (node (lf 3211601) (lf 8560199080687033729084) (lf 3211601) (lf 3211601)))) (node (node (node (lf 738671712145571973) (lf 89619862126608) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 7046750245) (lf 6442876952) (lf 7046750245) (lf 7046750245)) (node (lf 15503843527) (lf 891787499385962504) (lf 15503843527) (lf 15503843527)) (node (lf 16577896691) (lf 8560027917512914272268) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 107214061076526) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664227982) (lf 8855301932278463594524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712273) (lf 936838887815766052) (lf 1712273) (lf 1712273)) (node (lf 17249050813) (lf 8560280123490093989908) (lf 17249050813) (lf 17249050813))) (node (node (lf 10537312403) (lf 119859854639194) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957911) (lf 9298140892434703007788) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353181) (lf 1004411581171810364) (lf 16980353181) (lf 16980353181)) (node (lf 3359007) (lf 8560136018197622521894) (lf 3359007) (lf 3359007))) (node (node (lf 8117414155484147122316) (lf 8855256889685120040976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860061) (lf 131949449314356) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908841) (lf 8117197971152999383048) (lf 1908841) (lf 1908841)) (lf 3539291))) (node (node (node (lf 13356032135) (lf 10939449368) (lf 13356032135) (lf 13356032135)) (node (lf 7046897673) (lf 105561169854488) (lf 7046897673) (lf 7046897673)) (node (lf 12175256455500754599946) (lf 1004392886252634124) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13724936101522781798452) (lf 846753700323491852) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1140973581) (lf 107214866432052) (lf 1140973581) (lf 1140973581)) (node (lf 7583834157) (lf 1080949680529866780) (lf 7583834157) (lf 7583834157)) (node (lf 2007251) (lf 1004406082137194534) (lf 2007251) (lf 2007251)) (node (lf 2056383) (lf 7674611236765148987428) (lf 2056383) (lf 2056383))) (node (node (lf 10330428896601853558792) (lf 927820693310210064) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543159) (lf 7084387489496965791790) (lf 4362543159) (lf 4362543159)) (node (lf 942181) (lf 122609640030276) (lf 942181) (lf 942181)) (node (lf 3424567) (lf 8117477213021594533930) (lf 3424567) (lf 3424567))) (node (node (lf 1826971) (lf 1080943082923016208) (lf 1826971) (lf 1826971)) (node (lf 139100906021037) (lf 8855419045659984740416) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040943787) (lf 8117306057544056471560) (lf 16040943787) (lf 16040943787)) (lf 3506539)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 1134992876326060056) (lf 303139) (lf 303139)) (node (lf 4362575929) (lf 1080983764853325914) (lf 4362575929) (lf 4362575929)) (node (lf 7584210991) (lf 8117414143935113560072) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 107212853395484) (lf 11476770955) (lf 11476770955)) (node (lf 24741897609229) (lf 774704901304713244) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028331806795) (lf 1004400583371014164) (lf 61028331806795) (lf 61028331806795)) (node (lf 8389615707) (lf 8117306064141126238228) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 1135009371618508858) (lf 1204243) (lf 1204243)) (node (lf 33538930286643) (lf 94566053478444) (lf 33538930286643) (lf 33538930286643)) (node (lf 67626072694811) (lf 1004423674591936554) (lf 67626072694811) (lf 67626072694811)) (node (lf 141304157569216) (lf 7305757420083579682852) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 51129237069845) (lf 6862963493724590800912) (lf 51129237069845) (lf 51129237069845)) (node (lf 12886417590) (lf 9298239972726016966702) (lf 12886417590) (lf 12886417590)) (node (lf 1876069) (lf 1004423676739420234) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 936849882932084792) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 878297594512916496) (lf 1409392645) (lf 1409392645)) (node (lf 3691372583) (lf 927837185984806936) (lf 3691372583) (lf 3691372583)) (node (lf 1728707) (lf 1004379691844468744) (lf 1728707) (lf 1728707)) (node (lf 13577380161132323209296) (lf 9002677717688710758412) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10537246859) (lf 927848737165393964) (lf 10537246859) (lf 10537246859)) (node (lf 846771849111306380) (lf 85767678754844) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513271053890756686) (lf 1004393987374891044) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 68727731888189) (lf 7674674278363839266836) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 14161436819) (lf 1080977171206242382) (lf 14161436819) (lf 14161436819)) (node (lf 33538661720085) (lf 864785694508711980) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057693) (lf 101161445654584) (lf 68725987057693) (lf 68725987057693)) (node (lf 3277077) (lf 9002947946860493013028) (lf 3277077) (lf 3277077))) (node (node (lf 88521223348365) (lf 783705508053106704) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224227824150619963546) (lf 113256140750900) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274535) (lf 1098993765584724050) (lf 7047274535) (lf 7047274535)) (node (lf 3342673) (lf 9002947960054632546364) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2617368583) (lf 107212048367632) (lf 2617368583) (lf 2617368583)) (node (lf 3825524745) (lf 864791188308672536) (lf 3825524745) (lf 3825524745)) (node (lf 14027382921) (lf 936823495659749384) (lf 14027382921) (lf 14027382921)) (node (lf 16577880275) (lf 8560036924712169029644) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 878307492130979886) (lf 5301985295) (lf 5301985295)) (node (lf 3154485265) (lf 927827291588378652) (lf 3154485265) (lf 3154485265)) (node (lf 63228026216531) (lf 1004423674189283364) (lf 63228026216531) (lf 63228026216531)) (node (lf 1056887) (lf 6789149506826970382372) (lf 1056887) (lf 1056887))) (node (node (lf 3691192343) (lf 13087211616) (lf 3691192343) (lf 3691192343)) (node (lf 100617327796375) (lf 1080958476622889004) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 1004417078730031164) (lf 778327) (lf 778327)) (node (lf 3260709) (lf 8560226090190170095654) (lf 3260709) (lf 3260709))) (node (node (lf 516129) (lf 8855274904083629555728) (lf 516129) (lf 516129)) (node (lf 35738221912093) (lf 7600923351756606799930) (lf 35738221912093) (lf 35738221912093)) (node (lf 16175145191) (lf 6567707497755597504520) (lf 16175145191) (lf 16175145191)) (lf 3318163))) (node (node (node (lf 1677860873) (lf 131952334995480) (lf 1677860873) (lf 1677860873)) (node (lf 90068884478223274941366282) (lf 1080977167783411736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698537163) (lf 1004403881369075724) (lf 14698537163) (lf 14698537163)) (node (lf 138554908754148) (lf 7748479264659274694668) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1140957193) (lf 13086933044) (lf 1140957193) (lf 1140957193)) (node (lf 925713) (lf 7084333445201925619756) (lf 925713) (lf 925713)) (node (lf 2007261) (lf 1004413778718703654) (lf 2007261) (lf 2007261)) (node (lf 1958079) (lf 6789203550022498926628) (lf 1958079) (lf 1958079))) (node (node (lf 3959660571) (lf 79172890460176) (lf 3959660571) (lf 3959660571)) (node (lf 8120639543) (lf 8043645202929371578414) (lf 8120639543) (lf 8120639543)) (node (lf 106994141370981130044981282) (lf 127558314950724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522875) (lf 9002839868166017318962) (lf 3522875) (lf 3522875))) (node (node (lf 1826959) (lf 9298140877041540218896) (lf 1826959) (lf 1826959)) (node (lf 139101174472861) (lf 9298239982621621616704) (lf 139101174472861) (lf 139101174472861)) (node (lf 1974507) (lf 6936723444023752441864) (lf 1974507) (lf 1974507)) (lf 3482023))))) (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 4362346525) (lf 9298239956233342550032) (lf 4362346525) (lf 4362346525)) (node (lf 1135011022429847708) (lf 1080977167783559246) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1974501) (lf 9002758780282980319240) (lf 1974501) (lf 1974501))) (node (node (lf 1138699) (lf 138551552344088) (lf 1138699) (lf 1138699)) (node (lf 129205167055019) (lf 119853210615832) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 909804096918732812) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880247) (lf 8560226075896518934540) (lf 16577880247) (lf 16577880247))) (node (node (lf 79724190736521) (lf 138551552344116) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031319406406334308386) (lf 8855220876281263800364) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 65426781003847) (lf 1044940128051331110) (lf 65426781003847) (lf 65426781003847)) (node (lf 8658067569) (lf 8560090981101837107236) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 6862891436130552741904) (lf 10537361555) (lf 10537361555)) (node (lf 3825639449) (lf 927837186521940014) (lf 3825639449) (lf 3825639449)) (node (lf 1876131) (lf 936857580520210502) (lf 1876131) (lf 1876131)) (node (lf 3440961) (lf 9002857882564526833714) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 864785690750451736) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 1135039055815114848) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175194319) (lf 9002920909869565952008) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624500363) (lf 107212853674012) (lf 13624500363) (lf 13624500363)) (node (lf 33538124849165) (lf 8043555121041219354652) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465358) (lf 1004411578487455764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980599019) (lf 9002758786880050085908) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422773267) (lf 981891934036115520) (lf 3422773267) (lf 3422773267)) (node (lf 33538661834773) (lf 8855256905078282829868) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003407855819) (lf 1004406082942500914) (lf 138003407855819) (lf 138003407855819)) (node (lf 3285391) (lf 8560136017098110894116) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569877) (lf 774698307187736592) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550600218) (lf 100063611633716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 945870277333106768) (lf 7852564517) (lf 7852564517)) (node (lf 3260747) (lf 9002947957855609290808) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630814725) (lf 864780748316999696) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652258) (lf 95665565057048) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1459221259480481796) (lf 1004396184519131144) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990771) (lf 6936714439023520940044) (lf 1990771) (lf 1990771))) (node (node (lf 10537279629) (lf 1080958479508570156) (lf 10537279629) (lf 10537279629)) (node (lf 96218744414351) (lf 1134992876326256668) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712335) (lf 1004406082002976804) (lf 1712335) (lf 1712335)) (node (lf 14020102025499227422780) (lf 9002857866071852417044) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 29139004497941) (lf 10939531350) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 8855364991469339918380) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810651) (lf 1004417078461595704) (lf 1810651) (lf 1810651)) (node (lf 3424537) (lf 7674647266661679644710) (lf 3424537) (lf 3424537))) (node (node (lf 121506572181645) (lf 927820693310439440) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222026781) (lf 131948912230452) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257831) (lf 1099005867393450088) (lf 15638257831) (lf 15638257831)) (node (lf 3359063) (lf 1044949469739221060) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10134560903) (lf 107213926793240) (lf 10134560903) (lf 10134560903)) (node (lf 860197) (lf 981886979388424216) (lf 860197) (lf 860197)) (node (lf 1712265) (lf 1044909887320743944) (lf 1712265) (lf 1712265)) (node (lf 9224480056519836713138) (lf 6936777489418304241676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 107214061436974) (lf 11745222795) (lf 11745222795)) (node (lf 4362461201) (lf 85769960734748) (lf 4362461201) (lf 4362461201)) (node (lf 12470512453668770955282) (lf 1099000915631702052) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2105591) (lf 8117315080136474017828) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 138551552344184) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 927837185984856110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 70925010313249) (lf 108858027065412) (lf 70925010313249) (lf 70925010313249)) (node (lf 3326251) (lf 9002839863767970807850) (lf 3326251) (lf 3326251))) (node (node (lf 1319063) (lf 864770301345923088) (lf 1319063) (lf 1319063)) (node (lf 68723570810909) (lf 1080966173204283450) (lf 68723570810909) (lf 68723570810909)) (node (lf 8255266891) (lf 9002677715489687502856) (lf 8255266891) (lf 8255266891)) (lf 3490145)))) (node (node (node (node (lf 155655) (lf 3506553) (lf 155655) (lf 155655)) (node (lf 6509830169) (lf 864776894657298456) (lf 6509830169) (lf 6509830169)) (node (lf 516151) (lf 9298239990318203011150) (lf 516151) (lf 516151)) (node (lf 1974445) (lf 9002812823478508863496) (lf 1974445) (lf 1974445))) (node (node (lf 2885804043) (lf 878297595318222876) (lf 2885804043) (lf 2885804043)) (node (lf 8633913990596238000266) (lf 131948912312344) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663117) (lf 1044912086343999500) (lf 1663117) (lf 1663117)) (node (lf 70926621122665) (lf 6272631656766815633428) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 114909770817677) (lf 864793393975787578) (lf 114909770817677) (lf 114909770817677)) (node (lf 133603213631667) (lf 837764092583641132) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248573974) (lf 1004403883382341674) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8658034785) (lf 7305739405685070168100) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627475) (lf 702640713149677584) (lf 12550627475) (lf 12550627475)) (node (lf 8120705081) (lf 95665565384750) (lf 8120705081) (lf 8120705081)) (node (lf 1892515) (lf 1044943972181205062) (lf 1892515) (lf 1892515)) (node (lf 3178821) (lf 9002947954557074407474) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 13086654499) (lf 1597587) (lf 1597587)) (node (lf 3557138469) (lf 94564442800152) (lf 3557138469) (lf 3557138469)) (node (lf 1597507) (lf 122606552866852) (lf 1597507) (lf 1597507)) (node (lf 16040911055) (lf 9003001974662858768392) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887580933094851559428) (lf 783720904101576748) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915460059277) (lf 9297933718055750565916) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125265038) (lf 1004418175557320724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315707) (lf 6789203541226405904404) (lf 16846315707) (lf 16846315707))) (node (node (lf 10403094675) (lf 1080971125838446656) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412501) (lf 8855274919476792344620) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675162) (lf 1004417078058942514) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 1044925280483311652) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280076) (lf 783705503489703952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399583387) (lf 1080966172666970164) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638241445) (lf 1044949469739343952) (lf 15638241445) (lf 15638241445)) (node (lf 3490127) (lf 1098981670956597308) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10000375941) (lf 927848735286345744) (lf 10000375941) (lf 10000375941)) (node (lf 319525) (lf 113254932578328) (lf 319525) (lf 319525)) (node (lf 12027664488512300269574) (lf 1004406080123928584) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255332435) (lf 7674584201973245181964) (lf 8255332435) (lf 8255332435))) (node (node (lf 11611119757) (lf 1135001675037114412) (lf 11611119757) (lf 11611119757)) (node (lf 855780147877691534) (lf 9297996768450533867548) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027448465) (lf 1004411579561197604) (lf 14027448465) (lf 14027448465)) (node (lf 16980598973) (lf 8117504222524730900500) (lf 16980598973) (lf 16980598973))) (node (node (lf 10182836929063844724740) (lf 138551552344150) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 94566053756972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2072797) (lf 1099000916973879352) (lf 2072797) (lf 2072797)) (node (lf 3440925) (lf 846767993974652966) (lf 3440925) (lf 3440925))) (node (node (lf 8117288054694580748428) (lf 79172890689552) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570860085) (lf 131948912312372) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781927) (lf 6567671468958578475016) (lf 16577781927) (lf 16577781927)) (node (lf 3359067) (lf 9003056057440805912656) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355835527) (lf 107214866432024) (lf 13355835527) (lf 13355835527)) (node (lf 466953) (lf 981890277923356696) (lf 466953) (lf 466953)) (node (lf 1663051) (lf 1099000913752653832) (lf 1663051) (lf 1663051)) (node (lf 68727597867061) (lf 7674674273965792755724) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892968591) (lf 107214061633582) (lf 13892968591) (lf 13892968591)) (node (lf 368657) (lf 1080949679992864796) (lf 368657) (lf 368657)) (node (lf 16309182611) (lf 1004400584578973734) (lf 16309182611) (lf 16309182611)) (node (lf 2056439) (lf 6936741473815424745508) (lf 2056439) (lf 2056439))) (node (node (lf 31337759285257) (lf 79168327057424) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655861) (lf 95665565106222) (lf 3825655861) (lf 3825655861)) (node (lf 12987084341976450596896) (lf 114355585286212) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3391797) (lf 7674692304856976687146) (lf 3391797) (lf 3391797))) (node (node (lf 1269911) (lf 927820696129224720) (lf 1269911) (lf 1269911)) (node (lf 106115557187741) (lf 8855365002464456196160) (lf 106115557187741) (lf 106115557187741)) (node (lf 2056427) (lf 6789140484234552836104) (lf 2056427) (lf 2056427)) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 12953329821) (lf 85768349646872) (lf 12953329821) (lf 12953329821)) (node (lf 1564855) (lf 138546787385430) (lf 1564855) (lf 1564855)) (node (lf 1135039063198040236) (lf 8560117987306438590472) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 5033517067) (lf 864780749122306076) (lf 5033517067) (lf 5033517067)) (node (lf 4094009387) (lf 1135039055815114776) (lf 4094009387) (lf 4094009387)) (node (lf 120960239353996) (lf 860278798225293332) (lf 120960239353996) (lf 120960239353996)) (node (lf 13872528070710259417144) (lf 738671707312914452) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 936836693155233932) (lf 1080966176089964602) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1089973376620322978) (lf 981879282806980652) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 67626206978123) (lf 1004413778987139114) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050865) (lf 8560118002699601379364) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698373275) (lf 6420241635954756255760) (lf 14698373275) (lf 14698373275)) (node (lf 12886417590) (lf 95665565466670) (lf 12886417590) (lf 12886417590)) (node (lf 1990851) (lf 936859779543466058) (lf 1990851) (lf 1990851)) (node (lf 3293509) (lf 7674692312553558081592) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409359877) (lf 774708755769425936) (lf 1409359877) (lf 1409359877)) (node (lf 125355399856260) (lf 95661001654296) (lf 125355399856260) (lf 125355399856260)) (node (lf 680003) (lf 122609103093823) (lf 680003) (lf 680003)) (node (lf 1974385) (lf 666609715228344332) (lf 1974385) (lf 1974385))) (node (node (lf 9887652997286160605188) (lf 878304193461829676) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12684992677) (lf 9297942725255005323292) (lf 12684992677) (lf 12684992677)) (node (lf 53331750412305) (lf 1098959680724262932) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298289549712696230074) (lf 8560090972305744085012) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161207443) (lf 1135014321366990912) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 864785692227010604) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057755) (lf 1098976173398679602) (lf 68725987057755) (lf 68725987057755)) (node (lf 3457297) (lf 8560199067492894195748) (lf 3457297) (lf 3457297))) (node (node (lf 121506572230805) (lf 8043564121643404345360) (lf 121506572230805) (lf 121506572230805)) (node (lf 7010609527555859234970) (lf 105561169854516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892455) (lf 1004423677276291154) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 9002920938456868274236) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1105927) (lf 107212048171024) (lf 1105927) (lf 1105927)) (node (lf 466983) (lf 131948911951896) (lf 466983) (lf 466983)) (node (lf 13893165191) (lf 1004411577682149384) (lf 13893165191) (lf 13893165191)) (node (lf 16846332147) (lf 9002749775282748817420) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 819750800632234030) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 9298023790048298139676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948497) (lf 936838888822538276) (lf 16174948497) (lf 16174948497)) (node (lf 16980549821) (lf 9003001981259928535060) (lf 16980549821) (lf 16980549821))) (node (node (lf 10537312389) (lf 1135026965952036954) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669491) (lf 1080958476085887020) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 909830485197799484) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 9002857875967457067046) (lf 3440927) (lf 3440927))) (node (node (lf 8117414157133615890572) (lf 819734305072136208) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738221977645) (lf 1135039055815114804) (lf 35738221977645) (lf 35738221977645)) (node (lf 8121032807) (lf 8559919828922833928200) (lf 8121032807) (lf 8121032807)) (lf 3244381))) (node (node (node (lf 7305658333200028598407) (lf 13086933016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920940896786177097736) (lf 1135012667535654936) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 12175328513094792527882) (lf 1004393985764278284) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13724936103172250566708) (lf 7305757406889440149516) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 44531361898509) (lf 105564055535668) (lf 44531361898509) (lf 44531361898509)) (node (lf 7583670289) (lf 9298239962830412316700) (lf 7583670289) (lf 7583670289)) (node (lf 1728661) (lf 105014501081126) (lf 1728661) (lf 1728661)) (node (lf 2023663) (lf 8117333094534983532580) (lf 2023663) (lf 2023663))) (node (node (lf 10330428900450345598984) (lf 79170608758800) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737953558553) (lf 837765194645454894) (lf 35737953558553) (lf 35737953558553)) (node (lf 876647) (lf 120952655151172) (lf 876647) (lf 876647)) (node (lf 3506487) (lf 9003056036550084984874) (lf 3506487) (lf 3506487))) (node (node (lf 1237135) (lf 1134986279256768528) (lf 1237135) (lf 1237135)) (node (lf 139100906021021) (lf 1080969471202164800) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846250155) (lf 8560027915313891016712) (lf 16846250155) (lf 16846250155)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 783720896249823256) (lf 319523) (lf 319523)) (node (lf 96718788228421268288241696) (lf 119854821277786) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449960527) (lf 8560136001704948105224) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624254603) (lf 981891931620196380) (lf 13624254603) (lf 13624254603)) (node (lf 33538124898317) (lf 6715389547731715719196) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535523106831) (lf 1004403881905946644) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389615675) (lf 8560027921910960783380) (lf 8389615675) (lf 8389615675))) (node (node (lf 1812111379) (lf 1135014320964337722) (lf 1812111379) (lf 1812111379)) (node (lf 31339638579237) (lf 1135001672419278892) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357961242) (lf 1044957720505810986) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 7453331372673524531236) (lf 3162371) (lf 3162371))) (node (node (lf 51129505521685) (lf 7084324422609508073488) (lf 51129505521685) (lf 51129505521685)) (node (lf 1573049) (lf 1135002771931463726) (lf 1573049) (lf 1573049)) (node (lf 7852597349) (lf 1044946171204460618) (lf 7852597349) (lf 7852597349)) (node (lf 3227975) (lf 1044936275599589432) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 89619861766160) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 95663283355672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 178127595151426) (lf 1004384089891045384) (lf 178127595151426) (lf 178127595151426)) (node (lf 16175194345) (lf 6125057699778824273932) (lf 16175194345) (lf 16175194345))) (node (node (lf 11610988683) (lf 107213927137324) (lf 11610988683) (lf 11610988683)) (node (lf 1433647) (lf 981870486713958428) (lf 1433647) (lf 1433647)) (node (lf 1513262256791076880) (lf 1004396186398179364) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 70926889558109) (lf 8560117993903508357140) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 7748434236364146507923) (lf 1080977173353726030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524299813) (lf 9298023798844391161900) (lf 64325524299813) (lf 64325524299813)) (node (lf 1567320846489067610) (lf 122607895085112) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3293461) (lf 8560280132286187012132) (lf 3293461) (lf 3293461))) (node (node (lf 103914654638229) (lf 9297942718657935556624) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227823600260169882) (lf 1080977167783411764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 1099000918718709842) (lf 6912794663) (lf 6912794663)) (node (lf 3162451) (lf 8560235109484052758588) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764852231) (lf 1134996725959720976) (lf 4764852231) (lf 4764852231)) (node (lf 7046897703) (lf 1080963973643681816) (lf 7046897703) (lf 7046897703)) (node (lf 1908935) (lf 1004417075240370184) (lf 1908935) (lf 1908935)) (node (lf 16577880243) (lf 6789167508031340363788) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 95668451065902) (lf 9731956875) (lf 9731956875)) (node (lf 7583686701) (lf 8855364982673246896156) (lf 7583686701) (lf 7583686701)) (node (lf 50033618214931) (lf 1044940127917113380) (lf 50033618214931) (lf 50033618214931)) (node (lf 1007735) (lf 6936723459416915230756) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 138551552344160) (lf 5838675991) (lf 5838675991)) (node (lf 135801968418983) (lf 9298239971626505338924) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 1004418178241675324) (lf 778319) (lf 778319)) (node (lf 3326245) (lf 9002947947960004640806) (lf 3326245) (lf 3326245))) (node (node (lf 778273) (lf 837748703581650960) (lf 778273) (lf 778273)) (node (lf 68723839311917) (lf 864793389479493690) (lf 68723839311917) (lf 68723839311917)) (node (lf 16175145189) (lf 6936642379230459625480) (lf 16175145189) (lf 16175145189)) (lf 3375457))) (node (node (node (lf 9739988966106397196292) (lf 131954482479128) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532266470469812234) (lf 1135020364117164056) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15772278987) (lf 76972189843468) (lf 15772278987) (lf 15772278987)) (node (lf 2023543) (lf 8117414146134136815628) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 119859854393396) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583834129) (lf 7600842279266732589100) (lf 7583834129) (lf 7583834129)) (node (lf 1810581) (lf 1004417077253636134) (lf 1810581) (lf 1810581)) (node (lf 1827007) (lf 6936777502612443775012) (lf 1827007) (lf 1827007))) (node (node (lf 6107144219) (lf 1134986279256260624) (lf 6107144219) (lf 6107144219)) (node (lf 66524279136281) (lf 864786792409727022) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 134148203995204) (lf 1892581) (lf 1892581)) (node (lf 3326269) (lf 846774591044419634) (lf 3326269) (lf 3326269))) (node (node (lf 8191210140627507527822) (lf 1080943082923098128) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 864795044787617948) (lf 981897974504931406) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16175161517) (lf 747672309497905160) (lf 16175161517) (lf 16175161517)) (lf 3178869))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 6509830173) (lf 1134986279257047056) (lf 6509830173) (lf 6509830173)) (node (lf 1135012671898615964) (lf 113257751511118) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16175112365) (lf 6936741458422261956616) (lf 16175112365) (lf 16175112365))) (node (node (lf 1812045835) (lf 774708756574732316) (lf 1812045835) (lf 1812045835)) (node (lf 6862972516324592599178) (lf 1080983764853276696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832771275) (lf 1004413776973873164) (lf 14832771275) (lf 14832771275)) (node (lf 16577781943) (lf 8560280119092047478796) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697059469) (lf 864791194952532022) (lf 114908697059469) (lf 114908697059469)) (node (lf 92487031301390908245950482) (lf 783720901215895596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 47834326425623) (lf 1044957720237375526) (lf 47834326425623) (lf 47834326425623)) (node (lf 8658067553) (lf 9002812838871671652388) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361547) (lf 7084252365015470014480) (lf 10537361547) (lf 10537361547)) (node (lf 8120639541) (lf 927837188803641390) (lf 8120639541) (lf 8120639541)) (node (lf 1925351) (lf 1004417079401119814) (lf 1925351) (lf 1925351)) (node (lf 3506497) (lf 990889780730953778) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 927836086473162776) (lf 1400995) (lf 1400995)) (node (lf 9445602264933595545760) (lf 138546787582048) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175194287) (lf 8560226073697495678984) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 1134992876326117404) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059301) (lf 774704904257503260) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125297862) (lf 1004413777510744084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980599003) (lf 6567806583544469602324) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570256915) (lf 105564055797824) (lf 5570256915) (lf 5570256915)) (node (lf 64325524299827) (lf 819749698234925100) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410684874907) (lf 122607492431922) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 9002857874867945439268) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569869) (lf 8855211853688846254096) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399648939) (lf 864793387331960884) (lf 103916399648939) (lf 103916399648939)) (node (lf 6778560549) (lf 1004418179583852624) (lf 6778560549) (lf 6778560549)) (node (lf 3293515) (lf 8560280143281303289912) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9463472261) (lf 878307490117713936) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 100059182432280) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 1004400582565707784) (lf 1630279) (lf 1630279)) (node (lf 7852679251) (lf 738667309266403340) (lf 7852679251) (lf 7852679251))) (node (node (lf 11611021453) (lf 1080971124496269356) (lf 11611021453) (lf 11611021453)) (node (lf 131403384971431) (lf 7084387479601361141788) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174948559) (lf 90166329376804) (lf 16174948559) (lf 16174948559)) (node (lf 14020102025498824769596) (lf 990873288056537108) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 29138736029701) (lf 13087014998) (lf 29138736029701) (lf 29138736029701)) (node (lf 1499191) (lf 927836089292013612) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 1004418177973239864) (lf 16980353243) (lf 16980353243)) (node (lf 3490073) (lf 6936804525309719674918) (lf 3490073) (lf 3490073))) (node (node (lf 121508719730837) (lf 79170608988176) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311931) (lf 138546787303476) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 5460866824533992112136) (lf 16040911047) (lf 16040911047)) (node (lf 3424599) (lf 1098999263142838340) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208302727) (lf 95668450738200) (lf 11208302727) (lf 11208302727)) (node (lf 3825508361) (lf 102261024309272) (lf 3825508361) (lf 3825508361)) (node (lf 15638077577) (lf 1044957718224109576) (lf 15638077577) (lf 15638077577)) (node (lf 2007157) (lf 8117369110137863028748) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 1080959579020197934) (lf 13892706443) (lf 13892706443)) (node (lf 7583834159) (lf 1134992876326535196) (lf 7583834159) (lf 7583834159)) (node (lf 102158438020456222074355730) (lf 860280998456541222) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2105583) (lf 8560036937906308562980) (lf 2105583) (lf 2105583))) (node (node (lf 100065692762246) (lf 702640708586242064) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653868811560468630) (lf 95663283404846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695248) (lf 122608834625604) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326257) (lf 846770192997908522) (lf 3326257) (lf 3326257))) (node (node (lf 1319055) (lf 9298023783451228373008) (lf 1319055) (lf 1319055)) (node (lf 68723570745373) (lf 9298239979323086733370) (lf 68723570745373) (lf 68723570745373)) (node (lf 7181262891) (lf 6125057697579801018376) (lf 7181262891) (lf 7181262891)) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 6509830161) (lf 927827290380009496) (lf 6509830161) (lf 6509830161)) (node (lf 516143) (lf 119853210615894) (lf 516143) (lf 516143)) (node (lf 2072805) (lf 6936804508817045258248) (lf 2072805) (lf 2072805))) (node (node (lf 5033287691) (lf 89620667072540) (lf 5033287691) (lf 5033287691)) (node (lf 8633913991695749628042) (lf 8053850136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810641) (lf 1044957718492545036) (lf 1810641) (lf 1810641)) (node (lf 66528306077753) (lf 6567779561946705330196) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 720655664502898824) (lf 878307492936286266) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133602945163411) (lf 864785690750517292) (lf 133602945163411) (lf 133602945163411)) (node (lf 1794139) (lf 1004406082405629994) (lf 1794139) (lf 1794139)) (node (lf 8658034753) (lf 7453313358275015016484) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111123) (lf 8855139796094808195088) (lf 14698111123) (lf 14698111123)) (node (lf 66524816023577) (lf 981880382721572910) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990891) (lf 1044957722384859206) (lf 1990891) (lf 1990891)) (node (lf 3195205) (lf 9003001997752602951730) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 107212047581200) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 1080958476085461016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 122606687084582) (lf 565315) (lf 565315)) (node (lf 16040911023) (lf 9003056017858387312648) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652990688889487364) (lf 878297596391964716) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12684992683) (lf 7084333436405832597532) (lf 12684992683) (lf 12684992683)) (node (lf 8781650092016033906830) (lf 1004423673115541524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250203) (lf 6936777493816350752788) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013707411) (lf 105564055994432) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 837764096744439852) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029609626) (lf 1004418177570586674) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178765) (lf 1098968476817063972) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736230924) (lf 6862972500923845558288) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138001394393259) (lf 102262634922036) (lf 138001394393259) (lf 138001394393259)) (node (lf 2007269) (lf 1044957723055947856) (lf 2007269) (lf 2007269)) (node (lf 3539279) (lf 8560181066288524214332) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11074117765) (lf 107212048089104) (lf 11074117765) (lf 11074117765)) (node (lf 3825524773) (lf 5771788312) (lf 3825524773) (lf 3825524773)) (node (lf 12027736546106338197510) (lf 74773166587912) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255332403) (lf 7748371178268217606156) (lf 8255332403) (lf 8255332403))) (node (node (lf 6346382602072256233604) (lf 1135014320024813612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 7600923335263932383260) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132505178595473) (lf 909817291058266148) (lf 132505178595473) (lf 132505178595473)) (node (lf 17249050869) (lf 8560226080294565445652) (lf 17249050869) (lf 17249050869))) (node (node (lf 10182836931262867980292) (lf 119859854442586) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 1135001672419557420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810589) (lf 103360468910140) (lf 1810589) (lf 1810589)) (node (lf 3490077) (lf 7674692302657953431590) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615939732) (lf 1134986279256490000) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064438813) (lf 8053850164) (lf 33539064438813) (lf 33539064438813)) (node (lf 15503777959) (lf 6789032397843495747592) (lf 15503777959) (lf 15503777959)) (lf 3440987))) (node (node (node (lf 11208417415) (lf 107215269134360) (lf 11208417415) (lf 11208417415)) (node (lf 860217) (lf 105559559241752) (lf 860217) (lf 860217)) (node (lf 58829979639883) (lf 666609717040283660) (lf 58829979639883) (lf 58829979639883)) (node (lf 13724936103172250681444) (lf 8560117989505461846028) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187857) (lf 1135002774548742190) (lf 1187857) (lf 1187857)) (node (lf 925741) (lf 85769960816668) (lf 925741) (lf 925741)) (node (lf 1089990970752647314) (lf 860288695038050342) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056431) (lf 7305676355290286866468) (lf 2056431) (lf 2056431))) (node (node (lf 84626873552489231146975240) (lf 819734300642705424) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339772813337) (lf 1135002771930906670) (lf 31339772813337) (lf 31339772813337)) (node (lf 843877) (lf 122609505796164) (lf 843877) (lf 843877)) (node (lf 3424565) (lf 8117414162626811232298) (lf 3424565) (lf 3424565))) (node (node (lf 1269903) (lf 9298086833846011674640) (lf 1269903) (lf 1269903)) (node (lf 139101174472891) (lf 9298086860234290741312) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925323) (lf 6936714436824497684488) (lf 1925323) (lf 1925323)) (lf 3342691)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 12953329809) (lf 1080949679992307736) (lf 12953329809) (lf 12953329809)) (node (lf 1564847) (lf 131949449314390) (lf 1564847) (lf 1564847)) (node (lf 1957999) (lf 9002839845076273135624) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 878307490923020316) (lf 9597722763) (lf 9597722763)) (node (lf 3020251149) (lf 138546787581976) (lf 3020251149) (lf 3020251149)) (node (lf 1695823) (lf 1004393986301149204) (lf 1695823) (lf 1695823)) (node (lf 13872528070710125199416) (lf 7453223277486374420500) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 936836693155233928) (lf 1080971125435793466) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1089971177395601554) (lf 94564442865708) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 67626072694859) (lf 936842187357421610) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249050817) (lf 9002839860469435924516) (lf 17249050817) (lf 17249050817))) (node (node (lf 8043618171440365453450) (lf 774698304234946576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12886417590) (lf 1135002771931267118) (lf 12886417590) (lf 12886417590)) (node (lf 1990819) (lf 1004418179181199434) (lf 1990819) (lf 1990819)) (node (lf 3342661) (lf 8560136028093227171896) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483101701) (lf 878296495001272336) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 819750793317302296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 122609505796159) (lf 1630403) (lf 1630403)) (node (lf 7584161873) (lf 7674512144379207122956) (lf 7584161873) (lf 7584161873))) (node (node (lf 86321394720907) (lf 864785697394393132) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611185293) (lf 837755296490618908) (lf 11611185293) (lf 11611185293)) (node (lf 62127843434513) (lf 1099000914557960212) (lf 62127843434513) (lf 62127843434513)) (node (lf 2072701) (lf 9002812830075578630164) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 113260637192270) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864357) (lf 864785692898099244) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555816989) (lf 1099000916571226162) (lf 53332555816989) (lf 53332555816989)) (node (lf 3178773) (lf 8117504231320823922724) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186381) (lf 783705506442493968) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150620029098) (lf 1135012667535654964) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7449944167) (lf 1044950569250971730) (lf 7449944167) (lf 7449944167)) (node (lf 3260753) (lf 8117504244514963456060) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2617319431) (lf 1080953530431176720) (lf 2617319431) (lf 2617319431)) (node (lf 319497) (lf 8053489688) (lf 319497) (lf 319497)) (node (lf 1035941177349128326) (lf 909801897895477256) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443662547) (lf 6272640659568023879692) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723147) (lf 837765199141748782) (lf 5301723147) (lf 5301723147)) (node (lf 385069) (lf 927827290917290012) (lf 385069) (lf 385069)) (node (lf 16174948497) (lf 1004417077119418404) (lf 16174948497) (lf 16174948497)) (node (lf 16980353213) (lf 9003056024455457079316) (lf 16980353213) (lf 16980353213))) (node (node (lf 85771907383428) (lf 131952334995552) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107859607) (lf 94566053838892) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 1004413780195098684) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 1044926379994939430) (lf 3490079) (lf 3490079))) (node (node (lf 270359) (lf 7084387473004291375120) (lf 270359) (lf 270359)) (node (lf 35738221977629) (lf 138546787582004) (lf 35738221977629) (lf 35738221977629)) (node (lf 8121098345) (lf 9002641686692668473352) (lf 8121098345) (lf 8121098345)) (lf 3277149))) (node (node (node (lf 1122313) (lf 119859854393368) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 113255469662232) (lf 1400875) (lf 1400875)) (node (lf 12175328519691862294538) (lf 1004396184787566604) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980549875) (lf 7453331359479384997900) (lf 16980549875) (lf 16980549875))) (node (node (lf 44531361898505) (lf 107215269134388) (lf 44531361898505) (lf 44531361898505)) (node (lf 532497) (lf 1134992876326813724) (lf 532497) (lf 532497)) (node (lf 16443482323) (lf 122606687125542) (lf 16443482323) (lf 16443482323)) (node (lf 2023647) (lf 8560054952304818077732) (lf 2023647) (lf 2023647))) (node (node (lf 10330428900450345582600) (lf 79171279847440) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524816023607) (lf 8855274920576303972398) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 122610311200836) (lf 942187) (lf 942187)) (node (lf 3359035) (lf 6936804531906789441586) (lf 3359035) (lf 3359035))) (node (node (lf 1826967) (lf 981863890047156240) (lf 1826967) (lf 1826967)) (node (lf 106115557073053) (lf 1135012667535917120) (lf 106115557073053) (lf 106115557073053)) (node (lf 15772246187) (lf 9002749773083725561864) (lf 15772246187) (lf 15772246187)) (lf 3441009)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 94561490010136) (lf 352291) (lf 352291)) (node (lf 106115557171361) (lf 9298239996915272777818) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449731119) (lf 9002857859474782650376) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 107212853477404) (lf 11476787339) (lf 11476787339)) (node (lf 4094009381) (lf 7084324429206577840156) (lf 4094009381) (lf 4094009381)) (node (lf 61028197556295) (lf 1004406080929234964) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255266907) (lf 9002749779680795328532) (lf 8255266907) (lf 8255266907))) (node (node (lf 3422724115) (lf 927848738507571264) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579221) (lf 7084369473998944649260) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357895706) (lf 1098971775352168490) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3187075) (lf 7674692301558441803812) (lf 3187075) (lf 3187075))) (node (node (lf 51129505521677) (lf 7600833256674315042832) (lf 51129505521677) (lf 51129505521677)) (node (lf 1531963) (lf 837769590141796404) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 1044957722653294666) (lf 7047258181) (lf 7047258181)) (node (lf 3162443) (lf 1098979471933341752) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 107212047810576) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 981880382318559256) (lf 100617059360903) (lf 100617059360903)) (node (lf 178125514752004) (lf 860277697908342792) (lf 178125514752004) (lf 178125514752004)) (node (lf 17248952553) (lf 6272631652368769122316) (lf 17248952553) (lf 17248952553))) (node (node (lf 86321394720901) (lf 981891932693938220) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154468903) (lf 85768349843484) (lf 3154468903) (lf 3154468903)) (node (lf 1513271052884099088) (lf 1004400584444756004) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 68727329235005) (lf 9002839851673342902292) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1220629) (lf 113262784872526) (lf 1220629) (lf 1220629)) (node (lf 64325524299797) (lf 927836087010312236) (lf 64325524299797) (lf 64325524299797)) (node (lf 1567305453124927516) (lf 1004411580903374904) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3326229) (lf 9003001990056021557284) (lf 3326229) (lf 3326229))) (node (node (lf 103914654638221) (lf 819734300642934800) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548349) (lf 113257751363636) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 1044957723861254236) (lf 16040927463) (lf 16040927463)) (node (lf 3227987) (lf 8560280145480326545468) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4764917767) (lf 1135014318145765392) (lf 4764917767) (lf 4764917767)) (node (lf 7046750217) (lf 100063611633688) (lf 7046750217) (lf 7046750217)) (node (lf 1630345) (lf 1004418174752014344) (lf 1630345) (lf 1630345)) (node (lf 16846315731) (lf 6936741460621285212172) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 107214061355054) (lf 9731956871) (lf 9731956871)) (node (lf 532527) (lf 9298086840443081441308) (lf 532527) (lf 532527)) (node (lf 12470512453668972421186) (lf 1044925280483532836) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 974959) (lf 747687702660694052) (lf 974959) (lf 974959))) (node (node (lf 5838659603) (lf 131954482544752) (lf 5838659603) (lf 5838659603)) (node (lf 7010591510958326464662) (lf 1135001672419835948) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 1004423675799896124) (lf 1827035) (lf 1827035)) (node (lf 3162407) (lf 9003056034351061729318) (lf 3162407) (lf 3162407))) (node (node (lf 221207) (lf 864770299064221712) (lf 221207) (lf 221207)) (node (lf 68723839311901) (lf 9298023806540972556346) (lf 68723839311901) (lf 68723839311901)) (node (lf 131957033582820) (lf 7674512142180183867400) (lf 131957033582820) (lf 131957033582820)) (lf 3408225))) (node (node (node (lf 9731907719) (lf 13087211544) (lf 9731907719) (lf 9731907719)) (node (lf 102816082665643) (lf 6443155480) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772377291) (lf 122604942295052) (lf 15772377291) (lf 15772377291)) (node (lf 8121147495) (lf 8560136003903971360780) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 13087014964) (lf 5435957261) (lf 5435957261)) (node (lf 11216124835161132335120) (lf 783720898934194220) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 2007189) (lf 945860936248999974) (lf 2007189) (lf 2007189)) (node (lf 9445859000902036996286) (lf 801730898189238308) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107127819) (lf 6346382602065745772560) (lf 6107127819) (lf 6107127819)) (node (lf 4362543157) (lf 8855301942174068244526) (lf 4362543157) (lf 4362543157)) (node (lf 1925349) (lf 134155384815684) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 7674692309255023198258) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 79172891050000) (lf 1318945) (lf 1318945)) (node (lf 1135012671898730668) (lf 113256140816462) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 2072811) (lf 7674593206973476683784) (lf 2072811) (lf 2072811)) (lf 3277173))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 2214797329) (lf 774704900767711256) (lf 2214797329) (lf 2214797329)) (node (lf 532543) (lf 1135020364117311566) (lf 532543) (lf 532543)) (node (lf 2072817) (lf 6936777487219280986120) (lf 2072817) (lf 2072817))) (node (node (lf 2885787659) (lf 878296495806578716) (lf 2885787659) (lf 2885787659)) (node (lf 8633913991695816810658) (lf 119854821228568) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1712331) (lf 936825694683004940) (lf 1712331) (lf 1712331)) (node (lf 66528440393833) (lf 9003001976861882023948) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88520417976457) (lf 1080963977066709046) (lf 88520417976457) (lf 88520417976457)) (node (lf 92487031319405306755432466) (lf 9297942734051098345516) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248672326) (lf 1098983323579875366) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8658067521) (lf 6936804524210208047140) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550643867) (lf 7600761199080276983824) (lf 12550643867) (lf 12550643867)) (node (lf 66524279119897) (lf 95663954772014) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990887) (lf 1004418178912763974) (lf 1990887) (lf 1990887)) (node (lf 3522881) (lf 1098976173398458418) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 94563771711512) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151776) (lf 1135039055815180400) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943823) (lf 9002947931467330224136) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 1134996726765027356) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 8855211860285916020764) (lf 95119232770189) (lf 95119232770189)) (node (lf 8191291231262545068174) (lf 936830092729516052) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980598971) (lf 8117333085738890510356) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570453523) (lf 107215269396544) (lf 5570453523) (lf 5570453523)) (node (lf 29140480991253) (lf 7084387488397454164012) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675210) (lf 1004411580500721714) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 936838887815807012) (lf 3318163) (lf 3318163))) (node (node (lf 85835946946058649289785356) (lf 774698308798349328) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399648923) (lf 102260353220660) (lf 103916399648923) (lf 103916399648923)) (node (lf 1908965) (lf 990906273606893648) (lf 1908965) (lf 1908965)) (node (lf 3342667) (lf 9003056044246666379320) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 927820693310300176) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 102258474123288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 47834057990151) (lf 860288693024784392) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852679219) (lf 7305649320498383061004) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246853) (lf 94568939716652) (lf 10537246853) (lf 10537246853)) (node (lf 131403384971407) (lf 837755299040804892) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027448465) (lf 122606552907812) (lf 14027448465) (lf 14027448465)) (node (lf 16980599029) (lf 1098959680724041748) (lf 16980599029) (lf 16980599029))) (node (node (lf 10182728842672787832836) (lf 131954482479190) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 94564443144236) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853149) (lf 1004423675531460664) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 7674674288259443916838) (lf 3244315) (lf 3244315))) (node (node (lf 121508719730829) (lf 79171280076816) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064504365) (lf 119853210615860) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040911015) (lf 6051162634893771505672) (lf 16040911015) (lf 16040911015)) (node (lf 3490135) (lf 1099005860212703300) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355786375) (lf 107214061027352) (lf 13355786375) (lf 13355786375)) (node (lf 7046897701) (lf 102262634922008) (lf 7046897701) (lf 7046897701)) (node (lf 1908873) (lf 1098953083654234120) (lf 1908873) (lf 1908873)) (node (lf 68727597867123) (lf 8560090967907697573900) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222791) (lf 1080971124630487086) (lf 11745222791) (lf 11745222791)) (node (lf 7583686673) (lf 8855419025868775440412) (lf 7583686673) (lf 7583686673)) (node (lf 16309248211) (lf 1004396186532397094) (lf 16309248211) (lf 16309248211)) (node (lf 2105567) (lf 9002758795676143108132) (lf 2105567) (lf 2105567))) (node (node (lf 13745439023113) (lf 774698303697911824) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 95663954493486) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 111057050353732) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162419) (lf 7305757423382114566186) (lf 3162419) (lf 3162419))) (node (node (lf 1564833) (lf 927820694518611984) (lf 1564833) (lf 1564833)) (node (lf 95509714830349899516968988) (lf 1135009369001230394) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13355992209000575352874) (lf 6272631650169745866760) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3539297)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 6510092321) (lf 85767678558232) (lf 6510092321) (lf 6510092321)) (node (lf 1581247) (lf 131948912312406) (lf 1581247) (lf 1581247)) (node (lf 1876141) (lf 7674674271766769500168) (lf 1876141) (lf 1876141))) (node (node (lf 2885902347) (lf 107212853116956) (lf 2885902347) (lf 2885902347)) (node (lf 1417261) (lf 138546787385368) (lf 1417261) (lf 1417261)) (node (lf 1712269) (lf 1098955282677751820) (lf 1712269) (lf 1712269)) (node (lf 13872528070710259515448) (lf 6789140490831622602772) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 7674566190327676371080) (lf 107214866661434) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 133603213598867) (lf 927836086473228332) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 93464864260138) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969249) (lf 7674674287159932289060) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 702640714760290320) (lf 12550627467) (lf 12550627467)) (node (lf 8120639513) (lf 9298140893534214635566) (lf 8120639513) (lf 8120639513)) (node (lf 1925315) (lf 1098987168514957382) (lf 1925315) (lf 1925315)) (node (lf 3227973) (lf 9003056040948131495986) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 734172510832263184) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 94566053412888) (lf 94569074278532) (lf 94569074278532)) (node (lf 581699) (lf 122607895044152) (lf 581699) (lf 581699)) (node (lf 16040714415) (lf 6051198665889813790732) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887652997286160605194) (lf 94568939159596) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11611234445) (lf 8855220867485170778140) (lf 11611234445) (lf 11611234445)) (node (lf 1712209) (lf 1044916484390510612) (lf 1712209) (lf 1712209)) (node (lf 16846250171) (lf 801722102096216084) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161191059) (lf 107215269593152) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 9297996777246626889772) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956382669815962) (lf 1004423675128807474) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 7674737337554715590692) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 7084333429808762830864) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001394393243) (lf 1135009369000722484) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876133) (lf 1098992666073096272) (lf 1876133) (lf 1876133)) (node (lf 3178833) (lf 9002902924058358759484) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074183301) (lf 981891930814890000) (lf 11074183301) (lf 11074183301)) (node (lf 2617548809) (lf 119852807651352) (lf 2617548809) (lf 2617548809)) (node (lf 12027736550504384708614) (lf 122604673859592) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7718199347) (lf 8117306059743079727116) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 95668450787374) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 864776896805077020) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1974481) (lf 1004413778584485924) (lf 1974481) (lf 1974481)) (node (lf 17249050845) (lf 9002947938064399990804) (lf 17249050845) (lf 17249050845))) (node (node (lf 10182836931263069331460) (lf 1080983770423492698) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101717107957927) (lf 8855419034664868462636) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353181) (lf 122608163520572) (lf 16980353181) (lf 16980353181)) (node (lf 3522845) (lf 8117414160427787976742) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615939724) (lf 7084369458605781860368) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570860077) (lf 138546787385396) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870068535266164902) (lf 6936606350433440595976) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490139))) (node (node (node (lf 13355901063) (lf 113262784528408) (lf 13355901063) (lf 13355901063)) (node (lf 860169) (lf 1080969471201902616) (lf 860169) (lf 860169)) (node (lf 12175328519692063694914) (lf 1004384090159480844) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13724918087124272316468) (lf 9002839847275296391180) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9346855575561) (lf 1135014320159031342) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362444817) (lf 1134992876326617116) (lf 4362444817) (lf 4362444817)) (node (lf 1810643) (lf 1004403883113906214) (lf 1810643) (lf 1810643)) (node (lf 2056415) (lf 7453250307880231714852) (lf 2056415) (lf 2056415))) (node (node (lf 10330428900450345598996) (lf 864770297587499024) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136309) (lf 819750797746552878) (lf 66524279136309) (lf 66524279136309)) (node (lf 876645) (lf 115455096930372) (lf 876645) (lf 876645)) (node (lf 3359031) (lf 8560136020396645777450) (lf 3359031) (lf 3359031))) (node (node (lf 1564827) (lf 79171280355344) (lf 1564827) (lf 1564827)) (node (lf 103916399599773) (lf 1080969471202082880) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925291) (lf 7674584199774221926408) (lf 1925291) (lf 1925291)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 105563922071696) (lf 85769960259608) (lf 105563922071696) (lf 105563922071696)) (node (lf 1581121) (lf 1135039055815114838) (lf 1581121) (lf 1581121)) (node (lf 7584211023) (lf 7674692286165279014920) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 927848736091652124) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898341) (lf 6420241642551826022428) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523139655) (lf 1004396185324437524) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056315) (lf 7674584206371291693076) (lf 2056315) (lf 2056315))) (node (node (lf 936836693155217544) (lf 107214866939962) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1089973376418857106) (lf 1080958476085526572) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 50033349713947) (lf 1004418177033715754) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248952513) (lf 846766894463025188) (lf 17248952513) (lf 17248952513))) (node (node (lf 1286173) (lf 6715389541134645952528) (lf 1286173) (lf 1286173)) (node (lf 1515702) (lf 1080959576134516782) (lf 1515702) (lf 1515702)) (node (lf 8929278100447367282850) (lf 990902975072010314) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162439) (lf 9002857885863061717048) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 783715955024183312) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 864786790262095896) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 127558314950719) (lf 1663171) (lf 1663171)) (node (lf 8657969233) (lf 8559955859918876213260) (lf 8657969233) (lf 8657969233))) (node (node (lf 9731940491) (lf 878307491996762156) (lf 9731940491) (lf 9731940491)) (node (lf 12684992653) (lf 864776894657495068) (lf 12684992653) (lf 12684992653)) (node (lf 62128917192721) (lf 860278799299035172) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727732084797) (lf 6936804515414115024916) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14161240211) (lf 113262784675918) (lf 14161240211) (lf 14161240211)) (node (lf 64325255864341) (lf 8855301941074556616748) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605853) (lf 1004406083345154104) (lf 68725718605853) (lf 68725718605853)) (node (lf 3195157) (lf 8560226089090658467876) (lf 3195157) (lf 3195157))) (node (node (lf 121508719730843) (lf 8855220860888101011472) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 113255469662260) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274567) (lf 1044957723190165586) (lf 7047274567) (lf 7047274567)) (node (lf 3293521) (lf 8560226102284798001212) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4764803079) (lf 1080971122617221136) (lf 4764803079) (lf 4764803079)) (node (lf 860199) (lf 138546787024920) (lf 860199) (lf 860199)) (node (lf 1712327) (lf 1004413776705437704) (lf 1712327) (lf 1712327)) (node (lf 16443662515) (lf 6936723446222775697420) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723143) (lf 864786796906020910) (lf 5301723143) (lf 5301723143)) (node (lf 4362461229) (lf 8043708243428550230044) (lf 4362461229) (lf 4362461229)) (node (lf 1728595) (lf 1004418176631062564) (lf 1728595) (lf 1728595)) (node (lf 9445872513900345000124) (lf 6272640672762163413028) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237015) (lf 131954482479200) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 1135001672419639340) (lf 135802102669479) (lf 135802102669479)) (node (lf 778331) (lf 936852082962071612) (lf 778331) (lf 778331)) (node (lf 3522847) (lf 8560199068592405823526) (lf 3522847) (lf 3522847))) (node (node (lf 270351) (lf 837748701299949584) (lf 270351) (lf 270351)) (node (lf 68723839311925) (lf 864791192066850870) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282196226605860044900) (lf 6051198663690790535176) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3342685))) (node (node (node (lf 13745036271623) (lf 13087014936) (lf 13745036271623) (lf 13745036271623)) (node (lf 32438747504683) (lf 113256140750872) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 828739303625916428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980549861) (lf 7674692288364302270476) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143082815497) (lf 113262784528436) (lf 18143082815497) (lf 18143082815497)) (node (lf 925761) (lf 783720896652492844) (lf 925761) (lf 925761)) (node (lf 16443400341) (lf 1004411579695415334) (lf 16443400341) (lf 16443400341)) (node (lf 1958111) (lf 9002776810074652622884) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 1080943082922508304) (lf 1269787) (lf 1269787)) (node (lf 3825655833) (lf 7600923345159537033262) (lf 3825655833) (lf 3825655833)) (node (lf 876579) (lf 127550328922180) (lf 876579) (lf 876579)) (node (lf 3506491) (lf 7674674294856513683506) (lf 3506491) (lf 3506491))) (node (node (lf 1564815) (lf 8855419019271705673744) (lf 1564815) (lf 1564815)) (node (lf 139101174472877) (lf 1080969471739166784) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980517099) (lf 6789149491433807593480) (lf 16980517099) (lf 16980517099)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 819749693805658136) (lf 417827) (lf 417827)) (node (lf 141300197728441) (lf 1135026961187274842) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175194347) (lf 936823494653018120) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 1080953531236483100) (lf 11476885643) (lf 11476885643)) (node (lf 3020201997) (lf 7600833263271384809500) (lf 3020201997) (lf 3020201997)) (node (lf 43435743043599) (lf 81370236354580) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255135803) (lf 7674593213570546450452) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570207763) (lf 107215269314624) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864371) (lf 819749695953223724) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 1099000916034355242) (lf 121510733439179) (lf 121510733439179)) (node (lf 3219847) (lf 7748479277853414228004) (lf 3219847) (lf 3219847))) (node (node (lf 33537050976269) (lf 774698306516647952) (lf 33537050976269) (lf 33537050976269)) (node (lf 94902964506261946789871642) (lf 864791188308672564) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047258149) (lf 1098989367538212938) (lf 7047258149) (lf 7047258149)) (node (lf 3195211) (lf 8560199078488010473528) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 837759150552727568) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 95663954444312) (lf 127005875364007) (lf 127005875364007)) (node (lf 1459221259480481796) (lf 1004392885984198664) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175145169) (lf 6567779557548658819084) (lf 16175145169) (lf 16175145169))) (node (node (lf 9731940485) (lf 94568939520044) (lf 9731940485) (lf 9731940485)) (node (lf 25841409253391) (lf 1080949679992504348) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716473473078771728) (lf 860288694903832612) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 14020102025499227619388) (lf 7674692292762348781588) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 15944596496403) (lf 1135020368882270286) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987297813) (lf 8043708252224643252268) (lf 64324987297813) (lf 64324987297813)) (node (lf 1567320846287716380) (lf 909828286174543928) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3375385) (lf 9003056033251550101540) (lf 3375385) (lf 3375385))) (node (node (lf 121508719763613) (lf 837748699420852240) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026805) (lf 1135020364117164084) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577798375) (lf 1099000919389798492) (lf 16577798375) (lf 16577798375)) (node (lf 3277139) (lf 9003002003250161090620) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4765048839) (lf 107212852920344) (lf 4765048839) (lf 4765048839)) (node (lf 466981) (lf 864793387331960856) (lf 466981) (lf 466981)) (node (lf 15637995657) (lf 1004423672310235144) (lf 15637995657) (lf 15637995657)) (node (lf 16846315699) (lf 8560054939110678544396) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 981880387217866798) (lf 11745239183) (lf 11745239183)) (node (lf 385041) (lf 85768350122012) (lf 385041) (lf 385041)) (node (lf 12470404365078690807826) (lf 1044957720103157796) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 115457138689183988937637950) (lf 7453232293481722200100) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838921751) (lf 1135039058432458864) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 819750793317351470) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 1044957721713770556) (lf 1827023) (lf 1827023)) (node (lf 3522857) (lf 6936804527508742930474) (lf 3522857) (lf 3522857))) (node (node (lf 86441664369572614215221262) (lf 864770299735310352) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 33538661785629) (lf 1080966172667281466) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925227) (lf 8117233999950018412552) (lf 1925227) (lf 1925227)) (lf 3440993))) (node (node (node (lf 9731907717) (lf 138546786885656) (lf 9731907717) (lf 9731907717)) (node (lf 96218878664843) (lf 131948912230424) (lf 96218878664843) (lf 96218878664843)) (node (lf 14698504331) (lf 891789698409218060) (lf 14698504331) (lf 14698504331)) (node (lf 8121147479) (lf 9002857861673805905932) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 131952334995508) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 8043564137036567134252) (lf 1466419) (lf 1466419)) (node (lf 16443482261) (lf 1004418176765280294) (lf 16443482261) (lf 16443482261)) (node (lf 2105473) (lf 7674647265562168016932) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 6420169578360718196752) (lf 6107389979) (lf 6107389979)) (node (lf 35737953542169) (lf 864786794020339758) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990885) (lf 909835982755938374) (lf 1990885) (lf 1990885)) (node (lf 3375425) (lf 8117414167024857743410) (lf 3375425) (lf 3375425))) (node (node (lf 2214830105) (lf 1134986279256850448) (lf 2214830105) (lf 2214830105)) (node (lf 1135012671898730652) (lf 981897974907617358) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925293) (lf 8117315064743311228936) (lf 1925293) (lf 1925293)) (lf 3309941))))))
set_option maxRecDepth 524288 in
private def p29098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ce11082328463088411844ad8abe12b2142c22505090a261128288850f089414345278aba149a241c437090529661138a58894f157c25344a58abe1292255c55f09550d7e209835e86c7104c1b1436588260d921ddc41107750ed620883b4876710441d942478446091a121c223048509261118248851708941454311844e0c4218ac227062913b621c84ec8483088c120435d88260d721b0c41306c12f5e2088bd68627089c1894317844e0c5a146c2250519115621a84548847103c2114425881e1092210c40f08413f763118fdc8a5f1574297452b8aba14aa294c55d0a5114b62ae852ca15b10d485650e98b5e422a837c22520dd43862d8903ea097084c825501b844e406a7f6c2231fd9436658c90d908c6119c87050e785d62c62872c04720fe0552871c5a90cf1438616a82ed17a22dac3128640a1bf04540348244a1bb05bc86dc7df0e8720243a150d985aa0bac1768b6b13962f4426a9026859f090412385c7059d435e5b582e117a143562688110a1a707e437e50d18596039c06f8080a19f0be44e550cd8082110a865d0530885432608f8440a18f16a42ee90c58b0e19e23e3c7e50f8d1dc64048770a1870ba458c50c18482090c009857b046542fe33790bd888642ee3c987fea173047422050b78426109a85ac2f5139542ce39d87fea16301a48558244a15f17dc300859685931bf416481faa15b01c42e68454a157039c071802ca153006c2c08fe4a14f16240118244a14b15543888566a1470bac17689e0a143105406f8ff6a13f0884024907d0af63f9284ec2210b8640dc0098246a13705e40d4474f8f121d3a84cc6a7076915ae2aa856aa12f188430f85969bbf1f7c403c809100d376e06081d09ba3376c6e881a3034a37126e8cddf033e374284ac5c30bb9376e6ed8dcf03423862849c0652123011c040508f822e1e2a220c42d0082052c8298440a11b21f403c8858a117013415a8fe4a1132a3403c89fc876f10441db50878092421603280808ec71df43b150838036008c0405081a0f641f283fc01f010141f60328246a0f7172c2e386fc860b087c18250798d4e0eda83bc715084941d611185c304850ee620883b8a0e7104435383b8a0e3061c0e7506f8bea028c145506d8e0219ac360506b8422030408942d1882a0b42834c40f0426108211ac2210b6208d2833c2cd20cb18b431485969b9b03f407f8dcc97470da48329067173e0e345d1506786e60dec5d9506586d2295452283751491418e0278154a0c309bc12a8e58a0bf104432986570775417620886530cae0ed282cc221056241623c9c7d90f25416e2d886788eb3047c01f833f20021d640a5473b8fb21cea117c04d045d41660268234a0af16b43698678a0ab10b40d090092032414e3ca873d8efa1cf2828c5850b0e1aca7efc5cd1fbd413e2d385c30d451bc637886ed0dd608fc1b281f305a5413606f8112a0970fe4824c715084d411e383841aa08b08542135043822e1cd2820c4350abe11523b3c09304f1045e40787668223045c0f28110a07f08840278232a07b0b8417b89aea07703840875039827213b21a5c40b069510fe01b843f00f61cac3c650378b563f9281ac037087d40ce21a806b01d61152818c34f1fbd40be0168fe3061a0d82816c04d1fc940ae3ee9029902e1d22351c6a30d42165a813c21501be0452122c22304893f7e1118fde8853103c21450258b521772811c17b0a3912a62af80eb0951408635484e70a55407e3c287e38fca1f8a094c04b025200b20bfc69f02fe0e8280ec4110d5e187c37e501b8cc204e418a41d381be085408641d183a207840e95019865604740a6472b90221caa80bc6a70df940563e188210e7d404e38e878a887710b421d4443885a110a808c06300c2004c805900f875607ea805c1bd020e03323b0d00b0ec140363c584428f3b1e74805c80f0f1540262d080410885401e31e863b0df9401632f86b1062d400e08f814ca003168c19f822c9fff08140ef85670ea220843ed47598eb21ce63f987389ffb056c33f81730d263fee3a287e510153fe60f281e305a21bcc1b14ff78c4a0b427fac40b02b21a041a686930ede20844014ff392ee26344e481431d1e13ec2798f110a6a14e44fb8a031fe31a942954fef8b5608c27f6c5c306aa01b41234feb82aa04a6095812903f53fa6110822e895318bc2544fe7882a0b3a7edc2271fb51efe2af84a88f2f203c3ce471d8e3a1e5a391c80f0ec1001e39187be8003001c00087ef8b6e113238fc71f0fdd1e6638f87988f4b1e8440087bc8597105416547278e4e1e923aec80f0eb93f9611082348e671f843fc87329fc7058c0b0802c884f103c2134fe18b4e19027efc071048d3f762ae84c508f212a25ebc3eb0426109a409c7751042204a52cc12d06290da61b48bd7070e0dbc52c4bd786d22f5c1b68a7086d30e041b4837f14b93f6e096865706293f660f181eb039d3f5e0f281ed039d3f4e1118587061609227e7cfd11fa63f3a7eace631c860ca473f4fd39fa63c9418d8f829fa33f441988319065a3c12374c6e90dc2061c1db4fd3863e0cd477d4fcf9f9e3f467e8832506763be27e8cf1506423de27e7cf071eea0ca47cb443d86fe0e0443e4039885a10f201ac0391f9e00c401a8e2e9f9f00e46eb803b1b8900e60198039007e371a7e6c20f0835) (ReplayFast.packedGroup 6 0x2f44887d06b22e6443a81dc0c3207545de2089176a2cb011c851802ca2c3011c89fd0a3010144ae0f68114a24f17d43df50d78d4a449a5b5cb19096e2f3258cd161163244fc5b5906b2306435c8958bd096332dac8358b1920922ecc8618b6b20d62c648248bb30c160bdc5e8515f8b6208c258ccbd515824584835915f21ae2c641f28fb50a722f328afcac122c22dac83590d716320f9424881111cee0a7c8118f1ca1af2dac062860b17a2444c5b5916120d641348c190d6a2bb114c25550e79fc60e5a867ce251bde09446fe50b58e9a1e125d6d14908852dae5b590b517652dae4e58b6b20d645d48af4b6b93962b0486790e720d62f445e682df16d6456c3048bad22ca2f528add15d04fa109c0f081e522b546260f28426a30f1f0c3ed856aa30b08f4184802ca3071c5c822507384fa41ca1d1c179074546060c18185005945fe0c581faa2c313448b043a387a20e8a824c215209145f60c481cea2f715ac86d8174a2f345d488751778d560edc32dc65b0df945d610991738e2e109a8b8c21320e145be0278234a2db013c7f2516b8dca0b428b4c78522cf1f8c2b551658402458c87ac3d121e945862679160a2c714e4382844ea2c3272c8afc2f917a1457613e86e10dca0ee40f690fea2b743fc37683b8a2b305e41d1c69b0745455e2f78286a2ab1c5c32051538d861fcc3c051518ad6453e86d8172a29b031c0a981caa2970b2c1688629051545263ad8794a28f106c8868172a28b3f8c1b151438d6214ba302c6050b2d43d634d85390e0a43d288bc6ab222d450606e8114a22f062c18783baa213037c87fc27d1fcd43663a5874302dd20763a7881ca0d7445c88490d9176643fc17a906b09a6272a89fcbb320d70ba416e82f516322dac4e580df20d5442686c840507fe44245d9513d8922413289dc4510b2d44e60328244a26f122c3df51358c162c6286cd0ff0e2e182c86c513388be0452898d0f5089d44be2e18244a25b056c0b9512b85da2c62894c5af0461444e17b8bb28a3b05ec29b86990a3943fe5e8911321fd449e23c852ca1ff2f4487f8bd4a24b11e4254512383261ac429650f78d3243da806d00d103543fe38182f905da0bdc17089cb16322ecc5b5821501be03141fa8113158212bc5e68539040a43fc227512189a2044a88fc0df1fcd44760248232a23740ac0d5511981be4412885c7112215445e889860717a1445602490eca2270bdc1768bb307ee2c62888d0290e81443e17a8bb2a21b1d143c2510b87121f3a884c2f705ea0b745e889cb16d6441e06f827d220b18947f351038c5e3f9a880c5c320f943fe3ee87f3077a0fa45d690fd8d361b0a87dc2b1045d43e60038790a1ef159c87ac6c321e71fcc3ee50f189a24132877c04f21db16ac11950b18e521f6a851c06100c607ea840c5a70bb9419e0ef87eaa0ab188c255504f808a411e066903d803a020281ac5a1217d40be2d39094a04701247f450198e0a404629c8566a01b1f8c2b3500b8c4a0b32800c7790fcd3ffe09c8661062d3fe605381109fe733047f94ff58b424032164c41505913f36209902e905315547ff4827803a4042167c223059d209620a90669047088c840443f885a10fa410c2232161207e1bd8ff4902f0ba4851481585f240f2408c223209d203e20390468eb308643ac4809885a40d2400c04120a91d9e2f287668ffb155c81147f983ce3fe23f7c42f0fdd1f9601f90008fb3011480545698082406213dc21d04f509e610e827888ef10c423b444f8aaa15a2224c42f0891102e217844e869b102c1a6423b843608ea239c43108e50d262058348845b08641164307843e0c1a181c21f06051f3e2038fcc8837101c20d4789808200e2270c43309c1112e217844a889b10bc22644dd88661372272c43309c9137e21984de8a3b155c28e44a38ab6128a3a8c7890ea11e1e3c487868ef31e243bc475f8f121d7a0efc7e503bd1d363f2874c8f571f943d5477d8fca1f3a3a2c7e50e8900463be80108ef71df43bd47658efa1d923adc77d0eb51cc63be87308e4b1f6439247b78fb21eda3e0c7d90f811fde3fc87f68f531fe43d4476d90121db23e2c8090f891fce40b88148ed7205c3b5475790421d5a394c8210e511f2e41087ca8f8720843e1477590421dd23b7c8210edd1fc63f987fc8fab1fcc3ea4181900206023e9c8010fa51ece40087b28f4320043d0472f90021cba3d8c8110f6115e640785788e37203c38d47bb901e1eea36fc8250dbd1fb641486de8fd7209c36f47e990461b7a3abc81f0dbd179e3f885e68af31fa42bc47558fda15e23a9c7eb0af1077e3aa81de8ea31d5c0ef47478ea6077a394c75103bd06063a3818080231ca400847258e4a0042390c72100211c6e38d80108e9308142aa85690fba205c3a481790352205434d86c10fb620843ba832b07410e7e204839e874310241d043a388120e8a28dc5570a35141e2ac85068a131564284450b8ab2142a238c43108e111d6218847488df10c423744e38866138a2b3c5550acd15962aa8564a14b083c8525099882242627f8c55d1fe141de2079076a0fb088c83e5079882241e2818c5cd206108be110822ea09b085482650398cc240e2804c42d20114016113900482ff10240bf4fef84423fba810c55d20413fde20a8ff6a1d7013c7f442cd882a0b32169c41505a5)) (q (ReplayFast.packedGroup 6 0xfdc5308a0f0e922a02926c6330c2549269248c8ca49704b4831524984c609bc63892451871491e21c9038a48b16bc88e5243856644a2920cc81215a31ca91fc2b321d548f6358819307711936326869b060d48ee6ef8566a473132425551d59422475450950178e26405a821c11d0c8e0cac0a59043060d37666ec83290656375a6eccdd9067e37a291bc57509c548d61958306a4671f043b4523189c2002c205522f867a067c801522d8d4a149a915c089015948a62db80570899489e1a78246a44b0d3c18a52238e7a052a116c0430459488687c8442a417485c3474cbfa41632fa90fc1270c9e138a90ec5a52437010c2215219878a2c3290bc787101932fe9098ac3197d42f685e867080b3086c04580590021485628784e2a427094c188520f8f264022905c24b06213186346866e987b02242878474862330f4131831123f6482c61e826118c148362d7903ea1830b641778b7c99b71904089863501fa27a261ec31123f630f48608310987b482c66d826f1879482e1888413082a41d2904c2b90bde0a32860c223082610548605205823e480e0d1814ca3fb056c8e791679ff605ba683c68d1395340e2c6867899fb021c0564cf38bea028c1464773a2ce1dca676c96d06ea25ba674c5a500862eb2672c5b7089132de04985e508e92eb65d6822c99271dcc3a2816e973f134c0894b9d87862eba584c08701612b0e2098ab7881e0e5255acab7156a0f1456147598b6e015c205431f94a2293c2998a5686231044209840f19da0c4465b831f19d20c4c80d919923fa195c67e8c93173e2c24683828f0eb20e24901431f862232dc209840f24120c7a584c413082a33b45af8411173a2c2413b915719c90c7e2098ced081e2e7c20a920c862333b42098415081e48141888ce919e6483c6768413081e341c18f8c93241601046818b9f0c8e0c143b481170e761fec0a5866f071a480a188c41108260c4c188857f2423005c1194d03a3fa0cac674431f9a0e1044209840f2332340c18f8ce8a41f483c68385a119e5483e9078cb70b4a33ca907cced082610542079205a40a2e7c906c2dd16bd482e2088413023204741888ce8a40f1fc43374ceda40e104c20789cb07260de46764d039a0e104c207804f046616ac68189cb07261a346765207a3fa33a4209840f240e32dc904c31b2405481e8fe8ce90826103c9028d07063f0c7c9015205a3fa33a4209840f21c2324c18e9203872233b2900c04923ff16c411951fd8822104c1898311233215fc32b8017192608cc683833f196d47ee209841520ab019412044cd899a41528fcc3d7101d47de204869b0ead47d63b7877ea3e7089411182cc8cb7197c32d43498d020c041b7834884ff00b4855827ea32b14cc34c8705040a458c1f191948f53083406987a90ad547c633f815b0e16082c0b7873f0e861d143e187df1016142c2b58693088a12bc2e88468a3df064c358852aa32f1c148cb51ed81b6037401651eb8d0a0d928f4c7050a66113a8f3c3f5084d4796168914b0dca2f5a8f1c539035547860ad867f0a113fd62bc8ff4a3bf0e3c8ee46df8c721fdc36f50f3a1e61b128eed1dd04de098478951dd9c26098c6f546dd8fbe1f8440387f70d261b7431c412981320894094511b840a05ec29a911b0acd0d361bd81590d020d328edce7d03423b028ecd1d716a214d455551d78a6614e455151d58a6628628e9c699226147461058172a39f19fc3474137826e04cc0fd51cd82b647228e5caa505da2baa8e4c70b22a3082c8a851c789a2409a8e2c20907ae1c1c1bf841aa38710440c381faa2bb03a4311915ca383061c1dc46af8dc21aac3578fe10b2d46fe54a8533150d449e2a6914d234200b2604c2890c4e449a602c0c3022127ae4f58c21140212cc60449eb93d612dc25a8c0493d727f425889eaa37b18bc07584aaa37346e45ac51bb813246da8dccb55096e269a8dbc5ef051144ee144809d0132044a86bc54b0d4a11e486b860d0a4e07b427385fd2276129a839c18720e546d6073823d05a146ce02280cca36315540ad90b10ad546be2d68678a31f18bc8c751ad859607cc1b251ab8be60a2a8d4c6990d85436686c81aca00b0c5c80286610a55469e16582811fc5469618490aa8f53128c3d487e0a347032c1f79070a343060c0a881caa33f0024058519d8cca14028cdce7f01f238728ccc12d0621465e2b39195a1e61b02898c7052261464e168823d072d464621c84370a51463e07582d088ff12a48378bd0832311fc0c8852ca31b007c0aa518ba26a05ca888d111034d1eb63a887aca2f306340fd515b83da1efa89bc81d035544d63a18746a2271674221510f809603323a4c5390e9109fe13f8fe6a20710243ba87290742055c17f8360a1870be4578506b83da14b25eac3e922b52f460759102979b02245dec03d08862ece0568b198e621e52560c7950885272e56089cb20d62c645e891831766182c8614b6b9cd20a7c7834b19a2262b044e58b19095e41ac10a8427179a1b942588bbd01c21efc2458112958344dc8878ac116d62f443038bd507ca44d289bcb6b17a241ac8bc510f96d62f44887860717a9443e560918b16d62f4488781e5163203f4257906b179a14e42598e7b177a188c89b518b96d62f4458c84af231607948c68bbd0c4612243df518d963212cc5e6518b96d6) (ReplayFast.packedGroup 6 0x168422187910fe21e5439e878b022e10b406b8c370aba03cc6db8439207234c410f864709de36f42798cb1065615a408e866f03fe066418287470a7219c23a3c5530aba157c6068bff02be478406a87c50e8d03ce6e185a108861e2c3dd864509c6047c65880f314d713ec6de473982b6082c38290dd0acd03ce06b8dc30b42110c3c887f10c8a1e2c3dd84dd09c6047c6588125023200340ad87d50f2a1cc461b855314d601d40238a7b0e7205540b881970e7e14fc29e86bb0d7a082c8a88d5f0e52070464680f3015529ee06b855d0ce219bc35d8bc7041629d61c78ffc94d71684221878b0f761914271811f09ba1e443f880d70aba29ac3378bc714e70e3c8f84a6b8b42110c3c587bb0c8a138c08f8cb1024a003406b84dd02b61e443ca8731186e154c2ae855f0e7229ac35e866b1abe306c600820b0a7205bc574873f03821ca464680d3015529ae3ea87f10b4214ec8f8866c94c73ff403a91f090ff0ac443f4a618afa0a2a52fc0672081295e12790e119bd293e29c8bc6949b16842204a3f8d12052a39cc33506621ce251dc2b31fc928462798cb092e715742af80a30bea120a440c657062d1ffe14d82990e7328ec6af46898e72140e3c88038863f12246ce43198a0a140c24f849d20cd035e18c84fb196213e46e184ef1b6e047c6bc804120121e5439e814b067e337c06b831f07c619ce9218d5e87df0074066431f89f613bc27c8cb11af236dc6e180412012047c50740d7863213e418f40d581aa035c38d431f8632152c547854d143208141f78cb11b862a3c18c853112e62a5433f870b0ace0c7c3ef833707e7201c34943ef89f60c6218fc4ef1af236dc02085a1023e1914344431983d207c42ae855f1b7a0fcc534831914f62a3c18f81cb018625ec24784b31b590c7e27e8672863336f42ae83f314d21ffc440831f07ea28441f783bd0ce6199418c83670dee07e41568fe7149a0b7451f4a4d8e0e14cc3e78a630f021a6c51ec7f30d7d28462ae8a6d0a6629aa18fcdbd0ffe22042ae83f314d21bbc37381e903e2357c0e7831f055e0f2c1eb84270772297a3ffc6730ffe357c1f08a608fff36f42ae83f314d219cc3ff831f1422337c14f8291191a346c0e083a519620c9c6984a1183d207c491f90e903951ffe3ff8d1b052a0a4453a8c8c90ff16c481647ff851e16b42f7828b002a02647f28c8d0e5f0a7c66f46739b7a15741f98a690ce632c43ff81c1191a48fc66f829f1b7a0fcc18f8dc30ffe19cc658872f247e337c1948d310aba29a418c888107de0ab48cc834f10fd22062ae8a290a6628aa43fcd1b0dee07e468282d310fe14cc15e8a3e90ff157415e8a3c8e5f19cc6588dbd0aba0fcc53487ff0382323418f8dc3032e25cc2af8a8910fe220453d81511422337c194803b1a6229546db84db0a1e367452683170b0e16342418083003a028c8208d1b1b1a0a6458484470e5d29366de83f3063e370c5088cdf065234c43398cb10aba29a43ff81c1191a0fbc1d28a310532346a508c7ff0ce648fc65847ff9b7a0fcc18f8dc30aba29a40f481f11abe073c19d8a748ce736f41f9813d1b860c7c1958d3114aa140218fc55d063d0fce50883f32486337a1f9ca110da6284452783f9032e2934658803f0d6a36f44b98c371b86168c19f8a51029e292439d87110ffe0fcc33f8672949f29346588dbd0aba295c6e1833f14a2293c29a8a0894af1b4c5084a558aba491a526c4fd1422293491f8cdf1b7a15746e18a55191a012c24581551b3a04bc0968db71a62143c1948a4e94ab29545088a4d247e337c6de8a5714e614d414f8a2a94e7157414f8a2894af0a7c5034a55863228441fb839a949b28441fc839b0631284650886ef0dce13f436b4a118dde1b9c36b8a611abe36f40f481f10aba157c65881cd03460ce41918a1110be337c69890391b6e18442fe850f046a367436fc01509051a260a590b30ce10c6618c86ef0dce295c36b8dc31a9236f461b86df14aa1a24528870b07e51b7e19b8a4d19610fce2a9855d0abe293c525853514120fcc3038a4714a61a7c30b84b10dbd295e18c8dc31b7a157453e91bf14ae14cc3358a4e94af352437381e914ae0e042148a7294fb2a3c528866b15190c6618c8a6094d347545348a830a722a22534c5350a6e2a3a530cdbd03d207c42ae8a51149e14cc29a8a57141213f436981cc863335246de855d14d229f418c8cdf065a0ccc18d8d5f196234c40e08657025a323418b83ef074a346c14c8a2b145214cc51843199b7a29a453e8d4903ea1bd42d88a6106320d84540c6570cf10c662d8916d14fa35247ed8d310632357c1fa8ba294fb35242ae8a7d23aa357c5408cdf0b62416464681a120892a068298d4894d335246de8a691502337c829c333208b13f46584a819a9229f46af86e703d216c482c8c8d09fa32c40d08a17070210a45054a7d865e0c641968cb11a62492c66f4a699a9207a40f88a691abe073c1968a75a1d2337a534c3f907e635240fa86f50cee19d45d18a6106c2054418b4a6183d207c465881cb039a41641998cde949b1bbc37386650dae0cd451dd23f19bd283e82981468e5f1cbc390497392e6289c50782ed14fd283e37b86e7099e19024b9c9730c1629fa4b9ca7d0abe29d437b86e709621c3c17c82e105ee25cc51d8a69208a44241fa8a4d077a))) (q (q (ReplayFast.packedGroup 6 0xf402c859d08861e2c3dd850f09c604643cb808908e2029c2eb800f08ba118c665849719a9175e1168673000e15d401e80590b3a110c3c587bb0a1e1374271815d0f2e0224238878d0e3e1e443f887950e6215cc3a990bf0cda175c35d855d18362a1c29c84b10706454403c80aa8ea7016434685750a1e138c08c8541014e003c65e8cc1187e0974393c397069e32e2007c1e903e2418c91f81ce800f13cc05380591ad235f46b8859b0c8a19343be80070bca1de4688864b198d001e2878431187a1e8c39380070ea6003c271477d8abe16e42db8cf5215a35923bcc05904d2313a3aec263198d1cbe2af8d09215a3642339c0a70ce519f622b84928ce70164326826f18bd193623184928c9716bc154916c88b3157c8568d0108b2015462f4649807a02c42f3c731158115c62f786128477128c3d585e6845b029c02c81e903e213f46568ca5039602241168ca10b3a00f4221878b0f2a1cc405881a5193a08ec1598263192108b627e8ca50c921e2c65680a703d207c40e5864b0da60a3c2d68403045a32ac2b88c99074a0a5464b45718a1e0a3c90f87bd0f4230f42b785711fca00bc2218ca08c931924325c2a11939192614780a703d207c40e58ca5047632b22b8c29f19211506287921e84771b4c3dd8797080608b4655850f187a487c2f28c99074a325a116c65520ad03ce1318cd681af04b418b408f855245ba045c4cf092501660458059191a035c147808f196245bc397408f81e635e402c8c8d007a022c3258dbd09e236dc08f822d08861e2c3ca87970f761cc4271808f0aea346c61e864c845b022c079805909e236dc08f8d79191a00f42b8867309c5035e0798d7900b2323401e808b01ae08ec66f85a50c92065c33e8cb109ee36dc221878b0f2a1eec3ad921f045a34c41c18fdb025a35241a7854102a919f63248d790476337c2d28059191a00f406b8143175919266bc823b19be169402c8c8d007a192c32484428c9713e4045423b811613e411d8d7900b2323401e80390c93022c02c864909e236dc6de8cb11af2323401e878b0f2a1cc404780b11a360224326464989fa022a11dc0f31af20164646803d0116065c11d8cb109ee418c6db812d1a6200e42b0d0f9243d08ee02c8c8d0116068411d40f3811603cc11d42358b4a08b2079cd7900b2323401e80f300721e54398873d0112022c2ae850f1b6e10e481c84f70caa34c465884ed023a068400b814d01620c9c147823519bd03ce045855d0abe36740798db70caa13b401284998bda120a079cd9d011603cc11dc4f91b7903ce02c8c8d12e6346c6bc803d00721e2c3ca8731011e32c402c8c8d12e6346c0438d79007a15742af85ed0ffe120c0588015004a065c0aa408f80b23234043821d1af200f4216808b01ae068408f8b0901561c6c147829900ee337c63285ad00923f9202cc059091e36b202ccd79011613f4658804109f236f401c878b0f761e5c2788db7023e01642458d9d0a1e125c271857508dd016611d855f1b1a42b4682821b0f221f543c587bb0f2e1e5406b80f302b635e404584fd1962010427c8dbd09e236dc08f842d186e154c27185750c96192428587c90f8e01646ce846f08ea035424c80910fd61d442b081ff0a7901662af90ad1a0a086c06b80f302b635e404584fd196201042788db7023e10b461b855312e6346c22e805918ca05a402a8751011e004211dc08b09f236f4278823b1b6d03ce33e80f28dbf201c3f4467d9af2022c27e8cb1008213e46de84f11b6e047c28784df0ce7001c281464d92e636722ddc05f0b7611322a0cd05008e295c632408b811635e228bc55d0abe125c2878ad68117370c0458041196213cc6db8645007a323400285a109f636f421d878b0f76138c11dc50f01e7122c6ce408d884e0e6a045cdc30b42110c3c887f10c9a1914045808d0cde0cfc19e867319bd023606b8dc30c9a19142d084430f161eec045811f09c2056c09e84d701e610b461b8501011a19ac0a184891b3a145c11d44a184160c7e3858567057f377c349423b8a62154c2af854b0a9a2bbc56e88a504161c2c2b380d52161023629880d70c8a1684221878b0f76047c270867f02b61e443f887950e7a1e5c2168c370aa6400c33881ff02f61a64380823b0d2605ac632846308ba36b46c6831f0abe125c046882917710236046805b08e615dc008423b82f6202c401877d03be1d5c3fe808d09421784239408b9b86193432280f30b42110c3c887f10f2a1cc4658808b0ef219c2045c7cd1962370c326864501e6168422187910faa1e2c3dd875d0e3a10b406b8c370aa615742af83870cd613ec6de850f0a2236744b98d1b047615040cb81ff0116138460981190bfa1b7c0aa408b843a056c33f84db02de1cfc3e187290a16022c02d871a8477035c105870b14c6035c385820b186e154c2af84e1001604840b7873f0e8a1ca440586930cfa1a042058d8d215a341415f823a8f9b32c46e1864d0c8a03cc2d084430f221fc43ca87310cda1de6535855d0abe143c29b8d9d12e6122c2f684831a36323404187ff016119360798dc30b42110c3c887f10f16045c3ca80d7186e154c2ae8db7087240e46988a110a37191c39e85a1085a0cac2b4811d0ce219bc0ff817b0c9a0c1c18285370a360f440ac87cd0fa21dc43bc8751069a01648ac40f39b86) (ReplayFast.packedGroup 6 0x11d41318ccb24021cbc19592010e5e166c67b86470eaa1da43c990cd1ac911d62e8815d086104862e885b30b7216dc2e9826f0d0e297c3a8815d0c9a04843b1871f065211d23b1c5d10b6616e42db826f0d0e297c3a8815d02421aee35d875394be1d4a3a8c5b90b6e09bc34385d30b6633dc3a88121223a48042bf872f066e0cf4195846d0ec61c7a3a8c32706661c7c3a8846c8ecf0eec1fe47638dee07e467b8d51069e0c54189801f074a3f9c124471f8abe1c7a2e9c5d313951d561a2834f1a4e0474182475399ee1d4603292268e9f00fc0a5471f9a4e42b467546bb84ce11b2343c55f18a642b4620446d8abe34f48568cee8863098c6654393800e01642af84310b7216dc9208059086216e42db85b30d761934096804b07261d3c37781f1077246641a7846c872701642dc85b70b660e4c236ccf72082019c236443180b21aec326867308621a1c1288d088d0f01641a78a590b0e41f41348c6a886310c4326834f0dce19f40259199025a0e545eb815487270d3c52c858d055e0e4a236c25104d23102218c6bb0c9a04b41b386870cfa012c0aa80cb14aa1934096867d00b2167c339800708da10c40968a550dde1b9c0f8804b091605540e181c107721b5c18b86430e3e356c21987508e3f0cec14b871f143a2c4458a86bd0e711d462cf82191aaa353c2f280431fe91c7e19d8297163510c610c86ef0dce31d468b804b0c8a05540e181c11a321b5c686833b0d7a122c2188d1288db001c8dd9248886310c42ae855f0ce22f245df87fb08da15e235dc64d0ce6057400380590dee07e46388ce30d76048438f85ef23760b441c9c09905160e9437381e9069e109c1c941218abe048238fc48b199e32ec2f2821d0b36295466b86450866012c09687550ec61c7c3a7c1c102a91c7e65d848b199e1bbc0f88cc3077246641a78cb9043a0a4c15e87668d771bbc0f882b7055e0ee48cc834f04ae32e234ec09905111a1e37b81f905a119f600392488ce713f4326466d8aba157c04d84828c9b05741168c908c970dfc2f1c16f0baf443420d456385d6280a223c44715e5057600390e92491001e02c855d0abe001c4b9822d091217b424384830106175c2f1856319763464688923f222634343ca81a50e62057405845e3814e016437b81f90dce07a40f8855d007a331c6ba8d6d0226190491f80fd0c6a27dc4fd81cf0a6a26322b1c55d0abe17b42418083090e122402c856319aa36a46b6923f222635643ca87310bc1158e243848900b2178c2b191128bc7029c0f481f1198e35d491f8d4f039e0a6c0d280fd014e01640fc81e90bc6044c4be45e383f207a430581130c6a26322f0c29b034a02c22ebcc97195232842ce8573807a110c2b1c7950e620a54289c0fd19f9141e3a787ec88eb13f43974447983a14d4611423b8c0e1012116c26300b10676096815482bb0a8414a8d0c801f125c2dd4007800e13ec00741258bde0a2a090c5b90b6e004665c90ad1995003e0038ca5001e123465484971952029c02c86f703f21b9c0f4855f19b5003e02c8ca30abe0042003c0590abe08b40038ca5001e328c008d0ad08ba325412e8c3a801f32d46568ca10b3600f4221878b0f2e022405381e903e2072c00884750bc617842bb857508e2048438e8431092e127c6548123001e102c02b84631875003e2cd803d08861e2c223800f0e35048e26b8500801f05742cd803d08861e443ea87f11852154c2ae8cab087240e464c8123024a19fc00741258a121f243e287510fd206742b1853c802304842cd803d08861e443f8878b0e3a10c461485530aba143c2898cab087240e464c821f0c8e0044343868b0af2178423687eb0f8e0494283850900ba1132092c55f17fa14d456a41218abe16e42db8c95215a328a008c647001f19b433786bd065232749218c90800f19cc116805909e6001c216859d007a003c0088d951b421914221878b024215e410c821d199e192c68941218abe16e42db8cf9215a3602008c03d00b21674044812104de0042090c03d187a03be3ce8442802301642ce84f318ba11742218d870f161e5c0778472801f19cc116800700b213cc053800f1b2a0224008864d18b903de39f817281df125c2318da4802313cc07c803d0b3a110c3ca8731015606946ad923f04d2335a007c5750ce608b4003803d00b21674053855308861e2c3ca871d0f761cc40078c330d76315c00884e3001a0484092823b0c3615cc07b85d701de02b4134828f21d6333a2ebc7ad094503de01e819d01ee02aa2b9c0a7095e124a11dd2290bad004601e859d08861e2c38e855f002248a46c090ad04ba33e2008c69d007a1674221878b0f761c743ca8577085a029c2b984db00220354043823a8ae715cc2ebc67d1b0100462af84db0bae00446c08055215a33e211dc0a70c36124c257823a8ae715d42b992308baf136c223871a801f19cc1168007007a01642ce84430f161e5c04485e50a1e11c40078d1f0c96338c1348c6b08ba118c6c884971b61003e2ba822d0ce6001c01e80590b3a110c3c587bb0a1e138c26e8119011215042f287910fe21e5439885df014e003c35d871f0cda1af41348c451896310c2eb83a5055a0054145471f8d1a157424984cf0e3e175460c471f8aba47c42ea8a848d77029c32645d782aa065c14f80b0801f15d41168673000e)) (q (ReplayFast.packedGroup 6 0xfba884d0ad08d143ae17b8b0ca1bb0be44d150d9836a0332866c2e105f2264a6cac04b1b2942fe1708a1aa1670b8457b4dc38afa15ec6e150b18cd607fc0a191fca1170d541234dad841e36b2839c34d23ea106a53dc26b14f51fee17b8b3481ab03543fd50678756027c8a55063841236b2829c2f912cd411617b8a22a0770bdc58e50398df21bdc18a8313074e04c40fd501f81320b2a80bd0dd0ad53fd60578b190875399e17c89a69c6f3a2471b832b1ccd3f6e17b82e115f13f360b781dd034d3dae0ad8b489ebb1be437b81c11fd538b60f9810c9b87409c08a8dbd81c218c26dbd0a5203e1f3a6d6c71122d21f3a6cec215085136560e081551b1b009406642e783fe4362172cd8d05ce0b944cd4d8d95f20bec4c94d81818610126bcc2f90baa269a6afc2bf0ad5356617c897c81671a0434940af8166000c0574d5584aa37b26a4c4b3168534c617c82f71335348e6ef856a9a3f0844061810c9a372c5c3358b589a2f3d7412a8e2c9a1b050c58b4d07871e288a3fac8070fe9341606f82ca8fef2bdc1eb8b068fc31f843fb863899ff0e74183920f0ed133ee5fc8bf70cd62ec267cc2e31605339e33583811f2d2cbe6738b27964e0f5c1df8b2e964f2c9c1e58b3a99ef0bdc59c4cef81be084408a4c73962e31cc5954ceb83c207b40864ce796362c2c1e283d1161a42dc54c4c7387920efc6398aa699bf08440e44cdb82b64542632c57d0af63192658c2110219325e08e875c991b095c76d4c7585ea2cda639d0b7166d31961628245003a0a2213fd1f304fd3186105917a8d5f1bb43574c43841646c261ec0e7232530de11391849867164c7e64c2d8b3631822f0c0870bc130a629991d28f5312cc3d44c1d840a478a3a4c3cb0e91208e8fd882295130b7c54447fd840a1ff260cc59d219930062089016979300f42214bbf8a9a453240fc70b103d2eb638b84288f3b131c3ce4b098c4648e21f8c3f120e52ba610291628fcb08643f247cf8e221f3a56ec2af23752b5e09e815c899b03842664ad58992457248cc1991a09229e0f081ed0225224656a889112320f0c4534891878a0f744484ad5921624c41e8889295830a741488f6a951b0b7416a88b495130b544194a87844e08941fe8a83880a061c1dd4a7d8b3a202253dd1dd04be09b46f948278b42110a142c09905560184032882722960a12535c5bd0b7e1bf2531c21323cd0d2e340834a812b026404a8fe694bf06242954a5980d607ea52bc26b23b9037610880dd03f528465088327067e3e2a508cecf06523ac2452c8a51f1e0cfc75948a586520c9c76a48738cb60c5a438c55f01c207ea3ffc20902dd1ff629a85668fdb21c443985968fa3143c2a0853f0fa61ef23e6c3f72091189e31385968f93026414547ad8aba45e23cec21120751e4e56a84b115c11df610281a88ef308140d547638e16473a3aec64706091d56385820b230e4782397c33f065632f22e9c11f242915d608f811d1a590e4e7f38244811b02341c9920104de313a1c9c75d011b09b41c9839b03320e4c04685d309f2174427e864d00821674221878b0e5e047c2ba875504c61eec3cb8199033610bc09081f903d215742af8c71197a3364137821f0c9e1c7c61f8579199e019423185df0226120c00a80808eab1bdc0fc85b123fe08c400982a507ee3f9c82d858704891d4e1528fe68ba7195c1a783150626007c2e9408d872607a4373808c8ea31b7c8e747478f86200a2bac5750e5f13c41378c5d240203ca2bac5750cdb16c484545758ba215d427e864d0082066c2ce84430f161eec0cc842f024213e41cb834f04c6336465e8541043e193c66785790bbe19b235dc70b22351a1e66c81a3198519ce3398cbd0672348a339c3270646330a2bac26d072709bc1318c49240233020ccc5d1033219340038c7302ba32e42798cff0b3e08640cd842f024219cc68486450aea33d434384430f1613ec3dd85791a02177c3368cf90726150467545758ba206640ae8575197119ce2e881990ce515d61338cee8333066c67a85d10d0e1674221878b0aea34040cc8cff09f23424322848919f21e5439e8797022e1bdc0fc8491091a31cc67d922f0112125c67884730bbe179467382ad0d760b4414346bb8d760e741d2923519d515d60cc813d0a6214040cd8cf50ba21a1c2ce84430f2a1cc43c587bb0f2e066467f86bb0e5e1d1c67c850f09c615d42378497091e33ea3a3c19919fe174467a86870b3a110c3c587970f761e54398848b0e5f1aec2ae855f18e606842d6871f19f225cc2f68ce709062c2400a828f05323f9465c471f8a1e48dc61e419999ea066c21785d10b3a1a1c22187910fe21e5439e878b022e157421c903919d6087c26b86bb185a154c27784f11a023424195864703311aee2ae811f023a33fc9238cea8d0f0104021815d1971174e1a786fb03f2174a23ac065069e489c2c386ba886325cc37781f10aba157c1dc85ed062e0094241419b886209bc34341998ad242fc2208671060a06640cd851b0a721d1a008c55f002110c623a84308d770c4c2e9c3a5059d11d62af90ad04c611d465c45b38382443a218c43108eb11d42bd911c88eb174452f84750e3e1d4c23685b319960574900872f0b730cdc68345b388ea1aec38f447594be33dc03281f50dea0bfc23a8361048d11d652f8cf720fa) (ReplayFast.packedGroup 6 0xb7c2598afaa1e7268c16f8b00a17f259c16f8a1aa0a7265416f8af6a073269c16f8b049fe725f416f8a9698cb3f2c1318f38948326a416f8b06933b1c2c3358c648d6f0b5452042858dca1adc9408285133a28b4773c2eb12ed370e17690be9b7b0bb4829415f82be1422632c53915d20f8c879499d85da26724fbd01f229526764ce860d0dca1adc10a8427050a16bc2d385ad0afe49ec2688dc31b7a040c81c8a1c933b0bb41429052816705643a1880702e609bc05947f5841615ac3ee90290286405c63081dd01f2069a3f0c4b713390a169418d31250618bc14287e1219a319494186b704264a341c1928b03c216bc2d686ed0fea4a44175822b07be3fcc20e91a51e491fd6945870b251a050c1c185af0b4e1fd463080751c491fd6243848d0c1a14b43fa82eb131a0f7c4fb47f596b62a9c1f187f48fc34a0c3f04285a5061adc3728429084e46ec944928325160a14632ce5b16b10a1694190cd0c5e1adc2d785a70b5a15fc947929105d608ac3068a030cd63cfc12b826f1dce37d4632828525273bdc14a8e52a52335244d2528f8e1643341b386e51c4a01d48a38c61002e011c0a18a11062e2f5c946caa705d62632945c9fb05d62d4a944c62f0fc3185494382ed05f21f844d1899d896226728ddc6e50d6e109c1de92830dda12bc243848d0c1a493c94487f505d627de4fd8a03237627da944d283095e185494387e185da0be42ea87e113454a1e1768e66a22309bc1309110a50b05e48605039a0721b9410a84271b7a3d745088635114b2294888d11119f63cfa508ca111e723a5c1958efea5071b9435b92819b3a0e5c306927aa4ff0bb4859527d8baa49ca839cb5516961c3c66d4dd99bb241ca93dc6e5042a109c2c185810df21bdc2688dc31b7a01f403f8103016e030c7f1802d22fe100a8b1c9d113b205648b152758cd6483e38087410e8a1fcc40586bf8d7e1b6c3474e5b85d628025a7cb4f1c820a4472d4b4f853e0a5477447f596a62d3c8dd8b5a8c7318e43fa869499f70cac19f8f0299f32c543358b568dbf1a6436f46b7a4ea1adc5168bf185d229ba35bccfb17e23f6c317927505d201d430a8b4316a62d641c48b490e22156c104840702b619fc90791d124ae1cfc3ab86b719f133ee5f89275166e2fcc1058075237e479c5f7815b0cfe495c3068cfaa4f340540b952778a720f746db527585ee3f6c31782ed1662411467b85d50c2a2cd4939c4b10fc3082c3f0411b8f8e1d14284811b02e149b609e850097e32fc4174926d1fb62d4c5f88c7501be1bb45ac838b09a2044408a81e104222a9c306849109162d6c29683dd23ae36da5f8d26d17e62cdc7ed8c7501be1bb48df9273095e044408a860d0186124424580a703c22fe4568852d07ca2fc2939cc750b5e169c2688e259c4a09bc1318deea4db0bdc936527183d60d92937c159069549b61768cf70baa3f6c3178b3118ea16bc2d38b3509621344712cf3704c23892935c3d31b591dce3858772a4d3050c860450b8cfe142a3b9c20b0ee5499e387856aa4cb1c3c2b25111914a3a6a860c1ff222205ba67cc60d16b51dce3b9834c85cb430417289a519f22cda7edd16f1fb62cdc16e8b02a4c702440fd4f5d80963d72930c0bf1fc5497e340837b0d251f8638787e10ad544d689a816e8baf08240a183d50bae05c292ec13503f5496e4e58ffd162149667fd8172a4af1c2c0b98ffb0d1d49561938f888e670c044cc41018e660402929c2112241492e3728215084e02d40da924aa4a305ec89b91a89bb308a46ec8de3064e382a927d1930a59492e10a86e51b3a037c91a91e4a48319ac381874d10361b12283c5550a0e30720bac6f90dee3f8c8e181fb2296060c11e802c82e305d40ea8170a47307740d45237867e33a291ac6ed0dee1b94379908b059106b629c8ae9205606b2866cb1705d627226acc2ed1ab134c68c390cd134a0b7c5814c75902e34c463a89a48e931c143a45231a15a40cc165522f977627242598bcaa42f01142148d9d207a1f6290ac26d04a63b92907c70d21b125b6907921512d60dbc4b6521586f60e1c4de520f93a6272c1b6897894f729ec8ee50c1a1820bc417982db135d47fe12a8ed8a3eb2fcc5688bf18d762fc28f3c2e9071e29ba8f1c06d048d47568ea8e1304ae37da8eac26f04aa3d228e9c26b04a637928dfc2e905da2fda8a3c41d0df21bdc84280810122428a6dec57d0af641346de8112a1b308248a34097812e43620c7c185031e100a8ddc20b1851461e1769186850b01148428284a2df0bb48b751b18d6a19c2038c0710489469e6f282571be5422e036908aa34b19ac3068a02a03f038c80f50739bb237d2833c70d041241ca0c0c209028b106c90b8692823704f4091409183da419c16540778cd61c04069855b040e1a3c40588030e8a1eac0ef91f70eae05bc0b984a30236024434c8143028a01dc0c08720a327064c0c48402a30f0bac16a89b6a30b272416c8b68a2f70d941cb5179a2f207cc8d351798df21bdc37981fb234a0d928b6c20b22d9430686089e105ae26da8b6c68102b21c2c8b6516f85d20b545be516d8ad61f7c8b4c7430ee2201c1a5816f06561a3a8b1c30106954346380866b0d1d0a1637c86f7008a020414290d0a2bb3fb40fd515980ca018c1b2514d9c9603e46f7510d8e16082c2b543ef8026)))) (q (q (q (ReplayFast.packedGroup 6 0x26bc3ee87f30fbe201c50d4a29919623342cb4a1b8e161afa3b8c6e502fe36741b3870b03b22a8236cc6e51b3a082c10a8427077a0d9c0a1816f02e2077403a81a7014e1ae626981108c631c2c1a481d9169105fe091817f132518ae1c691c50cd6482a15ec61f0dda061c8e083b7044a0a24185923882ff048c81c812321e618c495886e508460ef421481e303c207f43858349050a1bb430a86f30c5628b44b3886110c6187c3118621212e289425987a90ad60af423587db06de1dd450f836105fe1b64185852f144205fc51442bd869228b43118a250966048c50d80d10c42187c37284290426281c21183bd03c607840fe870b0aaa0a1437686150de61ea42b5877108d61f6c51883ed144205e415e8a1f06c2440c36c869f0d7118ae3728423077a10a410981e10e160e1c3154771877a1c2c37686150d6a0e7c54f84b30f524ab42358531249e475a315c123050a34c47f9861f0c4618840a18771239636f429885350c5518c668f92b1024642fc37290b7077a2f5c82583670c6219ac1058123050a34c430f862121b626646de869b0a9a465c29989a10312408286dc1231a62188c8d2866b041626bc3ef88070ec60b7c57e4d1fa1b6347c958c12320a54aae0f08426a473009c84b50db824642fa68fc1231fe6082c1b3870b1af218c409187f58c0e34c23b8d1a50fe918c60918a40873f1c0468f42bd86021f7c3ed87710eea0af21a4c1230c62370a15ec349057a0e7a68fc2051af133ee86d856698e707ac1dd46318c66048c7ed8c730246347c2c386330b1a18c410a8cfb01c2030c2638112a0e7139c23c852699f7048c67d90729a3f48e43728c731b3a347c1cb52918096055293fc5e90c2549b62a681d0a4cf19949364d1f9a3e48e2932c223044e0d7a92dcddf0d2148e609186331fb5442e37686e50a961b5a6bcc3e32215347e63981230dca085467d907317ae048c63980c30a9a347c0f991209a3f1be437686f70dca1bcc06191a1062e0d9483d8245227201a468f4cfb82461b946398d9d24fe33ec1b38d79028607fc38481232472056c8f8901700ea18d47fe523985c22bf28e5c1ff0ace1f7c3ee87432052444691c816ea21714e433590d9a556159a839c2e1152d16f62de85dc9af30b845804cfb85c22c12639c633024634c2315d0211341189e315862696870dfc2f14a2787c62a723ffc4e714bd1fa67fd87fe8bc708242f147ab916222bc2cb45e382860f542f146d9844e10e433085968d7314bc514469590c2218c2cb4515918e23242cb43f3917e23042cb41d5a2223762091c625024631d459e862f050a07544628a2d16862d4c59b90650ab60fcc5918b590e220e24203820b0dda1b9430a868101661e0c3ef87e9221642941de85310d722d6c33a86d687e718941f98b488a130c2c1db43f38c4a28b40ad8123050a31d459e88c520ca18b437285dd16b219fc1f944a382e609bc34943f396b22cdc3888a2d0712082c1cd8231162e477403a90d924ae0ef4639866506163f3a0ecc67f02b6082c2b591510fbe09bc1f941d7841626bc05987de83ab048c822862f05ee2cd4598820b0e1e12c459992670fbe201c59c838f0baa4ada091cd790c4a07545a982850c4a18b42ee8b5903ae1894516820b162e1b9410a84271b3a0d9c06f8b490cfe056c8e4925723a212bc332866b0e7e41345ad87c31eba152c09191e083af189458b8a2d050a08c431680750db2074c0a1924b154d07566bc86e5042a109c6ce83670c5e1bb430a8695144a28bc5158a270ab612c42ea87090cfe1a4c40588070fc61f1c3d5856b24ca075c0ea81d9040a14c425185090fd2281c23585152096493c5144b3d844a088c68246958c5a0a1431285dd0dca36741b3862f0c2a1a5458a8b4116aa2d1c2ad85d50e1219fc3498807167a3ff40ec81ff0fd2472c5eb904b16521a6c5ab4b3d850a08c4312862d00ea1b640e981432496472a34ac6e51b3a0e5c31682850c4a177410a842706ce08c406f862f0df21bdc387820b0d2a2cf4839856b18c245442ea87df02ae496c40381fb0d2202441a78cfa967b082c387863509622d147fe8b3c8db31b9410a842701be01d4130826f03a63d7474d469580ea471a348c6950db21a426bcc6251af243726dec8351066165a6bcc6251b7a18bc10592911cce26bc3ef88070e160e3c95882f91af2267c95bc67f0d254ad61858662a56701e494c52b1934a2d248e6c07923994a463f092909b7b36f451650dda1ba2d4a733ce6716b147e61be91f8a55b19ac38592aca55f0bac16a89b8a55b1594955c7df0fba201c3f9868f0db641b2954c09d05112e0695482d505d22e02954cb0705ba2cea80ad01523a14a9e40e81a8a54b056c86c52a387b60e34407500da01a43f2950c8070fe61afa831c38d20c51afe33586be946f0ba416a8a3696ff0ba416a8b7ea53f2ce416e8b04a53b2c0416e8b34a537098c1258e00a5331c148a84e299be2098c7144d079a0e0e341c08a1ca52b0f74552528fa51e4a5294bc2dd14354a5679b824b1eb1437e89c90dea51f098c12b8ee0a51309bc12a82611dc94a0e8b3868ea5030e941434af9a4ea05c20d6c143035926be385856a93272be44c982e905aa26ba4c9c99b05ba264a57cc2eb05ea0b7c57c527b84c23a6a0d6c3e303590a163018284a3770bac16a89aaa34b) (ReplayFast.packedGroup 6 0xfb45788be3028605e4268904d014e02dc0d3914b005a1d2c91381370eda198c3328342831f18940bfc28524fd0246372815f042a109c1de8d9d06ce286c06f82e70b2a164c312862d0df21bb437b86f30122412c1f6817500ea01f403f817f095e413405b914b005a489c09b86d30cc505fe8e4815b02fe2b820bad1c702bd02463728d9d06ce085421380df0b2a164c314862d0df21bdc8e3807500fa01fc1cb8091246a07ec682917902ae1f248e484af209902462ca85930122063c1628175005a445c201417f841626bc3ee90290e1605fc5e1446b8a8e1ffa1cac34f14210bbe091829d05423c3c2478e4082ff082c0a1901718c2077403a81a7014e074a0afc6250246286c72d8a1b10c2189431781230dda1b9430a870b16a205fc4bb8a5b14f20bbc3408a6f0852108c0f08213077a285405483950f521aec3ef846b150a1f1429784d702be29fa0bfc6250246205c1058b510e16286c430862502461b94214821305d626344e489d106f6050c5a3817e96a3286c430862502463b9c3128123102e189409182850dca10a421187f90b7a0b141188907070e2d3c90b91de968f27440ac86650cd6280c825910b07da26348b18143192527c60ac868122d12186312812314363b9c091862f0c4a0d9c63a8a1b120e22bc14285bd0c5a082c175886113e201d433f815b24ae4744332866b0e7e158c3e1854b221647848a384d7008e1402430c70b18ea0bac4f881d9095e47c42348143206642b422a898d003a4792173c62502460a143728861167a41944848d9d06ce0b9c176895c92130bb4174892a85cf048c31289090e16082c21c80df0c5a1b9410a8427077a286c48089470cfe056c0ec84af204e413403a80a724963d7492b88a10cca050c1738b2f8a62140250dc2ed0245218614286250b7a048c457870b143621845979065086a420c484846906f612bc0eb4b2f8c4a31d4372822504460b2c0f28b29872e10a250dc70b0c4a1bcc50d9065086a420c4848469095e2ca41c781d896532134179894694370894111822723592426176887a920f0bb486648c19ab24a32457d2871cb52186312886120ca0bb4484486185da241a2b1c2ed0ac520766fe87f784c23b82318c20307aa106a1cac20d096615aa1a4c14307aa07fc20d87830f0a1d0c3a69110835306a440e906c82ff056434092828247048c318817f252e288a0bfc63102464a7c318817f0c0e048c7ed42bda05a3f94024811082ff18c4091929d0c62341c0bf886104220af43188349072a2d1c50d88c1050a1bb437287f707fa2cbc6db85310a662d445948221044e165445786791f9d1fde1a48b471182187c10881230dda1fdc8318db7095e14c4299913b23822a1c5a88b288fef0b743fb48c1842222d445b8b0d163a23048b64b2984222ca215ec17f10c208443188349168e0af450dc8cb119a22b215ec34902fe18c44308b470422048c14286ed0dca1bcc50d82bd07fa2cbc8318db7095e14c42998b51145208441118d1e857b187c10886ed030e0af41de8a8720c636dc25785310a6644ec5a883bb1fe70c2c84b4a1b842222d445b8b0d212e3fcc59388c114353fce30f82110dda061c15e830b07760ef489d84af143536f61b0835f02c609125a3c2111186231459b8b5b162e0f5c594d063118312bc51448618c621c2c4308b1b16762aac2f1815b16992186385820b10c249dc54c862b0cfe2a82430c70b161a35e454e4631869218c451686070c6228c41a48a2d10c621845158a2f0dca05fc10a8d9d06ce28741cf88ad140d18c60918631160a0d245ac8623168a03645aa820b0aaa1034372817f042a109c6ce83671396230482583ed15522cb40a181791b7a2d2a460c6310dca05fc6ce89cb06922d6446488c716aa085421383bd06ce2d743d58aa9115b134c51447ab8e0a050c29c91ca8c6305fc31887aa8ea307cc08a4631824618c4580834916a6188c5a080d90ab60a1446088bf212e1034310861f0dca05fc6ce8367042a2c5445684af2276437c6398b290ea2412c55281ff028605e45a38dbd82b644d267cce9d04963a8a456c17f050a08c4318834916a61884091821509a6437c31d928e8ea31b940bf8d9d0c620d245a986231682156c0918b01081a0d9c30a8b5719f21c044568bd716521a6c3a88b46915b2d5c3808cf9162a2a940ff814323fa2d1a318c17f0c621eae3728771872e3672318c6e502fe08542138d9d06ce0d2409182850de618c425787710c3e188489d90df0f56347c45688b1145122b63728bd7209612bc3858555042a36741b388ad0b2628a6061854d0222044c45391a10396011c8f648ad8c42187c30a8a29212e19ac45688b31176103434d87518cfe1d4268fc4af044e0d940618b0383e6044a3d5c6210c3e36f45818d1f0f5536f64438885212e347e6398607080531ce37686f3061631cc1b24b038c42187c385820b077a35e40a191cb0a6214d43038b0296a310e421b852711792c0e5148b51232640823b8c771154e412c93f47718dca36741b38215084e0ef4581840d162e1c2c10585551af2050c5ad83ed165605e45a4815b02de430436cc73f014e1ca406781128c631b940bf8d9d0e160d9c31881d9162118c6372817f1b3a0d9c10a8427077a18c410589af0fba40a43ef87430e161b643b8904b143607645a64a1b8416)) (q (ReplayFast.packedGroup 6 0xb845bd48e791ce24ac17088d891cf0bdc16e88e69437433c50d825d04d23b8250dcf37049e3d623ffc22714351ade0209034878b0f143ff86b6963f19fc58f477d82f614d43be4b9b88f2129a5c9c0b724c10f163ff82090406284a1e1c3c3078a0f7456343c397c20f0c5774b8d8d3605e45c64b8f814e0ae25c6d2a70d852e2e574900107452e262d68a80970f385407c8e6e96ff19ac1d0c70b1a461d8a1a5c34b03ba0e825bcce6b01f2383a5bac22504420ae25b9c9e507c6270203bc3870cfe056c03b4b7182b649648e749f98a6a27e25b6c70120212dae29c88288f5b1eb41d14ad387920f2c5694b6587c62f825b1d2ab07712d7e19c8ece96a3083c2b54a1b943600b2080c101089d2d1e385867f1abd0dd634083750289274e4e98ced071a0dec4e749d393c625e41b989d296072c0c1eb83dd13012c0e4c883d513992b3e1cf897a959707fc0a18fcc958310a40f18362956318d440f4a85839e13ec0e44a679f463ae419e8f9294b72a543a48a66946f14e48064a1b8df21bdc098925c94172b3c5ed83d117e927467c583211e7126ce78e8f7d06523ee24d6d277152522b60a191ca90db171422a463189a218c2430c0e1094d20e6385870d17e50516386814483031c340c04813870e0e7a3ffc20f040a082c50547f983c638b23facf971d6e0cac7ba477f8efe10f44e5838d10d11dfe47a892f070e21b23a8c8f5125e19ac499474b877e0f541eb8aca8db3078c3a846b794da07fc56745e382b6178a318c0c5022118865c984b11709187e1eb8ce6834f080c1ea8631216a069a091c6f90dda1bdc3728122861f195c82d42498df21bdc16282c724c5057e37c86f7061e4aa48074123a0f60922048c1230122057c30f8dc30d6d187e3a5812302be024451b82150c3e134c89d862121be1b946ce9183072e1b64303877e8db3134c10a86e50de62f5c06186d90a9a044c8d081f3062e0d923bfc123050a100c63982d510ca219c2cb476d83c244aa0afc12305aa057a36cc2110b261654456446b95823c741498ef083b307b41dd415f82be286c0488b9703b23f6a0afc60708d61d2c0af8091173623a447582150db222b455846d98dca36745c9853906ce272c0a18739171511ae36c815f8c0e0244091815f16fd0f660f18b0282bf057c3a5809102460ba446b88d9155a0844456415f812211ac0ff812316f62e541c683d925461e0c3bf876d0eea0a1447088e3212e07fc0918b67028619ac0d48343171a0a440af83a316e511ae0488b810e1607fc091828507ca14e42b387dd0fce1fcc3c3846b25462de446b88d9212e057c87e8b708e971d2c04887f502460bac4b447f58122048c4c986d9255d1eb640990fc83531a6429b817b03511ea6335870b21b11d2e16a81228db3048c16a81d882bf064c0af44a38a6a05ec414446b8a721c2c8d441d98122076450d84a317210766235904b0122076450d8607155d1aee1bd8b5e8947181c23541d98122286c23586e50fea08546ce904906ce0ef41f686070e16082c2aa8b6916ea050c20481791712056c0ec90c102de12bc36c446b88d61b946ce8397012211ac251817f050a1b9410a84270de61aec3a588ad0446089c1b280c309a62c0a3a5c4370a9a030c26984928d77188430f888b1112100c2cb84d32276437c63944a38dca11ac10a8427077a367450d80910d7607fc3728215084e36741b387ad032e100c1de82850e16128c47788ed16da425c0a191cb0a6214d41778b8e894707fc385839f0a72159c3ef8743100e2d9433f815b09451aee1b38b9117321eac5b4446b943602442358367070e0dec37284230852084c0f18123050a46145af86f324ca0d844688ff3080511ae04881230f5234c423582eb136911ae1058123050a1b9435d8bd7216e0ef48dd874b0dda19ac1758839106e26b484b869b08d6465c29989b28d771aec09147a983fe1ea43d6cb9516ce1c04335814323fa2e1a3d4c1ff02461c2c8dd8d790e970bac4dd46bb85d625fa314c4b116c50c3e2f8828682eb12c45bb4091943605d4048862502460ba45f9418f8cfe056c8b3869282eb05d4048862514362a2a0bac175143618940488c2082eb05d4825818e82eb1b941878215084e286c048862515d62f2c31483ed17be05e460786e5042a109c1de8d9d06ce05d2314c091061e189450d8bcb15d6050c0ff86e51b3a0d9c61187010cd647f4607430f94360244312928a85df139c8f742e78cd618e20bac15b24d2029c878415f8a864082048c6250246286c0488bf10c4a286c0488a910e16057c06f82e70b2a164c37c86e5042a367421383bd238e01f403f818f20962854268904d014e446c05b8a8521ce1eb401640918c4a048c04891bf0122286c0af82e70c4a048c14286ed0dee1b940ba807500fa01fc88e91e707360bbc35d88231a0a12bc06f85950b2618a437c86ed0dee1bcc0c7874b020e02dc3e4802d061e04dc33a86628e97037c2ca859302461bb4379811304221d2c5b583fb074a1b4c140866309d600b23a5c29d0542390235dc4af0b2a1bcc61980b701be044c5a782c50ff10bbe385915105de056c8318bee82eb024431282850b7a0e6c1188a7a8123082c50d815f01be0b9c2ca85930c4a18b409186f90dda1bdc37286f3042a36742138367077a02444e5817500fa01fc115818f2096) (ReplayFast.packedGroup 6 0x34bc1d2812485e70bcc6df87810f7e0a3c19f8cff02490bce3f28dbf051e1bdc0fc81e9195a098c02c85ef053e322404c81c115ba1f2488782d1073a0e942478d2f1aea0454880921d068a1e2c08b82f28fcb0a746ae4781823e04743c047bf8c8e19143c0cd2f14aa36ca1c0c7070702203c3c192a10f011dd632284e286970dbc18086810d360d2c40190d086971dbc3ba834a8f7314e410291968f6b078c21447af842203040e7479f9b9637541948dc68003000428f479987ea45ca296d1370d81139610a842089030acc66240018f3215542ac8943128a155c6068001095e13947ac84790b5a189c8ad848089cb155c2aa8559181a11e42ab85550ab23034257845109c912063548597090214b23ccc5590aaa155c2a18c0c8cab194c32a8a5e8d5b064c35883b688f710dc23d4599a2a6106a23dc47b0b2d139e352852e89cb129425386ed20d5013e0618492800b064c8a140018ab615642aa800117f9000e2a2922c80031ee400085590aaa25144a18ced182500062cc8003000a00042ad85570ab215542578945181a2ff44a18c110cd2013c376862709ce139429781ed094d013e2ac85551286156c5fe8557181a25142cc8003000a000425787bf094a07b422884e5009e139c29685eb0b2d013e001800108b611742728d77009e318a354c6a90d5a165a2ccccaf0f7115b607084aa89cb117422d8c631aee36d401b84bf8b4231a2224c26f1899000e2b68003091613942488005089212fa272c2b5196512fe6b98d670ab6155c2aa84af17f6343c23b87a30f3e1f543d8853b09721ad492644498916359c2ad85570aaa177c272846e83230134066400389161244000859b000a156c2ab8555087611243c587910f1a03b438e87d50f6204bc25c86330006365c25f8d7f0a7a14ec0cb86b51be611743dc8c55032209a4066804d1999000e00180008adb15b43d78c7b1ace0c0c3cf87990f62320c626845d0b311ebe000859b191d15b6000859b0ab615543f280010912155c2aa8c7b1ae633946b1845d189a320c3d787b50f761f542b6853d19ba35ba641c55b0aaa320a5fdc55b0aae15643e4869d224612a45fd4c8381f612ea001c59b0ab61554699855b0aae1554001847109cb13943cf40ef807a03bc18144bf8b3635ec641803d097e1e3c2214d7b851e0ad415b8ccd1aa6347619d8ce899cb04bc3cd87b3097f156c2aa863501fa12fa23bc55b0aae024c2f2847699c30cdc6164005800a16bc66285a704c635da66ec1a109e6327a659c263198916660978d62800b16640024caf88f2147a2ccc599191f156c2aa87e59a3a10ea3dcc5570ab21554606451f8ab615642aa8bfc8607156c2ab87b885e7191c1948302809f156c2ab851f1b3620243c5879708e202242488c8a800b0004647804f000a169c647921d0f2a1d6c1798caf0b32010c63484f31b690bce17987e4991f169c2d78cdc98d3110c87c856d8aae156432284dc8893156c2aa84bb0f1e10ea097c55b0ab23392000cd7b000232cc020855b0ab21554097921d088633842b6859d1b82116c2338d8f18d243a42248c8f0f3603ec81c412f8ab615642aa878b0f1a1c743d884b90c6a370422d8467025d34ce2218d1d8f1a13963d884e48f7302242384759834214f226fc5570ab2047c26f4001800235ea272c6350971112e38e8758825f31a46c7809b80ae112a027c55b0aaa48743c784ba80030004670855b0aaa4874002878d0f620be425d40058ab615547e640018ab6155c2ac85550442013c3dc8c8f1a3a37042ce903718d218d425c87af0f621c743cb87bb0f1a110c0018005000211c46c78d9f086a019c04d802d025e04b46dc8d330c9e139281bcd1d04de370268ec7b9191e013c15a90368f73013c07e803d0ab6155425d87b90e623fa414782a919fa347281cc7b3097540b638a8422a02344742bd91389d5f12dc25a8bb88c0b17ec3024a75840e01e453a4e61a5260a7c1488e609d273a4c19f83291d5d399672783291cc93bf61d691aa9d273a4c1958efc9fe718947fb8ff305990c4e32d8312a01f45747fb500d859a3f9c0738246a003007407182471fed197603c8dd88cb3197432c86fc9fe7038c1454fcda43a1e3c25c4f938b86091a7bac4c10f1f1ecc3c746518ca6194437e4f5d84020f9405481aa9eb31aa48394f4982a2054c855450b82b6142a2ebce2f065638fa1bfc37f0bad3b9e2e486fc9dcb47cc01690ab00ca0b42770c24b04be3d22169c22305a5396e30c87569cab15ec2c286129c5b265417c8b169c272c2c90c8b1a9bfb08041f280a924a137ce2f5861297db032c0e8414f811a01620a4c14f000a05225ecc5a70b0a1772566c1e51fed282e5668bd907a22fb21e1c3c3141535e61628c0e9abf1c3c3828bf882eb0b840ba4d5984a609b47ac4d2389a644f241cc7091071347e1bd926e80e3173403843198ab60c62676c4c321ad339e385856698e741bc2494c0f80ca2f825fac53b0fa61e3a14dce3b05363b5a5bdcb7b05ba0bdc5c84bf18b5616f2151d14904690a5e15182971ca92fbe944929b234d2f8e2d08f3e97bf0b8417b88d6849b2f8c1268df31bca096c6f5424d97be099c1268e0097bf2f7c7094be397c609c412c82651dc92f8e5f18ed904ba3c4a5f1c269049e3d225f0c5c704892f7e1288df697b719143384b7b97e6))) (q (q (ReplayFast.packedGroup 6 0x24ea866c0270036430486b80cca18316042c784370926430486690d7099e184a86bc60b05f22282866c4370926133c8608437092612bc2c0858f0c262f5486650cf886e10e48c8852703da1bb47f350cd85f2258448089150e92255a865c4370872464429381e10dc2109a3d6c3d10f593a1e29a89529ccb399474350c18c22181c83ac2eb05f22312566c71500461624304907521820fb48358c6322e6489c56650c18056008c013858f0b123fcc1458195048e44140f281f903e610a41ab82c8a0eb1824013858f0d4e1b2c145907522e542ee21b8439245942d603c8dd0a0eb07948825073a1ea2ba2835c71507da4aac83c4c29841a30a282dd05b0a6e14e44a6505b913a14cc44d4f5d8a9a225248fc67f123d35d68358845095a247449384b31eba35d26fec1c10a0135d6106860b0c0e22dc499870520b61f743f98d75112a405449185331bf935d629c8d74a0b72ba48f4905a9ebb12b448e884520d6249c259820d0a62182c30388b712661c1422787dd0fe635d444a8549124637f68d483e111e935d61068705089e1f74814843708720f947ae8dfd1aea05dc49186970a5d41ae495906585f22112001c4370872000a256c62f0959418e4868699000a248a82dc923202a2252256c435086e03ac2565039899e11a281bc623094940560c491909f9b131425246e98dd242da7c3d1bb255e46bc3358e609d1b3f7c8c7461f9d1a187c518837f15553a365aa8b5d24ee2aa25cec3dd15691d2e55a874b17391b3e367833b15891b3e3678e9d064a3a32367c323067a3c12364c6cf0d921bf27c1c2ad08091e3e3c784bc841f082c1078a6e9d2732347914e5989a645526bac539040a44c2050c0a10905358e6b192151ae926de72c824b136d396672c82631c7508a674982288bd317a42f586fc9eab3d547ed4f5982b20dec8e84b7d96fa109a7abc6e505993d5663a8f4781223392770c6251add3b7e58682f513293b662a6849298530f2c6144dcb9db2372a76ec2f905ee25ba6e5cdcb17613b6617b82f913813ad630785ff0b2d399e161917f024922be4578e669d5b36dc4d14e9b93c60ba44d340b5a30208440fd8113016a3f8a6a4c5e90bde447a3d6c7050a721eb2681c9a51a922d4a2bec57d1a05375677e841f0df9372e17a89c89b8307943728fe69b7f25dc17a8a6e9b730fd48344b6f86da2dba5fbcbf705f20bdc4f14bf794020bd45fb4db587c62f726d9c6e5223d36a60e092908a270a542894d9f85a23fdc0bf4513807a144a697c5ef1a5d366e15691b69b330a3c07e922a9b1f3a6c1918f029b13362476e82571e553626131824b1ea935fe6bf826304963d5a6bfcf3304ae3b7a4f0c2571eb526de12b8e50902b20544f089b69af724a417c884296fb079416849e185be0b744f049b7936e0bd45be43078c8e0c1a6bacd631db2095c7894d6f8e2619026b1c2631dc1357612b8f469a8f03f47ba843a8bcf167407e85e69a671b8c37986409a5f0494143809d05a10a8e90e82ed0545346604a8ee48e4703f413cc03d010e02b439687310e461e5413c8d0f8ade110a680c07117a242b253cc4b314f133fe0ad92790a1533b61c7815b202a142a436c62310d9339606f82d099bb030c8904cd98a9a0bca659c5ef055e1f224d7c20d135d32be8658148845308a47964cad848e41d40348fe6991f1eec2714b9f86520cec19f8eac958b2b1419383391f052b1676183211d6906ae0bc83d103552ad655a874b15a62b123ccc14f0ca11dde06f821101862e7a1d1c3a302f22e2c3bb84af0e9a044c0538c1c8a53084c3cc418d831a13a42944c898b4a2f2251dc5ad1475320e3418c6987360d8a631c7170845317e1fb902c98ab39548404c2d8e2e36721a5c3cb06952c6637686f70dca29ac81240ab963202aa608c499092508a61148e931f0e0c9c7634bfb963202ba5f1c5a50b3e3e6a5d9c59d17c5179e2f380ae94bf162c2c185dc85a7089416947e98e1a056c3f492b68fcb00942ddc01502a9116621d90bb18590bce22c82f319b21f948118c5e88b30bcc66c85bb15ae057402c8459095e1bdc0fc86e703d207c43208635056a044c1598c890396357407e819f13191efe01e803888b336a46ba85bb00b216741798cd902ba0104221878b0fca317c2438d990f7e322452f8d190126116252fc2f319b20a9c81147bf9aea16ec02c859d05e633640ae804108861e2c2438d990092022422c8d190f030aa47f444599aea0bcc66c85bb02ba01043c0805902421674216821d0bca1c6c2bc84590f7e36246df805f029d250e10e80870e35203e12e814e8fcb16ec13780588b7735d41798cd9222a317c01b80390f2a1f9414785ba8fcb0bcc66c90e91912445462f873101f2203a2ddc2f31fde3362179cd750fca08b4232845f1b12169402182f31b5216ec0768a5f1b32125c22187950f1a097c125875b0f62351c6808235097a01942e18633244e40944a14a5f8916297a2ddca5f0b76122c6cc45bb9b52117c6c48a5f008a1694021849708861e2c38e85bb210a340252fcc8900760bcc116826118be11946d48d750b4a110c3ca873101fa203a4a1cdbf065234ba407c0ad19fa022468c89731b3120265d9880885e70bcc3f2c26118bd0bce1798467029e094402c42f385e60a4468c42f385e60a7c64442f381321f941478d7505e6) (ReplayFast.packedGroup 6 0x21ae2a6854b1151215e01188dc909f01dc256885905c623aa3b0c917000a254213dc0890532179413d87612439212e203840d00462342422c1f10df91d2e02185a524421502396c1870765197606984e711ee12b44684551973a1d2a297c7050945139e06880d9107a01dc47b40ad807a0224056872d0e621e5c3ca8d0f08e5112e225878a857f0afc4a6449d8a1e32da027c04f093a24ca263c003004e15440618c1080ef10d421b8076857f10dc21c84e6809f249c26388950a5e008c46c840d057e013c32e9015124614cc422891f125d211638285550fd61f8c2b2404f809e24ac49384c7112a10dc2578835123a12cc42280c31db120d621a8437206d013e027865d898e3d72027d065098e22542688437009d131e26389268a5f10dc21c869b20c5131e15f892f0e02247c01188d9081a10dc21c8555040a14e42b387db0fc61fac8fb9062857f008c46c8435086e185430c861d12563f3448e4077898e2182011c077057e14bc011865d11e91d4606282b88dd308145b687dd0fe614e4425465d8a5e01dc15f802312662254256891d0b26160421a843707c6197449386e9096224ac88387510cf210147d984971f5d1ba603b82bf0a5e008c44a8439086e197400289231266249c3a891948cbb01dc15f852f004624344998895095a2474013858f124e1d24258892b2232182c14543a387a20e8a011c023018a43c2011c439086e1974002802320b63a1c45440238cba024488f802301be0b442c48247238e118c10a84150dd22eb48b98d2322aa0d5c1d682f3200d1ba62c0858f0c25197610a80270b1e100c1458db3084d14be15f8077093a000c82483ed004e163c3e6828b223e1bdc06f914b0e2a367410a8415005616240ca908b03f512763088607121222da15fc0770422037c66e41b387d61ba2080cb9f158901de0808d75122a0afc20a859300461604013858f0b1201dc0d9885f20ee12741f583f50516184c24686251fe644142a4915503f21acc803852d86ae091a24ec5930b02006c24e8fe510c6220c434887d0cf20f84335822b1e49127625688690a5221dc106893b06ce164c2c0858f0b121fb44418b7f10f9070e6dc8612836701dc825885e80ef01dc0d9904b114506ce03b82bf040e14c4825888f11320e1c0ad807902e61d0c3ef8ce7113901de15f84ad0b2616040d981c30a5a19e4297908300f219ac2c0801b1fca10d421b8c671c4638846fa8219045610ac45c88bb093a125c03b452f85d62332296c1b3057e0bac46441c383660afc17588b083670afc25681b3120623dc47c89cb02b601e41c788fd09664a620d9cbd5057e081c0d9891b121e245c335815b0cfe01e41c19257122106ce2c9858100562f5418b8679003608cc84181b31146258c84683f50796387470383291bd906ce2c9858100562f5418b82bf0cf2006c11990830a5a22a432e821307ea070c0d98a848a5b0e1c29883cb0d361c04335906d1032201c29691cf113114b61fa8f252336070c56241019aea245415f852f02022f542968593095a1604841867900f2160400d8233032e00ac0aa8593062e08046ec88f711e223e44e5855b01a610240bc815b071e462a32ec5930b02006c4819083046619e432e452d82022f5415f8531210621ac0bc888307a21a6c10081970b2600ac2c0801b062e0554434823310fa19e4380866b1bb203e42964101857e20d4466853102020afc85485930b02163c2c480f905f203f446283f30e0a420c34a884f04be336c45d484f899e37ba080c4ad1172034c46682010b2616042c7858907e612cc382810100f2218a426c875000a21aa41ac2eb057d14be2a58914889f056c4a242bf90a6113c42b860b089e215c38b82bf004e163c297828b220a079421386d5080514be2278857057e10dc21c80050a5e1f744188205159a21745b688588a5f0afc41888350a5e10e421b8005109e14c43f9854b10ba212e38291a8889f113c42c452f87be20f2227c70f0a620afc4188205095a212c258844f0fc6185c2ad894f1082102417688350a5e1fac33f884c8a5f10dc21c86970d361a7c42e884f0e2a0fdc955852e929f2f541768834857f14c442c883d109a19fc38584ad10960e144a788570962175415f8564929f0e14825917510ba0ef4416820b0f5124566ba85930b02006c48a894f0e2e214c42c8c29202a412c531884f10ba19e441e8233106a14cc335822b1e7930a642c882d071e21348418853106220f4539c14323e1253e42c88570baa216442b84ad1096214c258882d109a082c1c78b46922b35d47e0904b20ee405420a85930046009c2c78589122a189438b852917ae0a2c3598ff31fce091c1ab90d2922b12b483a83f517aa405421b80cb0926435c0e8813d08c629cc48a8961127e256c4b188830c2e49f248ac2f9129e24546148956a0ef084c83b842094e723f44e5886914e623e283bc213175a16042c783f50c250fe610983f920ed3f066ba90c1004e006c06690cb219a3f0430582f9219d3a1e743895aa19f255c29a894e9f8335d486080a7004e006c06690cd2196433c25690d717aa182c2478fc1056e0ad43088fb51e6a246c4b083c90545433e25690d717aa416c30590d8a197432c15590cea1b3080486c81ab05f2245286cd0290fba2ba417c8956a1af182c49d8957096a24da49dc4b3096e)) (q (ReplayFast.packedGroup 6 0xe1c0ad801b0056055406c84170046009c2c782890b023f9435a85930b1210e40b7873f0e821d143e1876b10164784285854b0a0242ec3328691057e0fcc115843706820d0c74a83df0fa10afe2db858100363f9421584371d8a3b2474c8ea70b3a086402185e508861e2c2bc84d9045622f206cc4390e16082c941816f0cca1d0c28087df0a62339a068c08b000a050c20b80231116221c16d86071141022e00d802b02aa00143e6808b01b2050c418889d028603443aa84af096e12cc44b88a081a3105c011814311160344206815b070e156421c82bf0a0242ec332889b0ec6202c3f181df0a22339a15fc1430d6a21aa06cc7cd0116006c015815502b60e1c2ac843902de1d0c3a287df1016036467387630a62467206cc7cd0116227445b8853095a44d40bb817b057d022e0ff820710610016002895b0b26160433c800512c6022c4668349087a14c44818883129615641c08417004623bc2068387121e1c2c10585670fbe1f6c3a187c501b205bc8f081431152151c1fa821312a645cc28c8e5b12c110f64818883082e008c015801b0872140409e815507ea084c8b9854712a60e1c487843d0e7e05bc105895a887b23bc4b086190e12155c1c0840d0eae1a7c8d1891a870319fc4a54349800a022c466890312c6220c1c3890f0b26160433c8439009e1c341a4820911520e04280813d0c960ef41df891b030e1ebc17a885c870308241c3890f0a62256c6db8ce70fbe1d0c403816f067a2432045c0051206258c4418387121e164c2c086790872022c027870d04120f4c20d864b0f0a04f43f185010a6242944ad41db9d163a941948ea881830fac396408b882e008c00282d511dd001621e80050116139c060887d10ee1b14868880b0fc6200c380840d086a10dc2aa839f10be151c43a86990a661d5c2b286150c3a12bc43740c18116001427385930b0219e421a84390c360e0402780c10e0219ac0ed820b089e151c2a68501027a24248fe85330ace3f247e287df0e86201c0b88691089629f2227c7010056006c21c81551132140486885312475076e30d889d000a022c21e861b0702013c060870109ce10342a385b50c32113c0ed8915129a1b7c86845b584260fd48b98956889f0e04027808b000a186c060866b0e02139c2c985810cf2153421c8501027a245422792828183228c10983f522e61c0c4ae8959041616d41e58917030e0be454280c110b116d62a389510a6643da1c0c61b0116001427383d7070216d4451461b8b26160433c80050116139c1f187ab087a0aec8538959003600ac0cb815502861604119866b19f1139e21b843906ce1dfc273887d1b722564451870504160f8c29c81430ace1f74814877d12221d82273c3670cd60e1c43b8db910be0f8c3dc869b0d32213221ec00509ce10f40118867070e23aa273c0050b26160433c84e710fa23ac01187070f9d16d62a3895112b214cc6db44e7800a164c2c086790e0219ac27383d70b6a19fc8e7862b0db516d62c985810b1e16243f6838187ae0e02273c66b0e0210e4011886711c62374105881323fa222c09e88b8800b272c380884b011621a430d8023009e234447e85b506ce23e40ad84e7000a23ec2518db9111d16d6434866713961c04415884b11fa082c47c815b09ce001447d85330946159c3ef87e30e861f1440385b4800b212c21b8439000a151c478888f02f22daa333c43708721a6c34c88f1000a23ea30dc9cb1056212c1c688fd24ee206444787df0fc6151c3a187c5100e23ec34c853311f216d62aa8701085619fc0ad87630e72478495b87eb23a219a433385b48117022c027877f0c361ba44e5886904124a8c3c287e311fa2066852853324ee23ec2a3888e8dd3022c02787070efe247c2c085930cf21ba443e87cfa38a1e143f183491146151c4ac89510a6642921a4c02b003610e40cb834902aa2cba374c3810d8a434436dc80d0f0e1f3c43b46c58b2616042c785890cfe1fb21c0c2090701186e38385930b02163c2c488b110c6145430d862a8117164c2c0858f0b12022c36288b110c61454443881307e51b16045891f124e0d9c49586c512b2272c3d588a28d8b164c2c086790872006c015808b02aa140448f85430d8a223c47d86e911f91b16380892706ce164c2c086790872006c015808b02aa1404298891f0cd61b1440c880721a21b6c47a89149257022c43e886910be0e7c43b49278b02163c309808b004e006c38b8d9d019a16042c7841700460a247f285931f0d248e0e3887d070a21a20e3c383071e272a045c9230b26160433c81c70b1e10dc309854d0115071e21c81c71bf9248e2c0858f22ea184a48fc0270b1e0ef448f8023009e0a2449388b1079e0f944788923111d249e48f804f004e163c0118289077a0f8c1f083cb110e22cc491d1c10dc22f5a48fc3d707b622c244bc835112d24761c592768a8f151c80a49158cfe2512381c7030e022572256c0d301a212b2426c43708722132488c3d1213520a6414815b1291186e33f88ba8b6b00cc2da811f20061cd438e87bb0af2138430d92290a1522e62a6850081b3103439480d101b222e2487c15b129524363b1894a913319fc44c4909a3fa250247ac7b9232e082c42f48d9a096013a45cc85d00ee24fa437c4a510dd22de203840d0046238a44ac2f7004512b649b84ad11c5) (ReplayFast.packedGroup 6 0x22120d4c29700522a341108297069206a4449422186020a5c11081790692242a110c2970602065c44883410442206c1a4890b124a1a6c38285390d8223cc335892c84431d3414b8301032e22441a08391044208941a48925171e30721c8ca8d00510e061a4892900520aec5ef434985ba00a2180c301068300a414b82dd12610c0611382250766061c14b83010682224c1eb888c86830a5c112830104420f7445a82b9116a00a416f80c510850c0614b8029068208e4180434185e200a416e89048603088c178829706020dac1c88f448603088c1108edb19d23d2a14bc02905c200648c1829700520b5446142f1844e088c11283b507661bac93841d981860b8a00cc01903b2182c2c1858b0bba0d02010c21322f9006601080190101076654480288183056c382838f0cfe495c8e886bd19f500a60608029167a214417882f912a903060148223044a341418080c103b235ea1a0c22104462fba0ecc223044a402c01440c180520e041a08349018200a417882eb1185030601482f1018212bc11182250596076453181e5113e109c1fb895f0e9223fa1c0c2f906810d2611182251ead0d0e37281e508510d06180802910860d0441982f105da21521a0c0c1095e00a4111822517aa47cc165883f0dca07942138a6307ee20bc42d874910750c060148223044a402c17a82f710a907661138223044a47cc80582cb0dda076448942f18446089480540c18052088c112900b0052030459e830106820bc442a84b312710d06111822114be4a3a180c029167a255417c885085e300a4060830105e22142180c029018212dc25a893485e312c442442d3916a24c41e7890a818303ac31782d2805300a446b80c105d222aa171c221044a0a6c16dce43052a3baa14dc291053e3972115c14300f205c2060c60b0181076e7df8f2106523dfa0d4c0cb16e903060148bdf11c900a60d488ab005218444764029919e00a446980c111aa0d2c47441a98052234c06088d5119e0e5c14d402983b606a406088d511b60b6c1b388e9119e19fc01488ed0d361c048688a3d100900a643288db05b623a433f836702b606a401488ab07ee0a5c41b820700f2495c470402990ca236c16d88cf06ce056c0ed80c111aa00a41108225003208ac825888902aa050c745829525090b6e113822306be0d7437187b485370c0414d41a98352076e06088d5119e0f241e581db11d90a5e11082250ea105b6103807902d906a646781a9052e23b214dc22704420dac1158ef8835306a40edd04b111106a64678865053623b40cb8029044200640a1815503523a441fb88ab0c0e0bb447241a9844a089c332822103b62e7c1fb8291115503061138225018222242ca8583119e06a484c83b311da07840f681f107c60a6c16d8679044e08845628f2485b7103c00c8fea85573d4c792824f1c390a6e46782978cd623a20d4c8cf044e089406088890116237c1de83ed11da21940ff8143035223a2045c193011508261028b6c82830c241dd413fa56e1d1c28540d98082283c22140d587a22ed2068ce771f6a068475f408b844e089435883ba80ef3b746df404f85563bf2015c6ed0dad008e382856680371bac36b4005852e0a6a001c01b0006008c475804f10b2001416c88c8800b184400240038036013c42c887d000a000c4a885930b02163c2c48407011600ac06a851512b21c4406c893d01a6034447583f100ee228a06cc01b109d034600d804f05c62162045c01b12b2013c00d80d1127a216404584af096e20d44ae40d18036013c42c89590966022e20b877f1b59013e00d89590116013c475802301b203446d640d9803603644ae804f11d6008c2c985810b1e162401580d5220e145206cc01b009e225447540d58036245c1df89ca81a30d04002404f803600142c985810b1e162416a85150f9a0b74027408b8036001421a8437095e218449e84b10c0e257203bc17b0a6a20a2015c01b07a6272a013c20b202d006e00d8005004e251c30888bb05e20b6c42b40278c0e001200dc02710d2056c0688027000a000c425888f003623ec41e88fd0e161974251401b804e034400d802b02aa223c33f815b03fe082447e87550e1620ac42580050d6a10ac03b88f70682036404583a1168e050409f85450c8a166c47d867101aa128a1a0c3670efe0afe38a8d9c8413001447e84af086a10dc1a1883d10c223dc258834081a3009c00288690412034447e82bf107a0d0e25b83418c0e240215fc4af086a10dc43084c681a300142a788fd0117056c21c870b04160e849339016804f0014013808b01a221dc1048341057e23621a0c437095e181c249887b018612dc41642bf8b2616042c7858924d6184434a420986ce0fe43bf40d1804e0014045802b003610e40aa885f0a02199443b90bb10ea1c2c3fe87df100e248c3b1408b8a960012013c15b070e19fc0028027009e1c3410485e3057e0f4c1a087df01a20e6c045834305ee2282045c04f07a6022c30388e707e20bdc462408b8b02006c11983bf07a60ef42c9802b062e22cc7e882f509fa022a1a1c609110d0d061c38743100e05bc19e868e857f082438683870872106c32587830f0a04f440387e30d1e199428080d18a62153c852889c8117376c4204027800a412c0ad83870cfe0014015801b02aa022c06880d9004e07fc44e40278cfe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8dc026814e872703cc1c985170ac31b9c0f4839b2486109a28bc78300b10e4e28785310a02135c07984310dee07e42ae855f0b86118428b8493182225cc00e83928a2f170c11b848b210243a431987990a2e19cc2b08261187519ce1308c6a8ac3157c8568261189e314c62d8c57201233a424b878d05d6154228bcce3002230fc6638cd5199e3244804849701fe1e3a287c0f3086213f4279813d0abe42b42878469000e123c924450f84461bbc37a85c321021dac331843b869e0e5a079c431046e119c0a780590a6219cc2808ad70996424c023819b08c6019411181f903d21574089864b016e00b408c812d072e0d1434380f30ac210ec6be8d251ad235b439683290a1e293c28b443b88761e2c3dd87470f5634d23a3c72d0eea14cc29b87af1579158666387b5197a158421d472d8c8a1cb46928d690a820ca491983048e5b191421d87470f161ebc64746878aba157c24c4673886208dc23380590336053c231806509e6193426d8045010203b4874848b04c6338c6638cd5199e402424b86350f1d136e29881f903d215742af8c11002a044c0404431900620640fa86f508621cb48bd443190321b4c230845b103213c427e87ed0a6207a40f881cd09b6324466b8ccb19aa1a1c40d86730a2e195c2188cce89b7119c40c84fd0ba219941b3881109b6208419c882489b748743ca873d008614c40f481f1039a15744e586911042209440581a30f8e282455d8ab9029a136c8f0482b8aea480a412ccf1049e312a410cc95049e30ea40dc5311922331c66b8687023e1a260208689029920464088cf4903307e40f488031032134423381149033206440d88030a621bdc0fc855d0abe0b444108465008e020400e8c110dce07a440a8d31056e109a410c7ed104230fc1258c40904309541308cb8903320640fc86f710060b442fc860b0c0e006440d87ed0dde07a437a85d90ed613cc1cd866322e64a046ca855d1056209441089a105be2bfa415ca4110530bac16a89ba904b14cc87988219cc219ac957481983f21bdc168860b0c0e15748dd88191625206e29886f503ea140452a917a90332c542998b1a8f33157439792470f3232aa408c24f189d2016322864719ae295465e48039232095c02c47ff9822005451d430f8b620c3c32b8315002e18447f247ed8fda01362d585310aba157c1198015009a118460847ed8a6207d437a855d15ae0e5c1b29129248e184418785008fb716c490847d184ba30fa3e7c259029d1f162d686fb0dde07d437386f506ca1b3c2f186788f6b333c2878cd68f5f1ebc39784f30f6a143c6d083291a511ed66dd83291a591ebe667850f19ae2954279872e8f571d2c6d0402782b6009a1d0c20b070e0e823cccdbb067e335a397c72f196a32441948c988e5f1cbc69a832719c51e160d18d5a80ab015402b819a8f07098c1378c3e8eff198c2c7477d8e222f3a265c59b0b3e338a14cc0e1099644cc2554005800a3d0472b82991db51dae2fc86030b1d1d8e00a903c8ec3011489f4757881e1c5c32c4751825a36a23a6c11f09c11d1e2d2804321791cb62d48a808e232af429b8bc68e070cfc75546e98b4e184a36fc06f14b11b6e268864a8c1318240e545f5814617d414446cf846e41ec2e1814e8d8b3c941958efa8d8303a401646bf81162a0432b85e28d5f047c27140b58b8a3b9a001c00301691aa60018eb48d47000c354469f80063b9234ac0031e911a3e00191808cd3000c8a2460580061812333c0030ffd19760018b928c4f000c313464b800628a213fc00304fd18ae00191ec8c37000c8934129800604a230cc0030d5d18560018c368c13000c8b245f1800620822f1c003215d175e00190968b6b000c4124597800620422cac0030d45164e0018fe2805b000c016458f8006165a052c8a70149162e2eb8e528b13000c03f8d19022516063b487b7097915463d884bc8a9f0e645d18b4e8a8f14ac608451b8dda190228ac1ef10890d26102834883af1c2c0eb4511882e1542285c3bd0d9d141e188879889cf1be458c424980ea295a0afc24902bd1366543808a85a71654169414183160502263c71116a112b62d08bc8894716945d9444f8e22357a027c099009d112e0008ca6887b00046b544398002316221bc0011b5510d60008da68857000468a441b8002334a203c001190d0fe60008d9287e700046d143f1800236ba1dfc0011b050ece00182bb005242aa1c6c5570a35046e0ad811a86ef1c0435f40b386ee02ca1b9c3d117190d263828a36868f0dbc4f841d786f6075a0afc5f102bd06061c6818086831c1c31542f187c61eaa171c28f120d06b60ff81ac85af185c93942d38d0630ca160c1ff16d90a5e1df8ad284ef0dcc83341d997a248c20d4c5790f162f22045c08b0052076482481a9151108962e88a7483b300a454681a98c22022e0ec808b06820a5c0d488930a7224920d4c1a905ae00a20ecc2d3035207640d4829700520b5c16c88428117022c0d482970052089416b890a844b0b4c0d48029044a09dc7b6849105c5022e0d4802905ae0d2411382250766061c053829711260d0404589210a6e0bc44828177076a1a5c1698029081a088c2488f7f1eda3d3c492834705821c14283434985a60b8c0d442d3868206a41478297044e08941ed83e505a61cb444943018002355a110c0c3018a) (ReplayFast.packedGroup 6 0x7c412c8c6a83e301ec0f8833706620acc64e41f180f63fbc0a4414b80f605247f7807b0292052c19b833121de06662d586f703f2325464e85c3054a08cc7f3817d802609120a5c07b029216ac37b81f91a1243bc2e18cb504660cbc0098d610ea609120a4c07b0dee07e402c815d066e0cbc0a4814f123235840a582a51fce09bc8088c6a8297408c1388c6a82931bd41b386e703ea08dc1b181e908520da203dc07b023b013427c82f280f701ec08cc04d09f60bca03dc07b19c60cdc648407b86660cd465a404d8296046403d814f15ae0164026814902d504660a5807b15ae016426584f3023204740be8cc719ae338c322845882fb047403d826700b104760a5807b15ae016402682631981046603d814b027a001c56b804d0232330463c8d4b06520cec08e8d2082330e0c08c414b8232071c0a5416b84a233020a5c07b00b2052c12b814e829701ec3268059009a34ec60c87910fe21e5439e859d0aba2cbc6a58a551a4215a41958647032e024c338411980f601641318118823b1d4469b4119809a01ec08e814f0232016412d8d3a823b01ec08e815d023201640268d3b0b7235f208eccc702330464020807b02ba052a08cc07b00b204740a58ad702ba04640b5825b0b620474026911d189105ae03d80590b3a0134298850114aa096c6a58d2102ab0cac85c411980f6057456b804d0a62053c2808155023231220aac1f5009a1bd403d8ad70a62053c2808a5506c201640cc909f210e019423180c509b5052e0268cc1029301ec1368058823b01ec02c827100f604740ae8059009a09a4660411d827a05240a58a5500f6016402681551a7634842ce811d01b211040d081a306560c9c63c8d371a9621fc660415580f609c402c414b809a01ec59787cf1a89052603d8059027a135c4078b2e828f1e5c3dd871e81271c4429c8533157501ee2338147012601ec877826b187d051e12f8093809a024c2338c48812701ec026826121de330203dc467012607d402686f50a6201ec2808a5506c2051c0fc86e703d200cc0a48c9b187611846548429022a03fc4e9414994aa135c026855d0abe04646178d4b1a421684804864710020cac08e868921721e2c3ca879118f2118408b87f10916350c338838d1a82125c29c8bfe8233295408c8337063a34d208cca550aba052408c811d09da311469a864302d616848048caf0f22065c3f891b114d105260aa81490e6a1e2c0a5900902d631aa0aacc451a6a05ac5264149822e05543238149192d0556635816b147d05262d09009149a1e441bd9206812707d402686f50a6201ec2808a5506c2051c217855d0abe34ec6508d7d1a4a0cdc10f811d02920554627805702d6410c0a5839d0e6a1c6c04184991ad202240498c7d196634420aac04d1a7644041298cf482933284019803f222a331a03dc07b08ce00ce0198041006e30ea019cca10066313a03dc4f1028e013429881e903e2157c0a48d3b194235c408f8155198e0e4c10c81cd1a9e068c0a687370e5611842338d6d189e015c0b5807b142612cc50641558292013469d846702a90526278804d060a052421285a524361e5439e8467061e05f408f874f038e0984624417d82fa3512212c4f119ae324408f804d1982119c01c8c3f0f2a05ac9114149860a05242d4804d08623304648831d084a32f2218c5a9009a10c41998327084a3482218c5a9009a326c18d8c99084b1b4c5404149809a0524212843119360cb464e443186660ce469b4425998232441978cc2829313c440d84f1009a169490d87950e7a0524233830e829301340a481c71a8a481469b430f9936099461d41498e9e052408f8784860b0e4c10c8305007108662308218860b1e5439e86e703d2013421284f1060a2e8c1878c9b105634da1c9c04d0dce07a42308219084a0c145d1830f193634dc1918d20860b16a402681f50dea0d841b185c30d7e425210cc5310aba157c43f87fe828f116c0268d3d1aca0c14665839309fa13c46518d870082047c10c84310f2a1cf40a58147065e06846a8887f190110c622d87891945086622d816b04310e4e22d8305199635940268d3d0a6236442d083930a02328c52a9009066e349c3c58791023a191c08b87f1149a325c1bd866e8727168422d84f31b0e0e4c21884430f221fc491f8bdb0d7a3542218c45b006e08621c9c04d1a7a0cc491f8d50860b013422d8d3d04ca08662338c5282fb099462e415584ca313a079c04702a902360098246809b10c411b855d0abe03cc1c984f1009a143c0468011187e331c66b842f0066015c01c811f0f161eec1cb834f197a087c2a0871b0a2e333a046c50f007e086421882370726053c2d490950c661184278808d0cca03cc2af90ad06ce154c1cb8345069e15d42e98d651862313c6b68d711a4a10bc02b864f064e0c144e587690d221cec3e087b70e4a202c0a5814d243e05f40b381690a6a077c5dc80d30981174e1c984f10a1e10c411b814f072e0d3c2ba839b007e16a484a80f3044600e43c58795022e1eec39e867319d2053414781970aea0d1437381e903e2109c36987c50806190c82f830512e634b42e98d288ce70c9c1308c448a1f0e4c026843109e2143c079855f215a15746508c3b194632ac21680370072015c3c58c9104320e5c1a78c990e96049c652871b0a2f020c24c404d8862)) (q (ReplayFast.packedGroup 6 0x47ac0b084ec845b0cac64b421d8d4e0fb436b421b8b86440431e86190b1e1a0c020421981d62c220fdc70b24be3fec7ac41f9881e0d5c1aa815d013e00ca08ec213030e0fac0e4410b821604720fac5a70b2e37ca003c0070ead07a600386de83bf001c89f41a9800e1d8205ac0070169066e00386088333001c189417b800e399a0b5c0070bd105a600386c882bb001c6ea4003800e000a0aac00710e5053e003900e829b001c32c414b800e194206ec00701b904de0038a6a8253001c6004121800e196a08fc0072385047600381288233001c09b410f800e458202fc00722ed017600390a280b7001c1644059800e41ea02ac0071045013600390068093001c80e4041800e1bf2019c00703f50046108864a801712a460440078016004401980068023052c005801118de0104638911515ad0106005810f00aa004402f804d05e61694244867d190a117c0ae8c80801700cc02682f30912043c02a804100b2444c3ca87310022012400590e920463664924400b845a016412b8c2b021e0154020805922261e343d887910fe21e2c3cb871d0b3a048402f819b029e125c671844d100a0024005805d00b61adc33884710d12175429784b880930154020805922261e543988049045a333a024c10f00aa004402490e90f0249242898d12821f0154008846700b2167422e84631b0a30d403a805f009a0bcc2a984fb195201040b584f909de110c6d88da50f161e543c88645023e1c743dd873d0fe213843ba814d19c22f6c282817b03fe05cc39f87cb0e52147402d849f0fdd015600884670022015408784631ad9043e008845d1aca01341798497091235a202ac059023a35f4008807500be01342af8bb9176e01543468a4b0416056c8a78ce680ab017c4e5403388ce00460198199198e00cc0cc8c3f029631c4008805908b6332c02b8119192210b40188c2b00be013417981f903d2157c27c84ef19c6335c2d08805104e047c86486b70f161e543c8894302d21eec39e87f119761d34271900317b625cc230817b0d321c046678cd5021e022418c80fb108e1c6a008c119192210b40188c2b00be013417980550b3a05540b484f909de110c6718cd70f161e543c88805023e1e5c3dd873d0fe21adc3a684e30ce205344a1868b02f61a6465d8973199e022438d8577043611cc18c801083330984627814b1872017c64487950eb60a7c11a415580be01341798cc70b3a432466b84f514aa338c0aa8cbc82d7017c02682f32192369427a8a551b6205546954167a15a2fba0aec043092e110c3ca878d0eb61ec411a82a305d612f207ac20b0cfe0c7a03dc57f0bb900ce019804d09de0bca019c56100f6351408e856100f6352c3228c4900be013417984fb1a76326c01985a1206a209c08f878b0f2211043dd87f10e9a19c438080f5088a11b412e813e81eb0134179805f023a158403d8d4b0c8a34ec2d08c4909f600cc41387910fe219c464d811f0f2a1cf40a6878b0f761abc34c90350e0205ec3a6867f0882059c0b4878d0f621c746178d3d01ea01642349229090a0c646a040f5985e01342a985d108c21a4c6a1880b0fc6077c2b380f5093612ea03dc26b023a31ac02f804d05e613bc27d8033189e317461d85a1023e1914220838f00f505562d08154810743d4104407b80be313c81a8c6a80bf017c0268cd880bf017c0ae804d05e61bdc36a82b30b5e01ec2028fef20463f948aa80131caa4104234407b809a1234179405f809a0bcc27d811d0f320664648811f19c620140d484330e5e15742af807b08ce118c0b58059198e335465c81210996010460c821b00be1e2c38d85790e3a020c2ef800f0906333a03dc199187e0474397807b04aa1c9a0ccc22d08ce09840cc41a98abe07d40d490ad08b6117448c824f033107d6665801108b611743e8805883530474651833f1b21066608e8c6b067e30ea0b5c15d00f61bec0fc847482bb1b9c0f48427073601ea0a4c2a7045d01ee03d816b1a96057469b833b067a33040a48c9a82bb1b9c0f4842900f60574685804d05e605ac6a5819919820cfc64d81c50daa12240a583ff1a8234ec63c839d04f5057603d816b1a960664660833f1936057469083a501ae161c37a81f523320d8c02682f3038a04b437b86e703d210a41fd82611892011c032827f227106660cc82b31fdd066603d855d02ba34849238d4502d6352c3228433009a0bcc02c81210b36086412c81991982416463c825b1a1608742448d410bca06a469d425b8dce07a415283a508520ff20ccc07b02d606646a54259809a152c17942198b5e0862128c3a50805086603d816b1a9633040ccc33f000e052c63c416b80f6066402c814f02d601ec0ae8d210cae1bd40fa8199029e08dc1b187db0629066603d815d1a42013417985a90a962a020aec199064a0c8c190811d196a338c0ae8ad6833306641958219023a358210cc199248604f417f804d04320bca0ccc2ff009a0bcc08c8199043313e439741998c9a44547f78c3b04aa06620f8c013231905768778ce28297013424882f2829343bc0ae407b8dce07a41b3842903ea1bd403d836106d101ee0a5807b029216ac37d86f70dde07e437381f10d9e08c41198013002e091487f888083e3052c32b807b029207d41b385ab0dea0d8c9088314829701ec0a485ab207e052c03d8149222a) (ReplayFast.packedGroup 6 0x22c0918dc7006e087c312863d0bb2163c321814b029a04847298e4d1c7e16840938325104e1e2c3c881170fe20c1c1e78670843f002c01882a1043e095471d421fa05e015a091c46700af002c01882a11ca2126c231800b00620a8425c8031054226dc00582db000a0b1401882a11ca2117472391bd1c96015c8aa82a104da0e6c72040a3814612648378489005a13a48f74057851e18d401882a100160bac4f484971c92424c2448e2f03a2393c0d188c08063015c00580311db6048c2328d548247002c0188edb1aaa002c02b82db0bde0a3c0028031019a3c7422f8122819b169c04586251fee18f40668ff282470bb40058e4301fa015c2d380050062463c16d85ef051e184c4f484cb20de1224236405780163a4c018c1230b8600c431f90808063002c1778ded024611cc0058f1d000a46f40058f1900ae10bc721803101f20b6c2f785a70116170c2c78005058a105414782ed086604840a68efb1e3e0a7410f81271e36132c04484bd0f661c82239c45b024510ce2d3863d21290bbe2338122853b028c24c8259a0de122417741238016048c0058f1700163c8c147800b05b6390c12c84631e3909662ce863501fa2f243c687b1097a1254136845d1e0e132c3b1849920de12240c986b10a5609641db429b8cce0eda0b2c045210902360b2803280170014045828f053617bc0058625086632cc14e85a70c7a02347fb80cd83da017c2ec858e811b18fc31e85a7013232cc31285ef082a022c2e1821b0c32163c026805f0d061db40c3808d01990a76219848f05390cfe7cb833f1d6d0a7600584330c66122c14e4459813232cc20a808b008a0194016818b076e04c40bd810701010a7614e82eb04c611c47d48fb71f62117490e8fad0f1a125c2a84433853e0a7423980050016189414d85ef053e0a7420a808b08b2169c31e85c30b1e052c0908fd50c4a105414f829d0c7a169c2f7808b0b86163c0a68e790242398c093814b1cfe18fc73b8633051e0bac1308dcf2202086c22e834520de10cc2c0875c8017001400580df051e1104817829b08b20014005828f091e11ac24e431986323ee224ec48b090711a425490ac88e3098c1308e1a88d7026465982c501be10540458045020e16240c5817b0b2604c48f190791ca9110604882d080170a6c2208cb30bde0a3c00585a70c261244002846b08db205c38a8b7d09ce0872235d02f00171104247828f053617bc002846b0016205c23686130e2a02445be446d88d215ec142903305a1002e220829b08d60014147809908d20b0c856848b001511ae220828f053632cc04c91b3030e001420a828f2366205c10981a88883116414f829d205e11ca14dc291053a0a6c00284150882446488281ed03ca06a42414441853a0a6c1488f65091e11ac2368291053a0a6c2458f69243a1e2c38e848305220a7422f8f67001e40bc7a042938122447a002c441099a127426a811108e22b7400284e10526379c12a8ed689c313340028471063b37b412a8eda800b110424e84d5099a044456e846b000a460c897807100d20c7224ec00522de1104824828f18a911061478005230e02444c987170bb2103c238808b08820b6c303876b0922122c090814d029612741498ef31dee1af4414449d9dd63c8478d8efb1e3e12743d28540888345cc0f085ef088210b469744cd88ce0012091c49f1e4500160028add08e213341498ef502461382266c4711e46127c091c00515ba048c238828f0212040c22e846b063a460c8248e5522723a4c1498ef504ae3b5a18ecadd08e245bc584848b063a132c1498eed092e3bba265cf1b092e3c62002c471090a048c00290d485b70b6c14982a11c79001614784cb2306412472a84d1227211d406d91b704ae0012265c45d08e20a3c8b78425099a0c742658293054238f47258e470bea138e24b8e48899711c41478f1d1c863c6414a84971dd617d478d44859e460a84728412382460a4c238848509962b7477a84e184de379a26dc07108d1132e2428123054211c425cce51093709bc6e344858936048c238848505420a4c1478e3d0ec646da091c4711e46048c24d8471090a127e1378dec824711c41478e43052a3bac8db85ef003a027c14391870936133c238828f22aa048c749449b851e264a216c5a70116176438b863b085911b6148829d08d91216022828f230e45d48234475842a044a212c28f084a264a238c47108ea119c56e8291053a120e1308e0488eb0a7414f828f05361104239c24b1cad11c622c8291053a2b74236c2631edd116614f829d04c639f2220c5c3011646dc2f785a7003a027c143858f1fa61aac1db44339cea39cc24b8e76866f0cdc792412381161bb414285d70a12048a218c4f9092510b602f858e884b13548b743fb89a6180c15e43c393961aec51943b58d9604da1cec6d11ca90e4e341876a871b079c0fb811286d31a8c293431f85be0bd45b0431d85d20b545bb431ba042120a18cc33f1d7d0c560908314828f049c0a34313956a0f0c288853917690c3e8dd9052860b3ffc891924685ff2c6c54c8b0d123a2c52179c2f306660c6c75842f39d720c9c7bb42c99e6a068472542a79c823c440d08e8e854b062c01642a382c204ea13dca830769099e70e80fb1f71040608086c51d2101b603680690065096e258897484b304e43309224846b))) (q (q (ReplayFast.packedGroup 6 0x1403486252016045c06680a2822f1c4c28e86cb00a9028e0348059220a07cc80582bb0052028c11f827a8147028c1478057204601642a740a380b201a488c8057082a028c8824069851e0a1408b809100b20a740344117851e024402c8fe701c607940f6805700160a3c1498563057600a40029023115e0b8c33581171cc2186c23991ae822f0a3c1498fe703ca07b420a81a880af143c08b805685db0bac4b5417f8eaa271a02bc0570a1e05fc14ec71500b21054002828f0d9602441668fe7008207941ab842882ff0a3c002850f02fe471c02b80591fce22bc0f9856305da0b8c1c3866b053a1b8c20f8361171244a418e429d851e0014287817f238e158c02c88af05c619ac166823705de490c14e8e608a1f0a1402b80050a1e147631282bb005210542fb87130c021b2c28bc46b0081143e1428059220a07cc02b900b047e0aec014827b800a0a3c1cd83fd04f6142637583a906c1141e17482eb13bd09ee13d876a850b0164147829318e909ee1fe830b04f501a6002828f050a1c543658415059a3f9c0348506850b39540bf900c824701a41234057851e01640918091059a3f9c0f28069058a091c02b8e5482470164091881720163f7c142412380b2048a176c2eb05da25da005c01d001513ae78a8ef906563a3a0fcc3ed1fd208c400a8a60817b10740fc400f817a003a162c71516510af617482eb13c90a16275846880b3001414286cb0da20a3c2f7860d00b20fb4092801d01c6024415d8029082a0104168846b0b96091a02cc2850c0e0a3c63a80df00b2030c9294059850a17bc14786070c1a001436986d50d961b4415d8029082a02447aa804100b211ac15e850703e21402142c285022e1422142c28f0ae20a1472a805f058a1424002850f04260fac0928d2f002a00740718081048e07e453d450f85c60bac176828f0ac6230428788ae8a2714e439c450f92ee204c94542c58a120a3c06f8d9f058a396414780df1b3e001416384150a12085401982bb0052471c72a907d0cba4482284c005051e0ff41408405058e142430182310eee0ba417589e513be1c144b789c10706082c1cd89e3049219ac5b889dc8a130aec01484151caa31d406f82110186367c089810d00da00cc123848d02c2066a283c059048d141610480b30fbd13ae26884cf102d138e7878f0b092e3c32270c4eb0ed513362f584cb8d56163a005c013001512f62c6828a89734a944f7449d88fe42b224dc14d0a0112160ec846888e7417c201446d8c36100a235c6850d06163a22fc98f13b627f45c58a0488b319dc2c744419cd60a7c78744339a5e0b32217ce6f053e3c521d5cef5052a394216dc46305b50c7678a82911ec50c1e07e80ff0f3d0bbe283905685b713ec24942d3940a27f4178898e858f0eac04f8124857b0aec01484150da217f4306814d0b1d0a865588772853b123c5e8910883ef1b2c368804083cf079c0fb8114800b001414dc28f2251087e210842303ca45aa10dcceb19bd07d64c689d913f60d245014127824e39da0b2ce311ce239fc7318c97211e209a093c0fd01f2385a08bc625019b133c8aa405f8b5e15c202bcfdf2071012e2e5852c806308dc188812106b605ac2c7401f8b5e0af2007c2470d1e164c019400b803e1a7a002c031001e0a3c002800b201617bc0668bee806300c4248800b099e00143128095001e1054045828f00ae170c31e876b029a052c02f85010096443c0dc81af22ea01b4123839b05a5017e31291190eda017c6594057800a002c2678031091612a400791088017015c007800b063a00c4248828f000a015c7a38127088207b40f282c7022e0734147881711822df41f287150ac5045e2208f47203e022c34a910e80af015c247803080af003c0188005091612a48179108801f00c4002828f008a003c31280950d3e007c02b90a10101015e0b291190212041c3128095008a1a7c20a808b196605ec0c58593026244041db86e10c81003e018848f00620114002808b051e015c80f811700ae003c1478031000a407c8d988172096158c1f082e2824f0244166405780620014147805708d6001402b8123851e0a4a007c00b001e1194018810900ae3a4a08bc0df020e01f44fb82d1005a062c376829a80af0594018400f80163c740188005082a022c14780571e46169c22f8f1909163c6c265800f1db6045c31281651a92446410d8cb2814707b4051400f801e1e6c3d982eb05da12f208bc031008a001414781f508b20a4c84240578ba2323402b86250c821b8408b84592231045e3128095008a019420a808b23661a3c22c8fe7014707940d4405782ca11ac149403180ae1344018405780ae00c4233811080af002c2428031000a015c3128ee10c82428437080a3001600c4088845d1c8e392c7218005237a037c0898211114e11d416d828f05d209b47208399069e0edc83784e31415028e00280570c4a19043708031214218cc088845d0016121406f88a708ea03b416d828f05423c7478b859d179209b43c68f070f620e6425e834f09960edc8374057800a00c4005848501be044c108847500ae392c31a82e91c862b441ef8bb080af002c242800b0062044422e82a11e3a18d400291bd00fa01fc06f847505b6022c14782e917d6028c2654031801600c41508e45001600c415080570b4e0b6c2f78005082a) (ReplayFast.packedGroup 6 0x2c7a16ac2ff13950b1e5868b1b24ee2a6215ecd0716720e24517429b84221b6a14acaa906ea2a6a07acb3516662ce407a8a228513021c0554287876e0a0430a428384820c24016427b9e4238641348fbc815700f405587be838b104c2c9802d006604d41b241a989a600420c0ce111f4a09a478840dd81ba0bba046c05d011905f638b8770829f071c0a7837d070a29c20a7c9cb071e0e2c52440e78c4a303a071d1551f0502767ba8bc880e708c47f4857b02f90166209858f08d604846de405780061012029c09f05160a240c586250d3d0136039868e802b17dc30085950a2d001e1b080510dc61bcc7f04005851e001402b800704f5002e2308492800f001c005839300ae18ec31e85a700b20064002828f002a10742ec804d220a402c0f680e301ce012c7c980490a3a11b2026c01500ae17641cb8059255e0a3c00280571fde001c005840f072618ec31e91bb00a6052c3418e61009a19ac365882880a701648dd92af000e0e4c00c80050bc6415c2398e60802b001c005839300ae18f402c828f0852079488282d5255e0a6c5a78387061d001e02b863b0016016400c85a7000a0a3c2078007002a0b1c20e814f013a049424d82c305060e5a003c0150bde002c20780570c7618f42d3805900322eb40f181e51fee170c2c7812100a24404003405188d60d82003c00b002a2eb402b828f000a016400c81e51fee170c2d385ef0b1e18f431d840f08b608640a58007024208dc10982c7072618fc80083b5213a3e4c77e83ed0092014c0f8867b0a8e14c41758393006a015c31f863300b217444b6842f088201446ec82290b42209c21f878d05a61ec425084c080a3016402b85d105da272c4de881f138d00562f7828f000a0b1c005840f00ae169c02c8019236e455c95481a9003a00941f6804d08d6005420e808c802b002c20780570c7618f414a8015051e169c7f2839300b20a1c21791bb08e64aba005c0570c7618f42d3805900320014147850f0bb20e6c0059105201607b40f980e71f26147401883610dd61d9a005c05700a2143c31d80590302002c84841818bde0a3c00282c700ae1764028850f072618ec31e863f0b4e016400c8181057a1474235804920de10040e28492857b08dc02b83ab07860014028923f027a143c20a83930c7e2e8c7c984411b9a01b415e81fd02b2324c1a6418180ae01441d5863d0a1e18ec02c80190b4e17641e18005247e04f41c9863f0ba20ef41478433009219ec2358181174611046e689dd23e2141a15ec05905d2273a028c50f0726015c31d863d0b4e016400c85d9057a441480581ed03e6039c7c980310536119c02883b309c204ea15ec05707860eac2ec850f082a18ec31e85a700b200642f7858f02960a6c1cd839300b210941c3842f0cd6181c15e439380ae0a3c0028059099610542ec863b012a16cc248863d0b4e00641c9816b0a4d0e4e02c80190996001402b85a70c7a18ec2488415051e02542d985d90a56402c88280e707263e4a295c5ef0a4f0b642c744cb851e001402c8d9500ae143c248863b0c7a132c28dc40f000e052c280450f851e01644c94097808a40f404b44cb80ae176402c80190ed5126e0f98fed05a111ce3358828884b0bac17489c08787016414782eb1d350ed61458ff30b86400216ac05905d60b544b440978fb2025a1d5c2eb00b20ba44b7428385060e94235836485b3052c24d429f84262eb2143c05912da0b641e18287070e2dba143c287148509ee2d38c55212a1b447aa840f04f5016602b846700b2435213dc3b518a908ee13082551dc5057609b908080b30a3c00283ab00b208ec048809501be1054048839705a2447c1ab815c817f169c14f4059851e015c2128bd90d3a45bc10a83ab072e001420f840f04f602fc06180b709a219740a0805908060ed61da9080828301f48a04059a25e00b402c8140884b030c02b83ab000a0a3c11d8411872e0854207863f15ba181c20185d921be119c36c876d00b201341a983ba87570a3c02b823b185a0afc62a423b8186015c2d3828f047642547aa423b800a0a3c11d43a98e161c04611431d8b52052c33c42ef81b6186a171c4470a7214cc5734119997e0462024c4110082012426542c5828218aa14fc16b0c250a1e1b78a34835317cc14341179516050c57540cd82d61aca02bc117099e015a04bc045012e06a202bc117051e0244066805722aa264a08bc0cd022d044e2d6857d0c2503361478091000a033436881130d96103c0208215058a09ec14ec60d0bfa11aa13dc2d50051044e02b916f084a1902066c0cd051e408c02b811304f630b4148ce552272358a13dc28f019a408c03f8057000a45bc1c88425054a09ec1ec840507fa084408f80db0c56366c0a0854e84f70a3c6c0800482270a3c048839b1cb200141cd8215051e0334811807f00fa015c72a84d1227209ec1cb82850226036c6cd8290852b052c8d74285842a103c081865d016e030c142803285230a444db826304ae0a5476b427b8b22160c30940cd853a015c13d828f019a264a143c3ad050d033604880cc85230eac148829f1cbd09ee14e827b0d710a96370851a853b015c8c390d500ae09ec8c342939ffe1402142c2a5080509ee00290fb17de134402b84da822f015c8c340a38422072a034c0910e32010202cc6eb07520d9202bc05700b2)) (q (ReplayFast.packedGroup 6 0x390202dcc750c221c6440a823f0d52150c2a6821703f60d64185865f032a016a0fdc4ef0a9a31d4354860f0c22142c0fd84cd0cc51286192833b1dfd11ce52982e11465113e0b8820b19f5083e2278175041e159c3ef87e70e861e1c0b88a9323f229ba0b4c611012205a2236c0051b1235fc4db84a317990a0e111905505060d820fbc1f7209102ae04481430155110622082df05f22da2220c9c905c226aa12dc97704b625c21bcc379148910fe095854d01e5010e2c28d49227100ee021803a885f104c28b44259f6a3a040cf8eca878b1bcc1e242a39d1a46f2120c2a305ee0902116c00518ca08b4208cf2704c63f0a116cce91dfe3cdc74b8c19211e08b2200c0910d3e34c201fca15135a29ba01dc03b007e38ca151c2a315a10fee315847486730ce44f543dd82561d8c040869f0de6456203dc58700f50f5e6c489b709463fd21e2c76302561a7c40a43c38afe184a1dac4b1040a28e45c18ffd17090ebe4c681f507a227621d5c3ab05c20be44dd43ab94060b7c5cc43a9942a2bcc57080c115d50e9656d898d09662baa1c9c39305c20be44dc4393972e0b7c500438b85c20be44d884b113690826259820918150ce62ea8d02859f148c290849285871bcc6bc836308c60f62151c2dd155d09061708aac83f70f145fb88390a6213bc2a182410cc61a5c0fd82f905ea2fe48988bf283f70be407e82f523e9064e8fd806520aa037c167412b802e41fa087c62d0b9d0236267808c8217042c19c83211d65042e7c083271d8103d609581b1021d039e001801905461a0c3428604811b119c305808d01224552059ca9916360f44585408d88ce023430590230736358a046c60b00061d8c0fd91b70586023422e8b08811b03d4244800300ca0204017801708ce47ec07387630c1607ec8db82c3024a455484990230c0e180c24c81930166161c11f810b042e0232085c39917460bac0e883a50cf2042c1318f9a821700146748263114902ce24485f90c06000c00c80b2820b041408540538dc6014a0fcc3f703f10bfe01e82fe86bb0d742da42fd800a0bf214bd213052d0e2638483a886fb081480c405f8552017a10ec71504390dd63b58371800600621aecb3d00310d2601b880886371c2436e417585ee05d217fc0050bcd0bb62ce8ff483f7000c23380e722aa182c0fd8bd1132507ee07a848900060194040802f08ce039c8aa90930c16408c3b18499000a264c15e82bb03f60e6417582631f423e6c7b087231cd90bae0028f131e123c3c72082a70bcd07ee0018019220a08fc0f690210ed503d6001849308ce039c8aa86070c16408c298854d000a0af4202839b03f63c1c002826301ea001417a8eac85d34a3c6c489b70946351a095c0f30256043a120c3c505d2090425c89de85d336dc4ea89e50692261216ac33906763af2163c33b064a3c02162c36124ca164a028c05104460d72052c02d0c560292160ce0f04c23c3a02cc63b0c7a170c02c42a59c3209bc7de42a3a4ca19a209ac13500650a5e1888255188d0a56708826f1f490a1e7ca826f1c1909de6ae8fa0849f0d347884249875e1452120ca8f14da299434d87070b31035606a8ba484770a5c6da4203813e0a32001c60b000507ee10181fa84732c9c70942038406289c59d422187a20d220fdc2c7162907be02b91ff1bd506a6209863d0bf21dac235812106c905f67a68f1d049e385a02bc24b04c2097c6fb405384461bac2358054803f01b412240038c0e0244001805300ae134c088871723063674813801e828b38341308f06828313bc27d82a281670c6c2c740578166000c02984d3022200140a081450bb2176c36c863d0bf200c402b41458bb2134c36c8c830ed5050645a88cb118e22fc48e822081c708ec6ff824b1be1014e2338002803f030c20840038006135408890e922aa001415e839b23b9000e269800322aa190400f805280af0e6c00340538b0e00141c880110dfe0af403a91af07360b5430f8a23166a2cec1788a9c803f01fc03e80030b0a45541c88d33054a02cc02b823f0281000e8aa83910c820a94059807f003e44e488c8d4900a6038c1438cb32272446405982a500fe3524029828720de00141c8807d0826037c00182bd078a1bfc03a84930a6213e41cd82d50c3e2c9c59a8b3b0f522ce2071c07f00fa104c89c80df0006038c88c401fa2aa0e6c00f4057882631a40f98056819b0624066414189b2104c20283fd00064aa416240b3800a051405985d102fa288c58e8b39166a207c12a81fa816702440a2800509aa45543208b3514462c741cc8b390dfe1c4c1058241167602cc0a087df05822a720a2c607047206a420b83c5000a09dc17690a1046e09242e8814503de0bfc175881f0cfe1fa454d81a3094105166db8295028a14e45ae4249800a09dc0d48417073208e417690a107f609248ee907d0af6161c1748417080a0b1c33c861e869b098c6748f9a85db08e40d48417000a0b745c08b05123a2a5a11cc1a9000a0bb411c424189aa007e00f8d628283135410881410eee09020d4c417035109de1c48371143d08e60028a2b16aa2c8413b82370472428458041a9872206a217fcaa907ba2d72177c6a500810bb694a8b5685d72a841ee8b4c85d31c343838b5c83df28c41ee8a06819b07bc28a81870199080e1eb83d515550516101814506ea) (ReplayFast.packedGroup 6 0x4a3c131834f24aa3b3201cd24508ce00e401fc011014900e623380110736014a017c00519d24a3c1318c65069e0ca47c4401188ce0044017924508ea036c01c8d9d0dc213940b982bf209a0f644538023011a17b4244854705220fa43078fff00a201fa017c02f248a1174046803f237a11041c28392807f02b41c1826d04be096c07e8e50805f491401c8011005e413401f807fa0aa358a017d245007200bc011403b8da640b2012d04b0385004601c811b08ba00448de856d181e49146b14011a48a053c08d807f004600e408d84890076008c2448039011a0e0400288a709fa13cc00880f3033a009424c91ef1fe20ffc7e7824f06260d34783403b800a03b408e803b17c6098c7cd8e6d1f4a3aec07a8442823b3c4c7208f09054e0bfa08dd2450072008c0a7802f891200146b180652126020401782eb04c62f8c7cd8e6d1f4a3aec22180fd01eb06845fd40ab8e2a0bba023c04701ea019c040409d8bea0fa4679403987360d9c1cb8039007f119c922802300fe103c1ec88a7042a21c423a80db209a03b40468075007e04f427e84fb09e630442a391ef1fe2408437586970dc2035c6798365084e088c1de829b000a000404e80ab0c6e18d4170811b023a19ac310411d95660ed45ca411b9ee63a2413c8fc6815702ac6138c1518422bc42898a9081570e240558c0b182e2f945cc8a930c3a19fc204811b0fd502ae335920f02e228543dc8a8a813b02ac2398bc317962afc2898bd2807f11d406d840f07b2229c10a8871004602342448499204200fc2788140807f03b4002850109d20fec11180291b1226dc1eb82e10946027447f887911860bc43e6895e8073119c22e8039073603d41b392450046023422e91bd08f234c424a84890c220e4c22083ab0cd6001401f91af0b0e44e46c489b701fa1efc3ca878d0e621ec4057839f097500fe2809247032900e6922839b072e023409580190ec604ec4f58367004601d424c847d0a8600e42d684f108d647bc440803f0e2a18443638ff10122145201fc665015a27ac33c8655204207ac1b28237023a1a44405880d0fc61d143af827302160ef40cc82f904b600fc4c382d7131506661d281f5041200fc545411d8c6a098c1d2811d075e280a08ec0fd1c5e050c53c8116807302342a180ad02560e6c1b380230a02149401c8d31071618441d5866b032a0d3c80282e9023a0e7c1d24195914a08a4131858b1d3a3cf40d082fe807304ac002841706ce023401c834f200a26dc5ea811d043a03f40ca403985760f744528229005e18d413180390b161e5407e876505f90656460896713460bc44d44175a04a1c54363813682e7038423a40f58256103c02380f30102084c03080f5095605a637290b682833fc48d7413b881e13ec0798c11042606240cd4069805a0c341b2405b8122447c7ed403f828605c2011c023007e119c02d904d00d204e48088d5904ed04e6052805280d3008c233924502764a3a011d24508ce117402d80ed00d2016c01f81411b3a1b8c37f84e5077a0afc23a80db011a119c22e904d00fe01f41ec80ed000a01d46b18023044644e4141905507f615ec2c28587058a04e4146867901ae1404298854d02d218d41708f9b1cda09e47b0416982d22a445458a93073e28520b4c1691842308c08b8af882d3082c227856702861f7c3ee8af315e2201c3f983768283119c249813b09f2066209dc493007e016c826807f114e088c82a83fb069e0502011d04d08e62184002849301562c5c3e6802281570b843148b66804714c403a8bcb17a6082c01187df0e8605cc0ad8bc280b702ac02d924508ce029202dc0ab08ce016c922805280b74914055846708ba016c25291bd181e4a3a02dc05b0156119c947909309260e5c27c839480b7023401f8467092610fc055840f00ea4a3c032804b02d2016c17c89c312d6271c16b85d51395016e5e58a5317a64a640ac8ba1069e13e402d40ab811a00fc22e80ab06ce04ec0ba81948157023401f845d03f604ec0ca9245011a119c107821705f218d412d8f9b1cda3e7c0558eba842f00146818db918be0e9410b825b13f60bc4501421781fa39b41318e4083f74914046803f08ce04ac22e81fb094a46f460784a501221b9425381e5084e0fa437981f3072e0d94440819883f706540fd820fa12613f40cc41fb872e10c44f5800503320d3c452850b045218d413183390b16184424980fd05da0e24298825b115a27ea0ccc46d01fa26da0cac441095202b20bac38513d504ee2538343094902b69178eaf138612c44e3403f88ce053c01f40a584da097c79b4069800a09b412f8f311ca23ccc79584970159016e508822c807f49141cd805305b600fa029cfa104c63c3a01fc08d07020e6c029807f00fa0f64453838d092649146b1803f20aa41f40c985cb0b8e05a438c8e5500aa09fc13e819920a2148409d403fa48a0e6c6b1804308ba218403f807d07b201d404684930a620e0427c80110a96150c02d819500d22dec120820f02ea050c01f406986b6023438c8043071a0e0411f80a5061a0c2435486b300d102961c6802d014a0a041618154832b01447e7860f0809016e002834d1e26138c31a8bba80a701d424992450ec604ac40a8dcb18ea10542ff86110c1e1c6427c8d6300a6016c02a86ed062a3f3c11488a5055a128c1318ee90ae6)))) (q (q (q (ReplayFast.packedGroup 6 0x9c64c489650eaa262a0dac2a51ba209bc0da408d811a01e450a426585f23082127cbc5174e2f041108ab8849b3c0c79183251e7d09064e689c713021eb44df41bf837e2b8211dc2f905be2e4211ac40f0156151400d4203839e41c4101405580aa0e62118c587248e08d207ac15301e903a625384a501d22f820eccd0103b107b60f68eb1067a3e2a0f6c323064a3b3a0ecc35d0b0e07620e4c1ed03ca0722116c1eb074e0d92114d05d235d06560ca8fba81ab035455a85110475087e6f78ce91c3d035628880d51569085e34880431bbe4432107ca950a72285a021c0430ad62d1c0c98a7e841312dc17141c783f611e40e341fb80fa19ac4f541c794d2071c0fb866b012d07de29c8537183630340fd89f4838f111c0e381f7184a27fc60981fb871229d20fbc4b713f107be0e38a18804f076c630802700f200e20edc3890e0a1c3c61341d193ea14dc4c541c795ea2b948f88aee81cb0394360404d809a054c0e841c580fe035c0b841c3a12a136a015c6e50055006e371801a82e305c44d941bf80f2336a0dece031bf634746f241b79e2e3dec1948faa836b3b440cf8e848337128c2d1859f1f8d0666190833b1c1609a47c741959f623e047d4874b1e45064e2ea831a81072f2c55f8bd301062eaa040c08103b5062e6fa83251bd105ee2518bc882e72bbc1e58ac682e312844e84081858e3cf41908f8c80ff020403f4161957e2f4c1e88baa828312dc528408181023ce419e8e96823b04741b683871649049613282711e75007600e81248277383407c8e68824f049c07fc0fd01fe373a09ac0171b1901367ec8a851fae0132098caa512fa12cc54f411b8c16046a08eca1f145e0dbc50e411b8236053c08e84cf0e2e046c6998ac1004504762ed823100ad046e305912903dd04665818b731309045e874824c805b05440d781e90059042610089748087083410289648047008c02141078a6e306a081c67508b1040612f826b1bdd03d60a8827e81e712ac074912e80af07bc02b91d281e337345bc40ed8b8632b2073c49d00e1036e3fd8b5281b343ac58b40c5a08a28b2036c06d225d02de0e38a2f070a2872058c33f1e0d018e0318316815f47bc80d86ac8047071c1c28022814b0f241f18be6813b189c252409795da263c25b8af0811b0ea44c68207142902162c683c281030cec5af407f86323c7203ec07f00fa27fc25a8c0680fb12c425b89ec80cf3ca47e283291f090196285810080c3042c791405d8baa04fa02ac6cd0d8e10ba029c45108f5013e2598b30808f06fc0db8032805312d425b89eb17fa29dc3848a748013119c004401180063d1c7ed400d837a06d40194009801200340628009001a00a4008839709ca43ec15f80031ac6395483e40458af64312021c047139500460068009018a003400180090206041c08480291eaa3f6c04891fb032641f42c480950af61614031828b0316004483c857080233d5483e804f073a0152006c46300120114040805300520e5c02e8db903e2182c62f806100ca019c0218423043e1b942208393095600346b192010021017620787630012025c83491b280a700a41cb8009008a0204032806100a6182c40a807d059500a60048029018a0024014845d00320114040805d010a032c0f8808c80230eac33580110cd60e2c1d283e3073e045c761408d80ca1844157860f0bfe1244235915917120a4c18586a90b9e1b943768b62810b00a415b800880bb0e6c02e407f9406308c2598c0a80fb05246b140438562358a014c009008a00a403f807d0086002403f8103020e0424001809108263f6c7aa911f0b1202540b0817a80ff104c042805c8087367415f84e50dc64994142402988260e6c00280850006010c01482e11185010e004841307360214083807d012201fc82484270dc6010a03fc41300120e6c042807d045e107c02281030826041c05b802d0b260464031807f0509021600480450ec604ac04b91b322ea1002021c103020e000c20980451caa02dc32e802d038a00cc021913903160a2c88f407f88260a740b581f70c1a1b2c36983650b8e1dfa031c13102690176004804501020194030805300c61d8c1b180e70789014e63a8ff71325012e1828500808f0e3c1bc403f87ea074201dc0051c5900e64eb898913e61d244f7400988c60022017c611053a1b1c0488040804b175418d910c80470dac52e401193c23f2a004c4670012491401f400d870a1102004d24500220024006846700a5003623380390046491400884110912229c207821500ba41340769245000a003479b8e4b1e6a167401e84430f2a1cc40578cfd034a3bc404e8f1c801b4914207928f20aa44e4607804b005e15ec2c381f70cf1002601185ed248a001401c8011011a04ac0048f991e1e014c2d3802501e63ae491b8ce91f460bcc01d8b888013119c92280110822008c0088039248a0034244845d000a002424a804700fe3cdc7258f2f1d2e167401e85b70592110c3c587950e3a1cc48cf844c80ff01fc82a928e801304ac3b18019248a126409d84890a1a0022006c45d02561d8c00c9245237a126409d84890a1a1044004c45d001201fc1cb4009800a3cdc6688e4b1e5e3a5c79a859d007a16dc16484430f161e543c8871d0e621f5405780b10a7a14fc0788009001a0214382840b1886036203fc00519d2) (ReplayFast.packedGroup 6 0x29605882d51e2a0cf4747407ba12a01ec1ae409d824a3742046c00914f5015e53d909500ad022e199832d066a3b0a041ce7b01f6386203ec107012d012e1338e7e808712a403880e8807f059c068403985b213b2016c19b09463cb42cd8f2a804f0394255400b8012002c0658026805306e4016402780160adc0458611004e124405d80c90916431c8179081072e164c8f5819d0095002e318800a802f06d41f1810e801700641cd8611004e169c2e88367001643bc15482b317e2431c817908100f643b416685c1002e11841cb80290086049c2208039247a08c428085310912027401f816113d500fe1c98389047608342b28217168e064c3358c1680730c5c0b980a5011a07b2014c54d007d002e013839b081e18441cb8bd9205e076c04190810b7e01ec2d385bd218e17441b3846102820ef415683e9083e0b3409b84410d66150c167800b0a0211e409e80d706ca055c01c89eb00fa00a493a825b02da2a2a01cc03904750506147812702822f54220817d02c2025c100817e82c30e24046816107c62a3c53a8c1282c306d453a8ade828305040e280a502e6023625b81fd0119050614789cb049e05840de838914ea0502041c39b0c220d9c0418bd5008711040bd8389008607644ff8975216227ba041c02707361844207902f06ce01ec2d385bd2102431c5ec820f02f6087c1de82ad083e07d416681370d66150c00584790716020a10fc21f03b227fc0b9866b0555087e4c889830cd60f2c15541db87ea076c15c420f938e27344c08221137d080e27c84fb00fd076e53182130a9a1b947eb82d10405024e04989cc837b087c0d187f6836f389c12a8f5a82fb05f40d187f70379068e12a824b1bdd059e0d181a51c6901a617c8bd2804f18c4013806905660ab4257846917de1734242807080d3009c1598e250736009c1fb83f507d20ef41b384c300d200e4041826502f5020e01c83890106059c0db866b24ea08ac5458a770baa185c31c4167871207d44f389ff0baa185c173408393160be4575403983b600e40bd820d0ad61f7c3a190c30456296a01cc039135e1f7c3ee81930e86201c3f98377152608ac579403983b607d401c8193133a44344b240698106272a013c631004e0ad4247846901160e5c0b380bb0192164c2ff860f08d6122c24784a908a2114c0e180690d5106de17c8c22807328144c88a03032609da013c039004e18441b381b703ef12bc2348445037e01740fb89cb04ca080625b8c2705e22a420fbc4af08d211140df805d040207dc0fe820f028601e407e8dc4841f0be454541fd896e0e7c5498143031907de0fb8bc104fa29420fbc4b71786294c0e8c07919d9017602e817b139501761c481d103b227bc4fd805d12e907661cf89f314e625ea0e8c9c5139201744b541bf812e0e2413c81b5040e06fc25b827d15bd06fe103827d15c106de2a68bec836b284c25b8a14831b12dc8f88c16821f2a3c25b8a9281eb2af44c084b7157d010e4bf82e1131900e6013861107360d9c07a8bed021e00e40bd820f15c6285c57a8aed02b64aca01cc3670736009c07a810f0c222fb41c481b700720e2417c81bf1ba201e413780428073199401c8229055207446e881b504c209bc0c68e5083a307444c440398072473c40587e303a237440da827704de05cc8ed41d193160e844b241b78c220e241b3839b004e03d4087839717da140426b81b703a20d3c7ff924717de0aa491e41d184e6374407c826f1c6d06de1388dd1036a09bc0c69061069e38da0c6c1a1034a3b02087c61117da272c0418bd50881020e1c480831392064c08740ff81fe27120bfc3e31849043e4c08277138d03fe0bf896a81eb184424684f908d21114013860f06ce15340c680f5206203fc087817b071209e40a18acf12e9063671282a903b211020bdc2d312f1043e093833d0506389a07fcecd1bba097474f40f583da3afc7dc832b1ef9009e1cd84fb004e022c2ff860f072e11ac257849308d2483427984fd02ce114402980f5099a4ad207ac08b095e11a43078493241a059c029845309fa13cc2ff839708d60ae409e861106ce33cc8c7862f224a10ec07a86630dc2109c0fe810f010229a40bd80a501fe0b4a0bdca6902f605cc23880ff049a18d44fd417b84120b8c8f8898913e617540fb410f8516272a013c4fb0c220e6c0138bd522e2483408784fd08820e4c1b3817b08762fba0bdc081028e08ec0e883aa828f29a401282e2821f13cc8f74027872e483415c827509f617fc308839b021e009c53182130dca080c8da80f4804f483409e8367028e272c22f80a504f629a40138264828f13f4279920d027a0d9c1208bef087605c4243808114d2009c0b98fd5036e06540bd82630f163bec78d81471e3d043e15c802109fa043c6799209031a16ea087c1f1057209d4308810f0482272a087c10f08d20714892858708a9043e04585ff0c1e11ac24384f308ae0da411f810e84830904041c2f901050a2e1c4808305162ea455e8bcf0efa0dca145c4b70515096e1cf83a50f2612dc8f8825a851727148f8896a814b029457a83cb159105ce0b983c916c90a160838c24850703e41378e82841f37440da9089041e14e403c8a0484ff095c1378e0284fb01e467f42799312259402e898c8087010c5454277840a15aa139c27105f206fe57581bf1429)) (q (ReplayFast.packedGroup 6 0x342d680150c4a18ec2eb8657001211a403883970de60d940b1886c802b00340168019002a15f403e915507350036303800c802b1c4c32085d9002a0e5a006c009001900860278b34801b01140098019001a18ec2d3863d0bb20e5c2fc846b0092100c1cd802d008600c424d842f0d46103c1ba8121225215340158d9501c600141878047060e00848a640479342268c29989a880870e6c20e840f072e18ec31e85d90b4e422c02183570b1e0124201854d005606c40a881530be200ca022c3970736003431d85d90b4e45cc0f18031073600348b981e503c218f485b8397002644a431d85d90b4e00b400c8043069e163c217842d0d46039c584804509f61f948878c10808b0194015820f0922049c00280b2808708dc18885ef02d60d5c076400d805a11a41cd840f0e2e010c10980451a6645540b5862310da01bc03581e9008e00340c480a1092501161cd917500870e6c2078397005a11a40098043083a100c69991550c4621b4856822d03d1010e00c802d08d217e43018043072e11ac818807e8087004c8948bee805f103c0ba8c54805b123c1cd84cf005a1c5401786cb0c1a17f40098019072e0244217402f8e2a103c00c8017005e0e5a016c39b005a004c048402d8026133c042802d083e01da016c059081e004c267848d090e021472a805708c61184257801901121074016839717ae10cc8458357019a03a40e5402d881e0e5c00984032246021482b836717de0d3c1ab8041075a004c00288af007600b40a390dc805b00b40298067008a3994021834880b3133c02c841f0111016600984cf081e021472a805708c61184044841d00b201745f74059883a004c2078e55080601645f740898026021403bd1af002d0176121801f06ae033202cc243003e0d5c1244057802644a2022cdf11c560ca4704402382020b02009c0230032004c1568083008a169c23382b300ad011623084670b4e17ec2ec863d0c76046c0768059005244140f98006804700240418013056629ea010c1a3036e0ca47a140138c22004c00480830c1601742d680568027017430580830552480415a85ad207e004c010814f045249b406a8f911d6e39a409d8f5f1b9601dc0a18288802701742d6823300264804041860b0032011412286a90cae0294863802323a9020e305800a81033c1c1318f9480fb16b4871863d0c76194c03e831c80ff0e6c1cb917322aa078c31190ad06c901f62178ab680d3386c12a8f5080bb182c00b40539c52098413780f91ca1009e38280270d8501364e082dd1355012e131826f1bad010e04380891ee100562098014807f035c5934039801218c201ac0190006230a007c211001d00c61b881a8802b1c4c00a402b8e2e146a014c2270061009e10580c08043108c6e084208037340c3f089a3096a2d0200bc01b002e02ec09a9291209e0fbc245848f0922041c89485010072395462a846908aa010c5f7401b802e041c109848f081e02ec00d802917b2412c374401b842612440e685010306032401c8084802f008401f8107081e02ec00c804d006a124c01387e5002e1834015801b0e2a02ac36b8c110d42014c8c484aa802f43940f884932252395462a846908aa11e401d90e508d2111409e849306ce01a40df805d002e020c02581c701a2082403e85d51845005e07d83e3002e46e40c68b5680d343940b8843b1435009e249839700321404013860d043a1c5401c86d720de3ffc09581330b2a47ac37881c2804f44a462a803b004e01fa01ac04d004200fc1cb834506ce041c05d9129095e118c2308487006a13cc01d8bef087602040348471093e0652034c199031609bc12640358a0200d426b830500ca272c05880ff01963744054816507ca0f34034821d00f2291a026c021007e02ec894848d0a96315401d84fb0406009e1b3800903ed008608382130032153493691a102a6008404b80e5009a30442298169004d0136083821324da02ec2a6801902a6025c01f839708c6115c026823d1a6100fe08380bb007e04941f78135209e4a44245848f0922140401c8e5518aa11a408b804308a900a605c80c7003206bc01481df08d100fe08c8107017604940968141205a272c8948c55010a00fc8728c55026d00fe249850109ae00fc05680f508f213b4049812b013a06020a0c0bb08c6118409bd12914f504b6894808b1f9e04b40a08c55026d0506207802b043a1c540aa4137a252022c8728a7a824b41a40834119817644a42a5810f98aa0232083c0bb18e9025e34781ce80fb19ac04b817b040201f207dc3df07c207ba074c695006503960c28a8481af0f4c1e383e117b9024e3be82090125034614285390a6a307a064c213019100fe01f80cb95722af43aa8a08807f00fc21240c9839a060c0c484ec8073103c01582350e2a00e205dc60f001602ec906800900ad02ee004800b0c1e184405d8423084241a437086e503c2079402b82b505523f9c1dc844107260eac33583851f2e385473783e3079603e44c140bb8012002c3078611029e02ec15a82a90192372c40a8a6700f62f440fb81fb032e3e9c7ce82ff1cdd0326005814f01760ad40048611095e12342438bed0a02372c03b8bf709ae0c141c487f504e642d408c40bb8116372a058ca1d162a009458b40a58b0e1a0c6de408b814a022c05883371d2102c6198832f1d39) (ReplayFast.packedGroup 6 0x15540d2853d0fae1f5439887910bc24874215808f0835028e02b80a307e613d40418077007a155c2aa8435034214f43ea85028147020c26f87bd0f421f4c2ab855506060fe42448759086901de21e84c3010601dc21e80ab0ab6155c2aa8bff0312028c4f38549099e072c601821305f62fa2051c08300ee10f405585570aaa156c5ff818900ae13e405140ab993e156c2aa84c315b206842ad85551ae6155c2a18bfe80ef10f403b80ab08ca3132055c05704c243846624077801201da041c057010613f46364083880e02ac0588c7f010631ea058c457080d02ae2308c8a810702dc60c4077889235da02bc0b10166015c05d80770ab615542618005168101de2d08407007a03bc25f83f907e617b4244843501061ad405c84370b4e1ba403b83710bb218f4055858e817710f402b846108c635dc626912904d2331205cc5570aaa12b404187910d7a1f54180853d0342112c91f82630835020e2ab855517ea12b202bc0b300ae02ec04180b1017e34e424684871ae6359c18187a70172097c2408d4c817f02ec04180b10aae155405f40b98d7a069405c40bf8b4200f4246848708861e2c3c887970faa0c0c69f8d97017e14f415981a51aa502fe01e85a1090e110c3c587970606097c66640bb88c202cc0418c7704da322a05cc28f0ef6097c66282b31a9a106419883e6816f404c09740b3816202cc2ab8555091e122c248842b07f210f421a84770f461e5c3ea878b0a76402490e86bd0896106c91f8300816b122c1fc40b3800a123c56e82af0ab6155c24584a9167e32cc248912281630fc4009c55b0aaa001426884c300262d0204dc55b0ab2026a04fc00501b1021e22d809f08ce046a03ec00909a23012010c021133501a6275807d010e0c9c034407d86521c0a017c07d005d011603e804480db01f403640af80fa0c72007c07d001d02b603e8154815701f40a640a980fa052a052c07d0241010603e8040806701f401940a18a720814574902b035501d617a82f71352000c5ad406787922b2a031c0bd209101360a183d516860dfc6d681dd00ea12bc7fc81a6802f49ec6f0400b80122fbc005826d00cd002e0058bef1c02094c033400b97de09ac8ea800b00c6020c8af400b84de09545f780a101f209ac8ea920d1d42029c921804d033e0cf4894800b002e000c4c040a181422fbc05290e91ba502960508bef04ae43a46e440a197de43a4830406780ce475204fc623237a03ca02bc0570025005e10d81c9002e372c220916b14c5005e2948ff7002d027603790de812f01f4082402b840a00aa007c223001d024e230808c811732cc6394089a31e17348de408781123b540458de3010e098c74e408b8116022604484671bc6098474e82551d4616ac84a408b84de3b52044c0891bc609ac0278ebc8113021c74e846704c63b52043d0231d8e022c76784671daa167400282a905660ad47548ec31c72021c32481a50111022e2338ed50b3a001415482b51d5238e404380fd177902262468ed2810b07cc1b0812280ff42b41af407d9586002414b40398072004a03bc6f90dca1bcc31d80be80df037c02a403f807e01bc5da8b1b07822eba037c6b504720f3c1ed8ba480d70944045405b93962c5402d8b10803b3e4c00e80ec80d30024705806904c23c12034c0691c1644547c7806704da3de2034c06704d63de2033c0832251018e13f8d1680bf1c543898c748063013c00fc00500c6007c698803117a23154004912900363892018c0090bde1ba402f801f001a29ea00fc06301220024088848b003e17bc56e86e90906339200fc0630012044487481e70eda395400f8c5517dd007e0488031223e085400f406389a20034894810e80c3030c02b405da4b64432028c051048e046a02dca1d0416016c58b80b700ba17545a3405d895e12dc2588995161e1754070867f04161c2c7fe813f0d2601d4222880b0f3a2e6c3f180010ffa2c4a02dc0b700b6000c4ca91cd1439016e001899509662c3c2628623162a2874385805b22aa000c76f405b800608944ca405988c2010a013c237231d00065038aa915420e3c552870b041600045a38cdb0baa01e402c4001871e2a943858091095e00040018aa70baa12c409f8a9f088a15b2000c97d154a12dc5538a071542000c0988aa500b6086454b840d0c4612bc2528479154612ac067897d00f20834000815b15521c2c1c78a75225a174439f87411ade1f0c39487f3155647648f08519004d016e001897d088a2a840e88aa880b32a9c001897c80af0024088405580120452029c3eb015d013e001800c809b01a413782571bf1011e59884b1166d01163fc8ceb04220374658402f86a200bc019404383462072018c00300b500be04f83b1097a018a016c10b1b1e0182015c1ff021100661a98128802f0c7c0264015a20a048c166400d8012005c00a85ad001a004c00c802b17b2139c0178054805700b42348015002e1b34363839b081e02d400c85fd0205005e00680150026044a00ac009005a003400a86f90dca1bb40ae80132252005c1cd841d08d2171401840158056003400c801707360e5c36886cb081e0052015c00d002e0e6c20e8013005600b462a84691caa44a4018cbef2116057c680402b872e0e6c0068017002600b462a84691caa44a45f780711a0240cc05e4015853a0102006c02d0032))) (q (q (ReplayFast.packedGroup 6 0x1b457d84b11c4900360488011000e002e001800900220854048800505c2002c5808fef05322bec2588058800f339488f80df017a0e5a001c011000a00d4001800716b2003458b838507d600041f68b5b073e2d4a006c011000a00d4001800716b200345918013205a41a45ad8001000a2d4c102870b0a0a28b2009c397001b004400280350006001c048800d0026118400a8b5b20d61a9c38a808e802b001401a8003000e2d4c0088b59162e0e141cf8001042606cc0c38061177e0d441848033076634c2009c011000600347f78005006a001c5ac8b17070a40b4834800916b600041f18144801b004400280350006001c5ac8b17070a002c006902d20d200245ad800107c60a1a006c005162e2d4c1a7906b03662d6c1cf8000800f0044048800718c60e5c006801920d5003600380110062318a003c0110e2e00348948bd70012024400283ed000e0e5c08d808d1f2603b405781f100d5001e00883ed22520024003803114f5001e00880090e2e0244009811b085207840f1850900820d6c23080070bde0eea009c01107da00c2006c00500b5000e002800300020034008829f00fa00c2006c0050006000403e8b5916b61c0400683670026269400a8a2d00f2081c5b88b48802b01f40028d1b16b5004e0618009000a00d4022400d800a000c0008035053600145958003000201f45ad8b59162e0d2c591866b070a024469889a5236a00340048b8722be431c53d400d8022084c21081c1045e002453d84610029000e0018005006a004c0068b2b16a6029c0cb83ef012234c404a8191221e46cc00a84af01422d6c02f8135007602b400d8677003a005c0a18a2c803b2f643e4807a803711840ea40159a62001423f801b0046389402190950b86489c2d48a11007500360cb83ef0022002438b8091099e180c32085f91966003408d85d9003a00a48978fe708d60212009c003000a004c00a8967144228ac0108027144a12cc002860720e628c2013c4c908fd005600980110e2e024400a84c9010e190200ac0050006004c00a838f004e268c4ca800505e2181c4d44027802a0e3c0278009099e03c200ac0110056002438b8005134e2cb45aa8b4505be01e406984b3160a0054631842903ca441413a8b8b16ba07e40498022802b05e42048367002a056c5a54021800a42fa009c005145a001400189a5115e34c41c78079002611fc5a9801b0e1631840a1803a802b020c07b4013895e22bc0028b530e1634346304003800a000c5a9800500062cac516801116b20e3c10a870b002a00840538027095e0154067809b03fe05e420481431ed6004a013c005000628b40ff856b0fbe1f743a1902900ce2c5a010c005000628b40088b590e162cac0bc8409001208540868111019e12bc6218b48802b00140018a2d00122cac0088215012233940e9911f01be409c3e48275074612bc1178bd916b6009c031808c8023012400a80031fb6001415e8057002212bc010870f006e18d401e8047237a111409f8b32807b0bdc010c0150006001402b82bd00123f6c00884af19de000459b8b590e1a01240268b16802300540018057000a0af40248fdb002200fc11f804b166e2d64386803d0042027201ec00500062cdc1088001009a00f2025c005002a000c02482f7057a015c01b820b0baa2d1c5994049802a000c00280c4807f00540018057002208dc0028027006e1dcc81d4037800a33da013c0051646075c5ac402189a2005663a84cf002a264c044809f18ea001401085d900ee0bd44d3800b047e009c4cb4015801a31d44c98015006e18f40048483023500560028c75006e027c4c986e300be18f41ba82bd009202442458489007e400400a8259182100fe00282bd012246d4025830b225200fc1fe8080809701fc004846880930dd430185f9000a46f4151847f17a203ac2548fdd15aa117418582810912122c02882c51b9a07ac0f189a913462efc8eb8294806f014c63a80910c823f8404f8993072200142fc80870bb2119c1ba80370236029401082bd00960004034846b0a9a0124042808b220901a600282bd18ea0e44048909d003a048c8f18619030e047c76f83b7037601a2025c005009601d204fc39b0012008c7f7800d225204e2025d27700ed005e0258016813700148598b1680ff11542e4807e8053170c2d38028810f1324027808680d704740358068811f0d4c0204013802644d2041c0130e5101f6825861100fa014a03bc2f51345014e3038c74804f1c2c4b3820b02b20dec340802700ee1f7c673853100a626a48258001132a050c0b792830e7e19943b7821d0e66347a029cce70a620d141be8533000226844ca80530696266203bc70b0416020a013c99b00ee26a4385820b01061f7c2638607004d020e1a3899480ef1a041a08994804f2694172801b004e0a8202bc00501b500f6001809e806f16a4054858e802700f422d803700260efa01ec03d006e015c03b8cc880af015c22b8437007a09a420d4057806e015c01b846308ba0efa02bcc5108ae10e201ec03d0cda015a03bc2631b1500de0098009087a10e401b809b0f361c743d0878b007a156c2ab84430ade11bc05a403d8a3e130c02b80a3089613fc051844b00ee015c2ab8559007a0c0491f84f708360fcc90e878b0f7613743219056807b10d403b80a30896020c01e80570aae) (ReplayFast.packedGroup 3 0x246e182e116022c1458385d5071e2bdc409866b000201742578060801300240038011042a01bc0e98461045e0232003c009002208540018633012200141b380072092002c88f80df00de33940e98397187a052404c802f095e025c0538355047e003c019800102ee00345aa8b150baa0194863802c801b00140068a2f1462287429c83e324821de2006c025139606b45ae400b8016000c6e18011000e41241b3800505c22c045828b070baa01cc57b80130cd612bc02e400786ce000c0088091000a001c6e1800d05c22c04582820b0baa01cc00984af168e2bf2009c00305c201c40048011042a0244002876d0ada)) (q (ReplayFast.packedGroup 1 0xbe44ca8967000618cc00388af070a001417c89a30baa1c241058009135201f40008143031e267a004c0030c661ad400f4007800600440028007057e) (ReplayFast.packedGroup 0 0xe400380050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29098 : (runProg 6 (evenMask 217) (s29098,get4 s29098 0) p29098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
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
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h20 h24 h88 h90 h100 h102 h106 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29098 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R Z4901 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1550,(R Z5830 u124 124),Z1550,Z1550⟩,⟨(R u118 Z2790 118),Z6776,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4119 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1063,(R (R Z5046 u76 76) u107 107),Z1063,Z1063⟩,⟨Z1911,Z6068,Z1911,Z1911⟩,⟨(R u63 Z3025 63),Z7018,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z375,(R Z4412 u90 90),Z375,Z375⟩,⟨Z1236,(R Z5323 u112 112),Z1236,Z1236⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6280,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u63 Z3265 63),Z7223,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z643,(R Z4754 u90 90),Z643,Z643⟩,⟨Z1407,Z5463,Z1407,Z1407⟩,⟨(R u113 Z2528 113),Z6572,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3615,Z7585,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4940 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1653 u88 88),(R (R Z5869 u112 112) u124 124),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z2837 127),Z6855,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4180,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1090 24),(R Z5082 u107 107),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z1993,(R Z6132 u98 98),Z1993,Z1993⟩,⟨(R u127 Z3151 127),Z7065,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4534,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1293,(R Z5348 u112 112),Z1293,Z1293⟩,⟨Z2327,Z6404,Z2327,Z2327⟩,⟨Z3321,Z7244,Z3321,Z3321⟩⟩,⟨⟨Z689,Z4794,Z689,Z689⟩,⟨Z1470,(R Z5518 u90 90),Z1470,Z1470⟩,⟨(R u49 Z2549 49),Z6628,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3665,Z7670,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R Z4963 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5968,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2910 u88 88),Z6905,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z287,(R Z4300 u112 112),Z287,Z287⟩,⟨Z1142,(R (R Z5113 u90 90) u124 124),Z1142,Z1142⟩,⟨(R (R Z2056 u36 36) u38 38),Z6188,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3200,Z7125,Z3200,Z3200⟩⟩,⟨⟨Z470,(R Z4676 u107 107),Z470,Z470⟩,⟨Z1312,(R Z5393 u112 112),Z1312,Z1312⟩,⟨(R (R Z2374 u38 38) u42 42),Z6464,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3433,Z7296,Z3433,Z3433⟩⟩,⟨⟨Z714,(R Z4815 u90 90),Z714,Z714⟩,⟨Z1502,(R (R (R Z5573 u90 90) u107 107) u112 112),Z1502,Z1502⟩,⟨(R u113 Z2623 113),Z6707,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3704,(R Z7750 u98 98),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4058 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u20 Z982 20) 24),(R (R Z4996 u76 76) u107 107),(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6018,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u113 Z2958 113),Z6945,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4354 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 (R u20 Z1189 20) 24),(R Z5180 u107 107),(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨(R Z2107 u42 42),Z6231,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3248 127),Z7181,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4728,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1390,(R Z5420 u90 90),Z1390,Z1390⟩,⟨Z2468,Z6532,Z2468,Z2468⟩,⟨Z3517,Z7431,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z742 79),Z4856,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1518,(R Z5704 u112 112),Z1518,Z1518⟩,⟨(R u49 Z2712 49),Z6745,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R (R Z4907 u76 76) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5835 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u118 Z2794 118),Z6814,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u1 Z201 1),Z4130,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1072,(R Z5050 u76 76),Z1072,Z1072⟩,⟨(R u118 (R u102 Z1958 102) 118),Z6088,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨Z3075,Z7035,Z3075,Z3075⟩⟩,⟨⟨Z392,Z4460,Z392,Z392⟩,⟨Z1273,(R Z5327 u90 90),Z1273,Z1273⟩,⟨(R Z2212 u44 44),Z6292,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3269 63),(R Z7228 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4762 u107 107),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u20 Z1411 20),(R Z5496 u107 107),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2532 113),Z6588,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3620,Z7615,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R Z4947 u76 76),Z864,Z864⟩,⟨(R Z1657 u88 88),Z5882,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2847 127),Z6878,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z261,Z4188,Z261,Z261⟩,⟨(R u118 Z1109 118),(R Z5086 u124 124),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2027,Z6144,Z2027,Z2027⟩,⟨(R u127 Z3162 127),Z7081,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4542,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1297,(R Z5359 u112 112),Z1297,Z1297⟩,⟨Z2343,Z6420,Z2343,Z2343⟩,⟨Z3327,(R Z7253 u98 98),Z3327,Z3327⟩⟩,⟨⟨Z694,Z4798,Z694,Z694⟩,⟨Z1480,(R (R Z5528 u90 90) u112 112),Z1480,Z1480⟩,⟨(R u113 Z2569 113),Z6640,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3684,(R Z7694 u98 98),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4018,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R (R Z4968 u76 76) u90 90),Z969,Z969⟩,⟨(R Z1786 u36 36),Z5984,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2926 49),Z6909,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4308 u124 124),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1174,(R Z5136 u124 124),Z1174,Z1174⟩,⟨(R u100 Z2062 100),Z6199,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u118 Z3211 118),Z7148,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4688 u107 107) u124 124),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1363,(R Z5405 u107 107),Z1363,Z1363⟩,⟨(R u102 Z2383 102),Z6484,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3452,Z7340,Z3452,Z3452⟩⟩,⟨⟨Z718,(R Z4823 u90 90),Z718,Z718⟩,⟨Z1506,(R Z5580 u90 90),Z1506,Z1506⟩,⟨(R u113 Z2634 113),Z6715,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3724,Z7793,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4068 u76 76) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z986 20),(R (R Z5006 u76 76) u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u100 (R Z1867 u98 98) 100),Z6027,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨Z2976,Z6971,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z344 79),(R Z4362 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 (R u20 Z1193 20) 24),(R Z5185 u124 124),(R u24 (R u20 Z1193 20) 24),(R u24 (R u20 Z1193 20) 24)⟩,⟨(R u106 Z2116 106),Z6242,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3252 127),Z7190,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z576,(R Z4736 u76 76),Z576,Z576⟩,⟨Z1395,(R Z5428 u90 90),Z1395,Z1395⟩,⟨Z2478,(R Z6540 u98 98),Z2478,Z2478⟩,⟨Z3560,Z7436,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z746 79),Z4880,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1528,(R Z5728 u112 112),Z1528,Z1528⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6751,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R Z4916 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6825,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R u1 Z212 1),Z4142,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1077 24),(R (R Z5054 u76 76) u124 124),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6104,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R Z3095 u44 44),Z7042,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4500 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1282 u90 90),(R (R Z5334 u90 90) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2302,(R Z6312 u98 98),Z2302,Z2302⟩,⟨(R u63 Z3274 63),Z7234,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4767,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5503 u112 112),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u113 Z2536 113),Z6600,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3637,(R Z7633 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3980,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4951 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5914 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2855,Z6890,Z2855,Z2855⟩⟩,⟨⟨(R Z272 u38 38),(R Z4260 u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1119,(R Z5100 u124 124),Z1119,Z1119⟩,⟨Z2038,Z6160,Z2038,Z2038⟩,⟨(R u127 Z3166 127),Z7100,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4550,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1301,Z5365,Z1301,Z1301⟩,⟨Z2348,Z6440,Z2348,Z2348⟩,⟨Z3380,Z7262,Z3380,Z3380⟩⟩,⟨⟨Z703,Z4805,Z703,Z703⟩,⟨Z1490,(R Z5539 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2576 113),Z6652,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3690,Z7709,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4034 u112 112),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u20 Z974 20),(R (R (R Z4975 u76 76) u90 90) u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u100 Z1797 100),Z5995,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2940 113),Z6914,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4316 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),Z5145,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6205,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u118 Z3218 118),Z7167,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4704 u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1370,Z5411,Z1370,Z1370⟩,⟨(R u102 Z2394 102),Z6500,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3460,Z7350,Z3460,Z3460⟩⟩,⟨⟨Z722,Z4835,Z722,Z722⟩,⟨Z1510,(R (R Z5584 u90 90) u124 124),Z1510,Z1510⟩,⟨Z2647,Z6727,Z2647,Z2647⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4098 u76 76) u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z990 20),(R (R Z5010 u76 76) u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1893 u38 38),Z6036,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2990 u42 42),(R Z6982 u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4376 u90 90),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1197 24),(R Z5190 u124 124),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6252,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3256 127),Z7195,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4743 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u20 Z1399 20),Z5443,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2511 49),(R Z6548 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3575,Z7464,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z750 79),(R Z4891 u107 107),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1535,Z5744,Z1535,Z1535⟩,⟨(R u113 Z2739 113),Z6760,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4920 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u24 Z1617 24),(R Z5863 u112 112),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u63 Z2815 63),Z6835,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4168 u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1082,(R Z5074 u90 90),Z1082,Z1082⟩,⟨Z1980,Z6120,Z1980,Z1980⟩,⟨(R u63 Z3127 63),Z7049,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,Z4510,Z406,Z406⟩,⟨Z1289,(R (R Z5338 u90 90) u124 124),Z1289,Z1289⟩,⟨Z2314,Z6336,Z2314,Z2314⟩,⟨(R (R Z3316 u112 112) u124 124),Z7239,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z678,Z4787,Z678,Z678⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5507,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2541,Z6616,Z2541,Z2541⟩,⟨Z3644,(R Z7645 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3992,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z922 20),(R Z4958 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5956,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2880 u54 54),Z6900,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u102 Z282 102),Z4284,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1123 u88 88),(R (R Z5109 u90 90) u107 107),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6172,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3187,Z7111,Z3187,Z3187⟩⟩,⟨⟨(R u65 Z452 65),Z4638,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1305,(R Z5371 u124 124),Z1305,Z1305⟩,⟨Z2364,(R Z6455 u98 98),Z2364,Z2364⟩,⟨Z3417,Z7277,Z3417,Z3417⟩⟩,⟨⟨Z708,(R Z4811 u124 124),Z708,Z708⟩,⟨Z1497,(R (R Z5562 u90 90) u112 112),Z1497,Z1497⟩,⟨(R u49 Z2598 49),Z6671,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3696,Z7717,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4044 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z978 20),(R Z4980 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u100 Z1851 100),Z6003,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2952 113),Z6929,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4328,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1185 24),(R Z5168 u112 112),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2095,Z6220,Z2095,Z2095⟩,⟨(R u63 Z3233 63),Z7176,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4716 u112 112) u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1381,(R Z5415 u124 124),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6508,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3493,Z7380,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z729 15),Z4846,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1514,Z5655,Z1514,Z1514⟩,⟨(R u100 Z2679 100),Z6735,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3756⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4110 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1046,(R Z5033 u76 76),Z1046,Z1046⟩,⟨(R u102 Z1899 102),Z6056,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6986,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4400 u90 90) u107 107),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 (R u20 Z1201 20) 24),Z5316,(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6264,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3261 127),Z7215,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4749 u76 76) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u20 Z1403 20),Z5459,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2524 49),(R Z6560 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3596,Z7577,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z755 79),Z4897,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1542,Z5751,Z1542,Z1542⟩,⟨(R u118 (R u102 Z2782 102) 118),Z6768,(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),Z4902,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1551 u90 90),(R Z5832 u112 112),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u118 (R u102 Z2791 102) 118),Z6778,(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩⟩,⟨⟨Z194,(R Z4120 u76 76),Z194,Z194⟩,⟨Z1064,(R (R Z5047 u76 76) u112 112),Z1064,Z1064⟩,⟨Z1923,Z6071,Z1923,Z1923⟩,⟨(R u127 Z3057 127),Z7019,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z380,(R Z4420 u90 90),Z380,Z380⟩,⟨Z1257,Z5324,Z1257,Z1257⟩,⟨Z2203,Z6282,Z2203,Z2203⟩,⟨(R u63 Z3266 63),Z7224,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4756,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u20 Z1408 20),(R Z5482 u107 107),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2529 113),Z6575,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3616,Z7587,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4941 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1654 u88 88),(R Z5870 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z2840 127),Z6862,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4184 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1093,Z5083,Z1093,Z1093⟩,⟨Z2001,Z6136,Z2001,Z2001⟩,⟨(R u127 Z3152 127),Z7067,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4536,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1294,Z5349,Z1294,Z1294⟩,⟨Z2338,Z6408,Z2338,Z2338⟩,⟨Z3324,Z7245,Z3324,Z3324⟩⟩,⟨⟨Z690,(R Z4795 u112 112),Z690,Z690⟩,⟨Z1471,(R (R Z5519 u90 90) u124 124),Z1471,Z1471⟩,⟨(R u49 Z2550 49),Z6631,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3666,Z7672,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4006,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z965 u84 84),(R (R Z4964 u76 76) u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5972,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2912,Z6906,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z288 102),Z4302,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1167,(R Z5114 u90 90),Z1167,Z1167⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6192,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R Z3201 u54 54),Z7127,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z471,(R (R Z4678 u107 107) u112 112),Z471,Z471⟩,⟨Z1314,Z5394,Z1314,Z1314⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6468,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3434,Z7325,Z3434,Z3434⟩⟩,⟨⟨Z715,(R Z4818 u90 90),Z715,Z715⟩,⟨Z1503,(R (R Z5574 u90 90) u107 107),Z1503,Z1503⟩,⟨(R u113 Z2624 113),Z6708,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3716,(R Z7751 u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4060 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u20 Z983 20) 24),(R Z4997 u76 76),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6019,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2961,Z6960,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),(R Z4356 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1190 24),(R (R Z5181 u107 107) u124 124),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2108 u42 42),Z6232,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3249 127),Z7184,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4732 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1392,(R Z5423 u90 90),Z1392,Z1392⟩,⟨Z2470,(R Z6535 u98 98),Z2470,Z2470⟩,⟨Z3525,Z7433,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z743 79),(R Z4857 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1519,(R Z5705 u124 124),Z1519,Z1519⟩,⟨(R u49 Z2717 49),Z6747,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R Z4910 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5836,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 (R u102 Z2795 102) 118),Z6817,(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩⟩,⟨⟨(R u1 Z206 1),Z4132,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1074,(R (R Z5051 u76 76) u112 112),Z1074,Z1074⟩,⟨(R u118 (R u102 Z1960 102) 118),Z6091,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨Z3082,Z7038,Z3082,Z3082⟩⟩,⟨⟨Z394,Z4470,Z394,Z394⟩,⟨Z1274,(R Z5328 u90 90),Z1274,Z1274⟩,⟨(R Z2214 u44 44),Z6304,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3270 63),Z7229,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4764 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u20 Z1412 20),(R (R Z5497 u107 107) u124 124),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2533 113),Z6591,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3632,Z7617,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3918 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z875 20),(R (R Z4948 u76 76) u112 112),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1659,Z5886,Z1659,Z1659⟩,⟨(R u127 Z2849 127),Z6880,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4254,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1110,Z5087,Z1110,Z1110⟩,⟨Z2028,Z6148,Z2028,Z2028⟩,⟨(R u127 Z3163 127),Z7095,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4544,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1298,Z5360,Z1298,Z1298⟩,⟨Z2344,Z6424,Z2344,Z2344⟩,⟨Z3352,(R Z7254 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z695,(R Z4799 u90 90),Z695,Z695⟩,⟨Z1481,(R Z5529 u90 90),Z1481,Z1481⟩,⟨(R u113 Z2571 113),Z6643,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3686,(R Z7696 u98 98),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4020,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u20 Z971 20) 24),(R (R Z4971 u76 76) u90 90),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R Z1787 u36 36),Z5988,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2929 49),Z6910,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 Z293 102),Z4310,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1176 u88 88),Z5137,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u100 Z2063 100),Z6200,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u118 Z3212 118),Z7154,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4692 u107 107),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1364,(R (R Z5406 u107 107) u124 124),Z1364,Z1364⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6492,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3454,(R Z7343 u98 98),Z3454,Z3454⟩⟩,⟨⟨Z719,(R (R Z4824 u90 90) u124 124),Z719,Z719⟩,⟨Z1507,(R (R Z5581 u90 90) u112 112),Z1507,Z1507⟩,⟨(R u113 Z2635 113),Z6718,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3733,Z7831,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4076 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u20 Z987 20) 24),(R Z5007 u76 76),(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,⟨Z1871,Z6028,Z1871,Z1871⟩,⟨Z2978,Z6975,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z346 79),(R Z4364 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 (R u20 Z1194 20) 24),(R Z5187 u112 112),(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨(R u106 Z2119 106),Z6244,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3253 127),Z7191,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z579,(R (R Z4737 u76 76) u90 90),Z579,Z579⟩,⟨(R u20 Z1396 20),(R (R Z5429 u90 90) u124 124),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2479 u44 44),(R Z6543 u98 98),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3564,Z7437,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z747 79),(R Z4881 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1529,Z5729,Z1529,Z1529⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6752,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R (R Z4917 u76 76) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5859 u107 107) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 Z2801 118),Z6826,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R u1 Z213 1),Z4146,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1078 24),(R Z5055 u76 76),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z6106,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R Z3096 u44 44),(R Z7043 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z403 u88 88),Z4502,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1283 u90 90),(R Z5335 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2303,Z6320,Z2303,Z2303⟩,⟨(R u127 Z3292 127),Z7235,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4784,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5504 u112 112) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u113 Z2537 113),Z6603,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3639,Z7636,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3986,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4952 u76 76) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5922,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2859,(R Z6891 u98 98),Z2859,Z2859⟩⟩,⟨⟨(R Z273 u38 38),Z4268,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u118 Z1120 118),Z5101,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2039,Z6167,Z2039,Z2039⟩,⟨Z3175,Z7104,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z447 65),Z4552,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1302,(R Z5367 u107 107),Z1302,Z1302⟩,⟨Z2351,Z6447,Z2351,Z2351⟩,⟨Z3395,Z7269,Z3395,Z3395⟩⟩,⟨⟨Z704,Z4808,Z704,Z704⟩,⟨Z1494,(R (R Z5540 u90 90) u124 124),Z1494,Z1494⟩,⟨Z2594,Z6660,Z2594,Z2594⟩,⟨Z3691,Z7711,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z88,(R Z4036 u112 112),Z88,Z88⟩,⟨(R u24 (R u20 Z975 20) 24),(R (R Z4976 u76 76) u90 90),(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨(R u100 Z1798 100),Z5996,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2943 113),Z6916,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4318,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1181,Z5147,Z1181,Z1181⟩,⟨(R u102 Z2072 102),Z6207,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u118 Z3221 118),Z7169,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u106 Z503 106),Z4708,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1371,(R Z5412 u112 112),Z1371,Z1371⟩,⟨Z2401,Z6503,Z2401,Z2401⟩,⟨Z3463,Z7352,Z3463,Z3463⟩⟩,⟨⟨Z723,(R Z4836 u124 124),Z723,Z723⟩,⟨Z1511,(R Z5585 u90 90),Z1511,Z1511⟩,⟨(R u20 Z2656 20),Z6728,(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3745⟩⟩,⟨⟨⟨Z139,(R (R Z4100 u76 76) u107 107),Z139,Z139⟩,⟨(R u20 Z994 20),(R Z5011 u76 76),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1894 u38 38),Z6040,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2991 u42 42),Z6983,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z357,(R Z4378 u90 90),Z357,Z357⟩,⟨(R u24 Z1198 24),Z5191,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6254 u98 98),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3257 127),Z7198,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4745 u76 76) u107 107),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1400,(R Z5450 u112 112),Z1400,Z1400⟩,⟨(R u49 Z2514 49),(R Z6555 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3578,Z7487,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z751 79),(R Z4893 u107 107),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1536,(R Z5747 u112 112),Z1536,Z1536⟩,⟨(R u113 Z2744 113),Z6761,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4937 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1629,(R (R Z5864 u112 112) u124 124),Z1629,Z1629⟩,⟨(R u63 Z2820 63),Z6836,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4172,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1084,Z5075,Z1084,Z1084⟩,⟨Z1984,Z6124,Z1984,Z1984⟩,⟨(R u63 Z3128 63),Z7050,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4512,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1290,(R Z5339 u90 90),Z1290,Z1290⟩,⟨Z2318,Z6340,Z2318,Z2318⟩,⟨Z3317,Z7240,Z3317,Z3317⟩⟩,⟨⟨Z684,Z4788,Z684,Z684⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5508 u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u49 Z2543 49),Z6619,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3645,(R Z7649 u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3994 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,(R (R Z4960 u76 76) u107 107),Z943,Z943⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5960,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u118 Z2886 118),Z6901,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4292 u107 107),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1129,(R Z5110 u90 90),Z1129,Z1129⟩,⟨(R (R Z2052 u36 36) u38 38),Z6176,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3189,Z7115,Z3189,Z3189⟩⟩,⟨⟨Z455,Z4640,Z455,Z455⟩,⟨Z1306,Z5372,Z1306,Z1306⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6456 u98 98),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3418,Z7287,Z3418,Z3418⟩⟩,⟨⟨Z709,Z4812,Z709,Z709⟩,⟨Z1499,(R Z5563 u90 90),Z1499,Z1499⟩,⟨(R u49 Z2610 49),Z6672,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3697,Z7720,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4046,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z979 20),(R Z4988 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6004,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2953 113),Z6934,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4346 u107 107),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1186 24),Z5169,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2096,Z6222,Z2096,Z2096⟩,⟨(R u63 Z3237 63),Z7177,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4720 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1382,Z5416,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6512,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3496,Z7382,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z730 15),(R Z4847 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1515,(R Z5659 u112 112),Z1515,Z1515⟩,⟨(R u100 Z2685 100),Z6737,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3758⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4112 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1048,(R Z5035 u76 76),Z1048,Z1048⟩,⟨(R u102 Z1900 102),(R Z6063 u98 98),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z3018,Z6988,Z3018,Z3018⟩⟩,⟨⟨Z366,(R Z4404 u90 90),Z366,Z366⟩,⟨(R u24 Z1202 24),Z5319,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6268,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3262 127),Z7216,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4750 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1404,(R Z5460 u112 112),Z1404,Z1404⟩,⟨(R u113 Z2525 113),(R Z6567 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3604,(R Z7578 u98 98),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z757 79),(R Z4898 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1547 u90 90),(R Z5823 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u118 Z2783 118),(R Z6769 u98 98),(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),(R Z4903 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1552 u90 90),(R (R Z5833 u112 112) u124 124),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u118 Z2792 118),Z6782,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R u1 Z199 1),Z4126,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1070,(R Z5048 u76 76),Z1070,Z1070⟩,⟨(R u102 Z1952 102),Z6072,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z3062 127),Z7031,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z383,Z4426,Z383,Z383⟩,⟨Z1259,(R Z5325 u124 124),Z1259,Z1259⟩,⟨Z2204,Z6284,Z2204,Z2204⟩,⟨(R u63 Z3267 63),Z7226,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4757,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u20 Z1409 20),(R Z5486 u124 124),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2530 113),Z6576,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3618,(R Z7593 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4944 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1655,(R (R Z5871 u112 112) u124 124),Z1655,Z1655⟩,⟨(R u127 Z2841 127),Z6866,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z244,Z4185,Z244,Z244⟩,⟨Z1107,(R Z5084 u112 112),Z1107,Z1107⟩,⟨Z2024,Z6140,Z2024,Z2024⟩,⟨(R u127 Z3153 127),Z7069,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4538 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1295,(R Z5350 u124 124),Z1295,Z1295⟩,⟨Z2339,(R Z6412 u98 98),Z2339,Z2339⟩,⟨Z3325,Z7247,Z3325,Z3325⟩⟩,⟨⟨Z691,Z4796,Z691,Z691⟩,⟨Z1478,(R Z5521 u90 90),Z1478,Z1478⟩,⟨(R u49 Z2551 49),Z6632,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3668,Z7682,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4008,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R (R Z4966 u76 76) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1765,Z5980,Z1765,Z1765⟩,⟨(R u49 Z2920 49),(R Z6907 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z289 102),Z4304,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1168,Z5127,Z1168,Z1168⟩,⟨(R u102 Z2059 102),(R Z6195 u98 98),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z3203 u54 54),(R Z7133 u98 98),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z473,(R (R Z4680 u107 107) u112 112),Z473,Z473⟩,⟨Z1341,(R Z5395 u124 124),Z1341,Z1341⟩,⟨(R u106 Z2380 106),Z6472,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3437,Z7332,Z3437,Z3437⟩⟩,⟨⟨Z716,(R (R Z4820 u90 90) u107 107),Z716,Z716⟩,⟨Z1504,(R (R Z5576 u90 90) u107 107),Z1504,Z1504⟩,⟨(R u113 Z2632 113),Z6713,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3719,(R Z7765 u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4062 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z984 20),(R (R Z4998 u76 76) u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u100 Z1863 100),Z6020,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2965,Z6967,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),Z4358,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1191 24),(R Z5182 u107 107),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2109,Z6234,Z2109,Z2109⟩,⟨(R u127 Z3250 127),Z7185,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4733 u76 76),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1393,(R (R Z5425 u90 90) u107 107),Z1393,Z1393⟩,⟨(R Z2475 u44 44),(R Z6536 u98 98),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3551,(R Z7434 u98 98),Z3551,Z3551⟩⟩,⟨⟨(R u79 Z744 79),Z4858,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1520,Z5706,Z1520,Z1520⟩,⟨(R u49 Z2719 49),Z6748,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R Z4913 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5853 u107 107) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6818,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4134 u90 90),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1075,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1075,Z1075⟩,⟨(R u118 (R u102 Z1964 102) 118),Z6092,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨Z3086,Z7040,Z3086,Z3086⟩⟩,⟨⟨(R Z400 u88 88),Z4472,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1277,(R Z5329 u90 90),Z1277,Z1277⟩,⟨Z2295,Z6308,Z2295,Z2295⟩,⟨(R u63 Z3271 63),Z7230,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4765,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1413,(R Z5499 u112 112),Z1413,Z1413⟩,⟨(R u113 Z2534 113),Z6592,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3633,Z7629,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3976 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z889,(R Z4949 u76 76),Z889,Z889⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5890,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2850 127),Z6882,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4256,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u118 Z1111 118),Z5091,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2029,Z6156,Z2029,Z2029⟩,⟨(R u127 Z3164 127),Z7096,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4546 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1299,(R Z5361 u124 124),Z1299,Z1299⟩,⟨Z2345,Z6428,Z2345,Z2345⟩,⟨Z3372,(R Z7256 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z697,Z4801,Z697,Z697⟩,⟨Z1482,(R (R Z5530 u90 90) u124 124),Z1482,Z1482⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6644,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3688,Z7702,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4028 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z972 20),(R (R (R Z4973 u76 76) u90 90) u107 107),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1788 u36 36),(R Z5991 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2930 49),Z6911,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z294,Z4312,Z294,Z294⟩,⟨(R Z1177 u88 88),Z5140,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2066,Z6203,Z2066,Z2066⟩,⟨(R u118 Z3214 118),Z7155,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4696 u112 112),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1366,(R Z5407 u107 107),Z1366,Z1366⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6495 u98 98),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3456,Z7346,Z3456,Z3456⟩⟩,⟨⟨Z720,(R Z4825 u90 90),Z720,Z720⟩,⟨Z1508,(R (R (R Z5582 u90 90) u112 112) u124 124),Z1508,Z1508⟩,⟨(R u113 Z2636 113),Z6719,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4080 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u20 Z988 20) 24),(R (R Z5008 u76 76) u112 112),(R u24 (R u20 Z988 20) 24),(R u24 (R u20 Z988 20) 24)⟩,⟨Z1885,Z6031,Z1885,Z1885⟩,⟨(R Z2986 u42 42),Z6979,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z353,Z4366,Z353,Z353⟩,⟨(R u24 (R u20 Z1195 20) 24),(R (R Z5188 u112 112) u124 124),(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨(R Z2135 u107 107),Z6246,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3254 127),Z7193,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z586,(R Z4738 u76 76),Z586,Z586⟩,⟨Z1397,(R Z5430 u90 90),Z1397,Z1397⟩,⟨(R u49 Z2509 49),(R Z6544 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3566,Z7440,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z748 79),Z4882,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1530,Z5731,Z1530,Z1530⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6753,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z792 79),(R Z4918 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5860 u107 107) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2806,Z6828,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z221 65),Z4148,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1079 24),(R (R Z5056 u76 76) u124 124),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1977,Z6108,Z1977,Z1977⟩,⟨(R Z3097 u44 44),Z7045,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z404 u88 88),Z4504,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1285 u90 90),(R (R Z5336 u90 90) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2312,Z6323,Z2312,Z2312⟩,⟨(R u127 Z3294 127),Z7237,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z669,(R Z4785 u90 90),Z669,Z669⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5505 u112 112),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2538 113),Z6608,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3641,Z7640,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3988,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z915 u90 90),(R Z4953 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5926,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u24 Z2878 24),Z6894,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z275,Z4270,Z275,Z275⟩,⟨(R u118 Z1121 118),(R Z5103 u90 90),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2040,Z6168,Z2040,Z2040⟩,⟨Z3177,Z7106,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z449 65),(R Z4634 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1303,(R Z5369 u112 112),Z1303,Z1303⟩,⟨Z2352,Z6448,Z2352,Z2352⟩,⟨Z3412,Z7274,Z3412,Z3412⟩⟩,⟨⟨Z705,(R Z4809 u112 112),Z705,Z705⟩,⟨Z1495,(R Z5541 u90 90),Z1495,Z1495⟩,⟨(R u49 Z2595 49),Z6663,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3692,Z7714,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4038,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u20 Z976 20) 24),(R (R (R Z4977 u76 76) u90 90) u124 124),(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,⟨(R Z1817 u107 107),Z5999,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u113 Z2946 113),Z6917,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4322,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 (R u20 Z1183 20) 24),(R Z5166 u107 107),(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,⟨(R u100 Z2075 100),Z6208,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u118 Z3223 118),Z7171,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4710 u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1375,(R (R Z5413 u112 112) u124 124),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6504,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3465,(R Z7359 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z727 15),Z4838,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1512,(R (R Z5586 u90 90) u124 124),Z1512,Z1512⟩,⟨(R u20 Z2665 20),Z6730,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3746⟩⟩,⟨⟨⟨Z141,(R Z4104 u76 76),Z141,Z141⟩,⟨Z1023,(R (R Z5030 u76 76) u107 107),Z1023,Z1023⟩,⟨(R Z1896 u38 38),Z6044,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u106 Z2997 106),Z6984,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z360,(R Z4380 u90 90),Z360,Z360⟩,⟨(R u24 (R u20 Z1199 20) 24),(R Z5192 u124 124),(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨(R u106 Z2168 106),(R Z6256 u98 98),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3258 127),Z7199,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4747 u76 76) u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1401,Z5451,Z1401,Z1401⟩,⟨(R u49 Z2518 49),(R Z6556 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3589,Z7567,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z753 79),(R Z4894 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1540,(R Z5749 u112 112),Z1540,Z1540⟩,⟨(R u113 Z2745 113),Z6763,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4938 u76 76) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1644,Z5867,Z1644,Z1644⟩,⟨(R u63 Z2826 63),Z6838,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4176 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1087 24),Z5077,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z1989,Z6128,Z1989,Z1989⟩,⟨(R u63 Z3138 63),Z7052,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4524,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1291,Z5341,Z1291,Z1291⟩,⟨Z2319,Z6347,Z2319,Z2319⟩,⟨Z3318,Z7241,Z3318,Z3318⟩⟩,⟨⟨Z686,Z4791,Z686,Z686⟩,⟨Z1447,(R Z5509 u90 90),Z1447,Z1447⟩,⟨(R u49 Z2544 49),Z6620,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3661,(R Z7651 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3996 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z960,(R Z4961 u76 76),Z960,Z960⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5962,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u118 Z2896 118),Z6902,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z284,Z4296,Z284,Z284⟩,⟨(R u24 Z1130 24),(R (R Z5111 u90 90) u112 112),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6184,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3196,Z7117,Z3196,Z3196⟩⟩,⟨⟨Z459,(R Z4644 u124 124),Z459,Z459⟩,⟨Z1307,(R Z5391 u107 107),Z1307,Z1307⟩,⟨(R (R Z2370 u38 38) u42 42),Z6460,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3420,Z7289,Z3420,Z3420⟩⟩,⟨⟨Z711,(R Z4813 u90 90),Z711,Z711⟩,⟨Z1500,(R (R Z5564 u90 90) u124 124),Z1500,Z1500⟩,⟨(R u113 Z2621 113),Z6692,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3701,Z7727,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z980 20),(R (R Z4989 u76 76) u124 124),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6008,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2955 113),Z6935,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4348 u107 107),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 (R u20 Z1187 20) 24),Z5171,(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨(R Z2104 u42 42),Z6223,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3241 63),(R Z7178 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4724 u124 124),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1388,(R Z5417 u124 124),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6520,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3498,Z7396,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z731 15),(R Z4853 u107 107),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1516,Z5662,Z1516,Z1516⟩,⟨(R (R Z2695 u84 84) u124 124),Z6741,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3759⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4116 u76 76) u124 124),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1051,(R (R (R Z5043 u76 76) u107 107) u112 112),Z1051,Z1051⟩,⟨(R u102 Z1905 102),(R Z6064 u98 98),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z3023 63),Z6989,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4408 u90 90) u112 112),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1206 24),(R Z5321 u107 107),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6270,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3263 127),(R Z7217 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4752,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u20 Z1405 20),Z5461,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2526 113),(R Z6568 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3613,Z7581,Z3613,Z3613⟩⟩,⟨⟨Z758,(R (R Z4899 u112 112) u124 124),Z758,Z758⟩,⟨(R Z1548 u90 90),(R (R Z5824 u107 107) u112 112),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6772,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),(R Z4905 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5834 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u118 (R u102 Z2793 102) 118),Z6807,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩⟩,⟨⟨(R u1 Z200 1),Z4128,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1071,(R (R Z5049 u76 76) u124 124),Z1071,Z1071⟩,⟨(R u118 (R u102 Z1953 102) 118),Z6075,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨Z3073,Z7033,Z3073,Z3073⟩⟩,⟨⟨Z390,Z4458,Z390,Z390⟩,⟨Z1260,Z5326,Z1260,Z1260⟩,⟨(R Z2210 u44 44),Z6290,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3268 63),Z7227,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4760,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1410,(R (R Z5495 u107 107) u112 112),Z1410,Z1410⟩,⟨(R u113 Z2531 113),Z6580,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3619,(R Z7596 u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4946 u76 76) u107 107),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1656 u88 88),(R Z5872 u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2846 127),Z6868,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z4186,Z247,Z247⟩,⟨Z1108,Z5085,Z1108,Z1108⟩,⟨Z2025,Z6143,Z2025,Z2025⟩,⟨(R u127 Z3154 127),Z7078,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4540 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1296,Z5352,Z1296,Z1296⟩,⟨Z2342,Z6416,Z2342,Z2342⟩,⟨Z3326,(R Z7250 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z692,(R Z4797 u124 124),Z692,Z692⟩,⟨Z1479,(R (R Z5526 u90 90) u107 107),Z1479,Z1479⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6639,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3670,Z7686,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4017,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R (R Z4967 u76 76) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1783,Z5982,Z1783,Z1783⟩,⟨(R u49 Z2921 49),Z6908,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4306 u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1171,(R Z5134 u112 112),Z1171,Z1171⟩,⟨(R u102 Z2060 102),(R Z6196 u98 98),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u118 Z3208 118),(R Z7136 u98 98),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4684 u107 107),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1356,(R (R Z5404 u107 107) u112 112),Z1356,Z1356⟩,⟨(R u106 Z2381 106),Z6480,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3445,Z7336,Z3445,Z3445⟩⟩,⟨⟨Z717,(R (R Z4822 u90 90) u112 112),Z717,Z717⟩,⟨Z1505,(R (R Z5577 u90 90) u112 112),Z1505,Z1505⟩,⟨(R u113 Z2633 113),Z6714,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3722,(R Z7767 u98 98),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4064 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z985 20),(R (R Z5000 u76 76) u124 124),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6025,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2966,Z6968,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z343 79),Z4360,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1192 24),Z5184,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u106 Z2115 106),Z6236,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3251 127),Z7187,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z567,(R Z4735 u76 76),Z567,Z567⟩,⟨Z1394,(R (R Z5427 u90 90) u112 112),Z1394,Z1394⟩,⟨(R Z2477 u44 44),(R Z6539 u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3553,Z7435,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z745 79),(R Z4879 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1526,(R Z5707 u124 124),Z1526,Z1526⟩,⟨(R Z2724 u54 54),Z6749,(R Z2724 u54 54),(R Z2724 u54 54)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u15 Z768 15),(R (R Z4915 u76 76) u107 107),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5857 u107 107) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u118 (R u102 Z2798 102) 118),Z6822,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4136 u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1076,(R (R Z5053 u76 76) u112 112),Z1076,Z1076⟩,⟨(R u118 (R u102 Z1966 102) 118),Z6099,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R Z3094 u44 44),Z7041,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z401,(R Z4492 u107 107),Z401,Z401⟩,⟨Z1280,(R Z5332 u90 90),Z1280,Z1280⟩,⟨Z2300,(R Z6311 u98 98),Z2300,Z2300⟩,⟨(R u63 Z3272 63),Z7231,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4766 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u20 Z1414 20),Z5502,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2535 113),Z6599,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3635,Z7631,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3978,Z35,Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4950 u76 76) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5906,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2852 127),Z6884,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4258 u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u118 Z1112 118),Z5099,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2030,Z6159,Z2030,Z2030⟩,⟨(R u127 Z3165 127),(R Z7097 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4548 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1300,Z5362,Z1300,Z1300⟩,⟨Z2347,Z6436,Z2347,Z2347⟩,⟨Z3375,Z7258,Z3375,Z3375⟩⟩,⟨⟨Z702,Z4802,Z702,Z702⟩,⟨Z1483,(R Z5531 u90 90),Z1483,Z1483⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6651,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3689,Z7704,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4032,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z973 20),(R (R Z4974 u76 76) u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1789 u36 36),(R Z5992 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2932 49),Z6913,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,(R Z4314 u90 90),Z300,Z300⟩,⟨(R Z1179 u88 88),(R Z5144 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6204,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u118 Z3217 118),Z7157,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R Z485 u42 42),Z4700,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1369,Z5409,Z1369,Z1369⟩,⟨(R u106 Z2393 106),(R Z6496 u98 98),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3458,Z7349,Z3458,Z3458⟩⟩,⟨⟨Z721,Z4827,Z721,Z721⟩,⟨Z1509,(R (R Z5583 u90 90) u112 112),Z1509,Z1509⟩,⟨Z2645,Z6720,Z2645,Z2645⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4092 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R u20 Z989 20) 24),(R Z5009 u76 76),(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,⟨(R Z1892 u38 38),Z6032,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2989 u42 42),Z6981,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z354,Z4368,Z354,Z354⟩,⟨(R u24 Z1196 24),(R Z5189 u112 112),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6248,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3255 127),Z7194,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4740 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1398,(R Z5441 u124 124),Z1398,Z1398⟩,⟨(R u49 Z2510 49),(R Z6547 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3572,Z7441,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4890 u107 107) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1534,(R Z5740 u107 107),Z1534,Z1534⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6757,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z4919 u76 76) u124 124),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1606,(R Z5861 u107 107),Z1606,Z1606⟩,⟨(R u63 Z2814 63),Z6832,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4160,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1081,Z5073,Z1081,Z1081⟩,⟨Z1978,Z6112,Z1978,Z1978⟩,⟨Z3124,Z7046,Z3124,Z3124⟩⟩,⟨⟨(R Z405 u88 88),(R Z4508 u124 124),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1286 u90 90),(R Z5337 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2313,Z6328,Z2313,Z2313⟩,⟨(R u127 Z3299 127),(R Z7238 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z671,Z4786,Z671,Z671⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5506 u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u113 Z2540 113),Z6615,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3642,Z7642,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R Z4955 u76 76),Z917,Z917⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5942,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u24 Z2879 24),Z6898,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u102 Z277 102),Z4272,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u118 Z1122 118),(R Z5104 u90 90),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2050,Z6170,Z2050,Z2050⟩,⟨Z3184,Z7107,Z3184,Z3184⟩⟩,⟨⟨(R u65 Z450 65),(R Z4636 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1304,Z5370,Z1304,Z1304⟩,⟨Z2358,Z6452,Z2358,Z2358⟩,⟨Z3413,Z7275,Z3413,Z3413⟩⟩,⟨⟨Z707,Z4810,Z707,Z707⟩,⟨Z1496,(R (R Z5560 u90 90) u107 107),Z1496,Z1496⟩,⟨(R u49 Z2597 49),Z6664,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3694,Z7715,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4040,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u20 Z977 20) 24),(R (R Z4978 u76 76) u90 90),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6000,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2947 113),Z6921,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4326,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1184 24),Z5167,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2083,Z6212,Z2083,Z2083⟩,⟨Z3226,Z7173,Z3226,Z3226⟩⟩,⟨⟨Z512,(R Z4712 u112 112),Z512,Z512⟩,⟨Z1376,(R Z5414 u112 112),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6507,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3467,Z7374,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z728 15),(R Z4843 u107 107),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1513,(R Z5606 u124 124),Z1513,Z1513⟩,⟨(R Z2668 u36 36),Z6731,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3749⟩⟩,⟨⟨⟨Z146,(R (R Z4108 u76 76) u112 112),Z146,Z146⟩,⟨Z1025,(R (R Z5032 u76 76) u112 112),Z1025,Z1025⟩,⟨Z1897,Z6055,Z1897,Z1897⟩,⟨(R u106 Z3008 106),Z6985,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z364,(R Z4392 u90 90),Z364,Z364⟩,⟨(R u24 (R u20 Z1200 20) 24),(R Z5313 u90 90),(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨(R u106 Z2172 106),Z6260,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3260 127),Z7201,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,(R Z4748 u76 76),Z618,Z618⟩,⟨(R u20 Z1402 20),Z5456,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2520 49),(R Z6559 u98 98),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3595,Z7571,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z754 79),Z4895,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1541,(R Z5750 u124 124),Z1541,Z1541⟩,⟨(R u118 Z2781 118),Z6767,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4939 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1645,(R Z5868 u124 124),Z1645,Z1645⟩,⟨(R u127 Z2834 127),(R Z6841 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4178,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1088 24),Z5080,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z1990,(R Z6131 u98 98),Z1990,Z1990⟩,⟨(R u63 Z3140 63),Z7061,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4532 u107 107),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1292,(R Z5346 u107 107),Z1292,Z1292⟩,⟨Z2326,Z6348,Z2326,Z2326⟩,⟨Z3320,Z7242,Z3320,Z3320⟩⟩,⟨⟨Z688,(R Z4793 u107 107),Z688,Z688⟩,⟨Z1468,(R Z5510 u90 90),Z1468,Z1468⟩,⟨(R u49 Z2545 49),Z6627,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3663,Z7664,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,(R (R Z4962 u76 76) u112 112),Z961,Z961⟩,⟨(R (R Z1735 u36 36) u38 38),Z5964,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u118 Z2897 118),Z6904,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4298 u112 112),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1141,(R Z5112 u90 90),Z1141,Z1141⟩,⟨(R Z2055 u36 36),Z6186,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z3199 u54 54),Z7121,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z460,Z4648,Z460,Z460⟩,⟨Z1308,Z5392,Z1308,Z1308⟩,⟨(R (R Z2373 u38 38) u42 42),Z6463,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3432,Z7291,Z3432,Z3432⟩⟩,⟨⟨Z713,(R Z4814 u90 90),Z713,Z713⟩,⟨Z1501,(R Z5565 u90 90),Z1501,Z1501⟩,⟨(R u113 Z2622 113),Z6700,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3703,Z7729,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4052 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u20 Z981 20) 24),(R Z4991 u76 76),(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨(R u100 Z1854 100),Z6016,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2956 113),Z6943,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4350,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 (R u20 Z1188 20) 24),(R (R Z5179 u107 107) u112 112),(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨(R Z2105 u42 42),Z6224,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3247 63),Z7180,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4726,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1389,(R Z5418 u90 90),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6524,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3515,Z7423,Z3515,Z3515⟩⟩,⟨⟨(R u15 Z741 15),(R Z4855 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1517,(R Z5702 u112 112),Z1517,Z1517⟩,⟨Z2700,Z6744,Z2700,Z2700⟩,Z3760⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4117 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1052,(R (R Z5044 u76 76) u107 107),Z1052,Z1052⟩,⟨(R u102 Z1906 102),Z6067,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z3024 63),Z6991,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4410 u90 90),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1235,Z5322,Z1235,Z1235⟩,⟨(R u106 Z2181 106),Z6272,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3264,Z7220,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),Z4753,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1406,(R Z5462 u124 124),Z1406,Z1406⟩,⟨(R u113 Z2527 113),Z6571,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3614,Z7584,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z759 15),(R Z4900 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1549 u90 90),(R Z5828 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u118 (R u102 Z2789 102) 118),Z6775,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,Z3848⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29098 ok29098)
