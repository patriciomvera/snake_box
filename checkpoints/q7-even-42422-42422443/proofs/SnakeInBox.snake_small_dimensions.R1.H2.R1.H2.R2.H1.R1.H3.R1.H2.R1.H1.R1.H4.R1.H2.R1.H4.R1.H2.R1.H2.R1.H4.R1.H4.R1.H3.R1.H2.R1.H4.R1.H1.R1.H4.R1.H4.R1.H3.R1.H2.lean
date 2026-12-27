import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s17860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135009369000722476) (lf 57349) (lf 57349)) (node (lf 12685058227) (lf 129755190755384) (lf 12685058227) (lf 12685058227)) (node (lf 15906676933) (lf 1098987168514752568) (lf 15906676933) (lf 15906676933)) (lf 3227987)) (node (node (lf 9887652997285959254020) (lf 1116994970222854202) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 138551150198940) (lf 134155384815720) (lf 138551150198940) (lf 138551150198940)) (lf 16846315699) (lf 927851487487967304)) (node (node (lf 10330428900450345598984) (lf 14965735432) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12175328513094792527882) (lf 666609713215078412) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 68727329235005) (lf 702645107706527768)) (node (node (lf 4362346513) (lf 105013293416468) (lf 4362346513) (lf 4362346513)) (node (lf 1761433) (lf 846758099980615700) (lf 1761433) (lf 1761433)) (lf 3326221) (lf 819740897712635932))) (node (node (node (lf 873778601320824964) (lf 1117015860944044076) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1107989974220161174) (lf 1004413780731969604) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1621361843598311496) (lf 891816087292264508) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3490145)) (node (node (lf 3422724115) (lf 1117005965339246656) (lf 3422724115) (lf 3422724115)) (node (lf 680003) (lf 81367618715656) (lf 680003) (lf 680003)) (lf 139104933028021) (lf 810733698323546128)) (node (node (lf 51129237069845) (lf 134148203995144) (lf 51129237069845) (lf 51129237069845)) (node (lf 15839297676) (lf 765688906225369100) (lf 15839297676) (lf 15839297676)) (lf 1056863) (lf 1116976278525018136)) (node (node (lf 88859811120685952352403462) (lf 122608700391462) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 138003407855819) (lf 107756703383590) (lf 138003407855819) (lf 138003407855819)) (lf 3522847) (lf 9150395794262824747036))) (node (node (node (lf 2617368583) (lf 9297996781644673400884) (lf 2617368583) (lf 2617368583)) (node (lf 138001394393267) (lf 122608834904134) (lf 138001394393267) (lf 138001394393267)) (lf 1639370194860933164) (lf 3244397)) (node (node (lf 10182836931263069331474) (lf 9150566955237920948296) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 98531217821735768226848834) (lf 93465468026888) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16577781975) (lf 102258474074128)) (node (node (lf 720662262378037388) (lf 945860934504169484) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 184724396507152) (lf 7231970430594467725324) (lf 184724396507152) (lf 184724396507152)) (lf 1958079) (lf 7379517368183718068248)) (node (node (lf 59927477723149) (lf 882798991828877354) (lf 59927477723149) (lf 59927477723149)) (node (lf 778331) (lf 1099008059235991590) (lf 778331) (lf 778331)) (lf 3359031) (lf 1116978477548437532))) (node (node (node (lf 5033271307) (lf 927841584031465526) (lf 5033271307) (lf 5033271307)) (node (lf 68723570860061) (lf 1062964968028889170) (lf 68723570860061) (lf 68723570860061)) (lf 16040911055) (lf 3416479)) (node (node (lf 5838675991) (lf 9298167939321234718810) (lf 5838675991) (lf 5838675991)) (node (lf 4899528773) (lf 882808885621522440) (lf 4899528773) (lf 4899528773)) (lf 8255135803) (lf 1008916274136809488)) (node (node (lf 1269903) (lf 1004400583371014164) (lf 1269903) (lf 1269903)) (node (lf 2007237) (lf 1062930883167961108) (lf 2007237) (lf 2007237)) (lf 3219847) (lf 8265042148516679974936)) (node (node (lf 133603213615283) (lf 122607492628530) (lf 133603213615283) (lf 133603213615283)) (node (lf 876579) (lf 1098976173398655026) (lf 876579) (lf 876579)) (lf 3260741) (lf 9298167905236374257692)))) (node (node (node (node (lf 90119) (lf 136347495432236) (lf 90119) (lf 90119)) (node (lf 12685058197) (lf 134155384815672) (lf 12685058197) (lf 12685058197)) (node (lf 1876165) (lf 6980075576) (lf 1876165) (lf 1876165)) (lf 3424599)) (node (node (lf 3154255887) (lf 8265105217603160948794) (lf 3154255887) (lf 3154255887)) (node (lf 516155) (lf 666609712007053320) (lf 516155) (lf 516155)) (lf 68727597867061) (lf 1008926176385433690)) (node (node (lf 6107144219) (lf 107758515421192) (lf 6107144219) (lf 6107144219)) (node (lf 15772278987) (lf 7231790286609372577804) (lf 15772278987) (lf 15772278987)) (lf 114852675792889672658288700) (lf 702645109048705048)) (node (node (lf 15100813469) (lf 1062972117538930708) (lf 15100813469) (lf 15100813469)) (node (lf 1843353) (lf 9002893894868871446548) (lf 1843353) (lf 1843353)) (lf 3227925) (lf 927827290380140572))) (node (node (node (lf 4630585349) (lf 837769590141796398) (lf 4630585349) (lf 4630585349)) (node (lf 66524279136309) (lf 107758515617860) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315742763) (lf 1062952873401057340) (lf 7315742763) (lf 7315742763)) (lf 3228003)) (node (node (lf 5570453523) (lf 1135026961187029056) (lf 5570453523) (lf 5570453523)) (node (lf 1728707) (lf 1098959680723648520) (lf 1728707) (lf 1728707)) (lf 16980549861) (lf 963856087935844368)) (node (node (lf 51129237020685) (lf 105012756004876) (lf 51129237020685) (lf 51129237020685)) (node (lf 113813078204559) (lf 801717705660317708) (lf 113813078204559) (lf 113813078204559)) (lf 2105591) (lf 83567179055128)) (node (node (lf 58827831877675) (lf 14966030374) (lf 58827831877675) (lf 58827831877675)) (node (lf 1126021967331803290) (lf 6174474278) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3162411) (lf 8264961085922410414108))) (node (node (node (lf 79187223900077411688054791) (lf 1135006070465888308) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 9224227824150620029098) (lf 111057050501194) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16980484331) (lf 3178869)) (node (node (lf 99516339626131) (lf 9298276015816687157320) (lf 99516339626131) (lf 99516339626131)) (node (lf 113812943986823) (lf 97863514603528) (lf 113812943986823) (lf 113812943986823)) (lf 2039929) (lf 1135006070465789968)) (node (node (lf 846764701413179532) (lf 105012756545548) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12470404365078690807826) (lf 9002857861673805905932) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 8658067521) (lf 9150404799263056248856)) (node (node (lf 25841409253391) (lf 1004418177033715754) (lf 25841409253391) (lf 25841409253391)) (node (lf 1827035) (lf 93465468141610) (lf 1827035) (lf 1827035)) (lf 3522875) (lf 8043681221830785957916))) (node (node (node (lf 10403029131) (lf 1135007169977516086) (lf 10403029131) (lf 10403029131)) (node (lf 35738221912093) (lf 1099000918718709842) (lf 35738221912093) (lf 35738221912093)) (lf 1990771) (lf 3383707)) (node (node (lf 10268893319) (lf 14966128703) (lf 10268893319) (lf 10268893319)) (node (lf 4899528713) (lf 1062952873400696840) (lf 4899528713) (lf 4899528713)) (lf 16980598971) (lf 981897974504865808)) (node (node (lf 1564823) (lf 1004406080929234964) (lf 1564823) (lf 1564823)) (node (lf 134154513055892) (lf 9002812830075578630164) (lf 134154513055892) (lf 134154513055892)) (lf 3293443) (lf 8043708241229526974488)) (node (node (lf 1089973376486105234) (lf 105015977410616) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1925351) (lf 882808885621522488) (lf 1925351) (lf 1925351)) (lf 3211591) (lf 837768490630152236)))) (node (node (node (node (lf 1106053) (lf 1008916274136809516) (lf 1106053) (lf 1106053)) (node (lf 1499191) (lf 122608163717180) (lf 1499191) (lf 1499191)) (node (lf 6912794663) (lf 134148204068920) (lf 6912794663) (lf 6912794663)) (lf 3490139)) (node (node (lf 5301985295) (lf 9298276008120105762874) (lf 5301985295) (lf 5301985295)) (node (lf 1564855) (lf 846753699786227720) (lf 1564855) (lf 1564855)) (lf 13724936101522781798452) (lf 819738698689216528)) (node (node (lf 12550643867) (lf 115455096930312) (lf 12550643867) (lf 12550643867)) (node (lf 15906463941) (lf 801717702841647116) (lf 15906463941) (lf 15906463941)) (lf 141304224719085) (lf 9150287705672744402968)) (node (node (lf 352291) (lf 105014769303590) (lf 352291) (lf 352291)) (node (lf 1117015867253129368) (lf 1062930883168501780) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3375385) (lf 1116978477548273692))) (node (node (node (lf 10000375941) (lf 138546787123246) (lf 10000375941) (lf 10000375941)) (node (lf 35737953542169) (lf 122608700686404) (lf 35737953542169) (lf 35737953542169)) (lf 16846266603) (lf 3178857)) (node (node (lf 12013756563) (lf 7896134315027861192776) (lf 12013756563) (lf 12013756563)) (node (lf 11953940559313576148996) (lf 103358119854088) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8121147479) (lf 1134992876326060048)) (node (node (lf 85837127663780156267462668) (lf 105012756152332) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1071978770998018190) (lf 846753699786588172) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2056439) (lf 810731500105793560)) (node (node (lf 12483649674) (lf 129757338239014) (lf 12483649674) (lf 12483649674)) (node (lf 68725718605853) (lf 882808885621522470) (lf 68725718605853) (lf 68725718605853)) (lf 3506477) (lf 7379535384781250838556))) (node (node (node (lf 40133852274697) (lf 9150512901047276126260) (lf 40133852274697) (lf 40133852274697)) (node (lf 1548349) (lf 1098989367538212938) (lf 1548349) (lf 1548349)) (lf 1941733) (lf 3375481)) (node (node (lf 10537345173) (lf 9150566958536455831630) (lf 10537345173) (lf 10537345173)) (node (lf 118211393151111) (lf 107756703383560) (lf 118211393151111) (lf 118211393151111)) (lf 13872528070710259515448) (lf 1116992771199516688)) (node (node (lf 778263) (lf 1062926485121916940) (lf 778263) (lf 778263)) (node (lf 14430134419) (lf 9002956940865608237068) (lf 14430134419) (lf 14430134419)) (lf 17249050873) (lf 9297996766251510611992)) (node (node (lf 63225878437907) (lf 122606955855914) (lf 63225878437907) (lf 63225878437907)) (node (lf 12987084341976450695200) (lf 846770194608521258) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3440961) (lf 7896134290838605381660))) (node (node (node (lf 11476885643) (lf 9298086854736732602422) (lf 11476885643) (lf 11476885643)) (node (lf 68723570810925) (lf 129757338239068) (lf 68723570810925) (lf 68723570810925)) (lf 7718199347) (lf 83567380201488)) (node (node (lf 12282159239) (lf 122605478772744) (lf 12282159239) (lf 12282159239)) (node (lf 57729259970569) (lf 108858631045128) (lf 57729259970569) (lf 57729259970569)) (lf 16846250171) (lf 1008923970718318608)) (node (node (lf 1318945) (lf 1004411578487455764) (lf 1318945) (lf 1318945)) (node (lf 12618104422856248573974) (lf 945837291111645204) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3211529) (lf 8265105198911463276568)) (node (node (lf 64325255864371) (lf 122609103093816) (lf 64325255864371) (lf 64325255864371)) (node (lf 1876069) (lf 103361072824376) (lf 1876069) (lf 1876069)) (lf 3244363) (lf 100059853537324)))) (node (node (node (node (lf 1138823) (lf 1008923970718318636) (lf 1138823) (lf 1138823)) (node (lf 93696104730989123407855638) (lf 1099000917242314812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 13282196222757368004680) (lf 882808888037507132) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3277149)) (node (node (lf 18143082815497) (lf 1117002666804314176) (lf 18143082815497) (lf 18143082815497)) (node (lf 11806492703664705568800) (lf 1062926485121237000) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16980549875) (lf 1008889885857349648)) (node (node (lf 12550627467) (lf 6980100104) (lf 12550627467) (lf 12550627467)) (node (lf 15839346884) (lf 76971988271116) (lf 15839346884) (lf 15839346884)) (lf 1153060609606975676) (lf 837753097467297816)) (node (node (lf 15302295684) (lf 12818251814) (lf 15302295684) (lf 15302295684)) (node (lf 67626072694811) (lf 93465468026918) (lf 67626072694811) (lf 67626072694811)) (lf 3490077) (lf 810733699129049116))) (node (node (node (lf 1613957) (lf 8264961099116549947444) (lf 1613957) (lf 1613957)) (node (lf 1531963) (lf 1098986074036666436) (lf 1531963) (lf 1531963)) (lf 15772246187) (lf 3309929)) (node (node (lf 1220629) (lf 9298086864632337252424) (lf 1220629) (lf 1220629)) (node (lf 1876165) (lf 6979633160) (lf 1876165) (lf 1876165)) (lf 16712130791) (lf 113254932512784)) (node (node (lf 88521223348365) (lf 882810539720867852) (lf 88521223348365) (lf 88521223348365)) (node (lf 6510157841) (lf 76971988418572) (lf 6510157841) (lf 6510157841)) (lf 2023663) (lf 9150395792063801491480)) (node (node (lf 128655344099466) (lf 105014769418282) (lf 128655344099466) (lf 128655344099466)) (node (lf 1567320846287716380) (lf 1098981670956531750) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3227955) (lf 900805692213428252))) (node (node (node (lf 9740205143287027277830) (lf 9298167918430513791028) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 68723839311931) (lf 115461539561554) (lf 68723839311931) (lf 68723839311931)) (lf 1958123) (lf 3539321)) (node (node (lf 12147990677) (lf 8265123247394833252438) (lf 12147990677) (lf 12147990677)) (node (lf 8486430125394151096454) (lf 6174474248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140754200477940) (lf 136347495432208)) (node (node (lf 1319055) (lf 105013292875796) (lf 1319055) (lf 1319055)) (node (lf 1728709) (lf 1098955282677825548) (lf 1728709) (lf 1728709)) (lf 17249018081) (lf 1008889885857677336)) (node (node (lf 92487031319405306755432466) (lf 1004406082942500914) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 942181) (lf 9002857882564526833714) (lf 942181) (lf 942181)) (lf 3547567) (lf 8265105201110486532124))) (node (node (node (lf 24740957888523) (lf 9298276005921082507318) (lf 24740957888523) (lf 24740957888523)) (node (lf 139100906021021) (lf 129749620686943) (lf 139100906021021) (lf 139100906021021)) (lf 16443662515) (lf 981870486713819164)) (node (node (lf 1253401) (lf 105014769303560) (lf 1253401) (lf 1253401)) (node (lf 1663051) (lf 134148203970568) (lf 1663051) (lf 1663051)) (lf 68727732084845) (lf 1135026961187029008)) (node (node (lf 6509830173) (lf 945837291984273428) (lf 6509830173) (lf 6509830173)) (node (lf 9076798001593970114710) (lf 1098959680723943444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326217) (lf 9150593950447406153752)) (node (node (lf 33538930286613) (lf 6376095800) (lf 33538930286613) (lf 33538930286613)) (node (lf 7852630117) (lf 107759119401016) (lf 7852630117) (lf 7852630117)) (lf 3244369) (lf 1135007169977434156))))) (node (node (node (node (node (lf 90117) (lf 109955995140140) (lf 90117) (lf 90117)) (node (lf 134702859460787) (lf 129757338239032) (lf 134702859460787) (lf 134702859460787)) (node (lf 1941733) (lf 111057654333496) (lf 1941733) (lf 1941733)) (lf 3277139)) (node (node (lf 10537246859) (lf 1135009369000771642) (lf 10537246859) (lf 10537246859)) (node (lf 1135011022429913244) (lf 1099008064269221996) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 16309182643) (lf 1008916280780783688)) (node (node (lf 87971199107220) (lf 105015977410568) (lf 87971199107220) (lf 87971199107220)) (node (lf 12175328519691862294538) (lf 6567707499954620760076) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 68726792364093) (lf 6641530511643681980440)) (node (node (lf 6509830161) (lf 122605479460884) (lf 6509830161) (lf 6509830161)) (node (lf 16711868617) (lf 846758100785922068) (lf 16711868617) (lf 16711868617)) (lf 3490065) (lf 837755296490553372))) (node (node (node (lf 1089541) (lf 1135030259721961516) (lf 1089541) (lf 1089541)) (node (lf 135252682399894) (lf 945863686705791044) (lf 135252682399894) (lf 135252682399894)) (node (lf 1621361843598295112) (lf 909830484996472892) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3514795)) (node (node (lf 5570207763) (lf 1135020364117164096) (lf 5570207763) (lf 5570207763)) (node (lf 1614019) (lf 846758097832804360) (lf 1614019) (lf 1614019)) (lf 16712114405) (lf 85766202163216)) (node (node (lf 51129505521685) (lf 134155384815624) (lf 51129505521685) (lf 51129505521685)) (node (lf 1695823) (lf 801717703244398604) (lf 1695823) (lf 1695823)) (lf 974943) (lf 1134990677302935576)) (node (node (lf 1400875) (lf 122608834625574) (lf 1400875) (lf 1400875)) (node (lf 1126021967331868874) (lf 108856349229094) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3162407) (lf 9297969746852769595420))) (node (node (node (lf 4764852231) (lf 900818886352961588) (lf 4764852231) (lf 4764852231)) (node (lf 103916399583387) (lf 1062958370959122502) (lf 103916399583387) (lf 103916399583387)) (lf 1639378441399517228) (lf 3309933)) (node (node (lf 10182836929063844724740) (lf 9298140907827865796680) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 98531217785703672605851654) (lf 846774590507466760) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577781943) (lf 819754091852234768)) (node (node (lf 846764701413228692) (lf 945832893937762316) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1728595) (lf 846753701934104588) (lf 1728595) (lf 1728595)) (lf 9445859000902036996286) (lf 7600878297068635340824)) (node (node (lf 1351139265865949226) (lf 1004410480452206634) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 778327) (lf 9002812842170206535722) (lf 778327) (lf 778327)) (lf 3424567) (lf 1134992876326354972))) (node (node (node (lf 2885804043) (lf 981884780365217846) (lf 2885804043) (lf 2885804043)) (node (lf 35738221977645) (lf 1062972121699680338) (lf 35738221977645) (lf 35738221977645)) (lf 1958125) (lf 3473789)) (node (node (lf 3691175955) (lf 9298276029010826690656) (lf 3691175955) (lf 3691175955)) (node (lf 57729259987013) (lf 891816085010481160) (lf 57729259987013) (lf 57729259987013)) (lf 16980599027) (lf 1117002666804314128)) (node (node (lf 1564827) (lf 105013293023252) (lf 1564827) (lf 1564827)) (node (lf 1613973) (lf 1098959680723795988) (lf 1613973) (lf 1613973)) (lf 3252619) (lf 9150485864056349065240)) (node (node (lf 837769598330101906) (lf 122607492726834) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 106994141370981130044981282) (lf 1062947375842918450) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293509) (lf 9298275991627431346204)))) (node (node (node (node (lf 155655) (lf 138546787123244) (lf 155655) (lf 155655)) (node (lf 16443220149) (lf 882810542942093372) (lf 16443220149) (lf 16443220149)) (node (lf 1892455) (lf 129749620588600) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 5301739535) (lf 8265123232001670463546) (lf 5301739535) (lf 5301739535)) (node (lf 516151) (lf 76968364179464) (lf 516151) (lf 516151)) (lf 13724936103172250681444) (lf 702645106632753168)) (node (node (lf 6107389979) (lf 122608700391432) (lf 6107389979) (lf 6107389979)) (node (lf 13893197963) (lf 666609717644263436) (lf 13893197963) (lf 13893197963)) (lf 114852675792889672121417788) (lf 7600761203478323494936)) (node (node (lf 15100813465) (lf 1098983322371915796) (lf 15100813465) (lf 15100813465)) (node (lf 2040009) (lf 9002920916466635718676) (lf 2040009) (lf 2040009)) (lf 3277077) (lf 963856087935975452))) (node (node (node (lf 1409392645) (lf 100059853537326) (lf 1409392645) (lf 1409392645)) (node (lf 35737953558553) (lf 122608700588100) (lf 35737953558553) (lf 35737953558553)) (node (lf 7449960523) (lf 891820485338775620) (lf 7449960523) (lf 7449960523)) (lf 3260771)) (node (node (lf 12013707411) (lf 1117015860944044096) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 93461307244552) (lf 1613893) (lf 1613893)) (lf 16980549813) (lf 981870486713761808)) (node (node (lf 51131384569877) (lf 122604942049292) (lf 51131384569877) (lf 51131384569877)) (node (lf 1071978770998051014) (lf 801717706465624076) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2105583) (lf 1116976278525034520)) (node (node (lf 58827831894059) (lf 12818645030) (lf 58827831894059) (lf 58827831894059)) (node (lf 9224371956382669815962) (lf 6979780646) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391789) (lf 9150404801462079504412))) (node (node (node (lf 13355835527) (lf 9150485879449511854132) (lf 13355835527) (lf 13355835527)) (node (lf 9224227824150620029082) (lf 122609103241290) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1941739) (lf 3277173)) (node (node (lf 10537312403) (lf 8265105228598277226574) (lf 10537312403) (lf 10537312403)) (node (lf 127008023060679) (lf 1062947375842476040) (lf 127008023060679) (lf 127008023060679)) (lf 66528440393833) (lf 100059853537296)) (node (node (lf 270363) (lf 76972794044428) (lf 270363) (lf 270363)) (node (lf 12470512451469747699730) (lf 9002902897670079692812) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 8658034785) (lf 9297978751853001097240)) (node (node (lf 11142328850567594852366) (lf 122606955757610) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1827031) (lf 1062942977796014122) (lf 1827031) (lf 1827031)) (lf 3350935) (lf 8265042150715703230492))) (node (node (node (lf 11476770955) (lf 7896107283534492270646) (lf 11476770955) (lf 11476770955)) (node (lf 68723839311917) (lf 6980100188) (lf 68723839311917) (lf 68723839311917)) (lf 7852679251) (lf 3506559)) (node (node (lf 12282175639) (lf 105012755791880) (lf 12282175639) (lf 12282175639)) (node (lf 57729259986953) (lf 1098981670956531720) (lf 57729259986953) (lf 57729259986953)) (lf 16846315739) (lf 1117005965339246608)) (node (node (lf 1826967) (lf 882810540257738772) (lf 1826967) (lf 1826967)) (node (lf 12618104422856248672326) (lf 846758097833099284) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326211) (lf 9150512885654113337368)) (node (node (lf 1089973376620322962) (lf 122608163455032) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1990887) (lf 891816085010481208) (lf 1990887) (lf 1990887)) (lf 3227975) (lf 98960341893164)))) (node (node (node (node (lf 1138821) (lf 1117002666804314156) (lf 1138821) (lf 1138821)) (node (lf 31339772796967) (lf 105015977771068) (lf 31339772796967) (lf 31339772796967)) (node (lf 16040911047) (lf 1099008059235991608) (lf 16040911047) (lf 16040911047)) (lf 3539291)) (node (node (lf 13892706443) (lf 927851479636181056) (lf 13892706443) (lf 13892706443)) (node (lf 11806208975238779568160) (lf 945832893064773640) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 139104933028083) (lf 83567178874896)) (node (node (lf 14698127515) (lf 122609640030216) (lf 14698127515) (lf 14698127515)) (node (lf 13624713357) (lf 76969572352012) (lf 13624713357) (lf 13624713357)) (lf 139104664527037) (lf 9297861658262689251352)) (node (node (lf 417827) (lf 122606955348006) (lf 417827) (lf 417827)) (node (lf 51133398278219) (lf 1098959680724336660) (lf 51133398278219) (lf 51133398278219)) (lf 3424537) (lf 1134992876326191132))) (node (node (node (lf 1155205) (lf 1008923970718318638) (lf 1155205) (lf 1155205)) (node (lf 66524816023605) (lf 1062957277017636932) (lf 66524816023605) (lf 66524816023605)) (lf 15906726091) (lf 3211625)) (node (node (lf 14161240211) (lf 8043708267617806041160) (lf 14161240211) (lf 14161240211)) (node (lf 11953940559313576148996) (lf 111055640772616) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8121147447) (lf 100059182366736)) (node (node (lf 85837127663781805736230924) (lf 122604942196748) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 6510207049) (lf 882782497342423052) (lf 6510207049) (lf 6510207049)) (lf 2056431) (lf 7379508360984463310872)) (node (node (lf 15704998059) (lf 134153237332006) (lf 15704998059) (lf 15704998059)) (node (lf 68725987057693) (lf 103360267517990) (lf 68725987057693) (lf 68725987057693)) (lf 3408175) (lf 8264979100320919928860))) (node (node (node (lf 9739988966106397196292) (lf 8265123228703135580212) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35738222026805) (lf 1099000918181838922) (lf 35738222026805) (lf 35738222026805)) (lf 2072813) (lf 3424633)) (node (node (lf 12147957909) (lf 9150593980134220103758) (lf 12147957909) (lf 12147957909)) (node (lf 127008023044231) (lf 108856349229064) (lf 127008023044231) (lf 127008023044231)) (lf 13872528070710259417144) (lf 109955995140112)) (node (node (lf 86441664369572614215221262) (lf 1098983321835044876) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16309248211) (lf 76972794019852) (lf 16309248211) (lf 16309248211)) (lf 2105597) (lf 900803493190172696)) (node (node (lf 92484965266054652776169490) (lf 1062942977796333610) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 140752589668512) (lf 846770195413827626) (lf 140752589668512) (lf 140752589668512)) (lf 3473729) (lf 8043708243428550230044))) (node (node (node (lf 13624500363) (lf 8265123229802647207990) (lf 13624500363) (lf 13624500363)) (node (lf 68723570810909) (lf 134148203995228) (lf 68723570810909) (lf 68723570810909)) (lf 16577896691) (lf 109964249595920)) (node (node (lf 14429642887) (lf 4228169736) (lf 14429642887) (lf 14429642887)) (node (lf 7047028745) (lf 1098987168514752520) (lf 7047028745) (lf 7047028745)) (lf 16846119099) (lf 1135024762163740688)) (node (node (lf 2214830105) (lf 909808494965243924) (lf 2214830105) (lf 2214830105)) (node (lf 14430134471) (lf 81370034929684) (lf 14430134471) (lf 14430134471)) (lf 3227913) (lf 8265123213309972791320)) (node (node (lf 33538661834773) (lf 115461539381304) (lf 33538661834773) (lf 33538661834773)) (node (lf 7315726437) (lf 1062952873400696888) (lf 7315726437) (lf 7315726437)) (lf 3260747) (lf 900819985864507436)))) (node (node (node (node (lf 1204359) (lf 1135024762163740716) (lf 1204359) (lf 1204359)) (node (lf 93696104730989123407757334) (lf 891820484734795844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1621361843598311524) (lf 8707746011679214305340) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3318163)) (node (node (lf 1140957193) (lf 1135017065582231616) (lf 1140957193) (lf 1140957193)) (node (lf 565315) (lf 1098955282677071880) (lf 565315) (lf 565315)) (lf 16443662517) (lf 1116976278524854288)) (node (node (lf 14698111115) (lf 14966128648) (lf 14698111115) (lf 14698111115)) (node (lf 13557596300) (lf 76972793577484) (lf 13557596300) (lf 13557596300)) (lf 1153060609606910140) (lf 83567179038744)) (node (node (lf 56628540203047) (lf 14965735462) (lf 56628540203047) (lf 56628540203047)) (node (lf 104576584825608357357961242) (lf 1062947375842476070) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3359007) (lf 7379508363183486566428))) (node (node (node (lf 1105927) (lf 9150404814656219037748) (lf 1105927) (lf 1105927)) (node (lf 33539064487979) (lf 1098986069003329604) (lf 33539064487979) (lf 33539064487979)) (lf 9224444023324234301610) (lf 3342697)) (node (node (lf 29139004497941) (lf 8043744296414825070664) (lf 29139004497941) (lf 29139004497941)) (node (lf 1613957) (lf 129749620146184) (lf 1613957) (lf 1613957)) (lf 16712130743) (lf 123151745122320)) (node (node (lf 103914654638221) (lf 882782499154460684) (lf 103914654638221) (lf 103914654638221)) (node (lf 184724396556360) (lf 76972793724940) (lf 184724396556360) (lf 184724396556360)) (lf 2023647) (lf 9297969744653746339864)) (node (node (lf 33538124898317) (lf 122606955462698) (lf 33538124898317) (lf 33538124898317)) (node (lf 1567320846489067548) (lf 1062958370958917670) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3277107) (lf 927827290380304412))) (node (node (node (lf 9740205143287027277828) (lf 9298276004821570879540) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 68723570860085) (lf 115455701016658) (lf 68723570860085) (lf 68723570860085)) (lf 1958119) (lf 3187075)) (node (node (lf 6641530511650192507012) (lf 9150566962934502342742) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8486466154191170060422) (lf 6979780616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056315) (lf 138546787123216)) (node (node (lf 1564833) (lf 122605478920212) (lf 1564833) (lf 1564833)) (node (lf 2007251) (lf 9003074034455920082956) (lf 2007251) (lf 2007251)) (lf 2105569) (lf 1116976278525181976)) (node (node (lf 102816619602099) (lf 882810542271004722) (lf 102816619602099) (lf 102816619602099)) (node (lf 876647) (lf 9002893911361545863218) (lf 876647) (lf 876647)) (lf 3178821) (lf 8265123215508996046876))) (node (node (node (lf 24740957921293) (lf 900822184887844922) (lf 24740957921293) (lf 24740957921293)) (node (lf 139100905971869) (lf 129757338239080) (lf 139100905971869) (lf 139100905971869)) (lf 16577880275) (lf 100060054863916)) (node (node (lf 13745439023113) (lf 122606955347976) (lf 13745439023113) (lf 13745439023113)) (node (lf 58829979639883) (lf 129749620686856) (lf 58829979639883) (lf 58829979639883)) (lf 70926889558125) (lf 1117015860944044048)) (node (node (lf 2214797329) (lf 1004418175557320724) (lf 2214797329) (lf 2214797329)) (node (lf 1843415) (lf 7231970434992514236436) (lf 1843415) (lf 1843415)) (lf 3178765) (lf 9298167903037351002136)) (node (node (lf 64325524332597) (lf 14966030392) (lf 64325524332597) (lf 64325524332597)) (node (lf 7315693637) (lf 1062957271447273528) (lf 7315693637) (lf 7315693637)) (lf 3260753) (lf 102258876825644))))) (node (node (node (node (node (lf 155653) (lf 117653516058668) (lf 155653) (lf 155653)) (node (lf 12148170901) (lf 134153237332024) (lf 12148170901) (lf 12148170901)) (node (lf 16443547845) (lf 1098989367538040888) (lf 16443547845) (lf 16443547845)) (lf 3342675)) (node (node (lf 10537246853) (lf 9298059835337991585850) (lf 10537246853) (lf 10537246853)) (node (lf 138551150149788) (lf 1099008059235991647) (lf 138551150149788) (lf 138551150149788)) (lf 9224480056519836713138) (lf 1008919579315667022)) (node (node (lf 1269787) (lf 122608163454984) (lf 1269787) (lf 1269787)) (node (lf 99740291233317385788735498) (lf 666609714423037964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 114852675792889672658419804) (lf 6715317487938654404632)) (node (node (lf 6510092321) (lf 1062954525352886292) (lf 6510092321) (lf 6510092321)) (node (lf 1843401) (lf 8707709960891962720276) (lf 1843401) (lf 1843401)) (lf 3178773) (lf 85766202294300))) (node (node (node (lf 872488965) (lf 1135043453861691436) (lf 872488965) (lf 872488965)) (node (lf 35737953558581) (lf 945863680263340100) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925227) (lf 909830485801779260) (lf 1925227) (lf 1925227)) (lf 3162467)) (node (node (lf 5570224147) (lf 981902372551442496) (lf 5570224147) (lf 5570224147)) (node (lf 1630403) (lf 81370839941128) (lf 1630403) (lf 1630403)) (lf 136905641205941) (lf 900805692213133328)) (node (node (lf 51129505521677) (lf 860268902083624972) (lf 51129505521677) (lf 51129505521677)) (node (lf 5302214727) (lf 6936777489418304241676) (lf 5302214727) (lf 5302214727)) (lf 115457138689183988937637950) (lf 819738698689396760)) (node (node (lf 32438747504683) (lf 122609103093798) (lf 32438747504683) (lf 32438747504683)) (node (lf 999919527894007962) (lf 111055640920102) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260711) (lf 819740898383806492))) (node (node (node (lf 4764917767) (lf 1008905279020466228) (lf 4764917767) (lf 4764917767)) (node (lf 138001394393259) (lf 1062972120894373958) (lf 138001394393259) (lf 138001394393259)) (lf 13429788191944845590572) (lf 3285391)) (node (node (lf 10182836931262867980292) (lf 9150593976835685220424) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 118211393167559) (lf 945853783786012680) (lf 118211393167559) (lf 118211393167559)) (lf 16577650871) (lf 98960341893136)) (node (node (lf 846764701413228684) (lf 1004418175020449804) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 50033618214931) (lf 846753702739410956) (lf 50033618214931) (lf 50033618214931)) (lf 8658067577) (lf 8043600154838469885976)) (node (node (lf 11068532865973856059404) (lf 1004411579963850794) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 778319) (lf 846770192461004842) (lf 778319) (lf 778319)) (lf 3506487) (lf 7600959364060951412764))) (node (node (node (lf 5033517067) (lf 1008906378532094006) (lf 5033517067) (lf 5033517067)) (node (lf 35738221977629) (lf 1098993770618060882) (lf 35738221977629) (lf 35738221977629)) (lf 2105581) (lf 3539325)) (node (node (lf 5838921751) (lf 122605479125012) (lf 5838921751) (lf 5838921751)) (node (lf 40136939708425) (lf 103360267517960) (lf 40136939708425) (lf 40136939708425)) (lf 16980599019) (lf 1135017065582231568)) (node (node (lf 1826971) (lf 122605479067668) (lf 1826971) (lf 1826971)) (node (lf 2007189) (lf 801722101290909716) (lf 2007189) (lf 2007189)) (lf 3260675) (lf 9298059816646293913624)) (node (node (lf 1089973376620331187) (lf 1098983324385181746) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1925349) (lf 1098976173398753330) (lf 1925349) (lf 1925349)) (lf 3342661) (lf 100059182383148)))) (node (node (node (node (lf 155659) (lf 927851479636181036) (lf 155659) (lf 155659)) (node (lf 16443154581) (lf 1004410481660166204) (lf 16443154581) (lf 16443154581)) (node (lf 7047274567) (lf 134148203970616) (lf 7047274567) (lf 7047274567)) (lf 3539287)) (node (node (lf 5301723147) (lf 9298140900131284402234) (lf 5301723147) (lf 5301723147)) (node (lf 516143) (lf 801717702841434120) (lf 516143) (lf 516143)) (lf 112434676557187077582389300) (lf 83565836697616)) (node (node (lf 10537361555) (lf 122608834625544) (lf 10537361555) (lf 10537361555)) (node (lf 14698504331) (lf 8707529812508821061644) (lf 14698504331) (lf 14698504331)) (lf 139105067245805) (lf 8043483061248158040088)) (node (node (lf 123156108116120) (lf 1098959680724262932) (lf 123156108116120) (lf 123156108116120)) (node (lf 1646745) (lf 9002956945263654748180) (lf 1646745) (lf 1646745)) (lf 3293461) (lf 981870486713892892))) (node (node (node (lf 4630618117) (lf 1135007169977434158) (lf 4630618117) (lf 4630618117)) (node (lf 66524816023607) (lf 107764958167108) (lf 66524816023607) (lf 66524816023607)) (node (lf 8255266891) (lf 1098987168515031110) (lf 8255266891) (lf 8255266891)) (lf 3309923)) (node (node (lf 12013723795) (lf 1135030259721961536) (lf 12013723795) (lf 12013723795)) (node (lf 1459221259681833026) (lf 97859890626568) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 9298276040563618513076) (lf 1008892084880637968)) (node (node (lf 51131384569869) (lf 765688908842614796) (lf 51131384569869) (lf 51131384569869)) (node (lf 999912930287337614) (lf 8707664920497642422284) (lf 999912930287337614) (lf 999912930287337614)) (lf 2105567) (lf 6715425574329711493144)) (node (node (lf 58827026554891) (lf 14966128678) (lf 58827026554891) (lf 58827026554891)) (node (lf 68725987057755) (lf 129749620293670) (lf 68725987057755) (lf 68725987057755)) (lf 3440941) (lf 9297978754052024352796))) (node (node (node (lf 13355901063) (lf 9298059832039456702516) (lf 13355901063) (lf 13355901063)) (node (lf 9224227824150619963546) (lf 122609103339594) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16980484331) (lf 3309941)) (node (node (lf 12147925139) (lf 9150548944137946316878) (lf 12147925139) (lf 12147925139)) (node (lf 127007083520135) (lf 1098976173398310920) (lf 127007083520135) (lf 127007083520135)) (lf 70926621122665) (lf 900819985864507408)) (node (node (lf 778273) (lf 122604942589964) (lf 778273) (lf 778273)) (node (lf 12470512453668770955282) (lf 909804097522712588) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 8658034753) (lf 837753097870065688)) (node (node (lf 1466419) (lf 105014769811498) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 1098971775351849002) (lf 1827023) (lf 1827023)) (lf 3375425) (lf 9150485866255372320796))) (node (node (node (lf 13624254603) (lf 9150485880549023481910) (lf 13624254603) (lf 13624254603)) (node (lf 68723839311901) (lf 14966128732) (lf 68723839311901) (lf 68723839311901)) (lf 7852679219) (lf 3539327)) (node (node (lf 12282159251) (lf 122604941836296) (lf 12282159251) (lf 12282159251)) (node (lf 7047028805) (lf 891820483057057800) (lf 7047028805) (lf 7047028805)) (lf 16846315707) (lf 1135020364117164048)) (node (node (lf 1564815) (lf 882786897200971796) (lf 1564815) (lf 1564815)) (node (lf 12617996332616565440534) (lf 882786895388934164) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3522823) (lf 9298086838244058185752)) (node (node (lf 1482805) (lf 107764957872184) (lf 1482805) (lf 1482805)) (node (lf 1990891) (lf 909830483788398648) (lf 1990891) (lf 1990891)) (lf 3162443) (lf 1116991671687872556)))) (node (node (node (node (lf 1204357) (lf 1135017065582231596) (lf 1204357) (lf 1204357)) (node (lf 31339772796951) (lf 122608163815484) (lf 31339772796951) (lf 31339772796951)) (node (lf 16577781959) (lf 7748515319844572790844) (lf 16577781959) (lf 16577781959)) (lf 3178845)) (node (node (lf 13892706439) (lf 981894675969933376) (lf 13892706439) (lf 13892706439)) (node (lf 96718788228421268288241696) (lf 76971988058120) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16712114419) (lf 900803493189845008)) (node (node (lf 12550627475) (lf 14966030344) (lf 12550627475) (lf 12550627475)) (node (lf 15906463885) (lf 846753699786440716) (lf 15906463885) (lf 15906463885)) (lf 1153060609606975724) (lf 810731499300421656)) (node (node (lf 1482885) (lf 105015306240038) (lf 1482885) (lf 1482885)) (node (lf 51133398278171) (lf 9003074038853966594068) (lf 51133398278171) (lf 51133398278171)) (lf 3490073) (lf 900805692213280796))) (node (node (node (lf 13221601413) (lf 819754092523339828) (lf 13221601413) (lf 13221601413)) (node (lf 66524279119897) (lf 1062957271447494724) (lf 66524279119897) (lf 66524279119897)) (lf 15906726059) (lf 3228009)) (node (node (lf 14161436819) (lf 8265069196502723313736) (lf 14161436819) (lf 14161436819)) (node (lf 1459221259480481796) (lf 115454224154632) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7986667575) (lf 4295327760)) (node (node (lf 86322065875085) (lf 860290892316508172) (lf 86322065875085) (lf 86322065875085)) (node (lf 5302198289) (lf 909804095509299212) (lf 5302198289) (lf 5302198289)) (lf 2056415) (lf 8043591147639215128600)) (node (node (lf 15704875146) (lf 134148203995174) (lf 15704875146) (lf 15704875146)) (node (lf 1567320846489067610) (lf 103361072824358) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3457327) (lf 9150422815860589019164))) (node (node (node (lf 9740205138888510980100) (lf 9150566944242804670516) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35738222026797) (lf 115455097012306) (lf 35738222026797) (lf 35738222026797)) (lf 16980484325) (lf 3449251)) (node (node (lf 99516339626117) (lf 9298167932724164952142) (lf 99516339626117) (lf 99516339626117)) (node (lf 8486466157489772093634) (lf 111055640920072) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16712130805) (lf 113254932676624)) (node (node (lf 1319067) (lf 1098955282677751820) (lf 1319067) (lf 1319067)) (node (lf 14698569875) (lf 1098955282677727244) (lf 14698569875) (lf 14698569875)) (lf 17249050849) (lf 927825091357048856)) (node (node (lf 92487031319406406334308386) (lf 1099000916034355242) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 843877) (lf 97862709346354) (lf 843877) (lf 843877)) (lf 3506497) (lf 8265069172313467502620))) (node (node (node (lf 7453250302387237781643) (lf 9150566945342316298294) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 68723570745373) (lf 134155384815708) (lf 68723570745373) (lf 68723570745373)) (lf 16846332147) (lf 981891931351760920)) (node (node (lf 14429905047) (lf 12818104328) (lf 14429905047) (lf 14429905047)) (node (lf 13490512069) (lf 1062964968028782600) (lf 13490512069) (lf 13490512069)) (lf 9298289549712696230074) (lf 1008926169741606928)) (node (node (lf 2214830097) (lf 1004413777510744084) (lf 2214830097) (lf 2214830097)) (node (lf 16577650887) (lf 81370840236052) (lf 16577650887) (lf 16577650887)) (lf 3260681) (lf 9150566928849641881624)) (node (node (lf 64325524299827) (lf 122609640030264) (lf 64325524299827) (lf 64325524299827)) (node (lf 7852597349) (lf 1098981670956531768) (lf 7852597349) (lf 7852597349)) (lf 3178833) (lf 1008906378532012076)))) (node (node (node (node (lf 1204363) (lf 1008926169741606956) (lf 1204363) (lf 1204363)) (node (lf 104465887019158) (lf 909834889686761540) (lf 104465887019158) (lf 104465887019158)) (node (lf 1621353597059760200) (lf 9002893916859104002108) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3375457)) (node (node (lf 10035172900632860393480) (lf 963883575726948416) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 581699) (lf 81366410756104) (lf 581699) (lf 581699)) (lf 139104933028069) (lf 1134990677302771728)) (node (node (lf 14698373275) (lf 129757338238984) (lf 14698373275) (lf 14698373275)) (node (lf 15839346828) (lf 1062926485121449996) (lf 15839346828) (lf 15839346828)) (lf 1139548161054703804) (lf 900803493190008856)) (node (node (lf 10847144907794593103878) (lf 105015977410598) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 104576584825608357357895706) (lf 1098976173398310950) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3440927) (lf 8043591149838238384156))) (node (node (node (lf 2617319431) (lf 9297978767246163886132) (lf 2617319431) (lf 2617319431)) (node (lf 94905178124558541550600218) (lf 1099000917779185732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1941613) (lf 3178861)) (node (node (lf 83417800140907063963435012) (lf 8265105225299742343240) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1630279) (lf 134148203528200) (lf 1630279) (lf 1630279)) (lf 16577880279) (lf 136347495268368)) (node (node (lf 103914386137229) (lf 1004410478438940684) (lf 103914386137229) (lf 103914386137229)) (node (lf 1513262256589701136) (lf 1062926485121597452) (lf 1513262256589701136) (lf 1513262256589701136)) (lf 2023615) (lf 6863008534118911098904)) (node (node (lf 59927477723179) (lf 1004406082405629994) (lf 59927477723179) (lf 59927477723179)) (node (lf 1826911) (lf 1098987168514752550) (lf 1826911) (lf 1826911)) (lf 3309875) (lf 981870486714056732))) (node (node (node (lf 1138699) (lf 9150422830154240180278) (lf 1138699) (lf 1138699)) (node (lf 33539064438813) (lf 122609640210514) (lf 33539064438813) (lf 33539064438813)) (lf 1958095) (lf 3219847)) (node (node (lf 1237015) (lf 9298167937122211463254) (lf 1237015) (lf 1237015)) (node (lf 8486466157489704943750) (lf 129749620293640) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389615707) (lf 963880277192015888)) (node (node (lf 1826977) (lf 860280997248581652) (lf 1826977) (lf 1826977)) (node (lf 1728661) (lf 81367618863124) (lf 1728661) (lf 1728661)) (lf 3162371) (lf 1134990677303099416)) (node (node (lf 100617462112403) (lf 1004410480989077554) (lf 100617462112403) (lf 100617462112403)) (node (lf 942183) (lf 9002920932959310135346) (lf 942183) (lf 942183)) (lf 3195205) (lf 9150566931048665137180))) (node (node (node (lf 9887580933094851559428) (lf 927843783054721082) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103916332548252) (lf 134153237332072) (lf 103916332548252) (lf 103916332548252)) (lf 16577880243) (lf 1116999922052169780)) (node (node (lf 31337759285257) (lf 122607492284424) (lf 31337759285257) (lf 31337759285257)) (node (lf 12175328519692063694914) (lf 134148204068872) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 68727329366109) (lf 1135030259721961488)) (node (node (lf 4362346521) (lf 81370236551188) (lf 4362346521) (lf 4362346521)) (node (lf 1761481) (lf 7305757411287486660628) (lf 1761481) (lf 1761481)) (lf 3244301) (lf 9298275989428408090648)) (node (node (lf 64325255864341) (lf 12818645048) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852564549) (lf 1098986069003108408) (lf 7852564549) (lf 7852564549)) (lf 3293521) (lf 900822184887795756))))) (node (node (node (node (node (lf 286725) (lf 123151745286188) (lf 286725) (lf 286725)) (node (lf 16443154611) (lf 134148203995192) (lf 16443154611) (lf 16443154611)) (node (lf 2007269) (lf 115455700910136) (lf 2007269) (lf 2007269)) (lf 3359063)) (node (node (lf 85771370446980) (lf 8043708259921224646714) (lf 85771370446980) (lf 85771370446980)) (node (lf 532543) (lf 1099008066416705644) (lf 532543) (lf 532543)) (lf 2007157) (lf 1008923977362178134)) (node (node (lf 3959660571) (lf 107764957872136) (lf 3959660571) (lf 3959660571)) (node (lf 14698537163) (lf 6936642381429482881036) (lf 14698537163) (lf 14698537163)) (lf 114852675792889672658419772) (lf 6862891440528599253016)) (node (node (lf 10805813401) (lf 1062930883168428052) (lf 10805813401) (lf 10805813401)) (node (lf 2040033) (lf 9002857866071852417044) (lf 2040033) (lf 2040033)) (lf 3195157) (lf 900805692213264412))) (node (node (node (lf 1409359877) (lf 1116991671687872558) (lf 1409359877) (lf 1409359877)) (node (lf 31339772813337) (lf 1004418178778546244) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315742795) (lf 103361073086524) (lf 7315742795) (lf 7315742795)) (lf 3195235)) (node (node (lf 5570256915) (lf 1008926169741606976) (lf 5570256915) (lf 5570256915)) (node (lf 1663171) (lf 1062930883167813640) (lf 1663171) (lf 1663171)) (lf 16712114357) (lf 927827290380009488)) (node (node (lf 33537050976269) (lf 1004384090159480844) (lf 33537050976269) (lf 33537050976269)) (node (lf 7449731147) (lf 7748434228663000907788) (lf 7449731147) (lf 7449731147)) (lf 2105595) (lf 837753097467314200)) (node (node (lf 58827026571307) (lf 122609640030246) (lf 58827026571307) (lf 58827026571307)) (node (lf 1126021967331868826) (lf 115454224302118) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3309863) (lf 7379517370382741323804))) (node (node (node (lf 4765048839) (lf 1116991671687970868) (lf 4765048839) (lf 4765048839)) (node (lf 7010609527555859234970) (lf 945866978798223434) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1639378441399468076) (lf 3482023)) (node (node (lf 10182836931263069331460) (lf 9298167929425630068808) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 127007486189767) (lf 97862709297160) (lf 127007486189767) (lf 127007486189767)) (lf 9150697582724241866934) (lf 1116991671687872528)) (node (node (lf 846763051944411276) (lf 122604942491660) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12470512453668972421186) (lf 8707709956493916209164) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 8658067553) (lf 8264961083723387158552)) (node (node (lf 1351139265865949196) (lf 945860936517435434) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1843423) (lf 882798990016839722) (lf 1843423) (lf 1843423)) (lf 3359035) (lf 7896107269240841109532))) (node (node (node (lf 9597722763) (lf 1116992771199598646) (lf 9597722763) (lf 9597722763)) (node (lf 68723839311925) (lf 1098993765584724050) (lf 68723839311925) (lf 68723839311925)) (lf 17181819116) (lf 3359103)) (node (node (lf 10268893331) (lf 14965792806) (lf 10268893331) (lf 10268893331)) (node (lf 7047028807) (lf 103361072824328) (lf 7047028807) (lf 7047028807)) (lf 16980599003) (lf 963883575726948368)) (node (node (lf 1237135) (lf 860290892853379092) (lf 1237135) (lf 1237135)) (node (lf 16443285653) (lf 6936777493816350752788) (lf 16443285653) (lf 16443285653)) (lf 3285391) (lf 7896134288639582126104)) (node (node (lf 1089971177462849682) (lf 1099000916571226162) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1990885) (lf 9003074055346641010738) (lf 1990885) (lf 1990885)) (lf 3162439) (lf 109955994992684)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981894675969933356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1098981675319574676) (lf 945860937725395004) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7047274535) (lf 129749620686904) (lf 7047274535) (lf 7047274535)) (lf 3440987)) (node (node (lf 5301723143) (lf 9298167921729048674362) (lf 5301723143) (lf 5301723143)) (node (lf 1564859) (lf 76969572139016) (lf 1564859) (lf 1564859)) (lf 13724918087124272316468) (lf 810731499300257808)) (node (node (lf 10537361547) (lf 115461539381256) (lf 10537361547) (lf 10537361547)) (node (lf 8634058124478159274122) (lf 9002677717688710758412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139105067180221) (lf 8264843990133075312664)) (node (node (lf 319523) (lf 1099000914557960212) (lf 319523) (lf 319523)) (node (lf 2039961) (lf 1098959680724238356) (lf 2039961) (lf 2039961)) (lf 3326229) (lf 1008892084880769052))) (node (node (node (lf 4630683653) (lf 102258876825646) (lf 4630683653) (lf 4630683653)) (node (lf 66524279136281) (lf 107759119622212) (lf 66524279136281) (lf 66524279136281)) (lf 7181262891) (lf 3342691)) (node (node (lf 14161207443) (lf 1135043453861691456) (lf 14161207443) (lf 14161207443)) (node (lf 1459205866317692932) (lf 3758407688) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 8121147495) (lf 1116978477548142608)) (node (node (lf 85837127663781805736280076) (lf 1004400582834143244) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1071978770998050958) (lf 9002812825677532119052) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2105535) (lf 6862999526919656341528)) (node (node (lf 90068884532266470469812234) (lf 129755190755366) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53332555816989) (lf 134148203675686) (lf 53332555816989) (lf 53332555816989)) (lf 3457325) (lf 837755296893321244))) (node (node (node (lf 108861718642823) (lf 8265069185507607035956) (lf 108861718642823) (lf 108861718642823)) (node (lf 9224227823600260169882) (lf 1062960569982378058) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16980484325) (lf 3252619)) (node (node (lf 99516339658901) (lf 8265123242996786741326) (lf 99516339658901) (lf 99516339658901)) (node (lf 127008023109831) (lf 103358120001544) (lf 127008023109831) (lf 127008023109831)) (lf 66528306077753) (lf 1008906378532012048)) (node (node (lf 221199) (lf 1062954524816015372) (lf 221199) (lf 221199)) (node (lf 14698602707) (lf 945832894541742092) (lf 14698602707) (lf 14698602707)) (lf 8657838145) (lf 9150422813661565763608)) (node (node (lf 32439150206995) (lf 93465468461098) (lf 32439150206995) (lf 32439150206995)) (node (lf 1843297) (lf 7231970447087142141994) (lf 1843297) (lf 1843297)) (lf 3408193) (lf 9298059818845317169180))) (node (node (node (lf 11476787339) (lf 9150512902146787754038) (lf 11476787339) (lf 11476787339)) (node (lf 33538661785629) (lf 129749620613212) (lf 33538661785629) (lf 33538661785629)) (lf 8255332403) (lf 83565232717840)) (node (node (lf 14429642899) (lf 105013292728328) (lf 14429642899) (lf 14429642899)) (node (lf 4899512329) (lf 107759119400968) (lf 4899512329) (lf 4899512329)) (lf 16846250203) (lf 981902372551442448)) (node (node (lf 8191210140627507527822) (lf 1004410478975811604) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12618104422856248672278) (lf 909808493555810324) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178761) (lf 8043744270026546003992)) (node (node (lf 31339638579221) (lf 122608700391480) (lf 31339638579221) (lf 31339638579221)) (node (lf 1089999768121016514) (lf 103360267518008) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3195211) (lf 1135006070465789996)))) (node (node (node (node (lf 1597573) (lf 1008919572671741996) (lf 1597573) (lf 1597573)) (node (lf 65424767508531) (lf 1062954528037240892) (lf 65424767508531) (lf 65424767508531)) (node (lf 135255904018630) (lf 882808887232200764) (lf 135255904018630) (lf 135255904018630)) (lf 3244381)) (node (node (lf 113259295359110) (lf 1008916274136809536) (lf 113259295359110) (lf 113259295359110)) (node (lf 11806492703664705601568) (lf 76972793364488) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 136905641320629) (lf 963853888912556048)) (node (node (lf 14698111123) (lf 12818645000) (lf 14698111123) (lf 14698111123)) (node (lf 15906414733) (lf 945832893064986636) (lf 15906414733) (lf 15906414733)) (lf 9445872513900345131196) (lf 819738698689380376)) (node (node (lf 1876149) (lf 122607492284454) (lf 1876149) (lf 1876149)) (node (lf 67626206978123) (lf 93462246801446) (lf 67626206978123) (lf 67626206978123)) (lf 3522841) (lf 6862999529118679597084))) (node (node (node (lf 1220741) (lf 7379517383576880857140) (lf 1220741) (lf 1220741)) (node (lf 66524816023577) (lf 1062972120760156228) (lf 66524816023577) (lf 66524816023577)) (lf 16846250155) (lf 3260777)) (node (node (lf 7748434236364146507923) (lf 9150512912042392404040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1646789) (lf 6174326792) (lf 1646789) (lf 1646789)) (lf 16712130803) (lf 109955994976272)) (node (node (lf 103914386186381) (lf 1004406080392364044) (lf 103914386186381) (lf 103914386186381)) (node (lf 6510206993) (lf 945832893065134092) (lf 6510206993) (lf 6510206993)) (lf 2056383) (lf 8264952076524132401176)) (node (node (lf 128655344099466) (lf 134155384815654) (lf 128655344099466) (lf 128655344099466)) (node (lf 1567305453124927516) (lf 1062952873400696870) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3162419) (lf 9297996768450533867548))) (node (node (node (lf 9740205143286557491204) (lf 9150593965840568942644) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35738222026781) (lf 122609640112210) (lf 35738222026781) (lf 35738222026781)) (lf 7449731119) (lf 3506553)) (node (node (lf 10537312389) (lf 9298276019115222040654) (lf 10537312389) (lf 10537312389)) (node (lf 7896134315035445444742) (lf 115454224302088) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 17249018101) (lf 123151745286160)) (node (node (lf 1319063) (lf 1099000914021089292) (lf 1319063) (lf 1319063)) (node (lf 8929206034056095482002) (lf 1062926485121990668) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2105593) (lf 981868287690801176)) (node (node (lf 92487031301390908245950482) (lf 122607492333618) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 876645) (lf 1098976173398360114) (lf 876645) (lf 876645)) (lf 3522881) (lf 9150512887853136592924))) (node (node (node (lf 1155085) (lf 9150593966940080570422) (lf 1155085) (lf 1155085)) (node (lf 103916399665309) (lf 129755190755432) (lf 103916399665309) (lf 103916399665309)) (lf 16443662547) (lf 1008913529116033048)) (node (node (lf 7896026202252887867526) (lf 14965587976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13490503876) (lf 1098993765584617480) (lf 13490503876) (lf 13490503876)) (lf 2072701) (lf 1117012562409111568)) (node (node (lf 4362346525) (lf 945860935041040404) (lf 4362346525) (lf 4362346525)) (node (lf 14430036119) (lf 1062930883168108564) (lf 14430036119) (lf 14430036119)) (lf 3293449) (lf 9298140881439586730008)) (node (node (lf 64324987412501) (lf 12818546744) (lf 64324987412501) (lf 64324987412501)) (node (lf 7047258181) (lf 107758314094648) (lf 7047258181) (lf 7047258181)) (lf 3211601) (lf 1116992771199516716)))) (node (node (node (node (lf 1597579) (lf 1135026961187029036) (lf 1597579) (lf 1597579)) (node (lf 135252682399922) (lf 909834883244310596) (lf 135252682399922) (lf 135252682399922)) (node (lf 13282196222757368004680) (lf 891816086486958140) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3408225)) (node (node (lf 1204243) (lf 1008919572671742016) (lf 1204243) (lf 1204243)) (node (lf 614467) (lf 801722100888010760) (lf 614467) (lf 614467)) (lf 16980582645) (lf 85764859985936)) (node (node (lf 1286173) (lf 134153237331976) (lf 1286173) (lf 1286173)) (node (lf 129755929673868) (lf 1098955282677284876) (lf 129755929673868) (lf 129755929673868)) (lf 1153060609204256956) (lf 1008889885857513496)) (node (node (lf 10847144912192639614982) (lf 122608163455014) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 104576584825607806998102042) (lf 103358120001574) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3490079) (lf 8264952078723155656732))) (node (node (node (lf 4764803079) (lf 9150422829054728552500) (lf 4764803079) (lf 4764803079)) (node (lf 103916399648939) (lf 108858631249990) (lf 103916399648939) (lf 103916399648939)) (lf 1639378441399517284) (lf 3195245)) (node (node (lf 10182728842672787832836) (lf 8265123239698251857992) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 47834058006599) (lf 93462246801416) (lf 47834058006599) (lf 47834058006599)) (lf 16577880247) (lf 138546786959376)) (node (node (lf 6936696433977169445004) (lf 909804096918732812) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 184723188547600) (lf 1098955282677432332) (lf 184723188547600) (lf 184723188547600)) (lf 1958111) (lf 819738699360550936)) (node (node (lf 59926403964941) (lf 882810541734133802) (lf 59926403964941) (lf 59926403964941)) (node (lf 794719) (lf 129749620686886) (lf 794719) (lf 794719)) (lf 3326259) (lf 1008892084880932892))) (node (node (node (lf 2885787659) (lf 900819985864589366) (lf 2885787659) (lf 2885787659)) (node (lf 68723570860077) (lf 1062964973599031378) (lf 68723570860077) (lf 68723570860077)) (lf 16040943823) (lf 3391869)) (node (node (lf 3691192343) (lf 9150593986731289870426) (lf 3691192343) (lf 3691192343)) (node (lf 1646665) (lf 134148203675656) (lf 1646665) (lf 1646665)) (lf 8389615675) (lf 981894675969933328)) (node (node (lf 1269911) (lf 1004396185324437524) (lf 1269911) (lf 1269911)) (node (lf 16443400389) (lf 846758097832951828) (lf 16443400389) (lf 16443400389)) (lf 3187075) (lf 7896107267041817853976)) (node (node (lf 102816485367955) (lf 1004418177570586674) (lf 102816485367955) (lf 102816485367955)) (node (lf 942187) (lf 9002956961756329164850) (lf 942187) (lf 942187)) (lf 3227973) (lf 9150593952646429409308))) (node (node (node (lf 9887652990688889487364) (lf 1008908577555349562) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 138551150198964) (lf 134148204068959) (lf 138551150198964) (lf 138551150198964)) (lf 16846315731) (lf 837769590745808950)) (node (node (lf 10330428900450345598996) (lf 12818251784) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12175256455500754599946) (lf 1099008059235991560) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 68727329366077) (lf 1135043453861691408)) (node (node (lf 6509830169) (lf 122605479362580) (lf 6509830169) (lf 6509830169)) (node (lf 2040023) (lf 7453331363877431509012) (lf 2040023) (lf 2040023)) (lf 3260685) (lf 810733698323677212)) (node (node (lf 64325524299797) (lf 14966128696) (lf 64325524299797) (lf 64325524299797)) (node (lf 16443613413) (lf 108858631045176) (lf 16443613413) (lf 16443613413)) (lf 3162451) (lf 1116994970222805036))))))
set_option maxRecDepth 524288 in
private def p17860 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2740288c7a8c7f158431f4cbb850a154c3638cb9866e2144229865e996f059c0814c2f852a30bc0804cb5986a088a659c4b501ca0dc2425c335109532c608e83a8995f042c270823c995b126428a4cab81d6088a654c85509e631d2653c549052d31ee1c2884a873b04241d884dd073931d618383a898df061c068814098d3047427983a898cb0a5c0e385af0ba531862a7829688ab115462dc4a90a2930f61448585018506260c483d2985f16542ea473f8ace1782336c3d10a16187e316861e8c5f11743a4862f065d166e2f1859a8cd7044c42a406f80de01cc197466981960082333c5650b35198604180208cbf1174233462f90aa0be426e862e8cbb151c32dc3b307a1195605a848303d104e601881388c9f0a6c62d464b87f23182323c3f918c91916014873e850f0a1c63a42b585360ad2158c29b056119060178c7a8c6706fc320462f878231ba311c29d0c65186e0178c688c23082461e41d38326074a14cc2870531072e14681ca860b0a7c18242c1853a0b0210dc28b0435067e0c7819e833b063c0ce41a1831e0682180c29f060107660c981d883ab064c0ea45d9850e30ba14ac28705290a4e143829286970a841a542c3853a0b0a1a3c2a1068d0d261508348873b0f041ce456d8bb215b2024c5d90091175e2ec85d68b9317642e445978bb2165a0a9c62302a5166631185988b97188c30845838c46160a2cac6230b29003e2e5800e8b03172c2c045798b9615e22dfc5cb0b7d159630d85648bfb186c2fe45b58c8e16d22d7c6470b5d182632a86088c5b198432f45ab8cc216aa313c6690c4d15a633485688c0f19a430345c78cd2171a2e0c6690b8118ae322864a8c33191430c46178c9e185a2fcc64f0bf117c632785f08afb193c2be45f78cba17da2cfc65b0b3d0a2632d82888bff196c2ff45258cda1492314c66b0a49189e333852487c718ac1f146258c520f8a2d0c62707c5167e31283e28b3b18bc1f1459b8c5a0f8a0a9c59f02a515b62d081528ad716740a945698b36054a024c56d0091003e2b5800e8acb15a4007455d8aca003a144c55d001d08f6144823c873f0f041cf439b87820e6a1b5c3c306d50dbe1e1836e86db0f0c1b6437187860dc217fc29f05fd0c0e14f830285fb0a7c17e434d85420d321e8c3bf07a1327e0c28c9e89cb153c2724c71890631c262ac29b18a90e8e1e483a2861f0a9c187432d879a0cb2195c3cd06550cc61e68330843f0a4410f42238522088a127c28f049d09261478248848f0a3c123435785520d5a16dc2a505b50de61e58378843b0a4410e42218522088216ec2a505b90b6615282d885ab0a9416a42d7854a0b5a3a4c45d0e910eae1e483aa874f0f241d343a587920e921d4c3c907510f4e1e383d298e702840eb8c730189164e32a85928b8b1714305c6230c15170e32a85c2994b123c15985e30c99328e2c6864c9943112422783ee85670a6c1594c9f877e153c1e84c8d830a323264ec45b08b20fba329c6550ca5326e5738a97024e2a9264cc29b005e030c63c82b28f6b1ffc3e087b504aa1e4264bc75b0e9e09543904c8d877e153c1e88c6d052d1ffe646880904ae1ffa64ac0310885092e147824a992705540af8102992305740b5810283af064c0eb4c8f830e040a646c25d04d22202645c057191318e42bbc61b0aed0936147824c990f10e403981b69077101c1038198906b0fdc20f41af8322017c0d7455f837e157a3efc6fb00f61f7a39fc2f107ee0aca357c6f70d5e0ec437f472d8e7e1cb46438835046e20ea643c22b045e211a396c73f0e721cb41168730990b00dc06d4c83805a0ad61fd82b48abf0fec214829b0322017c016855e8bc7186c2f14c81880e12b22c6c61b0b1931fe019819898fb0ffc28984ac98f70a6c0948c5518d231e62f2858f8b96163a63bc3e907d613d263ac5490529190602f864098e716142dbc65b0b6d31c605a835684330a2c10c4c6b8ae21772272c28718d50ac601482b089c7139427183ee98df04241ce4c6d8baa1886311862098d7061414c4c63851e13c422c854282930f2414784f30a85051e0a38155029111161f18c63088931a60fb80a1018915c632e857089d313a42a14c678aa61452632c4fd08891906012809b00fd158e2ef85630c821102156c29b0559318e31e865b0c49318627e849098bf0a6c15a4c5d885206fc22043d789fe0f5a09cc087026a04e40b74c5b8562111462cc5df18af193c32045a989fe12422afc1af0b52157c2ed82b48bdb17b432d85da98ab0ff401782b498a7028c0624c51854211ac051834c8b1719142c54c4f8202134c223c5950c46195a221c06b010d0f5e22383d70885313621384449897123c1ee841e98932dac1058b78987b082c1008b688b4716dc32d86488a3f30f42d1451d8a3a149c28f4c47809a0082197c3cd065d311632d85ec98870834620c4070331179e2af85e6987f179c61ec65b0c6130ee32d85a88c0717a42f745678ace180a319c40d058515862b086328b77159c2dd45e98ac217a261cc5f10c9e180261bc65b0b4503ce207841e81df03bc0798020986b03c4076802090cf03a407380208e930f24183832e852f0a1c14b473f8e92219c11a82290e7d219e3a48867044e1d6a3a4c233044a08c43a44c3388f2079a618c52f0a4e044412542af85360aba617c1850529) (ReplayFast.packedGroup 6 0x14f449c8a330806336442a820112d6282c4f68a2d09b2241c08184cf01fa325a635cc6b07ea0ff45164c6b851e0a443ad83f714fa316e23c820703c91d6e0e6875b040e28e22d4c5e318a907ae04f81ea80a700f407e8052835711ac2d4419b83e6063c14782910fe21fec0cd81ab0b3d2996267848e936710a432349af87260c0a4d5c2f31189265601f8994933b1034173841c93330154644841c932b0c9416148eb91d600a4012893891d7241c01688ea918b103420e46038c060c02375c6eb1189264642f822f113107ae051828f052209f40f5847914c9256602f8061137e1d3c50e492980520acc635805491eb00a42f285dd0af2158402b822f1069220611782370fe11fde05482888f0714bc29e84a709b11e0601f80568eff00fc07e80568eb70a3c1488a3919ae276a03fc05f00fd1d3e1478c868e7b10a42cf472b885e0c02394c3c50122054a348c691045a1a4a160c40d05811c6617682b2894309843fd427d851e0a4405ac0b5090607aa0f9c27d0e5e26444cc81f3051e14bc148853d135612844ac820d040a08244d984d9132a267426787b50476217406788810456325a250c27d0e5e26444cc81f302d20a3c0ad829101721ca43958207041626544ce823b11ea040c07e873d0e3208b41358c9709421d42395c0b9135609f43978991133205a4147852f02b614f44d984d9099e23d408180fd0e561c840d2874e8e5302e413e872f132226640b4828f02b623d408180fd0e9a1ca40d2871a8e5f0a3c668427d933207cc0b4852f02b614f43978209041625644d9827d1356136426788f5020603f43ad427d935624a40f9872f04122564015820b136608044ca899903da0fd413e472f925226640f9828f02b6058c148899d0e5e1dfc1068959027e049c3c087830f0a08b412c87b509421e4a3bfc929133a1cbc4cc828f0a5e056c0b182910a7a1dfc4ac813f024e1e043c2822d09b21ed23bfc9b312521cbc4cc81f30a5e14f44d584d9099e0a3c3da877f019e1c82397c1c103761cba3bfc2910e63202411587f68e5f26bc4c885bd851e155213ec46d014207fc0eb85bd0b6e163432480c3046e123a0ffc22d045607d60618ca3091d07ce0fa895903fe26740f98169051e056c47a8103133203f4398872f04aa1c520ffc1f503fe0a3c0ad816319a609f429b852f18b631fa0f9c28f052207ca0ffc959051e0a443cb899d0efe07ce0ff81f31366265466bc47903c91dfe66c892912b21e5c4ce812702b6058c09f877f0f311e5e66c828f02b6058c13e477f99b20a3c0ad8163133a335c09f879704aa1dfa66cc40318fd335e147825704d21fa20facc4105220a3c2848995006e14dc297819907ca100c0d989af132207d4420c51504fd07d621e89b30a6e0a3c297899d0a2e07d427f823b1081335602f8080988300dc620427d828209f2669c28f04fd334603581b0906f0b8c20688348e6720dc399822b108517162e28370999f099c1434ccd8b821732240c48106720ccc37344818de20cd4465447d890211f265cc4b101c20dc2282ccb90a09332e01e802900ae31ac1574c4782de02bc6234cc9896203840bf80ff0b22181c1b882bd05ed03a62a380e8998f0adc1b4421b896a039410d4cc581c212c41b74cc3986a00840ee822099830d6c1bc4cbf845e037c259821a997b0eb41d9878c910f137c26e8886996303d41bc4caf875a1c4a630c17f020102ce25884d0815f02cc057816e9687036409f48b782fa099c2a482310529216e088824c8def234419b86f6821b1df41d6877481af035c086802090af09540d28cae90ab0814653485180d6212e21a81b4908f061463047ed88a6119a3a4c6eb0df6234c19a88c48dd71d2437583330dc51d2619c8337116d1b1e33e811d19620932330c5670699187e01e819e821b043406581408a1302ac0f140e987a2187c28440e782be03a40738c6f01ae198233ec30d02360ea2335c3070a4e14ac1d4866982c20cba333c03d081e199a317c07f047b16042f2410b8ac21772042c84b10b602143f6826b108d021611e883f10ae1b1c042862f10b50216363808502b21d244234085847a20fc42b86c7066e2144085867d0cd6021404188470cd21d2611e883f10ae060c63085d50c420cdc428874910aa0eb464f466982c2025433481428cd708f441f8857021619ac5a1809b15c932e630f83d0847b08f4425c10b0f43154c229851b0a66119a317c553197108f642d86c7197a215c3d0884702ee08f42ea85cb0ab60f4c0ac8cbf0c5e212a65fc3b110aa1d24425c3851096214265ec7a1108e05dc11e85d50c420ecc64f4cb1836a06c421c8cb09977100c0cc4ca9852e04bc2cc85d4821f04340878020897b12f42a1447d88fa150a0e5c4570395329e01b819898f711b42cf466b82160eb43358144847b09b46534107820e137c11e4c758ab60f4a2aac4350365042e2aa810b10ae20fe2ad818882171b1c1288183066e21444238c610b9a171c41f810b10b520fe2aa84f704fe0444654884704a20eb46464827852e1ce628584e18c5a173a085c5550fda09e441f82510e722154270810b104e069411e473989ce044c63a40d7810a035c0a045558f42211c0bb82850d8e1fb403d88271976215c2aa825108a60f4c0ab818b0e720a4c39684670a72088a39cc7390112211c0bb85d50b06)) (q (ReplayFast.packedGroup 6 0x253418a877a835f265408689451306252453d8a6d0cee274429a83c702ca0f2406980d1035e28541268503025a07fc3d182530f8506be06880d3037e10a445e8a810c8e18f461d81af04720a0a33bc9451306252429a852d0ced26561e483cd00e610e4187498b88f207a24a4c3c9079a10cc188830f146229b402e8073005a27444a482af0bca16044c28081025a25724c2c1bb12bb254c50a4949862225245184945814600ac4a28a7b062228c45368129017e162c2f082af12930b7c170869d1481251621e877b8a7e14b4233408f8032021a046c08d011e0a22270c4e10a0d1dde2038c7e8e770f2c1e489768d3b0f2c1e483cd05aa0b5c1f48019061d19de45e85148ceb0d8c518427b80260c3a0e5cca3092104360e585350a5a043413cc4530a290436296853b039613645408a6d078e0f2413c827b021a19d41d684890e6919d64ff816b0a761cec11482230e9509ee3bd873709121de213cca6d078e0f2422a852d0a76072c26c89ff02d60f2c13c827b0cee1de406c8391198e1d64638822d04421d1a13dc3cd075a1db419b869c84f329b41e383c908aa14b429d81cb09b227fc0b583cb0cea1dd406c8391198e1d5c638822d04421d120e5ca6d078e0f2413c81cb04f61c0e2558455929211543b983b30eed11561d783b10ef509ee13c81cb13fe29b40ae816504f603640a1427b82d614ec1e4827b0406088422a87450eae08b4253877488ab0f1c1e484550eb21d1c11684a70ef111561d6875d0e9608b4253810c839729b429a852d078e05740b283c90e6e1cd41d683af0e761c0c22a8365039509e6536827912ba07b4203894503da31024aec1ed078e0f244a4840718fe25340948ca7130509e6536827912b926061b2898292bb27fc0f6816b0a76101c63f894d1882260c094849f0e2208a4111870484f307b429a852d02ba059413c814519b2146a13cc27903da27fc0b5853b093e12a424c872d128a088406581e8928b05740b281cb98fe0502048c091039522f601b8c428ee3033c653469798f202fa240c481071a1a5a240c3c7079a0f2c24086dd117a0cdc458469787960f1c3b883cd0ece0cdc34b48ed830a09ac26f48278c5618da0fcc94d104e0fdc4ae893711da249c01782b30bca163c4a28947025603140fc8932928b0f2c1e4809f014602844a2892f09060d5a4abc0ab190923b64b1894d12ba24dc29a852d02ba059429d88ed005e249c10682051266255c26c824b099e2d0c3da48ed83da25344ae8937104e0fdc49982b30bca17742c7856111da133c4ab820d040e249c49780a1018a04ac4a34977855231c24aec95d104e0fdc15985db0bca17742db858f0ac223b44bb8927126613242678957041631f4234847708f2251449780a303de075c11780c292ef209c4ae83f7056617742b088ed06ca255c267893292cf332c49549638806329a4aec02f124e254e201894f8412329a476c3f71256103c20f882785e223b214cc4b101c2153411b82990ba2164c304865302020dc417584d28e9b09b4130874c89bf152426e882688df11bc26f81d892931c34657870e89d3154c274494182161072492c061135d247e03080a302520e4c0628585188a17fc181891787be0d32487c53908cd139e27383a2833b103c01e819c91f301842138300911b10341758994835f10a40df81ae9063103c30f482d85e610723adc6050b1e030a2dfc177195116a605484710699167612c87ea84fb175c32c41ff911a223c1d787b683d707642df859c83cb153426886590bae0a620f1c54d053101061368800801f063c0318041001d06b61c9834c83570f740eb419b851e0a440cd81e303ca00541f38198833706b42848c6b04fa07b410081eb033627b44b189f30b5227a20cdc1eb040207b40d687ff0a1231ac13e81f3031e066c49c8a2314161cbc150846b035626fc32484290b3e103c516419b83da07cc0c7829b033625dc492896708d61cbc27f895d092210a4324859f081e26020cdc29b0a5e10f429b851703da0a4429e802f0eb6296423580a3105a1cbc26c89cd142606f427f81ab03fe1924412819b045a1fe2416c9350b5316a40d541ff852220c40ff882c8eb714bc21e85370a2e07b429e84cf09b21d6c2358941141e1cbc27f89c7037a20923adc48f0b5316a432641eb83da1ffc2848c6b0eb6262c50281eb11f229f20d6c7ff0a1231ac0d6875b1316254c5418a7d03d633640f68a0511f3247c477c2ed01fa32623ffc28f0522316a0d6c50918d609f4147852f0a7a121c51981ad130a253c52f802f014611ac50081fd11de080450b84d90ffe29da477c28f052207941f38c7e835b142463581ad11de24c2284c28f0522081428448ef91de08043cb48ef82b6058c49a813f090e0a3c297853d129216f626c84cf0f6906b62de840304fa336442a81ed040206b44ae89c7137200bc05188ef018603f447c48ef8b16178462a41ad91de258c4f9802f08d6028c14d81f3031e27f447f840f0c8a00f42ed8c370512167c0d6819c91df33640f688ef12ce283c0518a131206243c1788c988fff133c3ff848f19460312477ccd903da121c0b4852f02b614f426c810311de29644c08917014603f41778c9891df0a3c2678c97121e25dc477846b00520bc4652490f899e00bc07e890f08d60bb46524a33890e05a4147852f02b6) (ReplayFast.packedGroup 6 0x4b4040802d0391008e1b2897f12ea041c4c4829f0006008c2ed81ff041625fc03b815d02ca0504083898900060a7c0ff8513050907fe1ff89690376257c13d8199007223c4322896e80470ffc61b81ff12d206ec4af827b0332008c01c896511e2256c4b782f1007a103c0cf83f711ea317a13dc4350a6a0594103823f849606ca0ffc5ff00ee05740b2814112ea25fc0e5820312c20c6c1af897b03f70e4c2d441cb8a2617fc622828306b625ec1c989250b5210bc4b0823f12bd041e00183cb07920fcc0e5897b06be11dc4b78357005a317c00a85df18ae041c4b481d9880e06820e5c427053e249462285db190607261b0896e8343082c0cc410d899220d2083c50303823132021c393064a0d341ef82fc8007010c1b289830006246c07e89fe808f011c20882c281a711ac0e58c52808714fc29680431462034c18b846681a7010c518891b14da25341e3815d02ca0f341b18983028204a404d86a70d5a0ccc15b86a4814b159c2ae408b8be223e2021c9ff1502010c017898306ba2974235802d129a00141fe800301f214b41e383cb0a7613641c882df14da0ab42ed85e10bfe18ac1a68393149a0c5453d84fd092208d4245404381a6010c05c834305560da2031c1bf19a9010e54080d308d6022c1fe8c5f0bc218ac2f285811306010c0838490808704344c18a8101a611ac04583fd18be178430c85db0bfe30dc155829b000603e447485350a5a0f1c1e583bd07920f340f68235091229b41c98395149a26544e880a50776047c0b980430696237404f8515089a09ec06d404383220384258834501fe1644303856906e2018c0218288814b132400180f9078e0f2c1c88cc90006152c0bf88e9077a0d2c00580a501fe16442ca85690cae134c25784b3135a07240d0410d93062a04069846b01160ff462f85e10c5617942c0848b020f29b41e483cd07260ec427e8a4d14f6265418a8433061e27444a6805d130a0202069c08b15020ff462f85e10c56176c2db85e5000623a41e583bd079229741548c7113c618f4007c46d0b1e0ff414d81f70c360284248848f02e6042423781d903ae0ec41cd826101be183c30985c30b9215b465f800f020d022e54083fd18be178431585e50b1e176c2db829b000623a41e583c9011629741548c7113c6064c2368a6d06ba260c0fb861b0142123c0b9812103ae029c1d98490814f0f1c1e583bd07920f3446c88cf01ca331404686090ad5022e536800315020ff462f85e10c5611ac2ed85ff068e0d34051810d14f60ff462f85db0bfe11ac1a680a313061784315808b092214044ae408b92360ff462f85db0bfe11ac1a680a31306029c04f800d00060d1c07085e10c3217942c088e9078e0ef41e483cd03f6034c2808489142a07fc1c588df11a205fc1d980ff0fba164409e8569129a022c03e41ff83da260c00180f9078e0f2c1e483cd03fe0edc45f811f05ca036c520801105ad07fe0bf80ff0b26174445b82ef1129034e30c862b07fa0aac07c83c707960ed4069848a835f13241c8410d87fa0aac07c85350a5a0f1c1e583c9087a13f428a88e10922122c11a80d3899233241c84003835e29340698427021a28c453682bf14ba0e4c00181ff150211ac1a6800d000a0c0c2f682b48007109c30085670be217841818003056907fe4c0810d146229b415f8a5d035e29341c980d3084e00bc05182b50bb6179462285ff0b1e24941a680c3129a11ac0f681fe857f29b4069810d14620f2c1e482a918e2278c1ae8983005e028415a85e50b1e02fc061812903da07dc4a681ff8eee2a02086c36115020d6452e846b035e29341b1810d14da260c2f9839301461982086c35914ba0d8454081af149a034c21e810d0a6a14b41e383c9071a29b428a839309fa07fc461833311c107fe213839305f9034e06981ff06c228c20ffc0d303fe253453d81af149a0d6c1b28a5d130629b4051802f07260afc62f83d9069a181466c858f03da030a15fc0d306b629740d78a4d14da0e4c1b28983005e028c086838f14f6176c2f285ff0b1e0d3406180bf08d207b40958c7d1429034e0ff894d14f6043418b82bf01a6336215fca3115020f2c1e4898306d200bc62a82a918e217944f1858f014207dc06141ff83fe0afc1ad8a5c857f0d841b28a6d035e29341c9810d00ee05946378a31005a018414f848107960f241e689830252028c1c686790fa602fc3e48585057e0a24520803b05ad190604d83250dd107fe0ff8a6c83f707ec4ae41ff94f607fc015802d0cea260a0ffca8103fe0d8c320835d14b919065408a3107fa317c2f285790bb617fc62281af149a0184086848108d60e4c17f834d0b52027c4f180d3071a246c3208a41057e1e02320c16b079614ec1e682d504460fac0f341ff93061904518840103fd1906094864118aa278c2f2873b0b1e2974323c0a3017d07fe4c181af149a00e40cc81ed123e0d6452e41af835e29740ff863d86ba260a2bfc1bf136507fe0ff894d07960f2415381af14ba31c44f183cd0afe29ec2198311061e28c4536801d0c820d5c23b8a808aff07fc4a6802b132a274402f83cb07920a9c0d78a5d18e2278c05081bf14da04a4040857f0b1602fa0ffc3cb07920a9c0d78a5d18e2278c05083cd062a01b453d8313061e28c41f283fb005e317c2f2858f018607b463f41af835e))) (q (q (ReplayFast.packedGroup 6 0x266a053c29b0c8a176c2ff85b705e207dc4778c9901f60642007c61b194a326424881d70242048c00783b3014d06a60928c99017e07b40d3c12918fe24aa086c8f705e20264086419188e2075c1a5821b096a1712092c0a3014204944d38483132d04961e583c9013e028c1ab89a6820f0f2c1e4846b08da269c63889968133103c47b8007081e266c0c889b7024a07fc1788029013207b41ea80fd080e0d6c1598107134e1794051858f017e04a463f8966824b103c4cd8125032302640fe8006824b0d844db40e38ae2161a055cc57087d0266207899b01321cec47b8007004e269c05180aa8133103c206899b01020b9404c89a2815703f420783d507ba23bc06181ff0b1a0d843268a65136d026620783d508160f2c1e682d5132e23dc16f82f5014203f464c81fe810302e4003407f80d606d2022c3c9079a01b41874037891e209c20d402383220fcc39e40078ef6008c003892719b20c544ba8851006e01144c780030a6a14b40ae81650a7608040a18969049a16f44b240458006263c1fa895f085e064414f82e512c211b42d0856112ca133c20d40378046249c18a897510a2257c2178191053e33640f6803300060b9441d820b12c225a411d835b12f60c5c01b83f712dd00de054847103d5001e29a816512a6001c21a81c9047d001e003836300fd001e4a9800305360fdc17681f9006e336418a8007000a00a40f6820d040a011452589cb020e284453a89e1085e11b411d81ea808b0fdc040835d024a0ab42ed85ff008a133c23581ad13e1020649183f7055a17842ee862b0ac2312a03fc95302ca14d412680030a5a14ec4e18a2b127a283466c820d040a28f426c851913ba27bc280823b099e224201bc95300060dac17681f90bb617842ee8cd9062a17fc315856103da08341028037020e27ec53a84cf106900de1fb803706ba011409284cf08d6124428089ea808b294c53481fb13cd00de1fb883507ba103c65289b68047000c1e483cd0046265401b843306220c3c009805d008a072c03f89cb1386254c1b589bd0bca04b42c0808100fa026c17d407f80fe0f241e68433061e004c188800301320dac2ee856105da0fdc62189010846133c49140999456254c50681bb025a33542c085e500060afc071407f862201dc001815d02ca01fc2c085e506d628ac4a9809b141a05140dd812d0d3d01fe04d83c9079a10cc187805d002601fc03e81bb023e000c29a852d0a760f244a98c431432284428c84d913d6133c35740458a6a0594172895f12de100c176829b07ee00b415985db0bca1604478809b00fe01f41ca8199013208040d381a9049e1b0201bc0ab004626544af8037000625fc03b815d02ca050421481bf05ca0fcc1b3898f06b60d844bd896f005a01141f0855f0c9e11c411c84f70a0625844b4820705050d9e21481bf03220d9c27e896f06b225ec150839a8157008c0558036856b042c41a40ab86c6000c1f98995072e02ac4e589c305360d744e48c830bc21774315856107b211ac15a43d9932a000c2088835106e0b7c34e89c4856b13f424540ab86c6000c1ae83d9056a000c1b1835d07b210441f983e108d20d9453484710abe279c11c80ab040a07a2208c003081e0d944db43e1853610a40c883e087b310a40c883f307b20a6c1b3810714ae11ac1f0c59b19050f6621481bf03220fcc51381ff07b228aa1cbc36300060fcc4ca835d06ca0e5c4e18a2703fe28ac51e8191037e10a41ecc2a109fa0e6e2358444872f26541cd839713aa133c4dd439b85be0b8c178869d12190e5e21481bf005a0fcc2b182b286cf0a6c2bf8c59190500de0018989006e0fdc1fa8367146d00de01b8025123900de001802313120e5c1ec82b3146e0d9c1cb839b0c6e18ac204835d14c600dc235819903da0f8424743d993120e5c2ee856107b20e6e1cd841f1406133c1b3c367150d0f862678a0287b301dc190439b881e26c21cbc2df0d3a29141718363146d0e564bf812d12d1011e192804686e30bc4158436b87ee1c621a2c2f111e90bee48281bb11f50afe1fb83f5056b22f451e41cb805a0094485412594d2133c4fa40e3800614b429d8719117a28f426c89ef1216133c04d86bc813308041058961131e064c63d404585e223c2011c077000605740b283bd0046072c4bf897511ca05044c7829f00c20fd4092896f005a317c2ed85e50bba30dc62285790b021584172804506060f84215842d12b623c401e82f101320a2441a8057033e038c26584cf099a0ad407f404585ca0fd40168c5f0bc218ac2ed85e7053e23941e583bd07920e4c1cb897b055231c44b0819308da0afc26584cd0b3e10ac17d86290c160d141b5836f05c601141614345878e0f2c1e688cb075e1f42172c40f12b50afe236848f03e22592092c00306b225ec1c983c9057e23c41798124857f0f241e682f512e21904478412581361b7a04cc02d024a026403e42b58b2e149213dc3f705e2107a0ffc40f1341029614f81fb015202920e5c36300ee0c6a0e4c40310a9041e20789a8804701dc001815d02ca0d944bf8975028201840838989004607240ff835f12de0fdc0168c5f0bb617942c08081025a072c4b441ff92fe01dc0ae8165028225ec1c983c707921e3440e812d197a25a4289881e839307242ff820712c207ec1ad897a839301842bd820b12d2) (ReplayFast.packedGroup 6 0x17442ea85cd0c120b94313839906dd000602d800100b118ce10587768c5309dc42d461388660c3a307c4150a85182e305884304d62132305c26304e2226a2cec7e90b3a1fba2cbc49f09b1031e299852708cd0306255851c800b031c00280c084c31eec43e8261114512be2cb84ae80a7009c02944e98a9613a22b4c17b0ad111be103846e898b08144ab40f5898a03d2302c2a5188d17b61bc839087a3152c1e845d9887e172662c82ac8b8b0d64242429982fa0a622dec0650e5516a6235846d158916862d08ae705da2b822d0c2f305de30622cfc22d0e85145625585148b37167c3dc880304ba21ea241c59b090510ae215871a8b3f167c13482570ff9167e3c382550f6116560ca802089ef08bc43042438856090c390440d881a0e42254c4f70b29120e254848289ef08dc27b4591834a0242092c1250b2208dc3a3459b895205f40bb870e8b2f165c12c826d0f65165e44782570fc10d461a883908b2b1eac11587108b23049443b458182be059c03a88668aff0cdc449457b8db609cc362456d81b2051a2b5c3af0df1144e2a2865a89d3153427441918322144c64e456982fa05cc3514563875a1ef2259c13b031909f6259822d04f9157e2af8691046e08bc365455f8db21a6c11586d08abb1574133826d0d41157635882650d9114fe19a87ba8a5705541e9451f86661bb20fdc1fb0dad144e299852b195913de384822d0e0913a62a288ac896b153414a44af8f7e21fc13088ac895b104c16e40bb81761e9213ec54d04f912a60c2817902fe1c22248c2e31985123e3e183af1151122e07080df10d5120e3ac81730f7d12061fb892888df11e4640446980d2019c0b744618402093a22fc0330885113619c8410888f08c4042439584920e5412542798a6614ac13c4445822209dc0ed824a839311840e441e183c2092a216c2730f0910ae4408730812f025c0b744118d720ccc35b4233882208dc119871488231c6c11a87ea881b0d641bc43ed84da1e3a0c8c4a903210f8600e801b012d0afe295853909b1096e1d9826d057d052e01f825b118904ce28184ff18190406080844709a103d607a8222826304c40a581328217042c15643dd89b20e421ecc17d185d036e03480da823b0474127419d881e06741dec51f08390e9e2a6817d074d09f614a827d09a50ee62b78054811f004404740db826e021a018c03101b50e9e65f8ccd0529090e1168716836f090c0db42bf993e31b415f425b9912015206dc13d01b60074043425384b6099c129880084b71fec12d880a873725041594397814201121cac071036902960c980a486e30fd4532436b87e620b21b3c4f30d8d039e0ab80e686970a3c274431f805a317a17dc3f313390b96146872885c703c411141eb898a07aa15fc54f0bb1003e00789ac855309fc14ec2850222093a14dc3f706e10a0e1858093065908662598218847f0d3c0894239847222fc36f83371165044e08983a6847308e419c8335119d08e637a83330dd1086e02682d68407057c0ab814083ff012c0b741fb913e0cd444b41f983f607fc0fc82e715dd07fe0ff81fb85de07ea0ffc1f915d907ee17982e9185507e617682e115e107ae1ad8cb083d305dc0c0817d0d15072e30b86008393117c1f741af860e06b633583d302aa05641d48533065d064629585330a290496116822b0ef102ce2a580b280c7175c272404588da075a021c0a30142277a011c3cb079211dc1ab400f800e26a40c8800f01720da4053819113420b8c08683f70566176c2ff8c45001e269c092802300862692011c00f134e06444d0810d014e0b8c1fb82b30bb631142ff85e50b1e160403185df18ae17742b0829d0132265418a8045132626c421283e507da008c21f8471083213dc28189970992267c10184ac80c704941e483cd125604a406281ed00c60ffc0d489a508660c3c009819883530e4c48b892480c724ac4d8831f132a018c4c94191801e269c1b089a90172029c1738191134a14fc296831108cd069e15b87c483230f241e683250726331c459400f801e0d644d0400f83220b7c053829d07ee043415985e10c5617942c785db0b6e0f2c1e482a918e2265c0c98343024a239c1de835b135226dc0fb846d001d0646053835913420fdc08682e306b226841e583c9055231c44cb8125078e0d6c4db81f708da326465280f9035d048e00e8015010d04360178006820f009c3bf40a7814e0fd44db83f706c22682053c8f7000e07240538359134e0a8c09189b7020e23dc00380270072102409289a313520bd4086869d0b0a26942ff81ac82470d84053410d824a030c07dc1ed0331029e05389a706b6048a053c9a111ee001c092810d132e03ec05389b681f7101c4d0829b11ee19142ed8099021a265c0c984710b3e10941e685e50b02163c2ff85b705e2001c0928027079226a40d481fb01fa03ec4d28191061e011405d805d1256026c03e410d93420a6c47b86450bba15842f086190bca16040918407040e11e40d3810d135212b427b83b9072626944ca8993039631fc289892b0c6626c20e5c9950a6a14b40b283c9079a146c126843303d2007418741a791ee001c4d082f1053619142f2858f034e101c01380bb035226a20d3c407024a009c06281a71351048e4db88f7000e048c0e4c0fd1335048e4d088f705e2001c0928c9903fa)) (q (ReplayFast.packedGroup 6 0xf041df84d711bd04060808237045a1d12080c757045e218a028c1ad060a01440c583bf078206e416288bf06c2195a028c3c1077e062c0dc8305035a121c291814d02a214840f5887300a2126c24a837d0702214c46f88bf0ee608a41b082c1020101460c5830503720f041df81cb00a21a240d681c90662059c18483ef098233020e5c1ad07820efc20282b9068d01460c583bf078206e43448305035a0b8402881cb065611dc0e44051831606e41e083bf060a06b42438523029a054429082c5117e0b3c24d84950702214c46f8773046a040402886f4859f062c0dc82e1077e0f0434481c9059d0b860d6840507fe0c62167c3bf0372062c1e08305059e1a240d682e107de112c32f41b9860a0c1c1a781b8860b062c1e183bf078223640d7c1ad060e0d6c0dc418b86f60f4c0c581ad090e148c1e0814d02a214841e181af0dde22943b78675070e014446d823702010bfe1e083c3114a08dc3b742978cca175c14b42e187fe119a160c2ef05d2286a15cc2e105da0b9c50d42958e720a520e5c32b065a14e40b3837883730e8c1d285330cd106b60d681cb078a0f0c1df81b905720b0446588d5069e139a160c2ff057306b416083c107860efc46c837d060906e60d682c107820efc0dc837d05720c1645f838106fe1dcc46f83bf07821bd4028830485730ae40e581ad03720d241e283bf05fe1a141bf834f11a6122442783a50746057c08d81170a620fc41bc82d30b290bfe0e581b905fe0cbc195816106e60e9217fc1cb037214cc1a783a2837306b40e582c105720d241e283c107860efc34388d9119606e417f853303920d4c19e83ab02c20cb217fc3c3077e06b40dc82df078a232c1e088d90d0e072c16082b906920cbc195816105ea0b1c19e867906a60ea421883ee83730f0c1df81ad03960f1446588330782236416082b905fe0cbc1958093012a0b6c1f48c69111206e435389ce85ff0f0c1df83c511960f0446c86870a6607241a983a2835b0e1c1c2837b076a072c0d6837b05820f141e188b1119a22741c48767046e0bfc02886e687e313ac27783ee863f117419741cb878a0f0c1df831f060e0fc446581cb070e23320e5c2c114d60c7c18383c307e20f141df88cb113a072c335838914b61d9c1ac8237145e0bbc17f43f1863e0b0453582c1069e072c52d431f876a0dec1e083bf076a0c7c1a3c37d117d0c7e1608a6b076a072c52d837306b20b8651f82e1145d072e160834903960d1c53c856706220c542f08a2f12960ff418f43b585820f041e183bf11b222942ad86ef07a6062c3b783b5070e236a1dac2370cea014417f433d85be0bd448c8a2f14b600a41fe8660860b0bfc11b88a685ff148c0a681510a42313a17ec20103310b0617e834905820d8c1ac897d14aa11ac1a385ff0c920dc44fc42c185820d241e283bf05fe0bcc1da42ff86920b040e5869c85fb0d242fa8a290c9e0d2432d82c186920bfc17e83f5146a0bb415685db0bce17fc16083470d150bf617f85fb0c9e0bfc19e85fb062a0d2417e8a1f078a0efc03f89c1060a0fc42f742fd94520c5450f83c507820efc212843105fa17cc2f785670c3217a41a383b70582289408f8a1b06e6188a2fac3f5078a0efc17685f48c4719d433e86018066021a160c2e705810cf619e85fb85da0f141df834907ea17d615685dd07e317dc19d433d86920bfc1e083bf127628a4484833d0bea17ec2ff8619068e0edc33b8a2485ff0fc418b831105fe0d2219ec3c5077e0cf217fc3c1077e0d8c1ac82ff0c020d1c4a18a55148e25e431181290be618641db42ff878a0f042f88641127e0bfc182805d109624b2320c6170be20f041df8623149219044b943f186920f041df83f112a229bc1b18359130e29840948645068d0cf6179833c87e30d2435785f30ace0fc2357c313149e0c144e983c507820bf4212807e8d4f069440c433d81360cf2350c4630a850c161e283c100ca10bc182437183fa0dc234ec35912211a462ab846687e30d1c1ac8a6085730ae41f843d783820f5a1f8c3f10692195c514865b080628d233bc12906ba25b232dc3c5077e0ed619d85fb0c320ed21f8c65707e2196c33b468b94c2290c1b986750cf30c64183866a8cef0f141df833a8ceb0f041e183bf11760e1446c466b878a0f0c1df88b1070a232a311c3c50782188a330c2b30e7e0d1a32dc4730559195e32b82ef05da246232bca2f0c9f0bcc484434788d60f041e1834683970f041e1846b076a072c1a343b587820efc27e83b48c4f026c27243498c4e0d2451d463d80ce01b419742c1878a0f0c160462380c20bfa1a4c623131a193c4aa863d150a0f141e0831306b22944533842705fa30e41a4464f8c4626341e083bf06b229cc5338129069219160e583b68c8304a41db434987820f0c05183488c7b0f141e083bf062e25541888a7314a204a403083b705fe311430a46238c46189e4908a7f140e0a6c1a289b48c470d8c51d45f9881e0bcc418822f083d177e23881d68607109c18144e5804a01521a2c40f007a176c1a28c370c3d134e01c8409033101be22e806f109511fe14884bb0a8511ee09480d288eb11fc23d854288e717e42ef445788ea11cc2a14399830209ac14b436f8ba2182465c8337118a30fc31142e5897212dc1f7428d8962134a02dc23709c9016622b828d0782) (ReplayFast.packedGroup 6 0x29e0138057020e029a268c0b90a690cf60ae816b0206144c4fa84d106c2289a114c15d02d602e408183c702ca14ec1e483430a2608a429a833d08aa050431981428453003c16f82b70452332c4f74229817205740b581030686144c007803d004e0b7c02b856f031e028c1508289056e08a41c98523132a13444e1805f0a4224f229ac15d02d6040c1e383cb0721148e4f884d106c22882114c53b02d6088c0ae80b902060f1c0b283c90e8a14840a084550e1a127c25581290eea1cd411489328a43101c1e3815d02ca0f24019863302861c0c0cc45138a5a0f1c1e5853b09b2331c1c841a9988a17fc0d441ff83fe0ecc1d6879c855f04ac15741a187920f3431981a0893314d429683c70792047c09484550932144c28d8cd9126d144e3198c7d0641075610981d48a13089c432430391e2191c48942af805e031463c82ae835b0cd43ea400d860600340d644ef803a0d5a0d0c1cf0642004c0d044eb8d621aac1d686ac89cf101c23c81e7002a0662271c3f7005e317a26bc8fd05362772268c003069e003a053c03d014d09663a6870704b21c2225ec4650d411296225845107dd0536105814c892f129424b83ee88470adc46341f583fa03f40fa41ff8f3e0ec4429404d809a07fa210c187192604fa209c09500410f5621183d508410c16209860e802f005c182418b802e062a1f8c01707e1043e00b810e85cb005c17244b5802e32d2251c0170b01127600b85948323005c0c84491802e124206bc01701ad039e00b80e6892b005c6504493802e3272244c01709c5120600b8c3488ef005c43340ef802e03ba010c01700410fbe00b83ee887310e418d4473805a0aba14bc095052d03860c280e0834b03b40d2444d85be11321d3c22b074d030622980c0888b17c42de443986b20e8a1ccc549073110ae2a987ec880b03640a043ff84262cb21fec1790a250f161258247086e01fa1e1c4d509ae150a1e0c8c70f960ec445f42b3805e0aca1dac4b9082d0ace34b82b2875716a4566847115ed0dfe0bc817702ea1b5a151c3fd0565007e2ab84d8802f0a8c1bf8673002e007c34142a58976088a151c2a3054a0bda00fc339066e007a1bfc2a3054a07e211ec26d04790dbe25d821e86ab044412343538b4a16ec0ea424383b6087c10e853104850d3e1a2829a803f007c34042a7841622f40a3401f854a0a9c1a44017907e007c1518017054e021c18d434d82be055c0a1434988ba0caa1a3c82504b61e4219fc473067d0cf62a88596812f11a404b432d84d21ac2182c493093a0fba17fc02d05650b861fe83f718210b4601682cf87ee103c1cd41af88da07c40d742b585e20ad414d42c189e2093a15cc073087206d214bc45d05a20cc2146c3cb097907d623580a303e9045e08b8355074906861ff81a08487057c125423d8a9204241d885be847716ac2d941e189da07820eec3f705e224a20eac0a90bbd074e5ab84cf16b5074611e807c839f0c6c30983208397090c21541a583ba08720cdc1f30336276c516890713da103c01e8213033e16942dd81cb034a074c0ea80a108da25ac45e8a38834b06944f6819b13b607b40f887771471072e0d2872f137e07cc516840f0336276c4f68213120e00f40cf85a50b76073c11d8a0b0c6628e40f88044834b07cc516840f0336276c4f68213120e00f40cf85a70396063c148893911d6256414681cf0aca0a7c33d8a1d034a1d3c4df41cf83e628b40cd89db13da241c0e781d1014225ac45e8a39099e0fd417981ae851b24e44ac88eb03e628b4207819b13b627b41098907007a067c2d3818f051e14bc148853d0cfe1594050896b117a28e426c84cf10b9066e0cd89ec839707cc29b828f0a5e0a444f681cb0336276c109882b0fca0954505828d12a6082445e8840851b241c4f6816902b60a444b5810301fa1c920cdc1f3051e0a4405a819b0ffe14245118959147225ac15080a3005607f448381eb831e00f407e8c3c839727b40f98169051e056c1488829105e084c11589db0e4e142408141b9881e1072070c17d03021a62059c3390ba2194c3048593046e152c65c80e1051a02cc63083f5007e0dba0d7c40f0426107c3188c370b6e067c00581d680f32454001807914560a6c2ee85610bca15e42ed8c3707ee001c01381b9039626ac02b80a70bf227ea03cc079000e009c0dc81af000602640e58313149626a44fd829f031e03f402b856f0af20a2431d806506d6272c4288a7080f3001c01381b9035e02040e58947013607ac26981ed00aa27ec648856f0aea03f4337868d0b1619c403c80bc83d7251c04d81b90006072c2408a2a80f301e414441cb80060bcc48a41c98c5e0ac20dcc03d135106be05180a113c21cec52b41ad88d60d320c5c4a3092a0fba028c18b00a206b41e283c306f60e141b086571161062e02883c5077e0f0c465837d077e0f1402888b50cae0d840d64151852e141a0a6c207049501460d7818b00a205341bd838905fd05361df83c1031601441e188d907021dcc11780f510e501460dc805107820efc0a6855311c105360c581cb0cb2175c32885c10372014429383c1029a05441df88a7039212d20e5c1ad090e148c29084d08393333c128826d04b2214c3ed888b186211140e6821910e506e62ad8050831701440c583c107860efc46c855911b5062e1bd8051035a)))) (q (q (q (ReplayFast.packedGroup 6 0x168e2d1871a8b4f1e4413688248083095c02043ed87da208a06ac78b04da206a064c0c901aa00822d2c2e715e5168e391826d0e01165e40a826d0f0d165613382650f25163e15f84668317116c0c5427984f210aa2c0c3fb0b9211020d0c10f0341125e22c845b092e0afa240c81510061e1c11e880e87830fd41cb42af95c22fa407e8b7a83c30f040f087cf075e230a0e8c163055d01d60af8075090100b601681d108e515fe131879904d61e8a224c44f0892119417284110a1a0572110c2910902008404080b10441159e2a3866c83cf079c154454187020b5a277c4ef06d101be037884b00320b72085c3f70215130626084168a1f0a4423284630892143a1dec52f0a82119a177c40f077a20c2176c2ed05e60bbc5fc45658a52243a176cad105da2b6a1f4c3e905b9158e0df8bd28ac309ac632451f8402147a2acc3c7022209c20d0c1a10501106659081bd1661042e085841883eb009c0fa4047885e011a2a1c3fb09fa1762023c065064a180c023425d84ba150c3d7825f0f850f0e00183c3010115462a881c103762f2a2a8cbf3037e2f122a1c25504d61eda29dc2590e250976134827504ba220a138c2711136097c43d45178aa6145a138c26b04aa2212137c53b0ec61d04116875284c7098c13782710f8514ee4c8822b046e21b2230c28108c20a12218c43109e906de03881b6893303e424c443b88760fba29ac27f09c70a3c042808b09c514b6276824e8a470d4405b45218766158a122c4370489047605a8368823313cc08e41158402093c08c8115093911f600c847c848b09140d9451f849e0a02289c30b065d144607c8c808a1f113c287850988fe0212256c531048208821c1c2f7070612b2278c5090eb1139e21884e389da0fba26bc28d09820fba268c6cf045a1b5a261c3ad11d912fe362868f04561b0a196c32d115d11d64328475115512f60bf86928933041c1b44017802e0afa05ecb0b15120bc45844001817a038c00042d982ca0b6223fc4c3097e0fba23ec01d01ed11d6117875888d309d43ae445781ea0e4222ac0ab0c6911361a885ec884711342118ae6889b108c1748c2088470b9c1798ae2883f2fc41798ace88230b9426c440580f61ee20d7c4cf07ea06ba1f8c37705ed0f8e12684f1001d0f760348086865b21a4117875c85d70cb4175400f832e003a199c1fb06661b521edc16102b2050a1e6c5310a4e13621e3c3cd078e1ee21e6c26b04d21f3a196c26b06590bae35182750db5052e175814a8797077c010433f867e0a6a1e4c51101f10f1e13a889a87870ddc16b439b87ee0e6a17fc3f712820bfa1cbc03d081e26621b8c33910890d2e25487ba867b1b34371822d0da50ace35a86b3045a1af2155c2ab05650c160b1815b02810c0e1f883a286032284115886e85570c04155880c8603113419a88168567104435d42af8a6e0ea2155c33710210a8e05781e6853b09fc202828084f715fc36942298452092612488d5066a1bf2124c3390a3d08a637288b9066e108a0ffc4fd01a503160518129005606a42c280c481a704a401580d283ef19546348976801b0fe4213829f072611ac31283e30be2159c00641ef861a0e920f0c3b3075a1f220d0c119022a00820b7c159196d03ae14880eb010105ae14e824881e70fd4079404d8c3631e41514003800601320b2c0030609057600184bc8273000c1e140978006025a086c00308d1041e001847481f3000c22b40bf800611fa05dc003069502be001847c814f000c302409f800602ba04cc0030271022e0018c62810b000c2a14081800605ba03cc3db0601010e0238325011617aa011c46d04260e5c2d18370801f07841f7400780fe0f9463f400380f20204042802301f20f1c29d852d008613641e5839105be144c39d8007013203f400183f7020e003a042c02301f2010c2898359000e026407e890a8087008c04c8043045e003c109822706c214ec0b582230006001c07e83cb079a242c47e84e3040e11e40f385dd010a006c2b0838b106e0b5c486404386c214ec0b582230132001c011815d02ca06840a18043046202ea021c15d02ca0d840d081430a7605ac111802301f20f1c1e583c900860e44253849f03fe20f2021c36103420d6c29d816b0446008c003809901fa03e416f838b0e5a081c021890b055e241204cc0070006027c4f784e30bba15841fb802301f202641e383cb014e0e4416f841c814f132404f89ef0006026413d8900813f008c07c852d078e0f2c29d809e8047029c0b5852d078e0f2c0ae853b004602044858103013f0adc1b083dc804704340fb80810a5a0f1c1e5853b004613646488390804714ec0b58223000e000c1fb8c5f0bca163c0538023025204ac04f80bf0142030c0f78900817f2764319892e813f14ec0b58223040e139a011c0bf000a027c05080a303da008c61989de83ef000c1fb8c5f0bba15842f2858f0556029c04c82df0102003c0fb841f09920d6c18180070256047c1e383c9071a1154255849883ef0b7c00183f7014e331c39d81078006240449188fd099e06ba053c0070a5a14ec05c8229067a029c268835b09b1029e05c8229067a1cec00182df056e029c4f789d707ee02841598c99025204ac0fb893313d618cc50440a7856e0b7c05c8229067a1cec0138003014e15d42bc858b0bca135c05081ef0185) (ReplayFast.packedGroup 6 0xc54259825100ee10f42258083012e10b40b681cb0abe049419781c70b5a16bc30485d3066e211c1f788a1198a2272016c08108a60204428831500120bdc232846305be112c08e80f7005a0a440f9819b0396097450982b1120500b604082f708c611940048851005a0c5408e808f0c0218f416e841508160fac03b82bd087a0b7c08685bb01ba046c1a1835d06b6018c01787b504b212bc11b833704c100be0e4802f055e307426784c6805f0e6c085802f099e2e1a0e4cae7176a30645c180fd1995018e03180d505d6071a06ac6b50d7a08dc34640638b5a16c4304862106da1aa437981ef0de100b618a840305ee0b7c07a83f105960dd40e584e308a60474086825d03e6066c50985d7120500260408403005a066400881eb05ee119423182df028a0a3401d80090bb2018c0ee8329068e097c17f840b081e0b745578323067d018e165837501aa14d2004c08108c6119417b802d05be07ac0a2803b051a100c0cc80131096329c2f081dd00120ca41a3825f05fe0b840dd840f03922aba01dc2210a2100b616f81eb01020a34031820b028a0bdc229837d00de0774004803b06520d1c12f82ff005a102c08f84a5050213b408a434795a200f45d0432995b600f45d5428d86520a3412f41dd868e0eb40ee8ad117422ff41e4c0250781077617f81dd081e2aba1d6cadb17f20b84494434796762a3c0ee8b3280df1194122816500dd0a3604d8ad105a22aba06ac2cb0519018e16f85d903d6020417b82bd08a60c3c1be856d09060eb42ca83ed01aa0d1c65c80630c0e18741e843ad85d60ca41d6825f951e2ccc014825e875b026c0dd8abe84bf097c589432995b6026c59d430f85720c6a166c2cb09ce135a12fc40f04bd0ab605780f9041d097e59d839b166507ae0f584b30102119423182df10a233641048453046a0a0405380978066100c2258083085a025a053c1f30336176c4fe4097810600cc06d8cd90412080431982f70006029c24e8097016e0b1c08384a4846b00cc06d8201051e09dc127810d0c0214c41f8821f08f908861e4850d02ca12520f5c08108ca118c0f5885108a60c5408ec03319b2100c17b844b010610b411080d9023a058c0ad8142823b0bdc08e820f09360d6c1be84a5010a0b3463b810f07490476237811c8443044412385bf03be0b3424e41eb85ee0b7c229844b0bb207dc66c80f704ba1ed425781eb04b107de5fb8c0915b2175c5d441eb85ee0af4031837d01a9018e6648cb902561834031878481ef06541ee8601003a023c147800f0486043416580f6809b2fdc6068b73009a2f5205ac0b5109105160f9819b13fa0b44498411585020454142413d8a62044e20b84e28103020419040998446057c111815702890206019809901b618cc25983bd018e159417b800318ce03a409e808102ce0fc40538221043e01b41b4820103ed02060018081012e0ca418c40a7827a036c17b816707e211f40538cc6800f334413b800681d300cc06d845f08c102d63ae8235115d026617b8565018e026401985c1010612d43d0831903961cb42af81250572065c06c8629016a331c24d830901d20cdc089832d10e208b446b411384be09ac43e40e98e5a036405a8319018e0b7c07481ea816b0d6c05a40e98e5a03643d082f705be331c089848709360c2407441eb9852306c57482b1176d03a62af833701d20abc60b8769075a1db2074c3fb055a31642af833703060c3c212843f110e03a41d681010ded04d660a8b7b15c22ec415080a303d5032e42d83e30a62105a04cc2f7077a00cc16f85d90b82020c18c82b90b0202640658135000600822c0c5e10bbe06f4214858117f22b445d083f3081e110431f836a8bc32f245e385db172d17062e086008bbf303c5fd8bad0bb7154416745d997e22b3c5f48b9f0baf00a4167410d831a04322dfc4e30a62216a04cc15902ae170404c453b96822d1458a834f15210436086860089eb12ac13c43f79916107212cc2590a761d7412b8750868b02bc27a42d588fe088a10dc0f505aa086c20a822285630fdc1a282b0898f1a6c2df8778810b02140b284c68b9311fc10f4551805200bc55044198aa2106459e45c180da0c62071c0e3000916fe19b876a856b103c15a45bd87621bd22d4c89b112e0eb444a43ef8b521d62184c2c706120fba2ddc44b09ea05722d4c693066e1d5209fc15f027d04de1e385a8816304ec09b8080815b008405680b08b6712942d5c45b082d167629e852f09b1165e2cb88028a130a4428440b5816a083a299c5310a66105a1d0c3a1063510b623f84b4827f055c09f41fd87e63172011c1fd0045098e131842c809b00bc02641ef82f2197208dc11b03dd11d64a9879683d7009c0f541c980520722139c40f1745099e2d3880881ab0354402426584ca09cc133826d0f3d09ce42282730f7d09963f088ad04ca2162092c12508e9154e2a98737044a1d1a2a9c22b046220e2270c733044a08c43a040b18162020214ac54905290a1e2a484e1050d0c0e08383028877124c21d451b8f36210c136884c891303bc1b9804e889f204c401822d0fe5111e2a9851a846708cc390844710110a362278553092a122414644d789ae02121a3c3471011094e129859c8b2b16ac38f442d8b2a10b440545ab8e361c8c12d87008b531e1c40a881104b6200a1f6c3ed100d)) (q (ReplayFast.packedGroup 6 0x25204bc209050900562a08014811715040fc4085842613fc3fc4081900e208411687f48023061c008406385d60aca026c47f195500c623b8c8e802303440738102801300241c380108027004c04b8708802709a423440118022004c2018009087a01342ad883f08a6112c042872d0abe072c13780310102082c10081f900f603744a98281057a071c14785ad0b6218242cc85830b960dec037811900c60f4c0aa851f0a5a0da426d834306ae007430080bd0636048417c839f0202236c6598874810b11fc111815707a502060e5826f006203742d0406b899e0fd40fa406382ea04c4097814f0212027408080fd0ee9017e5a08b15168a0ac4548404d809a004c00483cf107e114c176802d068217dc2ee80110d6e0f1c04a8285041601ac239834703b90136004855b00260bb441f808f08a2114c30084630c7a0e141bd82d7002a176400bc3c70b2d0056074813d0501004e1908009107e1702008c3850013017c00b80110012155c1b782a5097603b426c898b0482022c05f4011802e0944042805f0012155c008843d08c611d422484030332004c00a884b05460aa426d83cd090e0e2c05d804d0aa6211c2a783390b9e12fc3168231044a141c3a5404d809a018c19c84f080c71b2c1138692809b0dc436240178012020425d836f0aae136402f82a501da262c00b8479090e03c40b380f50522021406b843d08c605740a484db094a0d941c5840b076a0d3416b8483065e0c54031804d04ca098c19c851a80c7168403181e10eca02643b040d78012020425d855706de136423c84070926119a040c00900220204224849f0b39020602f801112c633640428009071602ec0a385a1009a0ce413240118012017c042855708ce197c1de82bf080e06640088383010202ee39984e10ea6089c42f408580be00242ab808506de0a9425d80ed09b2262c04580bb048202fe0c580be817712ec1b7855709b20a94076898b002e055c0af838b06ca050c17681370129005e00b80ba810b017c0048557010a094407b843d08c611d42018cd905da11240cc828504fe004400980150222212c15182c10552104426d84870716035c01681710dca0a1c36940f7810a017c004855701ee00242ab858f04fe155c26a81d90116004c00a81b51866031c0b540f7802e119a042c0090992021407f809500121324042805f0aae03dc231840319b2258c1768199005a01ac0098015009a212c15185e106aa06ec12940f780be002407b82bf0eee0c82042c0850335005e22c845b002d03fe224849f079a145a07bc691001102160f988ff056a27f202fc0090aae017c26c84b9096e129404240ef96b62c740d78b2c81bf2ca458c8b53035e2d52066c49708cd032e20286d2816b04cc6098501181502c62a48150814f22e43728337118d02662a38504812f09ac389409597e22fa456782f10bb102263c7869f066e1e22042c00900ff125c348405f894e0022026c55d0af61a8a004c05f001100c625487a50e1208bc3e04009801200c4231846508060bb4026807f072203d4176843d08a6112c0a2806b005a135c36686e10da61b8c34a86e509b6037c2a5817f04d60a1c1ec83a7079209f2026c03105da1194231800900660e4407a804d010a18cc4a980a706d212641b984c10949021622988510066336420185d904e20f1c2ac885b09ce032c1e2808305a60f2a03fc28d0d6d00c6018832080d7097c59d403185da00cc004839101ea00c4026c3910fe6204c38e88110d6e1f9c401828b01be05ec1df808900b617442ea82ab0b26170c0a9845d052e18f407f8219020a03bc01080b9039a148a018c00900660e4407a806b018e01fc319804d033200c41f38c6706d20d440f3404d8066002403580c700fe036c3198251077a0e4427a8209040203a42f085df049e047c041823f085201341b480ef0b520d4405880e10526008404a85cd0b8e02145fc8ad117422ff41f98239033a13f442b8884810b15442a18c11059e2eba03fc5d9088e0f1c13886290c1501ae019800900d601fc22f8cd107ca10dc003811118fe0534125820503be00841c88369028605642444081818e07e432f82d880bf002422b802e807709ec44b402f8abe049419c826e805b0bb41464009801202042328463005a00bc2018cd9129e1cb4287844b04fe0a142848203095900be016800901020bdc232846305be100c66c8ca70e5a08cc1488453089600ec23f8099043e02bc252840b058e00bc2bf827504d202d2016c08108a60204201805f040200b40ca820904160bdc2328463019a09dc2aa808500eb087c10e847f02ce10cc03a4085860a0bdc1be8369012e12641d08084819b100c100820904160a04147846508c6112c166806f0232025e18d8499061213bc0e7405f8102114c02f802d0ad9017e0ca8081080600b4004846508c6112c187805f03960a44121847f04461424216821f02ce01d4186834480bf017c148828f0abe097449a809b1205017e17b82df019a017c12e82eb0486049404b80dd84ea09a4196405f80be14ea066c2c70592129415680cd06360c2c24e405f8896100c02f84c50b92157c092807b012f0cdc1a5405f83da0ab40e484a5081600bc17f835b179e017c09a40638a76072417f82ae805b0024040846508c600b4229837d032e06544288633041208d41b482810686) (ReplayFast.packedGroup 6 0x2cc18b83bc81670a3c0ad816301660a74065c5370a5e114c28a40b381ee00240ad816901da0a443c181cb04de0a3c2b680cb04ba12ac05940cb94260bcc4814065885e019205dc0bb01961daa07bc2b70011035e07b856901ad019614f80650ccd052617882ce825711b4593402d805a04ac0948b44805b00b46134105814604120a2c04f0939043e179810e8233024411d81c480f300fc03c40e98542046206fc0e9079e037a009c0130b4503de0b9817502ee1a4a04ec09d17fe0ba456d409d85ce0bcc5694097813a025c59c812716e5004600882e5072102960c380f6806b00d45c48aa917262d8c1a78b78806b2aa45c98035161e05145ca840100720c440cc8b8b16c600f4052407980c2009404d8079077102965c78061004a0d645c682f30136029402a86110ae62e1c2be812d00f905165c983f3006a2c3c01282f301360e5c5b14035806a2e4c5bc840903322d8c207831706262e545c58b8f07e60dac21386310c6a30dc62b8831087e084c2818611170d050e1fa83d5083a23142678272821f026c1e0407b80f6043a09bc147011101e662285e7007e0c9403c82c282630ecc2de411983261fda06cc363001102d62698008815b0ef4039c317001101c605a8bf517de13f45f9401d8e9e01cc056400f97ca2f5c0078acd09a62f6c1a78b9c801f0074597800f17ce01c45ec81c117c21474281812d0ada1e4a03ac09b072d01c6308800f17ce2f5c0388acc803b2b3400e8b69001e2f9c5eb8071804e03f45f28b9d05e6103c01e805719120daa00ec0d9001e2f9c1048bd9192a2f0c0de808900660f74123800f17ce08245ec81bd003a04645f08503026e095c405401d801e2f9c5ec81bd08522f6c1fd8be50882190c2f1829b1599003e0078b2f003a2b345ce8bd7069e2f9200ec31717b5003e0f6800f178600740dd8bd90c222b345eb80fd173a01c42ba858b17c204a400240718136014a00ec01d001e01dc201819500e9007600e855708c604ca00ecbd70566026c566400f909601cc5ee801d001e2f643088435036e100c0f689e5048a11942318be1075203140988bde801f2b3421a840317ae09445f285c9109601c42aa800908ca118c1ca800f026614c420b82f3013604f617a833c826f10f4281851d1001042626b8108816714bc29b85188113016c380869f071a0e243c383390f1d016e059878f00b6022209ac17d096208dc0f2413389b2119c25b84b9094902ce1c2878701660e1c3c840b386f61e2c14c878481131e1c19c869e80b70adc3c7869f06721e1c02d838d0e01016e3c3808905ee0b143c587850f1e1a7c1c587910166016a03dc6e300f61f32098c10709ae0d5a097c155075101a60138068816f058405b41218ac630a208fc3770721047615c831c82330c5c28e40eb81d622bc13a87c08223044417985a4822330b41748afc821f1f3444c88c1047a2322086c4a110150396245875f01ca1d02085c40f033d04260b282da820b1d6c628410380220de2080c1b1036600641f440ff809e068207bc0d1040603b2078cc0916ea04a459d40ed86c6040a075c5a704d609a43f140e18846078206fc0e101bd03a607080e902f61b5a05bc167016e0132074c0e101be1d62073c521091d037e0c184bc81bb09ac14a40bd804202f404340d783d21c22065c59f0ea902fe172801e817b043c05b40bb81760c0201bc3f5006d02ee11b84f6813b025c096812b1609026659f8bf503762f3204bcb6b17de04a45984095899e03ca008c5290021024e273824c808f307c6118bd1008e2eca045c3eb03a20c0a040c04d066101be010804d0a2501a60718056809b024c209402d824e2d4a00ac5270a55004629885390a7a135a004c011071e0022008c009002200b400a804c80c700f420783f6809b114c190402d811610f400484510896013401682ed00c6254c649838900de01a4040807b067202ec3ef406984a20acc05e80690386068c04b846109b6025435886a309861aaa04ac179012a0ecc2b54095991a159c36d406f8012022c016845108960e24176804d00de0204159406f80c60944045843d00121144225802d03f20a040e385ad0c12005414782bd05da01340348339070201bc04b80950fb232cc3d44095887a071c2d785d30b62172c0ba831b05f2025463283990a9a238a04ac8ad073a229a034c5af0ba616c431080bd108e1b6436d83fd0d45018e045802d05da0024228844b009a168403183390712017e04c83ec805b0024045845108960134016809d089e0cf402f80cb00f61e9c11687cc80bf002402f802d013a00541c482850416080405f831a805b002400a802d071a1b9435286d304b60e24370405f8012022c228844b009a0054034805f013a113c19e83c701362b9c55882d115c1017e02f838d002d01a6016809505d601a205fc0df0572078404bc28109e6025a05ec4d10df502ee3df822d0f51026604c88ad04ea1efa04cc26b04d21f82040c3390101025e04b8c9308c1022e00a832080d31ad435f826d0d3d00562e084530b82118c300863d001211440478465013a005404e80090132170423186010c7a019c0348cd9011e0e2421e80770176022c2cd83c70486113a05dc5a10dd613a4155803b045a31940b8837f01d61e9a04ec38d001102662e082ed03ee002418a8389071a078409b8c690502))) (q (q (ReplayFast.packedGroup 6 0xf5c565401f803e2ba4010c14701d5007e1fa841b0c6a315c1eb80fb15c9007620781ed0412082c100801d003e058c54f84cf07ea002c318841a803f00ac00f800f04260d6457c83ab025231ca00fc40f099e0fd420d863100162b2c07d8ac6803b009401e809b021e0bcc01a800f003e0152006c009016a0554003800100fe15940f68197001a2bec04d801d185208241008b9117c6014c00fc0a10426052200ec01d1722215410f82b30abe1dc4175401d81fa049c0718052801b002405a8155000e000403f8565032e000c006801d15ce070400f8c9b0112108409f82230395007e106885515fa087c0428ac8803b07b4104820b04022a9457e8ac907f20284236821303ae16e462b8c5d023a2b02006c009016a0554003800100fe031c001809b001a0acc2af801d0412324c18e82b918de118200ec1c100060474090400d80fe15940ca80f5034a32ac10f82e30446076c03780d50402055c0b381c1024200740808c250846010c610400180fe15940008ab9177e026c0068cab043e035410081c1176900365df8ab9013601fc00182b3037e04745cc400180fe15940f68195001a000400f82f306c22af200fc3f306c22af4012809b02962ef400f855f01aa087c0e082011771007e655813c80032f0455d81d9107622f4012809b05e62edc5cd8b61024e028407e8000801b159424384cf07ea007c0068abb004a026c17986e302960bd45dd400d87ea07b400682f306c60d6454e8ab703fe2ad2006c3f5099e07b41ea86310c7218dc31a85b7188a17f43158c5703fa0f5c0068ab1155623cc104820105722a745568ab30056064c050846d008a0a7c03088f9091a085c10a8289011a0c9c19284fb09f20124028400d81361bfc36c834109fa3232003c0b50012001c1b081ed004200940068ba917562eb45d783f506c600a40188359174d00360f68021001a07b401080250066302460783f906c600a40188359180d00ce0f6810f004100c627e847a80432b7456c8adf07f213f41b183590052034c56b400d982601d46084007816a0654004800316762c4c547840f031e001c1b08b3f166a2cf459c800d0041001e59e8007057200c40ec88bd054e106409640319676103c59e83f3167e05ac22a836a80430d6459b4007884e10a459a82b91641000e05a80210006001a010c55700e60332001c0030f41001e0018067010620fc05a803301b200241898317006215941ed834d063e12440928007028a0adc226400786c202ac03882288007019c0048313062e031c0418033016a159431980070812080409d80db00da008400185ab0b8a10ea036c0b50c66002418b8565003e019c003803301b2020c01883130812080409d883f003601b41ac80ab023e02f2036c0c70aca0d242d583e10876027c242406780660f74221806700da11840048317018d01b6033863304f1019e05a80c10066021c033806d0246023c03783dd0886002418b80c70cfa093402082b7062e0d84070838907020b5c21181e1008d03862b2801f018e03842ad83d301e6055c211822304de2b3c5f68bc5026e2fc2070c391031a03d407c80e1005e2fba09bc16517d5002e0f8800a80ef01dc09b406f88ba01ba0b1c209041600d2087c025021d022e1f3808a824b157c0b181248197032c05f416d897216aa099c557026505ae59e84fd167105062b684d2826f02e40948136801716dc61b8213008a002c0854075804a0fcc1798074819303240a0412f825e31d200ac3a5002a0e8a075c0eb04cd05a6136808880fb009c10980fd0142030c03e8584829315bc03ecc370b6e06ac30f402980fa2c140148b6d062e2dd45bb83f300fa2c140148b6d09a62a845ae82f3037218d462b831316de2dcc213843f09fa140c624407d95422dd40a48b7700522db4179809b004a01dc01c8cbb16ba00f4272856f0ae615f41888b6f00c201f41ac809716e208040748b6482930bcc04d802507e60e5c5ae402995422dd4014814916b905964468325088a17aa0b1c337017505761358255046e22420adc45302ab064421540fb87f213f420d86370c6a18ac62b843f07be03ec246413189d604c437c83af0df90146028852482a7061c649814082a311c4639414f84d600ea09cc615076d04b604b808880f3301403c8c0080472a2c54d8a89152e2a340118a8e82132e9c5898b5d174a03145d4405b80b60422086c05b0559041e02d84d681f3016c1e140f380b60b62001c05b000503b602d815c8197016c09c40b380b6041a057c05b01f102b602d80ae813f016c04f403b815a0ccc01d40ad80760ce40fd40ab85ea0c62020c25d01120104086409581fa00fe5c18095170a02b45bd8aa301560b7c17a8b7d007e0bec31886390bce15dc4468b7f0626189c58340ab954602545c280ad16f62dac5c183f316be032c01a84cf01662c1c179831301e62dfc5c08635084e13f405540b3813602ca065c0ad06c22dea059caa3015a2dec04a8b8517060d841798b81006a147427e86e4815b2e0c0568aa2812b2a8c04a8b07062e2dec0568b82812b2e0c04a8b7b015b2dac1a78b5e812b2e0c2698b5f007a2dac01282f3013601542b78579186e18ec4188095042600d41038b6680b7002401c8409033202cc0568931019600240ad816901da0a3c0b189f7053a15b44f4825d04b204b402d40b38012) (ReplayFast.packedGroup 5 0x40c1c8400f81460e4c0d48138801b09342998092800b102401c8199000a0d8c5854005952e0014595800d04162d6423680a1167607b401380fd06b22d4c5a780c3020a16341c9864d169a192c1888b56801b001405c8361041d0016100820716b22a5c58d803d167603f45a281ed16a600b4280800500d216242c386170ae2014c19c83ba800703440a94001800600342318000801b10ac1ac8363198e002c001840909a60004088843d0622112c1a4800f001a0e2463a815705aa09bc03c8ade801b00ec11482ab001a08e2007c3a50236045c0af81610289003613584dd098602c40c086e08007000c005c2bf0265000e00182b716b22cfc1b1835916960b9c204815b00160e2463a826f02ae0b5422580068017134c0f68b5516962d641738b3f0072002c01d8229055609ac5a48201001e008a005c45d01020cac1418331060e006c0b0815901920782003c003001202d40aa80070002002c0068209041608040f6802306b2003e0078b1f160201ac58b400f881e003c267803708d604aa007c00f16a2084c1a98830801b002c0cb819500060d8c009800d1516103c1b08a9b152a133c07d400d86c2000c005800d06c6004c03f814100620bcc00b80950055004e0a08b0d15322d1c07e8013071e0d840e980ea801b07b40ca800305be01fc00e8a9915162a441f981b90c6216dc0108a9b001a007a010c83b06be2a340ea8a92803f2a4454d84cf0041007616f8197032a007c01283f3003a00c4177802b01fa08bc1158035007e13fc457402b87e6018c0138035007e133c27f802a80632c7c58a8b01099e13fc07e802b81d610843be401d85be065441d802b003a2c5458080fd028e0e34009402b96222c0c07e802700c500965868b1d01fa009c01e805700c615bc1fa8c3716b6042c41d83fe803f083442a80ef07e6007c0068b15035e2c92006c4cf09fe003441288af02ba08ac1218878803f2c7c007801d84260bba006c4cf09fe03ac067877c8017000c54b8b1b00162d145ab81410082090c1b18b0b001a03f4009838f071203ac02f822d16a60d9c073400d82822d14585836116b200b427f87ac801707b41048201161601f45954001800e055405a8197032a00242b280c700fe0004006800b004a00f404d82f300aa15bc61b88310422157c1c6833c801700740f680030016007c019803115fe2a9c41d835f0056049c5658af504260542018c003006100ce1b08aea806307040188207006a01dc57c4031841e087c0e58c9308420534020401f841a21545758aff043e003c0e0821303961fe43f8877102d1002e20784cf07ea106c31886350016315c00f88551586)) (q (ReplayFast.packedGroup 4 0x1ec40d18113009e00342988114800b00cc05a81ed0062114c004840106b20c4418b836308960d8405f8015003a0014010821b055600ec0168019005d00860148c0918060314603401d88a600c405a800908020c4418b844b002a0d8405f836306b2086c0f6843d003e1d24155803b005a151400c801101be049407685610052042426d802101ba043c56a80c515ad006600f8363062e0c441ac843d192605bc05283a501f208e40b884c309be04c400e83b1035900560048361017e06541b18359043607b41e78389107e00541bd82d7003206d4012c009006a00a4084800f031e009417e8023004e0bcc01b809b166a2cdc59f8b21164611c405483f500c900de37183c10dba1a5409a86d2804700a456a802315ae031456c4025806a025c04480250132010401b82eb083e1a92020c7d70e16069c14c87d0806f035c19a807b01ca1e543e387c9099a078c2658058806b09bc05d83350abd00b6016801e80670bd4004403188ba114c07b800908020d8c188835900721194269844b063e0584025804d016e0e9402d81df015a10c2016c14f055500ae569832515a900963dc853f0d45008621e803b003e02c40bb80df030206140a986ac803f0924053400f805203c40028c031812003c603401d856e078200dc15f02c203fa009c16702de) (q (ReplayFast.packedGroup 3 0x2cdc0748b2280230aac00f803b0472070c26e85af0029000e41f80030021004e29884ed053a0a040ab8187107e1032006c005094a003429885b2801b1194006838903120f3c231800508a60c441a4845106c60c5c225843d01961424083812f006a0d6404e83610576134c00b800f000207b41fa81430212009431c81a30bfa0cec015819d021e0464240400d88ca118c002845306220d242288363062e112c21e82ab005a007c01d803906b216ac0b680130a62004421c8c93000608e426e80150b5e16d40e181c703461184251803f0846011c094800c802b152433185d30a160e64098400d800a1e543e285910122) (ReplayFast.packedGroup 2 0xe03dc004844b08a61144002843d062e0c441b1834908c6119400680b3015a02bc045800b0002134c01c81ed021a1724128801b002603b400184610346212c02e8011079e0e2401a809d0052008c084800f0286043c013803d0c62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17860 : (runProg 6 (evenMask 217) (s17860,get4 s17860 0) p17860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 18] [30] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  intro h40 h82 h84 h86 h88 h102 h104 h106 h108 h110 h120
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u88 (R u84 Z1215 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1226 84) 88) 120)
  have u72 := (R u120 (R u88 (R u84 Z1227 84) 88) 120)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s17860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5362 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1319 82),(R Z6486 u92 92),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u113 Z2573 113),(R Z7659 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3701⟩,⟨⟨(R Z272 u38 38),(R Z5661 u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z6708 u116 116),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R u113 Z2956 113),Z4560⟩,⟨⟨(R Z590 u44 44),(R (R Z5984 u68 68) u92 92),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1894 u38 38),(R Z6885 u83 83),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3196,(R Z4905 u86 86)⟩,⟨⟨(R u15 Z766 15),(R Z6158 u116 116),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z7124 u110 110),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3380,(R Z5075 u86 86)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5413 u86 86),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1390 u92 92),Z6540,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2672 u20 20) u56 56),(R Z7702 u116 116),(R (R Z2672 u20 20) u56 56),(R (R Z2672 u20 20) u56 56)⟩,Z3762⟩,⟨⟨(R u1 Z414 1),(R Z5730 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6736 u68 68) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3004,(R Z4754 u72 72)⟩,⟨⟨Z678,(R Z6027 u68 68),Z678,Z678⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z6934 u92 92),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,(R u63 Z3235 63),(R Z4950 u86 86)⟩,⟨⟨Z943,(R Z6256 u83 83),Z943,Z943⟩,⟨Z2338,(R (R Z7333 u83 83) u92 92),Z2338,Z2338⟩,Z3467,Z5113⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5531,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1480,(R Z6592 u116 116),Z1480,Z1480⟩,(R (R Z2776 u38 38) u56 56),Z3813⟩,⟨⟨(R Z482 u42 42),Z5781,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1786,(R (R Z6790 u68 68) u116 116),Z1786,Z1786⟩,(R u127 Z3061 127),(R (R Z4801 u72 72) u87 87)⟩,⟨⟨(R Z719 u110 110),Z6078,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R u40 (R Z2056 u38 38) 40) u56 56),Z6982,(R (R u40 (R Z2056 u38 38) 40) u56 56),(R (R u40 (R Z2056 u38 38) 40) u56 56)⟩,(R u127 Z3261 127),Z4981⟩,⟨⟨Z1096,Z6311,Z1096,Z1096⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7397 u83 83),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3572,(R Z5146 u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5600 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1510,Z6667,Z1510,Z1510⟩,(R u127 Z2849 127),Z3875⟩,⟨⟨(R u15 Z519 15),Z5865,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u40 Z1819 40),(R Z6829 u68 68),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u63 Z3140 63),(R Z4864 u72 72)⟩,⟨⟨(R u79 Z748 79),Z6120,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z7066 u83 83),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,Z3320,Z5017⟩,⟨⟨Z1268,(R Z6436 u110 110),Z1268,Z1268⟩,⟨(R u49 Z2520 49),(R Z7629 u110 110),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3637,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5371 u86 86) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z1331 82),(R Z6492 u92 92),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R (R Z7682 u92 92) u110 110) u116 116),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3719⟩,⟨⟨(R u15 Z308 15),Z5694,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6713 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2978,Z4696⟩,⟨⟨(R u15 Z622 15),(R Z5991 u68 68),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1900 102),Z6891,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3200,(R Z4910 u96 96)⟩,⟨⟨(R u79 Z788 79),Z6164,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z7136,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3415,(R Z5080 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5431 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1398,(R Z6555 u110 110),Z1398,Z1398⟩,⟨(R u49 Z2707 49),(R Z7730 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3769⟩,⟨⟨(R u1 Z426 1),(R Z5746 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6747 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u106 Z3008 106),(R Z4762 u72 72)⟩,⟨⟨Z689,(R Z6038 u83 83),Z689,Z689⟩,⟨Z2016,(R Z6967 u110 110),Z2016,Z2016⟩,(R u127 Z3249 127),(R (R Z4955 u87 87) u96 96)⟩,⟨⟨Z1032,(R (R Z6280 u83 83) u110 110),Z1032,Z1032⟩,⟨(R Z2345 u110 110),(R (R (R Z7339 u83 83) u92 92) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3517,Z5123⟩⟩,⟨⟨⟨Z113,(R Z5541 u96 96),Z113,Z113⟩,⟨Z1495,(R Z6615 u110 110),Z1495,Z1495⟩,(R u120 Z2781 120),Z3842⟩,⟨⟨Z491,Z5788,Z491,Z491⟩,⟨Z1798,(R (R Z6815 u68 68) u116 116),Z1798,Z1798⟩,Z3071,(R Z4825 u72 72)⟩,⟨⟨(R Z723 u110 110),(R Z6090 u116 116),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z2105 u42 42),Z6991,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u63 Z3268 63),Z4989⟩,⟨⟨Z1141,Z6328,Z1141,Z1141⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7431 u92 92) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3596,Z5152⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5607 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1514,Z6672,Z1514,Z1514⟩,Z2912,Z3881⟩,⟨⟨(R u79 Z543 79),(R Z5942 u116 116),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u40 Z1825 40),(R Z6837 u68 68),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u127 Z3154 127),(R Z4878 u72 72)⟩,⟨⟨(R u79 Z752 79),Z6128,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u106 Z2187 106) u110 110),Z7106,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3325,Z5031⟩,⟨⟨(R Z1286 u81 81),(R Z6450 u92 92),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u113 Z2530 113),(R Z7633 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3644,(R Z5328 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5378 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1341,(R Z6520 u110 110),Z1341,Z1341⟩,⟨(R u49 Z2610 49),(R (R Z7686 u92 92) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3739⟩,⟨⟨(R u15 Z320 15),Z5707,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6720 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2990 u42 42),(R Z4738 u72 72)⟩,⟨⟨(R u79 Z647 79),(R Z6007 u68 68),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1956 102),(R Z6919 u83 83),(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z3214,Z4919⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6234 u83 83),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2293 108),(R Z7170 u116 116),(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3432,(R Z5086 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5463 u87 87) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1406,(R Z6560 u116 116),Z1406,Z1406⟩,(R u113 Z2731 113),Z3793⟩,⟨⟨(R u65 Z449 65),Z5762,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1735 u38 38),(R (R Z6768 u68 68) u83 83),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u63 Z3024 63),(R Z4767 u72 72)⟩,⟨⟨Z696,(R Z6054 u92 92),Z696,Z696⟩,⟨(R Z2028 u104 104),(R Z6971 u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3253 127),(R Z4968 u96 96)⟩,⟨⟨(R (R (R Z1070 u81 81) u86 86) u87 87),(R Z6288 u83 83),(R (R (R Z1070 u81 81) u86 86) u87 87),(R (R (R Z1070 u81 81) u86 86) u87 87)⟩,⟨Z2358,(R Z7343 u83 83),Z2358,Z2358⟩,Z3533,Z5128⟩⟩,⟨⟨⟨Z159,Z5564,Z159,Z159⟩,⟨Z1500,Z6627,Z1500,Z1500⟩,(R u120 (R u102 Z2791 102) 120),Z3858⟩,⟨⟨(R u106 Z498 106),Z5830,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1809,(R (R Z6819 u68 68) u92 92),Z1809,Z1809⟩,(R Z3094 u44 44),(R Z4836 u72 72)⟩,⟨⟨(R u15 Z737 15),Z6095,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z2113 106),Z7026,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3291 127),Z5001⟩,⟨⟨Z1254,(R Z6340 u116 116),Z1254,Z1254⟩,⟨(R Z2477 u44 44),(R Z7440 u110 110),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3616,Z5166⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5631,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1518,(R Z6696 u110 110),Z1518,Z1518⟩,(R u49 Z2932 49),(R Z3975 u72 72)⟩,⟨⟨(R u79 Z555 79),(R Z5960 u68 68),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1834,(R (R Z6853 u68 68) u116 116),Z1834,Z1834⟩,(R u127 Z3165 127),(R Z4890 u72 72)⟩,⟨⟨Z758,Z6136,Z758,Z758⟩,⟨(R Z2214 u44 44),(R Z7112 u92 92),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3352,Z5043⟩,⟨⟨Z1292,(R Z6464 u92 92),Z1292,Z1292⟩,⟨Z2541,(R (R Z7640 u92 92) u116 116),Z2541,Z2541⟩,Z3665,(R (R Z5341 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5404 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1364,Z6532,Z1364,Z1364⟩,⟨(R Z2668 u56 56),(R Z7694 u116 116),(R Z2668 u56 56),(R Z2668 u56 56)⟩,Z3746⟩,⟨⟨Z364,(R Z5715 u96 96),Z364,Z364⟩,⟨(R Z1631 u24 24),(R Z6729 u68 68),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u106 Z2997 106),(R Z4747 u72 72)⟩,⟨⟨(R u79 Z658 79),(R (R Z6019 u68 68) u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R Z6928 u83 83) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,(R Z3226 u110 110),(R Z4940 u86 86)⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R Z6246 u83 83) u92 92),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z2314,(R (R Z7304 u83 83) u116 116),Z2314,Z2314⟩,Z3456,(R Z5104 u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5517,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1447,Z6566,Z1447,Z1447⟩,(R u113 Z2745 113),Z3799⟩,⟨⟨Z459,Z5767,Z459,Z459⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R (R Z6776 u68 68) u83 83) u116 116),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u127 Z3049 127),(R (R Z4791 u72 72) u86 86)⟩,⟨⟨Z708,Z6062,Z708,Z708⟩,⟨(R u40 Z2048 40),(R (R Z6978 u92 92) u110 110),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u127 Z3257 127),Z4977⟩,⟨⟨(R (R Z1075 u81 81) u87 87),(R Z6302 u92 92),(R (R Z1075 u81 81) u87 87),(R (R Z1075 u81 81) u87 87)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z7352 u83 83),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3557,(R Z5138 u96 96)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5583,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1504,(R Z6662 u116 116),Z1504,Z1504⟩,(R u127 (R u120 Z2834 120) 127),Z3864⟩,⟨⟨(R u106 Z504 106),Z5853,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1814,(R (R (R Z6825 u68 68) u92 92) u110 110),Z1814,Z1814⟩,(R (R Z3119 u92 92) u116 116),(R (R Z4857 u72 72) u96 96)⟩,⟨⟨(R u79 Z744 79),(R Z6106 u83 83),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z7035 u116 116),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u127 Z3296 127),(R Z5008 u96 96)⟩,⟨⟨Z1260,Z6408,Z1260,Z1260⟩,⟨(R u49 Z2511 49),Z7587,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3620,Z5179⟩⟩,⟨⟨⟨Z255,Z5652,Z255,Z255⟩,⟨Z1536,(R Z6703 u116 116),Z1536,Z1536⟩,(R u113 Z2947 113),Z4169⟩,⟨⟨Z565,(R Z5970 u68 68),Z565,Z565⟩,⟨Z1871,(R (R Z6880 u68 68) u110 110),Z1871,Z1871⟩,Z3182,(R Z4897 u72 72)⟩,⟨⟨(R u15 Z762 15),Z6147,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2241,(R Z7117 u92 92),Z2241,Z2241⟩,Z3359,Z5052⟩,⟨⟨Z1300,(R (R Z6479 u92 92) u110 110),Z1300,Z1300⟩,⟨(R u49 Z2546 49),(R (R Z7649 u92 92) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3691,(R Z5351 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5363 u86 86) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1321,(R Z6488 u92 92),Z1321,Z1321⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7664 u92 92) u116 116),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3703⟩,⟨⟨(R u102 Z282 102),(R Z5662 u96 96),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1551 u86 86),Z6710,(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R u113 Z2958 113),Z4576⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z5986 u68 68),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R Z1896 u38 38),Z6888,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3197,Z4907⟩,⟨⟨(R u15 Z767 15),(R Z6160 u116 116),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z2276 108),(R Z7125 u116 116),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3397,(R Z5076 u86 86)⟩⟩,⟨⟨⟨Z35,(R Z5414 u86 86),Z35,Z35⟩,⟨(R (R Z1392 u83 83) u92 92),Z6546,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R (R Z2673 u20 20) u56 56),(R Z7708 u110 110),(R (R Z2673 u20 20) u56 56),(R (R Z2673 u20 20) u56 56)⟩,Z3763⟩,⟨⟨(R u1 Z415 1),(R Z5731 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6737 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u106 Z3005 106),(R (R Z4757 u72 72) u96 96)⟩,⟨⟨Z684,(R Z6028 u68 68),Z684,Z684⟩,⟨Z1977,(R Z6959 u92 92),Z1977,Z1977⟩,(R u63 Z3242 63),(R Z4951 u86 86)⟩,⟨⟨Z1023,(R Z6260 u83 83),Z1023,Z1023⟩,⟨(R Z2342 u110 110),(R (R Z7334 u83 83) u92 92),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3498,Z5114⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5532 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1481,Z6595,Z1481,Z1481⟩,(R (R Z2777 u38 38) u56 56),Z3816⟩,⟨⟨(R Z483 u42 42),Z5782,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1788,(R Z6807 u68 68),Z1788,Z1788⟩,(R u127 Z3062 127),(R Z4813 u72 72)⟩,⟨⟨(R Z720 u110 110),Z6079,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z2083,(R Z6988 u110 110),Z2083,Z2083⟩,(R u127 Z3263 127),Z4983⟩,⟨⟨(R (R Z1098 u18 18) u24 24),Z6312,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7422,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3575,(R Z5147 u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5603 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1511,Z6668,Z1511,Z1511⟩,(R u120 (R u88 Z2889 88) 120),Z3877⟩,⟨⟨(R u15 Z524 15),Z5871,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1821,(R Z6830 u68 68),Z1821,Z1821⟩,(R u127 Z3151 127),(R Z4866 u72 72)⟩,⟨⟨(R u79 Z749 79),(R Z6122 u92 92),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7067 u83 83),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3322,Z5019⟩,⟨⟨(R Z1282 u81 81),(R Z6440 u116 116),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u49 Z2524 49),(R Z7630 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3639,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5372 u86 86) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1332 82),Z6494,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2594,(R (R Z7683 u92 92) u110 110),Z2594,Z2594⟩,Z3722⟩,⟨⟨(R u15 Z309 15),Z5698,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6715 u68 68) u83 83),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2986 u42 42),(R Z4733 u72 72)⟩,⟨⟨(R u15 Z634 15),(R Z5992 u68 68),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1901 102),(R Z6898 u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z3201,Z4913⟩,⟨⟨(R u79 Z791 79),Z6166,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z7151,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3417,(R Z5082 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5432 u87 87) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1400,(R Z6556 u110 110),Z1400,Z1400⟩,⟨(R u49 Z2712 49),(R Z7738 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3771⟩,⟨⟨(R u65 Z440 65),(R Z5748 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1712,(R (R Z6764 u68 68) u83 83),Z1712,Z1712⟩,(R u106 Z3010 106),(R Z4763 u72 72)⟩,⟨⟨Z690,(R Z6040 u83 83),Z690,Z690⟩,⟨(R Z2024 u104 104),(R Z6968 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3250 127),(R Z4964 u87 87)⟩,⟨⟨Z1038,(R (R Z6282 u83 83) u116 116),Z1038,Z1038⟩,⟨Z2347,(R (R (R Z7340 u83 83) u92 92) u116 116),Z2347,Z2347⟩,Z3528,Z5125⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5549,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1496,(R Z6616 u110 110),Z1496,Z1496⟩,(R u120 (R u102 Z2782 102) 120),Z3847⟩,⟨⟨(R u106 Z492 106),Z5824,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1799,(R Z6816 u68 68),Z1799,Z1799⟩,Z3073,(R (R Z4827 u72 72) u96 96)⟩,⟨⟨(R u15 Z726 15),(R Z6091 u116 116),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2107 u42 42),Z7008,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3270 63),Z4990⟩,⟨⟨(R Z1153 u24 24),(R Z6336 u110 110),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7432 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3613,Z5153⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5611,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1515,(R (R Z6691 u110 110) u116 116),Z1515,Z1515⟩,(R u49 Z2920 49),Z3885⟩,⟨⟨(R u79 Z544 79),(R Z5954 u68 68),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1828,(R Z6838 u68 68),Z1828,Z1828⟩,(R u127 Z3162 127),(R Z4881 u72 72)⟩,⟨⟨(R u79 Z753 79),Z6130,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2210 u44 44),(R Z7107 u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3327,Z5034⟩,⟨⟨(R Z1287 u81 81),(R Z6452 u92 92),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u113 Z2531 113),(R Z7634 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3645,(R (R Z5329 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5380 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1343,(R Z6522 u116 116),Z1343,Z1343⟩,⟨(R u113 Z2632 113),(R Z7687 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3741⟩,⟨⟨(R u79 Z341 79),(R Z5709 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1627 u24 24),(R Z6725 u68 68),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2992,(R (R Z4740 u72 72) u96 96)⟩,⟨⟨(R u79 Z648 79),(R Z6008 u68 68),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1957 102),(R (R Z6920 u83 83) u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3221,Z4920⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6236 u83 83),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2300,(R Z7171 u116 116),Z2300,Z2300⟩,Z3434,(R Z5087 u86 86)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5495 u87 87),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1407,Z6562,Z1407,Z1407⟩,(R u113 Z2732 113),Z3794⟩,⟨⟨(R u65 Z450 65),Z5763,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1736 u42 42),(R (R Z6771 u68 68) u83 83),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u63 Z3025 63),(R (R Z4786 u72 72) u86 86)⟩,⟨⟨Z697,(R Z6056 u92 92),Z697,Z697⟩,⟨(R u40 Z2035 40),(R Z6972 u92 92),(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u127 Z3254 127),Z4969⟩,⟨⟨(R (R (R Z1071 u81 81) u86 86) u87 87),(R Z6290 u83 83),(R (R (R Z1071 u81 81) u86 86) u87 87),(R (R (R Z1071 u81 81) u86 86) u87 87)⟩,⟨Z2364,(R (R Z7349 u83 83) u110 110),Z2364,Z2364⟩,Z3538,Z5134⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5577,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1501,Z6628,Z1501,Z1501⟩,(R u120 (R u102 Z2793 102) 120),Z3860⟩,⟨⟨(R u106 Z501 106),Z5833,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1811,(R (R Z6820 u68 68) u92 92),Z1811,Z1811⟩,(R Z3096 u44 44),(R (R Z4849 u72 72) u96 96)⟩,⟨⟨(R u15 Z741 15),Z6098,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z2115 106),(R (R Z7031 u110 110) u116 116),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 (R u120 Z3292 120) 127),(R Z5002 u96 96)⟩,⟨⟨Z1256,Z6343,Z1256,Z1256⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z7441 u116 116),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3617,Z5167⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5643,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1519,(R Z6699 u110 110),Z1519,Z1519⟩,(R u113 Z2940 113),(R Z4012 u72 72)⟩,⟨⟨(R u79 Z556 79),(R (R Z5965 u68 68) u83 83),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u40 Z1837 40),(R Z6855 u68 68),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u127 Z3166 127),(R Z4893 u72 72)⟩,⟨⟨(R u15 Z759 15),Z6139,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 Z2217 108),(R (R Z7114 u92 92) u110 110),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3353,Z5047⟩,⟨⟨Z1294,(R Z6470 u92 92),Z1294,Z1294⟩,⟨(R u49 Z2542 49),(R Z7641 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3666,(R Z5342 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5407 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1366,Z6535,Z1366,Z1366⟩,⟨(R (R Z2669 u20 20) u56 56),Z7695,(R (R Z2669 u20 20) u56 56),(R (R Z2669 u20 20) u56 56)⟩,Z3756⟩,⟨⟨(R u40 Z366 40),(R Z5716 u96 96),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6730 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u106 Z3001 106),(R Z4749 u72 72)⟩,⟨⟨(R u79 Z659 79),(R (R Z6020 u68 68) u116 116),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z6929 u83 83) u116 116),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,(R Z3227 u110 110),(R (R Z4941 u86 86) u96 96)⟩,⟨⟨Z935,(R (R Z6248 u83 83) u92 92),Z935,Z935⟩,⟨Z2318,(R Z7330 u83 83),Z2318,Z2318⟩,Z3460,Z5105⟩⟩,⟨⟨⟨Z88,Z5519,Z88,Z88⟩,⟨Z1452,Z6567,Z1452,Z1452⟩,Z2750,Z3800⟩,⟨⟨Z471,Z5774,Z471,Z471⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z6777 u68 68) u83 83),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u127 Z3051 127),(R (R Z4795 u72 72) u86 86)⟩,⟨⟨Z711,Z6063,Z711,Z711⟩,⟨(R (R u40 (R Z2051 u38 38) 40) u56 56),(R (R Z6979 u92 92) u116 116),(R (R u40 (R Z2051 u38 38) 40) u56 56),(R (R u40 (R Z2051 u38 38) 40) u56 56)⟩,(R u127 Z3258 127),Z4978⟩,⟨⟨Z1084,(R Z6304 u92 92),Z1084,Z1084⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z7368 u83 83),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3559,(R Z5140 u96 96)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z5586,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1507,(R Z6663 u116 116),Z1507,Z1507⟩,(R u127 (R u120 Z2837 120) 127),Z3866⟩,⟨⟨Z506,Z5855,Z506,Z506⟩,⟨Z1815,(R (R (R Z6826 u68 68) u92 92) u116 116),Z1815,Z1815⟩,Z3124,(R (R Z4858 u72 72) u96 96)⟩,⟨⟨(R u79 Z745 79),(R Z6108 u83 83),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z7036,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R u127 (R u120 Z3298 120) 127),(R Z5010 u96 96)⟩,⟨⟨Z1262,Z6410,Z1262,Z1262⟩,⟨(R u49 Z2514 49),Z7596,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3632,Z5183⟩⟩,⟨⟨⟨Z261,(R Z5653 u96 96),Z261,Z261⟩,⟨Z1545,(R Z6704 u116 116),Z1545,Z1545⟩,(R u113 Z2952 113),(R Z4263 u86 86)⟩,⟨⟨Z567,(R Z5972 u68 68),Z567,Z567⟩,⟨Z1885,(R (R Z6881 u68 68) u116 116),Z1885,Z1885⟩,Z3188,(R Z4899 u72 72)⟩,⟨⟨(R u15 Z763 15),Z6148,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z7118,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3372,Z5053⟩,⟨⟨Z1301,(R (R Z6480 u92 92) u110 110),Z1301,Z1301⟩,⟨(R u49 Z2547 49),(R Z7650 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3692,(R (R Z5352 u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5367 u86 86) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1322 82),(R Z6490 u92 92),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u113 Z2575 113),(R Z7666 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3706⟩,⟨⟨(R u102 Z291 102),Z5671,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1552 u86 86) u96 96),Z6711,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,Z2961,Z4636⟩,⟨⟨Z618,(R Z5988 u68 68),Z618,Z618⟩,⟨Z1897,(R Z6889 u92 92),Z1897,Z1897⟩,Z3198,Z4908⟩,⟨⟨(R u15 Z768 15),Z6162,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z7126,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3412,(R (R Z5077 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5417 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1395,Z6547,Z1395,Z1395⟩,⟨Z2700,(R Z7709 u116 116),Z2700,Z2700⟩,Z3765⟩,⟨⟨(R u1 Z421 1),(R Z5738 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6745 u68 68) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3006,(R Z4758 u72 72)⟩,⟨⟨Z686,Z6030,Z686,Z686⟩,⟨(R u40 Z1978 40),Z6960,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u63 Z3247 63),(R Z4953 u87 87)⟩,⟨⟨Z1025,(R Z6264 u83 83),Z1025,Z1025⟩,⟨(R Z2343 u110 110),(R (R Z7335 u83 83) u92 92),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3503,(R Z5116 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5538 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1482,Z6596,Z1482,Z1482⟩,(R Z2778 u38 38),Z3823⟩,⟨⟨(R Z484 u42 42),Z5784,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1796,(R Z6812 u68 68),Z1796,Z1796⟩,(R u127 Z3063 127),(R (R Z4815 u72 72) u96 96)⟩,⟨⟨(R Z721 u110 110),Z6080,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z2096,(R Z6989 u116 116),Z2096,Z2096⟩,(R u63 Z3265 63),Z4986⟩,⟨⟨(R Z1100 u24 24),Z6316,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7423 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3578,Z5149⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5604 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1512,Z6670,Z1512,Z1512⟩,(R u120 (R u88 Z2900 88) 120),Z3879⟩,⟨⟨(R u15 Z531 15),Z5882,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1822,(R (R Z6835 u68 68) u110 110),Z1822,Z1822⟩,(R u127 Z3152 127),(R Z4867 u72 72)⟩,⟨⟨(R u79 Z750 79),(R Z6124 u92 92),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z7095 u92 92),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,Z3323,Z5020⟩,⟨⟨(R Z1283 u81 81),Z6446,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u113 Z2526 113),(R Z7631 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3641,(R (R Z5314 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5374 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z1334 82),Z6496,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u49 Z2597 49),(R (R Z7684 u92 92) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3724⟩,⟨⟨(R u15 Z315 15),Z5701,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6718 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2987,(R (R Z4735 u72 72) u86 86)⟩,⟨⟨(R u79 Z645 79),(R Z5996 u68 68),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1906 102),Z6899,(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3208,Z4916⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z6167,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z7162,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3418,(R Z5083 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5442 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1401,(R Z6558 u116 116),Z1401,Z1401⟩,⟨(R u49 Z2717 49),(R Z7795 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3773⟩,⟨⟨(R u65 Z446 65),(R Z5749 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z6766 u68 68) u83 83),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,Z3013,(R Z4764 u72 72)⟩,⟨⟨Z691,Z6043,Z691,Z691⟩,⟨(R Z2025 u104 104),Z6969,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3251 127),Z4966⟩,⟨⟨Z1039,(R (R Z6284 u83 83) u116 116),Z1039,Z1039⟩,⟨Z2351,(R (R Z7341 u83 83) u92 92),Z2351,Z2351⟩,Z3530,Z5126⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5550,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1497,(R Z6620 u116 116),Z1497,Z1497⟩,(R u102 Z2787 102),Z3848⟩,⟨⟨(R u106 Z495 106),Z5826,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1801,(R Z6817 u68 68),Z1801,Z1801⟩,Z3082,(R Z4828 u72 72)⟩,⟨⟨(R u15 Z730 15),(R Z6092 u116 116),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2108 u42 42),(R Z7013 u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3271 63),(R Z4991 u96 96)⟩,⟨⟨Z1235,(R Z6338 u116 116),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7433 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3614,Z5155⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5615,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1516,(R (R Z6692 u110 110) u116 116),Z1516,Z1516⟩,(R u49 Z2921 49),Z3886⟩,⟨⟨(R u79 Z550 79),(R Z5956 u68 68),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u40 Z1830 40),(R Z6839 u68 68),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u127 Z3163 127),(R Z4882 u72 72)⟩,⟨⟨(R u79 Z754 79),Z6131,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2211 u44 44),(R Z7108 u92 92),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3349,Z5035⟩,⟨⟨Z1288,(R Z6454 u92 92),Z1288,Z1288⟩,⟨(R u113 Z2534 113),(R Z7635 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3661,(R Z5338 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5381 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1344,(R Z6524 u116 116),Z1344,Z1344⟩,⟨(R u113 Z2634 113),Z7691,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3742⟩,⟨⟨(R u79 Z344 79),(R Z5712 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1629,(R (R Z6727 u68 68) u110 110),Z1629,Z1629⟩,(R u106 Z2994 106),(R Z4741 u72 72)⟩,⟨⟨(R u79 Z656 79),(R (R Z6016 u68 68) u110 110),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z1960 102),(R Z6921 u83 83),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R Z3224 u110 110),(R Z4938 u86 86)⟩,⟨⟨(R u84 (R u82 Z904 82) 84),(R Z6242 u83 83),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z2302,Z7172,Z2302,Z2302⟩,Z3437,(R Z5092 u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5510 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1410,Z6563,Z1410,Z1410⟩,(R u113 Z2733 113),Z3795⟩,⟨⟨(R u65 Z452 65),Z5764,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6773 u68 68) u83 83),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u63 Z3037 63),(R (R (R Z4788 u72 72) u86 86) u96 96)⟩,⟨⟨Z702,Z6058,Z702,Z702⟩,⟨(R u40 Z2037 40),(R Z6974 u92 92),(R u40 Z2037 40),(R u40 Z2037 40)⟩,(R u127 Z3255 127),Z4974⟩,⟨⟨(R (R (R Z1072 u81 81) u86 86) u87 87),(R Z6291 u83 83),(R (R (R Z1072 u81 81) u86 86) u87 87),(R (R (R Z1072 u81 81) u86 86) u87 87)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z7350 u83 83) u116 116),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3540,Z5136⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5579,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1502,(R Z6659 u110 110),Z1502,Z1502⟩,(R u102 Z2796 102),Z3861⟩,⟨⟨Z502,Z5834,Z502,Z502⟩,⟨Z1812,(R (R Z6821 u68 68) u92 92),Z1812,Z1812⟩,(R u108 Z3100 108),(R (R Z4851 u72 72) u96 96)⟩,⟨⟨(R u79 Z742 79),Z6099,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z2116 106),(R Z7033 u110 110),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3293 127),(R Z5004 u96 96)⟩,⟨⟨Z1257,Z6348,Z1257,Z1257⟩,⟨(R u49 Z2509 49),(R (R Z7574 u92 92) u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3618,Z5168⟩⟩,⟨⟨⟨Z244,Z5645,Z244,Z244⟩,⟨Z1520,(R Z6700 u110 110),Z1520,Z1520⟩,(R u113 Z2943 113),Z4104⟩,⟨⟨(R u79 Z557 79),(R (R Z5966 u68 68) u83 83),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u108 Z1846 108),(R Z6872 u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3175,(R Z4894 u72 72)⟩,⟨⟨(R u15 Z760 15),Z6140,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 Z2223 108),(R (R Z7115 u92 92) u116 116),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3355,Z5049⟩,⟨⟨Z1295,(R Z6472 u92 92),Z1295,Z1295⟩,⟨(R u49 Z2543 49),(R Z7642 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3689,(R Z5348 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5408 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1388 u83 83) u92 92),Z6538,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R (R Z2670 u20 20) u56 56),Z7696,(R (R Z2670 u20 20) u56 56),(R (R Z2670 u20 20) u56 56)⟩,Z3758⟩,⟨⟨(R Z374 u24 24),(R Z5726 u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6732 u68 68) u83 83),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3002,(R Z4750 u72 72)⟩,⟨⟨(R u79 Z660 79),(R Z6024 u68 68),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z6930 u83 83),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,(R Z3228 u110 110),(R Z4942 u86 86)⟩,⟨⟨(R Z940 u20 20),(R Z6250 u83 83),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2319,(R Z7331 u83 83),Z2319,Z2319⟩,Z3463,Z5110⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5520,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1471,Z6568,Z1471,Z1471⟩,Z2753,Z3810⟩,⟨⟨Z480,Z5775,Z480,Z480⟩,⟨Z1765,(R (R Z6778 u68 68) u83 83),Z1765,Z1765⟩,(R u127 Z3056 127),(R (R Z4797 u72 72) u86 86)⟩,⟨⟨Z714,Z6064,Z714,Z714⟩,⟨(R u40 (R Z2052 u38 38) 40),(R Z6980 u92 92),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,(R u127 Z3259 127),Z4979⟩,⟨⟨Z1085,Z6308,Z1085,Z1085⟩,⟨Z2401,(R Z7369 u83 83),Z2401,Z2401⟩,Z3560,(R Z5143 u96 96)⟩⟩,⟨⟨⟨Z194,Z5596,Z194,Z194⟩,⟨Z1508,(R Z6664 u116 116),Z1508,Z1508⟩,(R u127 (R u120 Z2840 120) 127),Z3868⟩,⟨⟨Z512,Z5859,Z512,Z512⟩,⟨Z1817,(R (R Z6827 u68 68) u92 92),Z1817,Z1817⟩,(R u63 Z3127 63),(R Z4862 u72 72)⟩,⟨⟨(R u79 Z746 79),Z6110,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z7056 u83 83) u92 92),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3317,(R Z5011 u96 96)⟩,⟨⟨Z1264,Z6412,Z1264,Z1264⟩,⟨(R u49 Z2515 49),Z7611,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3633,Z5185⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5655 u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z6706 u116 116),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,(R u113 Z2953 113),Z4416⟩,⟨⟨Z579,(R Z5980 u68 68),Z579,Z579⟩,⟨(R Z1892 u38 38),(R (R Z6882 u68 68) u116 116),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3194,(R Z4900 u72 72)⟩,⟨⟨(R u15 Z764 15),(R Z6155 u110 110),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z7119,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3375,Z5056⟩,⟨⟨Z1304,(R (R Z6482 u92 92) u116 116),Z1304,Z1304⟩,⟨(R u49 Z2549 49),(R Z7651 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3694,(R Z5353 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5369 u86 86) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1323 82),(R Z6491 u92 92),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7675 u92 92) u116 116),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3716⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z5682,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6712,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2965,Z4680⟩,⟨⟨(R u15 Z621 15),(R Z5990 u68 68),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1899 102),Z6890,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3199,Z4909⟩,⟨⟨(R u79 Z785 79),Z6163,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z7127,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3413,(R Z5078 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5429 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1397,Z6548,Z1397,Z1397⟩,⟨(R u49 Z2706 49),(R (R Z7727 u110 110) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3767⟩,⟨⟨(R u1 Z424 1),(R Z5743 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6746 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u106 Z3007 106),(R Z4760 u72 72)⟩,⟨⟨Z688,Z6032,Z688,Z688⟩,⟨(R u40 Z1980 40),Z6965,(R u40 Z1980 40),(R u40 Z1980 40)⟩,(R u127 Z3248 127),(R Z4954 u87 87)⟩,⟨⟨Z1027,(R Z6272 u83 83),Z1027,Z1027⟩,⟨(R Z2344 u110 110),(R (R Z7337 u83 83) u92 92),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3505,Z5117⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5540 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1494,Z6607,Z1494,Z1494⟩,(R (R Z2779 u38 38) u56 56),Z3830⟩,⟨⟨(R Z485 u42 42),Z5785,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1797,(R (R Z6814 u68 68) u110 110),Z1797,Z1797⟩,Z3068,(R Z4824 u72 72)⟩,⟨⟨(R Z722 u110 110),(R Z6088 u110 110),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z2104 u42 42),Z6990,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u63 Z3267 63),Z4987⟩,⟨⟨(R (R Z1102 u18 18) u24 24),Z6326,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7424 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3589,Z5151⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5606 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1513,Z6671,Z1513,Z1513⟩,(R u120 (R (R Z2906 u104 104) u116 116) 120),Z3880⟩,⟨⟨(R u79 Z539 79),(R Z5890 u83 83),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u40 Z1824 40),(R (R Z6836 u68 68) u116 116),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u127 Z3153 127),(R Z4877 u72 72)⟩,⟨⟨(R u79 Z751 79),Z6126,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2182 106),Z7096,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3324,Z5030⟩,⟨⟨(R Z1285 u81 81),Z6448,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u113 Z2527 113),Z7632,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3642,(R (R Z5317 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5377 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1337 u92 92),Z6510,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u49 Z2598 49),(R (R Z7685 u92 92) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3737⟩,⟨⟨(R u15 Z318 15),Z5704,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6719 u68 68) u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2989 u42 42),(R Z4737 u72 72)⟩,⟨⟨(R u79 Z646 79),(R Z6006 u68 68),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1923,Z6900,Z1923,Z1923⟩,Z3212,Z4917⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6168,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z7169 u110 110),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3420,(R Z5084 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5443 u87 87) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1404,(R Z6559 u116 116),Z1404,Z1404⟩,(R u49 Z2719 49),Z3774⟩,⟨⟨(R u65 Z447 65),(R Z5752 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R (R Z6767 u68 68) u83 83) u92 92),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u63 Z3023 63),(R Z4766 u72 72)⟩,⟨⟨Z695,Z6052,Z695,Z695⟩,⟨(R Z2027 u104 104),Z6970,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3252 127),Z4967⟩,⟨⟨Z1048,(R Z6286 u83 83),Z1048,Z1048⟩,⟨Z2352,(R (R Z7342 u83 83) u92 92),Z2352,Z2352⟩,Z3531,(R Z5127 u96 96)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z5562,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1499,Z6623,Z1499,Z1499⟩,(R u120 Z2790 120),Z3854⟩,⟨⟨Z497,Z5828,Z497,Z497⟩,⟨Z1808,(R (R Z6818 u68 68) u92 92),Z1808,Z1808⟩,Z3086,(R Z4834 u72 72)⟩,⟨⟨(R u15 Z732 15),Z6094,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z2110 106),(R Z7024 u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u63 Z3274 63),Z5000⟩,⟨⟨Z1241,(R Z6339 u116 116),Z1241,Z1241⟩,⟨Z2454,Z7434,Z2454,Z2454⟩,Z3615,Z5156⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5630,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1517,(R Z6695 u110 110),Z1517,Z1517⟩,(R u49 Z2930 49),(R Z3973 u72 72)⟩,⟨⟨(R u79 Z551 79),(R Z5958 u68 68),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u40 Z1831 40),(R (R Z6845 u68 68) u116 116),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u127 Z3164 127),(R Z4889 u72 72)⟩,⟨⟨(R u79 Z757 79),Z6132,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2212 u44 44),(R Z7110 u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3351,Z5042⟩,⟨⟨Z1291,(R Z6456 u92 92),Z1291,Z1291⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7639 u92 92) u110 110),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3663,(R Z5339 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5393 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1345,Z6526,Z1345,Z1345⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z7693 u110 110),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3745⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5713 u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1630 u24 24),(R (R Z6728 u68 68) u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2995,(R Z4745 u72 72)⟩,⟨⟨(R u79 Z657 79),(R (R Z6018 u68 68) u116 116),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1969 102),(R Z6926 u83 83),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3225,(R Z4939 u86 86)⟩,⟨⟨(R u84 (R u82 Z905 82) 84),(R Z6244 u83 83),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z2303,(R (R Z7295 u83 83) u92 92),Z2303,Z2303⟩,Z3439,Z5103⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5511,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1413,Z6564,Z1413,Z1413⟩,(R u113 Z2744 113),Z3797⟩,⟨⟨Z455,Z5766,Z455,Z455⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R (R Z6775 u68 68) u83 83) u110 110),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u127 Z3045 127),(R (R Z4789 u72 72) u86 86)⟩,⟨⟨Z705,Z6060,Z705,Z705⟩,⟨(R u40 Z2039 40),(R Z6976 u92 92),(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u127 Z3256 127),Z4975⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z6292 u83 83),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7351 u83 83),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3553,Z5137⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5582,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1503,(R Z6660 u110 110),Z1503,Z1503⟩,(R u63 Z2826 63),Z3863⟩,⟨⟨(R u106 Z503 106),Z5837,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1813,(R (R Z6823 u68 68) u92 92),Z1813,Z1813⟩,(R u108 Z3109 108),(R (R Z4855 u72 72) u96 96)⟩,⟨⟨(R u79 Z743 79),Z6100,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2135,(R Z7034 u116 116),Z2135,Z2135⟩,(R u127 (R u120 Z3295 120) 127),(R Z5007 u96 96)⟩,⟨⟨Z1259,(R Z6404 u92 92),Z1259,Z1259⟩,⟨(R u49 Z2510 49),(R Z7577 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3619,Z5170⟩⟩,⟨⟨⟨Z247,Z5648,Z247,Z247⟩,⟨Z1532,(R Z6702 u116 116),Z1532,Z1532⟩,(R u113 Z2946 113),Z4108⟩,⟨⟨Z562,(R (R Z5968 u68 68) u83 83),Z562,Z562⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6873 u68 68),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,Z3177,(R Z4896 u72 72)⟩,⟨⟨(R u15 Z761 15),Z6146,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 Z2224 108),(R Z7116 u92 92),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3357,Z5050⟩,⟨⟨Z1298,(R (R Z6478 u92 92) u110 110),Z1298,Z1298⟩,⟨(R u49 Z2544 49),(R (R Z7648 u92 92) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3690,(R Z5350 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5411 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1389 u83 83) u92 92),Z6539,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R Z2671 u20 20),(R Z7701 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3759⟩,⟨⟨Z406,(R Z5728 u96 96),Z406,Z406⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6735 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u106 Z3003 106),(R (R Z4752 u72 72) u86 86)⟩,⟨⟨Z671,(R Z6026 u68 68),Z671,Z671⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6931 u83 83),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R Z3229 u110 110),(R Z4948 u86 86)⟩,⟨⟨(R Z941 u20 20),(R Z6252 u83 83),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2321,(R (R Z7332 u83 83) u92 92),Z2321,Z2321⟩,Z3465,Z5111⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5530,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1478,(R Z6591 u116 116),Z1478,Z1478⟩,(R (R Z2774 u38 38) u56 56),Z3811⟩,⟨⟨(R Z481 u42 42),Z5779,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1770,(R (R Z6781 u68 68) u92 92),Z1770,Z1770⟩,(R u127 Z3057 127),(R (R Z4798 u72 72) u86 86)⟩,⟨⟨Z718,Z6071,Z718,Z718⟩,⟨(R (R u40 (R Z2053 u38 38) 40) u56 56),(R Z6981 u92 92),(R (R u40 (R Z2053 u38 38) 40) u56 56),(R (R u40 (R Z2053 u38 38) 40) u56 56)⟩,(R u127 Z3260 127),(R Z4980 u96 96)⟩,⟨⟨Z1086,Z6310,Z1086,Z1086⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7395 u83 83) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3561,(R Z5144 u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5598 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1509,Z6666,Z1509,Z1509⟩,(R u127 Z2846 127),Z3874⟩,⟨⟨(R u15 Z518 15),Z5864,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1818,(R (R Z6828 u68 68) u92 92),Z1818,Z1818⟩,(R u63 Z3128 63),(R Z4863 u72 72)⟩,⟨⟨(R u79 Z747 79),Z6112,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z2170 106),(R Z7057 u83 83),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3318,Z5015⟩,⟨⟨Z1267,Z6428,Z1267,Z1267⟩,⟨(R u49 Z2518 49),Z7622,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3635,Z5188⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5659 u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6707 u116 116),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,(R u113 Z2955 113),Z4423⟩,⟨⟨(R Z588 u44 44),(R (R Z5982 u68 68) u92 92),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1893 u38 38),(R Z6883 u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3195,(R Z4903 u72 72)⟩,⟨⟨(R u15 Z765 15),(R Z6156 u110 110),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z7120,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3376,(R Z5074 u86 86)⟩,⟨⟨Z1307,(R (R Z6484 u92 92) u116 116),Z1307,Z1307⟩,⟨(R u113 Z2572 113),(R (R Z7657 u92 92) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3697,(R Z5361 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17860 ok17860)
