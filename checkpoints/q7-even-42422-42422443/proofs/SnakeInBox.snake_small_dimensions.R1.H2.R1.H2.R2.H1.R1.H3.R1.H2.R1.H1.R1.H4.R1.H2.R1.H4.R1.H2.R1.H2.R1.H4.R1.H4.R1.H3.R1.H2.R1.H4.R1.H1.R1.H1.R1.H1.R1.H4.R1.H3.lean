import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s34438 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8658034801) (lf 6567788564747913576460) (lf 90117)) (node (lf 270359) (lf 13086752808) (lf 1098969576329019430) (lf 270359)) (node (lf 94905178124557991190806554) (lf 9150593950447406153752) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1679517) (lf 1004392886252634124) (lf 1679517) (lf 1679517))) (node (node (lf 2751668233) (lf 3440943) (lf 76973062357004) (lf 2751668233)) (node (lf 30239321546759) (lf 1135014320695902262) (lf 945853785262669874) (lf 30239321546759)) (node (lf 1663171) (lf 1135006070465789992) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 122607492595762) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892968591) (lf 3440993) (lf 9002893894868871446548) (lf 13892968591)) (node (lf 16174669969) (lf 1008926174237950042) (lf 7748542345840383574084) (lf 16174669969)) (node (lf 1679437) (lf 9150503893848021368884) (lf 1679437) (lf 1679437)) (node (lf 16443662515) (lf 134148203995224) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642887) (lf 1116999919636250640) (lf 7305793448880598712356) (lf 14429642887)) (node (lf 134702591025301) (lf 8855364976076177129488) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443400389) (lf 8043708269816829296716) (lf 16443400389) (lf 16443400389)) (node (lf 136905708437688) (lf 7305712368694143107080) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 1335443) (lf 3219847) (lf 765688909446594572) (lf 1335443)) (node (lf 1269911) (lf 138551552344104) (lf 882798990822244394) (lf 1269911)) (node (lf 4362575931) (lf 7527082315773431414812) (lf 4362575931) (lf 4362575931)) (node (lf 12987084341976450662432) (lf 1004403881905946644) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 9597722763) (lf 3359035) (lf 7231862348601457147924) (lf 9597722763)) (node (lf 31338833174565) (lf 112163272884288) (lf 7748515317645549535288) (lf 31338833174565)) (node (lf 118211393151111) (lf 123151745286184) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 1004413780195098684) (lf 7181262891) (lf 7181262891))) (node (node (lf 10805715081) (lf 3457393) (lf 6567788577942053109796) (lf 10805715081)) (node (lf 100617462112403) (lf 684626310882066448) (lf 1098986069003436100) (lf 100617462112403)) (node (lf 13758980237) (lf 918834384642506806) (lf 13758980237) (lf 13758980237)) (node (lf 16712114419) (lf 630578719991365640) (lf 16712114419) (lf 16712114419))) (node (node (lf 101715631349909) (lf 927848735823216664) (lf 909817291930681380) (lf 101715631349909)) (node (lf 101717107957927) (lf 8855139800492854706200) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 9298276018015710412876) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 7305793433487435923464) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11074084997) (lf 3277077) (lf 828739303156154380) (lf 11074084997)) (node (lf 6509830169) (lf 1135002774548742190) (lf 9002956957358282653738) (lf 6509830169)) (node (lf 8389107765) (lf 1116978477548437532) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 1004403882979688484) (lf 1925351) (lf 1925351))) (node (node (lf 1946263557) (lf 3293509) (lf 7453250299084138692628) (lf 1946263557)) (node (lf 7181131819) (lf 138551552344128) (lf 1098979471933505592) (lf 7181131819)) (node (lf 5973352517) (lf 1008926169741606952) (lf 5973352517) (lf 5973352517)) (node (lf 110016824881924623630630988) (lf 122608834707526) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1220629) (lf 3187075) (lf 765702101975515172) (lf 1220629)) (node (lf 33538661834789) (lf 1008885487810969616) (lf 111057922883658) (lf 33538661834789)) (node (lf 62127843434573) (lf 1080966172667019322) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023543) (lf 6789140484234552836104) (lf 2023543) (lf 2023543))) (node (node (lf 10537361547) (lf 819744752848519196) (lf 6936741474914936373286) (lf 10537361547)) (node (lf 66524279136309) (lf 8264952076524132401176) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769369) (lf 9298140915524447191126) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980549821) (lf 74774039101448) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 882782499758440460) (lf 9597689991)) (node (lf 1368227) (lf 837769597188259894) (lf 846774593728774194) (lf 1368227)) (node (lf 516143) (lf 9150666010240467468316) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 1004418176765280294) (lf 7852630117) (lf 7852630117))) (node (node (lf 1140973579) (lf 3227987) (lf 828743701202665492) (lf 1140973579)) (node (lf 7315169293) (lf 981897979403911246) (lf 103359999246396) (lf 7315169293)) (node (lf 58829979623499) (lf 819754092523339828) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 14965997648) (lf 1974385) (lf 1974385))) (node (node (lf 12147990677) (lf 89619861667856) (lf 9002812838871671652388) (lf 12147990677)) (node (lf 93091568025198314593337364) (lf 8264979093723850162192) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965201) (lf 1135019264605519936) (lf 7583965201) (lf 7583965201)) (node (lf 66528306077785) (lf 747672311913824264) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10478020867438799912972) (lf 1008913529384468508) (lf 882796792335859750) (lf 10478020867438799912972)) (node (lf 66524279021593) (lf 1134990677303099416) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101288653) (lf 1004392885984198664) (lf 15101288653) (lf 15101288653)) (node (lf 2105567) (lf 666609717912698892) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1106053) (lf 8657969217) (lf 7748380185467472363532) (lf 1106053)) (node (lf 221207) (lf 117660831105064) (lf 7305739408983605051434) (lf 221207)) (node (lf 138001394393259) (lf 819740897712603164) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 1004406080392364044) (lf 1826911) (lf 1826911))) (node (node (lf 684626317392527492) (lf 3195187) (lf 9002956940865608237068) (lf 684626317392527492)) (node (lf 88858040197222780681601030) (lf 918841538850160698) (lf 1098976173398622258) (lf 88858040197222780681601030)) (node (lf 5167947781) (lf 1008906378532012072) (lf 5167947781) (lf 5167947781)) (node (lf 66528037642343) (lf 1004406083345154104) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10035172900632860393480) (lf 3539297) (lf 909808495569223700) (lf 10035172900632860393480)) (node (lf 16107552912) (lf 1135026963804553306) (lf 945863679390908484) (lf 16107552912)) (node (lf 59928551710789) (lf 9150512901047276126260) (lf 59928551710789) (lf 59928551710789)) (node (lf 16309182643) (lf 134148204068959) (lf 16309182643) (lf 16309182643))) (node (node (lf 48929945346057) (lf 107212584583192) (lf 882795692824231972) (lf 48929945346057)) (node (lf 134702322458773) (lf 8265105194513416765456) (lf 134702322458773) (lf 134702322458773)) (node (lf 1613973) (lf 9298086866831360507980) (lf 1613973) (lf 1613973)) (node (lf 8389615707) (lf 6936804508817045258248) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 872488965) (lf 3326211) (lf 6936777489418304241676) (lf 872488965)) (node (lf 1237135) (lf 837765199141748782) (lf 882798992701292586) (lf 1237135)) (node (lf 33539064504349) (lf 819740898383806492) (lf 33539064504349) (lf 33539064504349)) (node (lf 843877) (lf 1004411578487455764) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 3506491) (lf 738671709728833556) (lf 11476787339)) (node (lf 57728185999399) (lf 117660831105088) (lf 891813886658396216) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 927853678659469352) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250155) (lf 122608163848252) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570207763) (lf 3178869) (lf 7305658340891777351716) (lf 5570207763)) (node (lf 102816619585683) (lf 6641530507245635469328) (lf 945864778902536262) (lf 102816619585683)) (node (lf 100949364644900102929465414) (lf 1116992771199598646) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662517) (lf 9002641686692668473352) (lf 16443662517) (lf 16443662517))) (node (node (lf 720660063086346376) (lf 981891931351760920) (lf 90167201890340) (lf 720660063086346376)) (node (lf 135802102669479) (lf 837753097467265048) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917328870719638) (lf 8265123242996786741326) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 70926889558125) (lf 882780300735184904) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 7453331359479384997900) (lf 13221601413)) (node (lf 10805813401) (lf 878304193998700596) (lf 1098971775352274986) (lf 10805813401)) (node (lf 139100906021045) (lf 8043699236229295472668) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990891) (lf 1004413778584485924) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093899) (lf 3490121) (lf 6789203541226405904404) (lf 112710479093899)) (node (lf 1053944579064422562) (lf 963882483530252364) (lf 882808886426894396) (lf 1053944579064422562)) (node (lf 5973254153) (lf 1117015860944044072) (lf 5973254153) (lf 5973254153)) (node (lf 7449960527) (lf 122608834904134) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182836929063844724740) (lf 3416479) (lf 765702103854563364) (lf 10182836929063844724740)) (node (lf 64324987412517) (lf 6715425569931664982032) (lf 7248478288) (lf 64324987412517)) (node (lf 5436465169) (lf 8265069188806141919290) (lf 5436465169) (lf 5436465169)) (node (lf 16712130803) (lf 7453223270889304653832) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111123) (lf 89620667170844) (lf 801732000385220646) (lf 14698111123)) (node (lf 31339772715033) (lf 819738699360550936) (lf 31339772715033) (lf 31339772715033)) (node (lf 12765570287405265141786) (lf 9298276023513268551766) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1056879) (lf 74774039298056) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 891789697402585100) (lf 11208351879)) (node (lf 3557105701) (lf 918841538581725238) (lf 7748515314347014651954) (lf 3557105701)) (node (lf 11806208975238779568160) (lf 918829986595848232) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564517) (lf 1004403883382341674) (lf 7852564517) (lf 7852564517))) (node (node (lf 5301723147) (lf 3359063) (lf 7231970434992514236436) (lf 5301723147)) (node (lf 1351139265865924620) (lf 1080977173353726030) (lf 103361073053756) (lf 1351139265865924620)) (node (lf 99740291179273090748661770) (lf 9150422829054728552500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577380161132323242064) (lf 14966161488) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3691192343) (lf 837759150552727568) (lf 828752497295687716) (lf 3691192343)) (node (lf 134702591025331) (lf 1008885487811166224) (lf 134702591025331) (lf 134702591025331)) (node (lf 50033618214931) (lf 1117005965339246656) (lf 50033618214931) (lf 50033618214931)) (node (lf 66527500640313) (lf 6789167505832317108232) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12684861595) (lf 1116999920441557020) (lf 909818390100131878) (lf 12684861595)) (node (lf 136901614297269) (lf 8265060162915189489688) (lf 136901614297269) (lf 136901614297269)) (node (lf 2072795) (lf 882780300131205128) (lf 2072795) (lf 2072795)) (node (lf 2056415) (lf 6789140486433576091660) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1597573) (lf 17249050849) (lf 9002758782482003574796) (lf 1597573)) (node (lf 516119) (lf 123156241842216) (lf 828755797172748330) (lf 516119)) (node (lf 138001260044443) (lf 963856087935942684) (lf 138001260044443) (lf 138001260044443)) (node (lf 778319) (lf 122604942393356) (lf 778319) (lf 778319))) (node (node (lf 83572548509830) (lf 3326259) (lf 76973062553612) (lf 83572548509830)) (node (lf 88859811120685952352403462) (lf 981886984287633466) (lf 846777890384609336) (lf 88859811120685952352403462)) (node (lf 15369543813) (lf 918836583665713192) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642281) (lf 1004418177973239864) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10035389081661512728584) (lf 3342691) (lf 1098959680724140052) (lf 10035389081661512728584)) (node (lf 30240126951443) (lf 1117015863829921888) (lf 1098986069003206724) (lf 30240126951443)) (node (lf 44535388872717) (lf 9150566944242804670516) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727597867061) (lf 6051162634893771505672) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 48932092846101) (lf 819744752580083736) (lf 891802891542118436) (lf 48932092846101)) (node (lf 9002839869819446395028) (lf 8855446040869469945872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 9150548943038434689100) (lf 1761367) (lf 1761367)) (node (lf 8255266907) (lf 828737105206640648) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 1409392645) (lf 3375377) (lf 801717706465624076) (lf 1409392645)) (node (lf 1826959) (lf 918841538044854318) (lf 891806191956049962) (lf 1826959)) (node (lf 68723570860061) (lf 7527109337371195686940) (lf 68723570860061) (lf 68723570860061)) (node (lf 843843) (lf 81370236518420) (lf 843843) (lf 843843))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 6936723450620822208532) (lf 7453250302387237781643)) (node (lf 57727112224777) (lf 123156241842240) (lf 909828287046959160) (lf 57727112224777)) (node (lf 7047012421) (lf 1117004865827602472) (lf 7047012421) (lf 7047012421)) (node (lf 8389501035) (lf 122608700489796) (lf 8389501035) (lf 8389501035))) (node (node (lf 12013707411) (lf 3252619) (lf 747687705076613156) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 8264843985735028801552) (lf 108858631192646) (lf 8929043885775664726162)) (node (lf 113813078204559) (lf 8265105215404137693238) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114405) (lf 6936642379230459625480) (lf 16712114405) (lf 16712114405))) (node (node (lf 828750302635262088) (lf 1116982327987077144) (lf 90166933520420) (lf 828750302635262088)) (node (lf 9076653869361651925158) (lf 1008889885857480728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 8855446074954330406990) (lf 6510288983) (lf 6510288983)) (node (lf 14020102025499227619388) (lf 891787498916200456) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 7231862348606289805445) (lf 3473693) (lf 846753702739410956) (lf 7231862348606289805445)) (node (lf 15100813457) (lf 927840490224205876) (lf 828760193340211250) (lf 15100813457)) (node (lf 138551150198964) (lf 9298077833243826683932) (lf 138551150198964) (lf 138551150198964)) (node (lf 1990819) (lf 122606553071652) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093893) (lf 3457357) (lf 801722102901522452) (lf 112710479093893)) (node (lf 4093992997) (lf 1008918479804039244) (lf 882808888305942588) (lf 4093992997)) (node (lf 7047094281) (lf 1135043453861691432) (lf 7047094281) (lf 7047094281)) (node (lf 16175194319) (lf 122609103142986) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516071190675) (lf 3359103) (lf 7231925407792333471780) (lf 99516071190675)) (node (lf 64325524332597) (lf 9150395787665754980368) (lf 134148204101712) (lf 64325524332597)) (node (lf 6510223437) (lf 9298167921729048674362) (lf 6510223437) (lf 6510223437)) (node (lf 16577880279) (lf 738665112927502344) (lf 16577880279) (lf 16577880279))) (node (node (lf 8043618171440365453450) (lf 918820090991370268) (lf 828753597881057318) (lf 8043618171440365453450)) (node (lf 35737953542169) (lf 837753097870065688) (lf 35737953542169) (lf 35737953542169)) (node (lf 16846119123) (lf 9150666047623862812768) (lf 16846119123) (lf 16846119123)) (node (lf 1007711) (lf 6272559594774731063308) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13356032135) (lf 3375401) (lf 9002902897670079692812) (lf 13356032135)) (node (lf 88255274414891845003001860) (lf 981884785264377910) (lf 7453376416366379712562) (lf 88255274414891845003001860)) (node (lf 11806492703664705568800) (lf 98960341893160) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15369543845) (lf 93464864358442) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956875) (lf 3359067) (lf 846758099712180244) (lf 9731956875)) (node (lf 11142328850567594819598) (lf 1135020368882270286) (lf 1098981670956892220) (lf 11142328850567594819598)) (node (lf 129206509478091) (lf 1008905279020466228) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990771) (lf 115455701016658) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 918841536031588368) (lf 7231970443788607258660) (lf 5838921751)) (node (lf 99517816152213) (lf 7600977371862391160848) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698602707) (lf 1008926169741606976) (lf 14698602707) (lf 14698602707)) (node (lf 113643491687329514818043960) (lf 7453250292487068925960) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805813389) (lf 107214061027368) (lf 1098969576328790054) (lf 10805813389)) (node (lf 136351858475188) (lf 8043708241229526974488) (lf 136351858475188) (lf 136351858475188)) (node (lf 16980336797) (lf 74773166686216) (lf 16980336797) (lf 16980336797)) (node (lf 1958111) (lf 7453223273088327909388) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1597575) (lf 1157563659344281824) (lf 7305676342096147333132) (lf 1597575)) (node (lf 1319063) (lf 131954482479144) (lf 846770195413827626) (lf 1319063)) (node (lf 9224227824150619963546) (lf 1116978477548240924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 1004392886789505044) (lf 1827023) (lf 1827023))) (node (node (lf 2885787659) (lf 3424567) (lf 6272631656766815633428) (lf 2885787659)) (node (lf 1035927981531652258) (lf 1116999922454822970) (lf 9002857885863061717048) (lf 1035927981531652258)) (node (lf 6912925767) (lf 112155286831144) (lf 6912925767) (lf 6912925767)) (node (lf 1925227) (lf 122607895412792) (lf 1925227) (lf 1925227))) (node (node (lf 9731956873) (lf 3244397) (lf 1098959680724205588) (lf 9731956873)) (node (lf 92484965266054652776169490) (lf 1117024662070427760) (lf 107759388000324) (lf 92484965266054652776169490)) (node (lf 12248998395249496195084) (lf 9150666023434607001652) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13724918087124272316468) (lf 6936606350433440595976) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 84122774184073) (lf 89620398735384) (lf 9002902910864219226148) (lf 84122774184073)) (node (lf 31339772796967) (lf 6862891440528599253016) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003847) (lf 9150593979034708475980) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599019) (lf 846751502105542664) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630683653) (lf 3490065) (lf 7231952416195958210572) (lf 4630683653)) (node (lf 4362346525) (lf 1008901984982138926) (lf 909820590197129258) (lf 4362346525)) (node (lf 4362575901) (lf 9297996768450533867548) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 1099000914557960212) (lf 1925349) (lf 1925349))) (node (node (lf 1140957189) (lf 3547567) (lf 6567806583544469602324) (lf 1140957189)) (node (lf 10920940896786378424328) (lf 131954482479168) (lf 1098979471933440056) (lf 10920940896786378424328)) (node (lf 5436399625) (lf 1117005965339246632) (lf 5436399625) (lf 5436399625)) (node (lf 8389533805) (lf 122608700686404) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013756563) (lf 3449251) (lf 6789167521225479897124) (lf 12013756563)) (node (lf 33538930286643) (lf 79169132494864) (lf 111057654382666) (lf 33538930286643)) (node (lf 1071978770998018190) (lf 9150593966940080570422) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104664461493) (lf 666607518889443336) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3959644171) (lf 89620666974236) (lf 1098968476817358884) (lf 3959644171)) (node (lf 1515577) (lf 6715425574329711493144) (lf 1515577) (lf 1515577)) (node (lf 5973401625) (lf 9298239990318203011150) (lf 5973401625) (lf 5973401625)) (node (lf 16980599029) (lf 909801898499457032) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 7453367388276404027404) (lf 2617319431)) (node (lf 319523) (lf 1008905283517022260) (lf 9002839868166017318962) (lf 319523)) (node (lf 138551150149788) (lf 8043744272225569259548) (lf 138551150149788) (lf 138551150149788)) (node (lf 7315726437) (lf 1004400584578973734) (lf 7315726437) (lf 7315726437))) (node (node (lf 918820095555379338) (lf 3457359) (lf 801722104780570644) (lf 918820095555379338)) (node (lf 7315365931) (lf 1117004870861127756) (lf 891816087292264508) (lf 7315365931)) (node (lf 12101532535098593296392) (lf 918829986595995694) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16040911055) (lf 1099000918181838922) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537345173) (lf 3506559) (lf 7748434241857140441124) (lf 10537345173)) (node (lf 33538661720085) (lf 7600878292670588829712) (lf 7248609368) (lf 33538661720085)) (node (lf 53331750395921) (lf 981896874993221696) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577650871) (lf 6936723444023752441864) (lf 16577650871) (lf 16577650871))) (node (node (lf 10477894764999764770828) (lf 963877533110681628) (lf 846767996390572070) (lf 10477894764999764770828)) (node (lf 66524279119897) (lf 963853888912883736) (lf 66524279119897) (lf 66524279119897)) (node (lf 120410684874907) (lf 122607895044152) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 7305577262904345001996) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1140924421) (lf 3522857) (lf 909804097522712588) (lf 1140924421)) (node (lf 1026919682161262724) (lf 1080971125167358006) (lf 9002920932959310135346) (lf 1026919682161262724)) (node (lf 614467) (lf 981883680853491752) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1004406082942500914) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222795) (lf 3539291) (lf 882786896194338836) (lf 11745222795)) (node (lf 11745419407) (lf 1080981571400237142) (lf 891820484265033796) (lf 11745419407)) (node (lf 8043708269824413548682) (lf 7600977391653600460852) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255332435) (lf 6980100184) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429659287) (lf 1008885487811190800) (lf 846766895805202468) (lf 14429659287)) (node (lf 103916265447573) (lf 8855355968876922372112) (lf 103916265447573) (lf 103916265447573)) (node (lf 8929206034056095482002) (lf 1117024657037197376) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283577) (lf 765686710691774472) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12684861589) (lf 107214463729704) (lf 91266713583654) (lf 12684861589)) (node (lf 1531963) (lf 9150548914451132366872) (lf 1531963) (lf 1531963)) (node (lf 16980385997) (lf 74773770788872) (lf 16980385997) (lf 16980385997)) (node (lf 8658067577) (lf 738667311682322444) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 155653) (lf 8658034785) (lf 6789149493632830849036) (lf 155653)) (node (lf 270351) (lf 112161125400616) (lf 801734199408476202) (lf 270351)) (node (lf 103916399648939) (lf 9150666008041444212760) (lf 103916399648939) (lf 103916399648939)) (node (lf 2072733) (lf 1004393985764278284) (lf 2072733) (lf 2072733))) (node (node (lf 79790579942186610048679940) (lf 3457327) (lf 1098955282677628940) (lf 79790579942186610048679940)) (node (lf 56628540153895) (lf 102265520652346) (lf 9002956961756329164850) (lf 56628540153895)) (node (lf 1728707) (lf 100059853537320) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 122607492726834) (lf 16577781959) (lf 16577781959))) (node (node (lf 7600842263877932630150) (lf 3473761) (lf 7453376399873705295892) (lf 7600842263877932630150)) (node (lf 1425552) (lf 1008926176385433690) (lf 909834882774548548) (lf 1425552)) (node (lf 44535388921925) (lf 9298077846437966217268) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577880243) (lf 134155384815704) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 1134996725959720976) (lf 7453367401470543560740) (lf 14429905047)) (node (lf 103915996881045) (lf 9150512881256066826256) (lf 103915996881045) (lf 103915996881045)) (node (lf 14161584277) (lf 8265069198701746569292) (lf 14161584277) (lf 14161584277)) (node (lf 140754200477880) (lf 801715505831755784) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 1597587) (lf 3260675) (lf 765688909715030028) (lf 1597587)) (node (lf 1269903) (lf 810743601377476654) (lf 7748515309948968140842) (lf 1269903)) (node (lf 35738222026781) (lf 8264952078723155656732) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450596896) (lf 860290892853379092) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 10403029131) (lf 3391803) (lf 7305649324896429572116) (lf 10403029131)) (node (lf 22542605918217) (lf 113260637044800) (lf 882806687940509752) (lf 22542605918217)) (node (lf 1035945575865442498) (lf 131948912050216) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943819) (lf 103360469008444) (lf 16040943819) (lf 16040943819))) (node (node (lf 720655664502898824) (lf 3482023) (lf 6789149506826970382372) (lf 720655664502898824)) (node (lf 133602945179827) (lf 7526956208386795044880) (lf 7748542346939895201862) (lf 133602945179827)) (node (lf 13758931085) (lf 927841584031465526) (lf 13758931085) (lf 13758931085)) (node (lf 136905641320629) (lf 630578720528236552) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 101715094446217) (lf 963859940656201752) (lf 945846087204864036) (lf 101715094446217)) (node (lf 101717107957911) (lf 9297861658262689251352) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 8265105228598277226574) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 7453367386077380771848) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13221568645) (lf 3293461) (lf 828739304229896204) (lf 13221568645)) (node (lf 4362346513) (lf 819754099167117364) (lf 93465468403754) (lf 4362346513)) (node (lf 68723570810909) (lf 1134992876326354972) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990887) (lf 1004406082002976804) (lf 1990887) (lf 1990887))) (node (node (lf 5167620109) (lf 3342661) (lf 7748398204264028389396) (lf 5167620109)) (node (lf 102816082649227) (lf 927853678659469347) (lf 101162318364728) (lf 102816082649227)) (node (lf 7047094341) (lf 1080983764853276712) (lf 7047094341) (lf 7047094341)) (node (lf 1957999) (lf 1004418178912763974) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 3219847) (lf 7748398213060121411620) (lf 29139004497941)) (node (lf 33538661834773) (lf 1116971880478474256) (lf 1098989367538319434) (lf 33538661834773)) (node (lf 44535523155985) (lf 1116994970222854202) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121147479) (lf 6936714436824497684488) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550643867) (lf 878301993364799516) (lf 765703203097755686) (lf 12550643867)) (node (lf 35737953558569) (lf 8855247886883911794712) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901657) (lf 8855446079352376918102) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606975676) (lf 1098953083654373384) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 882782500026875916) (lf 10134560903)) (node (lf 1400995) (lf 878304194132918326) (lf 9002857882564526833714) (lf 1400995)) (node (lf 1564859) (lf 9298239962830412316700) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 122606687289382) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140973575) (lf 3277139) (lf 828743702276407316) (lf 1140973575)) (node (lf 7315365901) (lf 1008919577168183374) (lf 103361072988220) (lf 7315365901)) (node (lf 50032947060747) (lf 7896026217641687826484) (lf 50032947060747) (lf 50032947060747)) (node (lf 62129722695761) (lf 6980100176) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12147925125) (lf 107212047712272) (lf 6936804524210208047140) (lf 12147925125)) (node (lf 103916265447603) (lf 9297996761853464100880) (lf 103916265447603) (lf 103916265447603)) (node (lf 62128917192721) (lf 981897974504865856) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528306077753) (lf 747672312182259720) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86322065875085) (lf 1080953531236483100) (lf 882796793409601574) (lf 86322065875085)) (node (lf 94298575369917379513745432) (lf 7600977376260437671960) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 16980386011) (lf 1004393985495842824) (lf 16980386011) (lf 16980386011)) (node (lf 2105535) (lf 6125057699778824273932) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1138821) (lf 8657838145) (lf 747674509863337996) (lf 1138821)) (node (lf 221199) (lf 119857706909736) (lf 828755795293700138) (lf 221199)) (node (lf 102816351084699) (lf 837755296490520604) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 1004410478438940684) (lf 794719) (lf 794719))) (node (node (lf 684626317392527492) (lf 3227955) (lf 76972793987084) (lf 684626317392527492)) (node (lf 88859811120685952419553314) (lf 927843788759089210) (lf 97863783481394) (lf 88859811120685952419553314)) (node (lf 11953940561512599404548) (lf 1080963973643681832) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8121032807) (lf 1004410481391730744) (lf 8121032807) (lf 8121032807))) (node (node (lf 82209907356971112272592904) (lf 3162467) (lf 81369766690836) (lf 82209907356971112272592904)) (node (lf 1966224) (lf 1135026965952036954) (lf 107758045757508) (lf 1966224)) (node (lf 42336231399437) (lf 8265105214304626065460) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 134155384815720) (lf 2007157) (lf 2007157))) (node (node (lf 31338296188949) (lf 878297595049787416) (lf 882795693897973796) (lf 31338296188949)) (node (lf 6936804533563976614036) (lf 9150548910053085855760) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2007189) (lf 8043744298613848326220) (lf 2007189) (lf 2007189)) (node (lf 8389615675) (lf 7231952413996934955016) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 7231925394598193938444) (lf 1409359877)) (node (lf 1564823) (lf 95668450885678) (lf 7453376411968333201450) (lf 1564823)) (node (lf 68723570860085) (lf 7527091322972686172188) (lf 68723570860085) (lf 68723570860085)) (node (lf 942181) (lf 81370236452884) (lf 942181) (lf 942181))) (node (node (lf 11476885643) (lf 3350935) (lf 738671709997269012) (lf 11476885643)) (node (lf 57727112241161) (lf 119857706909760) (lf 891813887195267128) (lf 57727112241161)) (node (lf 8486466157489704943750) (lf 963882476215304232) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 1099000917242314812) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570453523) (lf 3277173) (lf 7453232293481722200100) (lf 5570453523)) (node (lf 133603213631667) (lf 6862891436130552741904) (lf 108857557385286) (lf 133603213631667)) (node (lf 100948774286038799349235726) (lf 9150503894947532996662) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104933028069) (lf 6051198663690790535176) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 828750302635278484) (lf 1008895936929988632) (lf 1098968476817162276) (lf 828750302635278484)) (node (lf 100617327796375) (lf 83567179005976) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 8855419053356566134862) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329366077) (lf 882780301003620360) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11074183301) (lf 3490073) (lf 846753701128798220) (lf 11074183301)) (node (lf 10805813393) (lf 98966985769012) (lf 6936804531906789441586) (lf 10805813393)) (node (lf 139100906021021) (lf 8265060165114212745244) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 90166329475108) (lf 1925315) (lf 1925315))) (node (node (lf 86321394720901) (lf 3162443) (lf 6936777493816350752788) (lf 86321394720901)) (node (lf 1053937981793255562) (lf 981896882039767116) (lf 7748515319844572790844) (lf 1053937981793255562)) (node (lf 7046995977) (lf 1135030259721961512) (lf 7046995977) (lf 7046995977)) (node (lf 7449731119) (lf 122608834936902) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836931262867980292) (lf 3441021) (lf 9002776810074652622884) (lf 10182836931262867980292)) (node (lf 64324987412501) (lf 810727102059282448) (lf 134148203937872) (lf 64324987412501)) (node (lf 62128917192783) (lf 8265105217603160948794) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130791) (lf 738665111048454152) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 107212853215260) (lf 7231952430489609371686) (lf 12550627467)) (node (lf 66524279136297) (lf 7527091320773662916632) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696389844703002650) (lf 8855446081551400173658) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1056863) (lf 1098953083654569992) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 891789697939456012) (lf 13355835527)) (node (lf 2751766533) (lf 927848737836482614) (lf 882803390479368242) (lf 2751766533)) (node (lf 11806492703664705601592) (lf 1008901980485435432) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6778560549) (lf 1004406082405629994) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154239495) (lf 3424599) (lf 7305757411287486660628) (lf 3154239495)) (node (lf 1433647) (lf 1117005968225271886) (lf 103361341489212) (lf 1433647)) (node (lf 99740291233316286277107722) (lf 9297996781644673400884) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13577380161132323209296) (lf 134148203995216) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5838675991) (lf 89619861864464) (lf 828752498369429540) (lf 5838675991)) (node (lf 103915996995749) (lf 1080943082922835984) (lf 103915996995749) (lf 103915996995749)) (node (lf 12470512453668972421186) (lf 981902372551442496) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955258445950943320) (lf 6936741458422261956616) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 88521223348365) (lf 1134996726765027356) (lf 91265371340838) (lf 88521223348365)) (node (lf 136901614297241) (lf 8855355973274968883224) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794205) (lf 1004410478170505224) (lf 1794205) (lf 1794205)) (node (lf 2023663) (lf 6936714439023520940044) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1138823) (lf 17249018097) (lf 6789167508031340363788) (lf 1138823)) (node (lf 778263) (lf 123151745310760) (lf 7453331375972059414570) (lf 778263)) (node (lf 7010609527555859234970) (lf 981870486713860124) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843423) (lf 122604942458892) (lf 1843423) (lf 1843423))) (node (node (lf 83572548509828) (lf 3424565) (lf 1098955282677825548) (lf 83572548509828)) (node (lf 100617059360903) (lf 1008908582051905594) (lf 846777890921480248) (lf 100617059360903)) (node (lf 1026932878448541828) (lf 1008908577555300392) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584161833) (lf 105015709204536) (lf 7584161833) (lf 7584161833))) (node (node (lf 10035389081661512712200) (lf 3211625) (lf 945837292588253204) (lf 10035389081661512712200)) (node (lf 63225610018867) (lf 1117015865977405536) (lf 945863679793578052) (lf 63225610018867)) (node (lf 59928820162573) (lf 8855446060660679245876) (lf 59928820162573) (lf 59928820162573)) (node (lf 13724936103172250681444) (lf 6124949611188743929864) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 48932092846089) (lf 878301993096364056) (lf 891802892078989348) (lf 48932092846089)) (node (lf 9002857884217955877012) (lf 9150593946049359642640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 8265123241897275113548) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255266875) (lf 828737105475076104) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2483134469) (lf 3408145) (lf 801717706734059532) (lf 2483134469)) (node (lf 8191210140627507527822) (lf 927848737299611694) (lf 9002902914162754109482) (lf 8191210140627507527822)) (node (lf 4362575925) (lf 8264979100320919928860) (lf 4362575925) (lf 4362575925)) (node (lf 942187) (lf 122605479329812) (lf 942187) (lf 942187))) (node (node (lf 1155085) (lf 3473729) (lf 7231871355800711905300) (lf 1155085)) (node (lf 57728185999369) (lf 123151745310784) (lf 101160975990840) (lf 57728185999369)) (node (lf 4765294601) (lf 1135019264605519912) (lf 4765294601) (lf 4765294601)) (node (lf 7315742797) (lf 107758515585092) (lf 7315742797) (lf 7315742797))) (node (node (lf 14161191059) (lf 3375481) (lf 747687705345048612) (lf 14161191059)) (node (lf 8929061900174174208146) (lf 9297861653864642740240) (lf 108858899628102) (lf 8929061900174174208146)) (node (lf 1071978770998051014) (lf 9150548930943806783542) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905641205941) (lf 7231790284410349322248) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1269787) (lf 1116999920173121560) (lf 90167201955876) (lf 1269787)) (node (lf 9076653869361651925142) (lf 1080947480969150488) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 9150593980134220103758) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020102025499227553852) (lf 891787499989942280) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 1105927) (lf 3490077) (lf 846753703007846412) (lf 1105927)) (node (lf 1008894837687255184) (lf 927848737702264884) (lf 7748461271151486107698) (lf 1008894837687255184)) (node (lf 1135011022429913244) (lf 8043708243428550230044) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1597603) (lf 90166933577764) (lf 1597603) (lf 1597603))) (node (node (lf 702640716170477700) (lf 3359055) (lf 7748434233061047418900) (lf 702640716170477700)) (node (lf 2885984269) (lf 1080976071694614604) (lf 7453376421863937851452) (lf 2885984269)) (node (lf 7047159817) (lf 819750793988456494) (lf 7047159817) (lf 7047159817)) (node (lf 16175194287) (lf 111057050468426) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268876947) (lf 3383707) (lf 7305712384087305895972) (lf 10268876947)) (node (lf 31339638464533) (lf 9297969740255699828752) (lf 115455700959314) (lf 31339638464533)) (node (lf 7583965261) (lf 9298239979323086733370) (lf 7583965261) (lf 7583965261)) (node (lf 16577880247) (lf 9002749773083725561864) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 918841536836894748) (lf 828753598149492774) (lf 1286173)) (node (lf 66524816023605) (lf 9150422813661565763608) (lf 66524816023605) (lf 66524816023605)) (node (lf 14698569883) (lf 9298240000213807661152) (lf 14698569883) (lf 14698569883)) (node (lf 1007679) (lf 6567707499954620760076) (lf 1007679) (lf 1007679)))) (node (node (node (lf 7305658333200028598407) (lf 3424553) (lf 909804095912099852) (lf 7305658333200028598407)) (node (lf 98967120789636) (lf 981891933365026870) (lf 7748524321546269409330) (lf 98967120789636)) (node (lf 1597507) (lf 918833285130780712) (lf 1597507) (lf 1597507)) (node (lf 134155788124324) (lf 122606955724842) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 9731956871) (lf 3391835) (lf 846758100785922068) (lf 9731956871)) (node (lf 11745452199) (lf 981902379597906006) (lf 1098981670956924988) (lf 11745452199)) (node (lf 113813212455051) (lf 1080962874132135988) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679251) (lf 122609640210514) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268893331) (lf 927831143100301328) (lf 7305757420083579682852) (lf 10268893331)) (node (lf 134702322573477) (lf 7896125277042280857616) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 1080987063388209216) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445145505848) (lf 765686708812726280) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12684894365) (lf 98959536488483) (lf 945847187119161382) (lf 12684894365)) (node (lf 1116994424628740248) (lf 8265069170114444247064) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1843405) (lf 122604673957896) (lf 1843405) (lf 1843405)) (node (lf 1958079) (lf 738667310071709708) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1204363) (lf 3162371) (lf 7453250294686092181516) (lf 1204363)) (node (lf 1319055) (lf 136350381572136) (lf 846770195682263082) (lf 1319055)) (node (lf 9224227823600260169882) (lf 1134992876326158364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 1004393986301149204) (lf 1843297) (lf 1843297))) (node (node (lf 5033271307) (lf 3506487) (lf 6567779561946705330196) (lf 5033271307)) (node (lf 1035923583015338118) (lf 1135009371618508858) (lf 7305793459875714990136) (lf 1035923583015338118)) (node (lf 5839052807) (lf 113254932676648) (lf 5839052807) (lf 5839052807)) (node (lf 7449976939) (lf 1099000916973879352) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520417976457) (lf 3285391) (lf 81371109064724) (lf 88520417976457)) (node (lf 92487031301390908245950482) (lf 1135039058432458864) (lf 1098986069003272260) (lf 92487031301390908245950482)) (node (lf 12249124497688531386380) (lf 9298276004821570879540) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13724936101522781798452) (lf 7231754255613330292744) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 101715094462613) (lf 107212584779800) (lf 7748542328248197529636) (lf 101715094462613)) (node (lf 93696104730989123407855654) (lf 702645109048705048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 9298167931624653324364) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980598971) (lf 846751502642413576) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630814725) (lf 3522833) (lf 7305739392490930634764) (lf 4630814725)) (node (lf 6509830173) (lf 1008913530592428078) (lf 93464394596394) (lf 6509830173)) (node (lf 8389140541) (lf 918820090991345692) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 1004393987374891044) (lf 1990885) (lf 1990885))) (node (node (lf 1946296333) (lf 3178821) (lf 6936741465019331723284) (lf 1946296333)) (node (lf 1400875) (lf 136350381572160) (lf 945857082723811384) (lf 1400875)) (node (lf 7047159879) (lf 1008923970718318632) (lf 7047159879) (lf 7047159879)) (node (lf 7584194637) (lf 122608700719172) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161240211) (lf 3473785) (lf 6936741473815424745508) (lf 14161240211)) (node (lf 31339638579237) (lf 918813493921382416) (lf 111057922818122) (lf 31339638579237)) (node (lf 8781650092016033906830) (lf 9150666024534118629430) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549813) (lf 9002677715489687502856) (lf 16980549813) (lf 16980549813))) (node (node (lf 6107127819) (lf 107212853018652) (lf 1098968476817391652) (lf 6107127819)) (node (lf 35737953558581) (lf 810731500105793560) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882073) (lf 8265123247394833252438) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598973) (lf 909801898767892488) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 882782498147827724) (lf 4764803079)) (node (lf 352291) (lf 1008913530995081268) (lf 7453331380370105925682) (lf 352291)) (node (lf 532543) (lf 8855401011470265925660) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 1004403883113906214) (lf 7852597349) (lf 7852597349))) (node (node (lf 918820095354028164) (lf 3490127) (lf 9002812830075578630164) (lf 918820095354028164)) (node (lf 7315218445) (lf 1135019264605519907) (lf 891816087560699964) (lf 7315218445)) (node (lf 12101532535098593280008) (lf 1008901980485582894) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16040911023) (lf 115455096930384) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190661) (lf 107212584542232) (lf 801730899531415588) (lf 99516071190661)) (node (lf 64325524299813) (lf 8264961079325340647440) (lf 134148204068952) (lf 64325524299813)) (node (lf 62127843418129) (lf 1008918473160097856) (lf 62127843418129) (lf 62127843418129)) (node (lf 9150697582724241866934) (lf 7231871349203642138632) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478020867438799962132) (lf 981874339434151964) (lf 846767996659007526) (lf 10478020867438799962132)) (node (lf 35737953443865) (lf 1008889885857677336) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003407790235) (lf 1004379691844468744) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105595) (lf 7748299120674179547148) (lf 2105595) (lf 2105595)))) (node (node (node (lf 22541666230281) (lf 3391789) (lf 909804097791148044) (lf 22541666230281)) (node (lf 1026919682161262724) (lf 1116992774085738550) (lf 97862441107506) (lf 1026919682161262724)) (node (lf 680003) (lf 1008905279020367912) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 1004410480989077554) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892706443) (lf 3318163) (lf 882786896731209748) (lf 13892706443)) (node (lf 16040452263) (lf 1117010366271782998) (lf 891820485338775620) (lf 16040452263)) (node (lf 8634004080183119200394) (lf 7896125296833490157620) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7718199347) (lf 14966128728) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159251) (lf 1008913528579162128) (lf 846766896878944292) (lf 12282159251)) (node (lf 134702859493557) (lf 9150503874056812068880) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728709) (lf 1135039055815114816) (lf 1728709) (lf 1728709)) (node (lf 140754200477940) (lf 9002776794681489833992) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12684861581) (lf 107214597963816) (lf 1098969576328855590) (lf 12684861581)) (node (lf 33539064487979) (lf 8265123213309972791320) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101173917) (lf 122604674154504) (lf 15101173917) (lf 15101173917)) (node (lf 8658067569) (lf 738667311950757900) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 155655) (lf 8658034753) (lf 7231871351402665394188) (lf 155655)) (node (lf 516129) (lf 113260637044776) (lf 6936804527508742930474) (lf 516129)) (node (lf 103916399648923) (lf 9298239960631389061144) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980222109) (lf 1004400582834143244) (lf 16980222109) (lf 16980222109))) (node (node (lf 84122371432583) (lf 3506479) (lf 945832894541742092) (lf 84122371432583)) (node (lf 56627600613383) (lf 107214866481210) (lf 97863514914866) (lf 56627600613383)) (node (lf 1613893) (lf 918834384642424872) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 122607492759602) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3490145) (lf 891794095985967124) (lf 1187857)) (node (lf 1966254) (lf 1080983768276009050) (lf 909834883848290372) (lf 1966254)) (node (lf 59928820162635) (lf 8265069185507607035956) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846315731) (lf 7248609375) (lf 16846315731) (lf 16846315731))) (node (node (lf 7896026202252887867526) (lf 734172511369134104) (lf 882795692287361060) (lf 7896026202252887867526)) (node (lf 134702859460773) (lf 9298086833846011674640) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443400341) (lf 8855365009061525962828) (lf 16443400341) (lf 16443400341)) (node (lf 140754200461496) (lf 801715507442368520) (lf 140754200461496) (lf 140754200461496)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 9002776796880513089548) (lf 7158066364012550996100)) (node (lf 1564827) (lf 878300895061114926) (lf 882798991359115306) (lf 1564827)) (node (lf 68723839311931) (lf 9150395794262824747036) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471083827036192) (lf 1004406080929234964) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 11476770955) (lf 3440955) (lf 738671708118220820) (lf 11476770955)) (node (lf 57727112241189) (lf 113262784528448) (lf 882806689014251576) (lf 57727112241189)) (node (lf 963883583311200390) (lf 136347495432232) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943787) (lf 1004418178241675324) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 3506545) (lf 6936723459416915230756) (lf 1204243)) (node (lf 102816485367955) (lf 9150269686876188377104) (lf 909835983628353606) (lf 102816485367955)) (node (lf 112713499443340) (lf 1008906378532094006) (lf 112713499443340) (lf 112713499443340)) (node (lf 16980549875) (lf 630578721601978376) (lf 16980549875) (lf 16980549875))) (node (node (lf 101715631349897) (lf 963877532842246168) (lf 90165859713060) (lf 101715631349897)) (node (lf 135802102669491) (lf 810731499300388888) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 8855401038958056620110) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 882780299124572168) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000375941) (lf 3326229) (lf 828739304498331660) (lf 10000375941)) (node (lf 6509830161) (lf 878301994975412276) (lf 93465736839210) (lf 6509830161)) (node (lf 8389107741) (lf 7600977378459460927516) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 1004410480049553444) (lf 1892547) (lf 1892547))) (node (node (lf 86321394720907) (lf 3424585) (lf 765693307493105684) (lf 86321394720907)) (node (lf 129205167055019) (lf 927853684363739212) (lf 1098979471933669432) (lf 129205167055019)) (node (lf 5436383241) (lf 1117012562409111592) (lf 5436383241) (lf 5436383241)) (node (lf 7584211023) (lf 122608834773062) (lf 7584211023) (lf 7584211023))) (node (node (lf 83417800140907063963435012) (lf 3375485) (lf 765702102512386084) (lf 83417800140907063963435012)) (node (lf 64325524299827) (lf 6715398548333900709904) (lf 115455700910160) (lf 64325524299827)) (node (lf 6510223439) (lf 1135009369000771642) (lf 6510223439) (lf 6510223439)) (node (lf 8121147447) (lf 7231862342004387381256) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 837759151358033948) (lf 765703203366191142) (lf 14698127515)) (node (lf 35737953558553) (lf 9150395792063801491480) (lf 35737953558553) (lf 35737953558553)) (node (lf 1794139) (lf 9150593984532266614870) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 74773770731528) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11208302727) (lf 3260709) (lf 9002893890470824935436) (lf 11208302727)) (node (lf 1466531) (lf 100066497396790) (lf 7305793456577180106802) (lf 1466531)) (node (lf 1564855) (lf 9298275991627431346204) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 122606687420454) (lf 7315693605) (lf 7315693605))) (node (node (lf 3154255887) (lf 3293523) (lf 828743702544842772) (lf 3154255887)) (node (lf 1351112876378849292) (lf 1008919579315667022) (lf 103361341423676) (lf 1351112876378849292)) (node (lf 99740291233317385855918146) (lf 9150404814656219037748) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13577380161132323242088) (lf 14966128720) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 6641530511650192507012) (lf 878300893047848976) (lf 7231952429390097743908) (lf 6641530511650192507012)) (node (lf 101716973740197) (lf 918813493921579024) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1008919572671742016) (lf 1728595) (lf 1728595)) (node (lf 66528305946681) (lf 9002758780282980319240) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914386186381) (lf 1080971123422527516) (lf 882796793678037030) (lf 103914386186381)) (node (lf 94300641405253634983526424) (lf 7896125281440327368728) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101288605) (lf 1004403881100640264) (lf 15101288605) (lf 15101288605)) (node (lf 2056439) (lf 6272631652368769122316) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1204357) (lf 17249050873) (lf 747674510937079820) (lf 1204357)) (node (lf 778267) (lf 119859854393384) (lf 828755795830571050) (lf 778267)) (node (lf 138001260109995) (lf 85766202261532) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 1004411577950584844) (lf 778331) (lf 778331))) (node (node (lf 79174032212100) (lf 3277107) (lf 76973062422540) (lf 79174032212100)) (node (lf 88859811084653856798556166) (lf 963872585778118714) (lf 1098976173398753330) (lf 88859811084653856798556166)) (node (lf 15369609413) (lf 1116992771199516712) (lf 15369609413) (lf 15369609413)) (node (lf 8121032805) (lf 1004411580903374904) (lf 8121032805) (lf 8121032805))) (node (node (lf 10035389073414974177288) (lf 3260771) (lf 81370840432660) (lf 10035389073414974177288)) (node (lf 1466419) (lf 1080987066810892384) (lf 107759119499332) (lf 1466419)) (node (lf 59928551710733) (lf 9150548929844295155764) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867123) (lf 134155384815724) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 31337759285257) (lf 810737553325326360) (lf 882795694166409252) (lf 31337759285257)) (node (lf 9002857885867424759972) (lf 8265123208911926280208) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443285653) (lf 8265105227498765598796) (lf 16443285653) (lf 16443285653)) (node (lf 8255332443) (lf 828737103596027912) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 7305712370893166362636) (lf 2483101701)) (node (lf 1826967) (lf 107214061174830) (lf 891806190077001770) (lf 1826967)) (node (lf 4094124061) (lf 9150404801462079504412) (lf 4094124061) (lf 4094124061)) (node (lf 876647) (lf 122605479264276) (lf 876647) (lf 876647))) (node (node (lf 13624369291) (lf 3375425) (lf 9002749779680795328532) (lf 13624369291)) (node (lf 31338833158153) (lf 119859854393408) (lf 891813888269008952) (lf 31338833158153)) (node (lf 5436399685) (lf 1008918473160097832) (lf 5436399685) (lf 5436399685)) (node (lf 7584194667) (lf 1004411581708681284) (lf 7584194667) (lf 7584194667))) (node (node (lf 10134659219) (lf 3309941) (lf 747687703466000420) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 702640711002193936) (lf 108858631127110) (lf 6863008549520194945170)) (node (lf 100949364644900102929465358) (lf 8265069186607118663734) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980582645) (lf 6272559592575707807752) (lf 16980582645) (lf 16980582645))) (node (node (lf 828746454143238280) (lf 1008913529116033048) (lf 945846087607533604) (lf 828746454143238280)) (node (lf 135801968418983) (lf 918817891967893528) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 9150566958536455831630) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020102025499227619436) (lf 9002893888271801679880) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 13221666949) (lf 3391773) (lf 7748479264659274694668) (lf 13221666949)) (node (lf 10805780625) (lf 107214463828020) (lf 7231952437086679138354) (lf 10805780625)) (node (lf 139100905971869) (lf 8855355975473992138780) (lf 139100905971869) (lf 139100905971869)) (node (lf 1925283) (lf 1004418176631062564) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787525) (lf 3244363) (lf 7231925398996240449556) (lf 112709673787525)) (node (lf 1053944578863022218) (lf 1008918473160097827) (lf 882808886963765308) (lf 1053944578863022218)) (node (lf 7047159889) (lf 1117024657037197352) (lf 7047159889) (lf 7047159889)) (node (lf 16175194347) (lf 1099000917913403462) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182836931263069331460) (lf 3506557) (lf 6789203550022498926628) (lf 10182836931263069331460)) (node (lf 33538930286629) (lf 7600869285471334072336) (lf 7248609360) (lf 33538930286629)) (node (lf 53331750412305) (lf 9150548933142830039098) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130775) (lf 738665111585325064) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111115) (lf 918820090991108124) (lf 828753596270444582) (lf 14698111115)) (node (lf 66524279136281) (lf 8855256894083166552088) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696389844702937114) (lf 9150593986731289870426) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007735) (lf 6051198665889813790732) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 891789699013197836) (lf 11208417415)) (node (lf 6778331173) (lf 963870386754863158) (lf 882803390747803698) (lf 6778331173)) (node (lf 96718788228421268288241696) (lf 819754091852234792) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 1004410480452206634) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301723143) (lf 3473751) (lf 846758099175309332) (lf 5301723143)) (node (lf 11142112669538808283150) (lf 1117005970372755534) (lf 1098981670956761148) (lf 11142112669538808283150)) (node (lf 99740291233317385788735498) (lf 918833285130879028) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132188991568) (lf 134155384815696) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3691175955) (lf 107212047908880) (lf 828752498637864996) (lf 3691175955)) (node (lf 103915996995733) (lf 1116971880478670864) (lf 103915996995733) (lf 103915996995733)) (node (lf 12470512451469747699730) (lf 1008923970718318656) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445950943288) (lf 7231889363602151653384) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914654638229) (lf 1135014318951071772) (lf 91266445082662) (lf 103914654638229)) (node (lf 136901614280857) (lf 9150503878454858579992) (lf 136901614280857) (lf 136901614280857)) (node (lf 16980336845) (lf 1004411577682149384) (lf 16980336845) (lf 16980336845)) (node (lf 2023647) (lf 7231862344203410636812) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1204359) (lf 17249018081) (lf 6936741460621285212172) (lf 1204359)) (node (lf 86441664369572614215221262) (lf 123158389325864) (lf 846770193803214890) (lf 86441664369572614215221262)) (node (lf 9224227824150620029098) (lf 1008892084880736284) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 122604942589964) (lf 1827035) (lf 1827035))) (node (node (lf 1138699) (lf 3359031) (lf 1098955282677858316) (lf 1138699)) (node (lf 127005875364007) (lf 1008913531397734458) (lf 846777891995222072) (lf 127005875364007)) (node (lf 1630279) (lf 1080966172666970152) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 122607895248952) (lf 8121032745) (lf 8121032745))) (node (node (lf 79724190736521) (lf 3260777) (lf 81370840498196) (lf 79724190736521)) (node (lf 32439284424723) (lf 1135030262339436640) (lf 945863681135755332) (lf 32439284424723)) (node (lf 59928551661581) (lf 9150593965840568942644) (lf 59928551661581) (lf 59928551661581)) (node (lf 112434676557187077582389300) (lf 6272523563778688778248) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 84628054252200188107210772) (lf 837759151089598488) (lf 891802893152731172) (lf 84628054252200188107210772)) (node (lf 9002857885867424645268) (lf 9298167898639304491024) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587159) (lf 8855419052257054507084) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255135803) (lf 7231970428395444469768) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630618117) (lf 3440913) (lf 9002812825677532119052) (lf 4630618117)) (node (lf 2214830105) (lf 963877534318641198) (lf 909820588586516522) (lf 2214830105)) (node (lf 35738221977629) (lf 8855274910680699322396) (lf 35738221977629) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 81370840555540) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1140957195) (lf 3506497) (lf 747678908983590932) (lf 1140957195)) (node (lf 10920724715757726105608) (lf 123158389325888) (lf 101162049732664) (lf 10920724715757726105608)) (node (lf 5973352519) (lf 1008919572671741992) (lf 5973352519) (lf 5973352519)) (node (lf 7584194661) (lf 122608700555332) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013723795) (lf 3408249) (lf 9002758795676143108132) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 810727101253877776) (lf 108858899759174) (lf 8929061901273685835922)) (node (lf 999912930287337614) (lf 8265123229802647207990) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712114357) (lf 666607517010395144) (lf 16712114357) (lf 16712114357))) (node (node (lf 3959660571) (lf 1134996726496591896) (lf 1098968476817227812) (lf 3959660571)) (node (lf 9076653869361651826838) (lf 1116976278524985368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348761) (lf 9298167932724164952142) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020088513050675347516) (lf 891787500258377736) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1006706695) (lf 3522845) (lf 9002857861673805905932) (lf 1006706695)) (node (lf 1335331) (lf 963877534721294388) (lf 828760193877082162) (lf 1335331)) (node (lf 138551150198940) (lf 8265069172313467502620) (lf 138551150198940) (lf 138551150198940)) (node (lf 8929278100447367282850) (lf 122606553235492) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7526974222789667537028) (lf 3408207) (lf 801722103438393364) (lf 7526974222789667537028)) (node (lf 7315218469) (lf 1080976073842098252) (lf 891816085681651772) (lf 7315218469)) (node (lf 12101532535098593296452) (lf 8264961095818015064110) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16040943823) (lf 122609103208522) (lf 16040943823) (lf 16040943823))) (node (node (lf 12147925139) (lf 3408255) (lf 7453286336677250744356) (lf 12147925139)) (node (lf 64325255864357) (lf 6863008529720864587792) (lf 1098993765584666706) (lf 64325255864357)) (node (lf 5436448785) (lf 927853678659469376) (lf 5436448785) (lf 5436448785)) (node (lf 16577781975) (lf 6272640657369000624136) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 927831143905607708) (lf 846767994779959334) (lf 15944730714125)) (node (lf 31339638497305) (lf 9297996766251510611992) (lf 31339638497305) (lf 31339638497305)) (node (lf 16846119115) (lf 9298276029010826690656) (lf 16846119115) (lf 16846119115)) (node (lf 974959) (lf 6936642381429482881036) (lf 974959) (lf 974959)))) (node (node (node (lf 1122313) (lf 3457321) (lf 7748542315054057996300) (lf 1122313)) (node (lf 125356406513826) (lf 1008906383028650038) (lf 891810589734125618) (lf 125356406513826)) (node (lf 565315) (lf 927840484519739432) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 122606955888682) (lf 1892455) (lf 1892455))) (node (node (lf 11745239183) (lf 3473755) (lf 846758101054357524) (lf 11745239183)) (node (lf 11745452175) (lf 1008923975214694486) (lf 7453376426261984362564) (lf 11745452175)) (node (lf 129207314800843) (lf 1116991671687970868) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 122609640243282) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 963877532305375248) (lf 7453331372673524531236) (lf 10268893319)) (node (lf 134702322573461) (lf 8043699229632225706000) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 1117015860944044096) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955257345633878072) (lf 765686709349597192) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 103914386137229) (lf 98966985670696) (lf 945847188461338662) (lf 103914386137229)) (node (lf 136351858475160) (lf 8855364980474223640600) (lf 136351858475160) (lf 136351858475160)) (node (lf 2072801) (lf 74773166751752) (lf 2072801) (lf 2072801)) (node (lf 9445859000902036996286) (lf 7748371178268217606156) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 765688907835981836) (lf 1335435)) (node (lf 1564833) (lf 136352529055784) (lf 7305793452179133595690) (lf 1564833)) (node (lf 1548349) (lf 6862999529118679597084) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450662480) (lf 860280997248581652) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 5033287691) (lf 3211577) (lf 6789140490831622602772) (lf 5033287691)) (node (lf 1035927981061849222) (lf 1135014320964337722) (lf 7453367412465659838520) (lf 1035927981061849222)) (node (lf 56630687948871) (lf 117653516058664) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742795) (lf 1004410481660166204) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731940489) (lf 3375473) (lf 1098959680724336660) (lf 9731940489)) (node (lf 92487031319405306755432466) (lf 1135039060579942512) (lf 107759388131396) (lf 92487031319405306755432466)) (node (lf 13758980293) (lf 837769590544482358) (lf 13758980293) (lf 13758980293)) (node (lf 13724936103172250566708) (lf 7305541231908302716936) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 101715094462601) (lf 918823944382414872) (lf 909817290588504100) (lf 101715094462601)) (node (lf 93696104730989123407855638) (lf 7526974227183351070744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 9150666036628746534988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315707) (lf 846751503716155400) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9463472261) (lf 3178773) (lf 7453313345080875483148) (lf 9463472261)) (node (lf 2214797329) (lf 1080959579020197934) (lf 93465468338218) (lf 2214797329)) (node (lf 68723839311901) (lf 1008892084880932892) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 1004396186398179364) (lf 1876163) (lf 1876163))) (node (node (lf 42333143965709) (lf 3227973) (lf 7231889370199221420052) (lf 42333143965709)) (node (lf 3959808043) (lf 136352529055808) (lf 101162049798200) (lf 3959808043)) (node (lf 5973270537) (lf 1080981565829988392) (lf 5973270537) (lf 5973270537)) (node (lf 8389501029) (lf 1099000917779185732) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161436819) (lf 3506553) (lf 7231889378995314442276) (lf 14161436819)) (node (lf 31339638579221) (lf 927820693310341136) (lf 945866979670638666) (lf 31339638579221)) (node (lf 5436465229) (lf 918836583665762362) (lf 5436465229) (lf 5436465229)) (node (lf 16443547829) (lf 6125057697579801018376) (lf 16443547829) (lf 16443547829))) (node (node (lf 6107389979) (lf 783715955829489692) (lf 6567806593440074252326) (lf 6107389979)) (node (lf 31339772813353) (lf 7527082313574408159256) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120967257) (lf 8855419057754612645974) (lf 8120967257) (lf 8120967257)) (node (lf 17249050869) (lf 74772696924168) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4764852231) (lf 3490079) (lf 7748515293456293724172) (lf 4764852231)) (node (lf 417827) (lf 1080971125033140276) (lf 846774591849726002) (lf 417827)) (node (lf 516155) (lf 8855446047466539712540) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 1004410480183771174) (lf 7047258181) (lf 7047258181))) (node (node (lf 918820095555379332) (lf 3539279) (lf 6936804515414115024916) (lf 918820095555379332)) (node (lf 4093943821) (lf 1135019269370642508) (lf 7748542341442337062972) (lf 4093943821)) (node (lf 1663051) (lf 1116988373153087534) (lf 1663051) (lf 1663051)) (node (lf 16040714415) (lf 122609640030288) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268876933) (lf 878285499884830736) (lf 801730900605157412) (lf 10268876933)) (node (lf 64325524299797) (lf 9150404794865009737744) (lf 134148204101720) (lf 64325524299797)) (node (lf 7584096337) (lf 1080976068271767616) (lf 7584096337) (lf 7584096337)) (node (lf 2039929) (lf 747672310303211528) (lf 2039929) (lf 2039929))) (node (node (lf 10478020867438799962124) (lf 981891931620196380) (lf 7453367402570055188518) (lf 10478020867438799962124)) (node (lf 66524816023593) (lf 1080947480969347096) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956382669815962) (lf 666607518017028104) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 666609716570521612) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1677860873) (lf 3359023) (lf 76971720179724) (lf 1677860873)) (node (lf 1368103) (lf 1116999922186387510) (lf 97863514849330) (lf 1368103)) (node (lf 1614019) (lf 1080962874132037672) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 1004411580500721714) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222791) (lf 3375457) (lf 882786897804951572) (lf 11745222791)) (node (lf 131403384971407) (lf 1117010368419266646) (lf 891820485607211076) (lf 131403384971407)) (node (lf 8634058123378647646346) (lf 8265060178308352278580) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577896691) (lf 7248535640) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642899) (lf 1080953530431176720) (lf 846766897147379748) (lf 14429642899)) (node (lf 101716973625493) (lf 8043708236831480463376) (lf 101716973625493) (lf 101716973625493)) (node (lf 2007251) (lf 1135043453861691456) (lf 2007251) (lf 2007251)) (node (lf 1153058410315284664) (lf 6936777487219280986120) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6936696433977169445004) (lf 102265520603176) (lf 91266713714726) (lf 6936696433977169445004)) (node (lf 94905178124558541550665754) (lf 9150566928849641881624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980385949) (lf 1099000913752653832) (lf 16980385949) (lf 16980385949)) (node (lf 8658067553) (lf 9002749775282748817420) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8657969249) (lf 747674509326467084) (lf 77978150488493595035746308)) (node (lf 778273) (lf 113262784528424) (lf 7231952432688632627242) (lf 778273)) (node (lf 103916399583387) (lf 810733698323644444) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135030266031079580) (lf 1004403881369075724) (lf 1135030266031079580) (lf 1135030266031079580))) (node (node (lf 84122371432581) (lf 3162419) (lf 945832894810177548) (lf 84122371432581)) (node (lf 56628540137479) (lf 918836589504331834) (lf 97863783350322) (lf 56628540137479)) (node (lf 6778626117) (lf 963870381587218472) (lf 6778626117) (lf 6778626117)) (node (lf 15503777959) (lf 1099000916571226162) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 3514795) (lf 9002902902068126203924) (lf 44531361882121)) (node (lf 16107552912) (lf 1117012567442522202) (lf 909834884116725828) (lf 16107552912)) (node (lf 44535388921869) (lf 8855364995867386429492) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846315699) (lf 14966161512) (lf 16846315699) (lf 16846315699))) (node (node (lf 1253401) (lf 878287699444989976) (lf 7748515306650433257508) (lf 1253401)) (node (lf 134702859460757) (lf 8043744265628499492880) (lf 134702859460757) (lf 134702859460757)) (node (lf 2007237) (lf 9150512914241415659596) (lf 2007237) (lf 2007237)) (node (lf 2056315) (lf 801715507710803976) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3293443) (lf 6789203536828359393292) (lf 1089541)) (node (lf 1826971) (lf 878301994572759086) (lf 882798992432857130) (lf 1826971)) (node (lf 4094124085) (lf 9297969746852769595420) (lf 4094124085) (lf 4094124085)) (node (lf 140752589668512) (lf 1004410478975811604) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 13624254603) (lf 3473723) (lf 738671708655091732) (lf 13624254603)) (node (lf 31338833174537) (lf 117658683621440) (lf 882806689282687032) (lf 31338833174537)) (node (lf 1035941177349128326) (lf 138546787123240) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250187) (lf 122608163684412) (lf 16846250187) (lf 16846250187))) (node (node (lf 3422724115) (lf 3539313) (lf 7231871364596804927524) (lf 3422724115)) (node (lf 133603213615283) (lf 702640709391581200) (lf 9002920943954426413126) (lf 133603213615283)) (node (lf 44535523139655) (lf 1080963973643763766) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104664576181) (lf 630578721870413832) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6789122479188201341064) (lf 981874339165716504) (lf 90166933454884) (lf 6789122479188201341064)) (node (lf 101717107859607) (lf 819738698689347608) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 9150548944137946316878) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727732084845) (lf 882780299661443080) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 11074117765) (lf 3375385) (lf 7305757406889440149516) (lf 11074117765)) (node (lf 6510092321) (lf 837768497676632116) (lf 93465736970282) (lf 6510092321)) (node (lf 103916399665309) (lf 7896125283639350624284) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892515) (lf 1004411579561197604) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787531) (lf 3457353) (lf 765693307761541140) (lf 112709673787531)) (node (lf 837765199679471754) (lf 927853686511222860) (lf 7305793462074738245692) (lf 837765199679471754)) (node (lf 7047159877) (lf 1080987063388209192) (lf 7047159877) (lf 7047159877)) (node (lf 7584210991) (lf 108858631249990) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836931263069331474) (lf 3391869) (lf 765702103586127908) (lf 10182836931263069331474)) (node (lf 29140480991253) (lf 783705504295010320) (lf 6980042832) (lf 29140480991253)) (node (lf 7583965263) (lf 9298077849736501100602) (lf 7583965263) (lf 7583965263)) (node (lf 7986667575) (lf 7305649318299359805448) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 878304192388087836) (lf 9002776811174164250662) (lf 12550627475)) (node (lf 66524816023607) (lf 9297969744653746339864) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626072694859) (lf 9298239994716249522262) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056887) (lf 74774039166984) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 7453376395475658784780) (lf 13355786375)) (node (lf 1351717) (lf 107214598045750) (lf 882803388868755506) (lf 1351717)) (node (lf 1564847) (lf 95661806960680) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 1099000915765919782) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301739535) (lf 3342675) (lf 9002839851673342902292) (lf 5301739535)) (node (lf 1351139265865924644) (lf 1080977171206242382) (lf 1098981670956695612) (lf 1351139265865924644)) (node (lf 99739700883462732043010058) (lf 837768491032854580) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13577312605488510992464) (lf 7248535632) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1237015) (lf 878301992559493136) (lf 828752496758816804) (lf 1237015)) (node (lf 101716973740181) (lf 927820693310537744) (lf 101716973740181) (lf 101716973740181)) (node (lf 63228026216531) (lf 1080977167783411776) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926621024313) (lf 6567806576947399835656) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10537361549) (lf 1116982328255512604) (lf 891803991590617126) (lf 10537361549)) (node (lf 101717107974297) (lf 8043699234030272217112) (lf 101717107974297) (lf 101717107974297)) (node (lf 1794253) (lf 1004406080123928584) (lf 1794253) (lf 1794253)) (node (lf 2056431) (lf 6567779557548658819084) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1335429) (lf 17249050865) (lf 747674511205515276) (lf 1335429)) (node (lf 188431) (lf 123151745089571) (lf 828755796904312874) (lf 188431)) (node (lf 138001260109979) (lf 918820090991149084) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 76972189941772) (lf 778327) (lf 778327))) (node (node (lf 83572078723204) (lf 3309875) (lf 1098955282677694476) (lf 83572078723204)) (node (lf 88859811120682653817520134) (lf 963877535123947578) (lf 1098976173398786098) (lf 88859811120682653817520134)) (node (lf 13758931077) (lf 102258876825640) (lf 13758931077) (lf 13758931077)) (node (lf 8121098345) (lf 1004413779926663224) (lf 8121098345) (lf 8121098345))) (node (node (lf 10035389081661512728588) (lf 3309923) (lf 81371108868116) (lf 10035389081661512728588)) (node (lf 32439284441139) (lf 1080987068958376032) (lf 107759387934788) (lf 32439284441139)) (node (lf 59928820162629) (lf 8265123228703135580212) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727597867109) (lf 5460866824533992112136) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 48929945329673) (lf 878300893584719896) (lf 9002893903664964468772) (lf 48929945329673)) (node (lf 9002857885867424759956) (lf 8855419019271705673744) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134154513055892) (lf 8855401037858544992332) (lf 134154513055892) (lf 134154513055892)) (node (lf 8255332411) (lf 828737104132898824) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 4630585349) (lf 3293449) (lf 801717705391882252) (lf 4630585349)) (node (lf 1564815) (lf 918829992434565166) (lf 891806191687614506) (lf 1564815)) (node (lf 8389107771) (lf 837755296893321244) (lf 8389107771) (lf 8389107771)) (node (lf 942183) (lf 1004418175557320724) (lf 942183) (lf 942183))) (node (node (lf 13624500363) (lf 3408193) (lf 6272640663966070390804) (lf 13624500363)) (node (lf 57728185999397) (lf 123151745286179) (lf 909828285704781880) (lf 57728185999397)) (node (lf 5973270597) (lf 1080976068271767592) (lf 5973270597) (lf 5973270597)) (node (lf 68726792478797) (lf 107758515519556) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10403094675) (lf 3342709) (lf 747687704002871332) (lf 10403094675)) (node (lf 8929061901273753084066) (lf 7526974222785304559632) (lf 108858899562566) (lf 8929061901273753084066)) (node (lf 100949364644900102929432590) (lf 8855364996966898057270) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028021) (lf 6567707497755597504520) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 828750302635278472) (lf 1080971123154092056) (lf 9002956954059747770404) (lf 828750302635278472)) (node (lf 7010591510958326464662) (lf 963853888912687128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 9298140911126400680014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419772) (lf 891787498379329544) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13221798021) (lf 3440925) (lf 846753701665669132) (lf 13221798021)) (node (lf 15100813465) (lf 918841538447507508) (lf 7305739413381651562546) (lf 15100813465)) (node (lf 103916332548252) (lf 9150503880653881835548) (lf 103916332548252) (lf 103916332548252)) (node (lf 1990851) (lf 90166329540644) (lf 1990851) (lf 1990851))) (node (node (lf 112710479126669) (lf 3391821) (lf 7305712375291212873748) (lf 112710479126669)) (node (lf 8633913991695749628042) (lf 1008918477656555596) (lf 882808888037507132) (lf 8633913991695749628042)) (node (lf 5973352457) (lf 1135039055815114792) (lf 5973352457) (lf 5973352457)) (node (lf 16175194343) (lf 111057050402890) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321931657363) (lf 3539325) (lf 6936777502612443775012) (lf 86321931657363)) (node (lf 33538930286613) (lf 8264952072126085890064) (lf 134148204068944) (lf 33538930286613)) (node (lf 62127843434513) (lf 9150593969139103825978) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130743) (lf 738665112659066888) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698373275) (lf 918823944650850332) (lf 828753596807315494) (lf 14698373275)) (node (lf 35737953542185) (lf 9150404799263056248856) (lf 35737953542185) (lf 35737953542185)) (node (lf 14698569931) (lf 9298167939321234718810) (lf 14698569931) (lf 14698569931)) (node (lf 1007727) (lf 6124985642184786214924) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355901063) (lf 3260711) (lf 891789699281633292) (lf 13355901063)) (node (lf 29139809902597) (lf 963877534855512118) (lf 9002893911361545863218) (lf 29139809902597)) (node (lf 11806492703664705601568) (lf 837768490630152232) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443547813) (lf 1004411579963850794) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301985295) (lf 3490135) (lf 7748479269057321205780) (lf 5301985295)) (node (lf 11142328850567594852366) (lf 1135020366734786638) (lf 103361341620284) (lf 11142328850567594852366)) (node (lf 120410416455883) (lf 963869282075672628) (lf 120410416455883) (lf 120410416455883)) (node (lf 17181843694) (lf 115455096979538) (lf 17181843694) (lf 17181843694))) (node (node (lf 5838659591) (lf 918823943845543952) (lf 9002839860469435924516) (lf 5838659591)) (node (lf 134702859460787) (lf 1134986279256588304) (lf 134702859460787) (lf 134702859460787)) (node (lf 12470512453668770955282) (lf 1117010363385823296) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950812216) (lf 7305676339897124077576) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914654638221) (lf 95668450738216) (lf 91266713518118) (lf 103914654638221)) (node (lf 101717040857240) (lf 9298077831044803428376) (lf 101717040857240) (lf 101717040857240)) (node (lf 14698520733) (lf 74772159913992) (lf 14698520733) (lf 14698520733)) (node (lf 2023615) (lf 7305649320498383061004) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1335431) (lf 17248952545) (lf 7231889365801174908940) (lf 1335431)) (node (lf 1319067) (lf 131952334995496) (lf 846770194340085802) (lf 1319067)) (node (lf 9224227824150620029082) (lf 1080949679992406044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 1099000914021089292) (lf 1827031) (lf 1827031))) (node (node (lf 1006739467) (lf 3408183) (lf 6125057704176870785044) (lf 1006739467)) (node (lf 819750800901554310) (lf 1116994973108994106) (lf 846777892263657528) (lf 819750800901554310)) (node (lf 5839118407) (lf 1135009369000722472) (lf 5839118407) (lf 5839118407)) (node (lf 108807751488355205487820840) (lf 105015709368376) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9731956877) (lf 3178861) (lf 81371108933652) (lf 9731956877)) (node (lf 63225878470707) (lf 1135030264486920288) (lf 107759119564868) (lf 63225878470707)) (node (lf 12249124497688531386436) (lf 9298167918430513791028) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13724936103172250681396) (lf 6789032397843495747592) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 84628054252200188107210760) (lf 878304192119652376) (lf 891802893421166628) (lf 84628054252200188107210760)) (node (lf 1499191) (lf 702645107438092312) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 8855446073854818779212) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980599027) (lf 7305757404690416893960) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2483200005) (lf 3457297) (lf 6936804511016068513804) (lf 2483200005)) (node (lf 2214830097) (lf 981880387217866798) (lf 909820589123387434) (lf 2214830097)) (node (lf 68723839311925) (lf 9150422815860589019164) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892581) (lf 122605479460884) (lf 1892581) (lf 1892581))) (node (node (lf 42332338626571) (lf 3522881) (lf 747678909252026388) (lf 42332338626571)) (node (lf 10920940896786378440712) (lf 131952334995520) (lf 101162318168120) (lf 10920940896786378440712)) (node (lf 7047094343) (lf 1080977167783411752) (lf 7047094343) (lf 7047094343)) (node (lf 68727060930637) (lf 107759119622212) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161207443) (lf 3424633) (lf 6567806592340562624548) (lf 14161207443)) (node (lf 1482805) (lf 819734300642836496) (lf 111056580640842) (lf 1482805)) (node (lf 1071978770998050958) (lf 8855446061760190873654) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980549861) (lf 666607518621007880) (lf 16980549861) (lf 16980549861))) (node (node (lf 6107144219) (lf 1135014318682636312) (lf 90167202086948) (lf 6107144219)) (node (lf 9076653868811560468630) (lf 1134990677302902808) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901719) (lf 9150666037728258162766) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025498824900668) (lf 909801896888844296) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 1543577607) (lf 3359007) (lf 7305793435686459179020) (lf 1543577607)) (node (lf 303139) (lf 981891933230809140) (lf 828760195219259442) (lf 303139)) (node (lf 1135011022429913244) (lf 8855364982673246896156) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876069) (lf 1099000915631702052) (lf 1876069) (lf 1876069))) (node (node (lf 918813498284261508) (lf 3440975) (lf 801722104512135188) (lf 918813498284261508)) (node (lf 4093992973) (lf 1117004865827602467) (lf 7748524327043827548220) (lf 4093992973)) (node (lf 12101460473105837752328) (lf 8264979110216524578862) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 16040943791) (lf 122609103339594) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339658901) (lf 3441023) (lf 801730898994544676) (lf 99516339658901)) (node (lf 64325255864341) (lf 819734301314039824) (lf 115455969525842) (lf 64325255864341)) (node (lf 62128917192781) (lf 963882476215304256) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781943) (lf 6789149491433807593480) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537050976269) (lf 927848736091652124) (lf 846767995316830246) (lf 33537050976269)) (node (lf 66524279119913) (lf 918817891968090136) (lf 66524279119913) (lf 66524279119913)) (node (lf 14698504347) (lf 9298276037806919712880) (lf 14698504347) (lf 14698504347)) (node (lf 974943) (lf 7231790286609372577804) (lf 974943) (lf 974943)))) (node (node (node (lf 1140924423) (lf 3506473) (lf 909804096448970764) (lf 1140924423)) (node (lf 125355399856260) (lf 1008913531129298998) (lf 9002902918560800620594) (lf 125355399856260)) (node (lf 581699) (lf 963869282075574312) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 1004403883919212594) (lf 7449944167) (lf 7449944167))) (node (node (lf 13892722831) (lf 3490139) (lf 9002857866071852417044) (lf 13892722831)) (node (lf 16040452267) (lf 1008923977362178134) (lf 891820483728162884) (lf 16040452267)) (node (lf 8634058124478226456770) (lf 1135006070465888308) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7986896979) (lf 1099000918718709842) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282175639) (lf 1008895936393117712) (lf 846766895268331556) (lf 12282175639)) (node (lf 103916265447589) (lf 8265060158517142978576) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569875) (lf 1135030259721961536) (lf 14698569875) (lf 14698569875)) (node (lf 136905775554745) (lf 765686710423339016) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537312397) (lf 98960543219752) (lf 91266445148198) (lf 10537312397)) (node (lf 136351858458776) (lf 8265105198911463276568) (lf 136351858458776) (lf 136351858458776)) (node (lf 1843357) (lf 122604674023432) (lf 1843357) (lf 1843357)) (node (lf 2105473) (lf 738667310608580620) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597579) (lf 3195139) (lf 765688908372852748) (lf 1597579)) (node (lf 1826977) (lf 138549404860456) (lf 7453367404769078444074) (lf 1826977)) (node (lf 35738222026805) (lf 810733699129049116) (lf 35738222026805) (lf 35738222026805)) (node (lf 12986944728738332016672) (lf 1004400583371014164) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 5033517067) (lf 3277113) (lf 6936714443421567451156) (lf 5033517067)) (node (lf 8486322024707295297670) (lf 112161125400640) (lf 882806687403638840) (lf 8486322024707295297670)) (node (lf 127008023109831) (lf 119852807749672) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 1004411581171810364) (lf 7315742763) (lf 7315742763))) (node (node (lf 10805715085) (lf 3408241) (lf 6272640672762163413028) (lf 10805715085)) (node (lf 102816619602099) (lf 1135043458626453624) (lf 1098986069003403332) (lf 102816619602099)) (node (lf 112713566560397) (lf 8264979114614571089974) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104933028083) (lf 7453115184498247565320) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88520954912905) (lf 918841536568459288) (lf 909817291662245924) (lf 88520954912905)) (node (lf 93696104730989123407757334) (lf 8264843990133075312664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215052822) (lf 9298239989218691383372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250171) (lf 846751503984590856) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000343173) (lf 3195157) (lf 828739302619283468) (lf 10000343173)) (node (lf 4362346521) (lf 1116999921649516590) (lf 93465736773674) (lf 4362346521)) (node (lf 4094074909) (lf 1080949679992602652) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 1004400584444756004) (lf 1876131) (lf 1876131))) (node (node (lf 5167521805) (lf 3260741) (lf 7305676346494193844244) (lf 5167521805)) (node (lf 3959775243) (lf 138549404860480) (lf 101162318233656) (lf 3959775243)) (node (lf 7047012361) (lf 1117010363385823272) (lf 7047012361) (lf 7047012361)) (node (lf 8389501005) (lf 1004413780866187334) (lf 8389501005) (lf 8389501005))) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 7305676355290286866468) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 963849490866176016) (lf 111057654448202) (lf 64325255864371)) (node (lf 53331750412365) (lf 1008908577555349562) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298276040563618513076) (lf 6272631650169745866760) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537361555) (lf 878300893853155356) (lf 6789167522324991524902) (lf 10537361555)) (node (lf 31339772813337) (lf 7896017195049270280216) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288921) (lf 9150566962934502342742) (lf 6510288921) (lf 6510288921)) (node (lf 17249050813) (lf 74773770665992) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 882782498684698636) (lf 4765048839)) (node (lf 1351843) (lf 1135014320561684532) (lf 846774592386596914) (lf 1351843)) (node (lf 516151) (lf 9298167905236374257692) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 1004411579695415334) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3162451) (lf 828743700665794580) (lf 1171471)) (node (lf 7315365925) (lf 963883583041880142) (lf 909830486070214716) (lf 7315365925)) (node (lf 50033081294923) (lf 9150593962542034059310) (lf 50033081294923) (lf 50033081294923)) (node (lf 8855513644349823500462) (lf 6376063056) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12147957909) (lf 734172510832263184) (lf 801730900873592868) (lf 12147957909)) (node (lf 64324987297813) (lf 837748699823554576) (lf 134148204101736) (lf 64324987297813)) (node (lf 6510223377) (lf 1117004865827602496) (lf 6510223377) (lf 6510223377)) (node (lf 66528440393833) (lf 747672310840082440) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478020865789331144716) (lf 1008895937198424092) (lf 882796791798988838) (lf 10478020865789331144716)) (node (lf 66524816023577) (lf 1116976278525181976) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843419) (lf 1004384089891045384) (lf 1843419) (lf 1843419)) (node (lf 2105583) (lf 666609717644263436) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2751602697) (lf 3408175) (lf 76972793921548) (lf 2751602697)) (node (lf 30239724216359) (lf 1135007172595253302) (lf 1098976173398556722) (lf 30239724216359)) (node (lf 1630403) (lf 1116991671687872552) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 97862910869554) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892706439) (lf 3408225) (lf 882786898073387028) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 1135024766928781398) (lf 909834882237677636) (lf 8781505959233624260750)) (node (lf 8634058124478159274122) (lf 8855355988668131672116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 14966161496) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159239) (lf 1080971122617221136) (lf 9002857874867945439268) (lf 12282159239)) (node (lf 134702591025317) (lf 8265069165716397735952) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728661) (lf 7896134317226884448332) (lf 1728661) (lf 1728661)) (node (lf 1153058410315284664) (lf 7231925392399170682888) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 270363) (lf 10939269160) (lf 1098969576328986662) (lf 270363)) (node (lf 94905178124558541550600218) (lf 8855446045267516456984) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2072781) (lf 1004384090159480844) (lf 2072781) (lf 2072781)) (node (lf 8658067521) (lf 6272640659568023879692) (lf 8658067521) (lf 8658067521)))))))
set_option maxRecDepth 524288 in
private def p34438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3392a21c3c5079a33d2a20d36d178a2ee41e38bbaa87f1f943ed8782a87b05e42d5543b806a122aa1cc217044206a2a19c25f2865122e331848a918323ec4605437842e08840d754358ce2013c13c484391f6210a139c04704e550ce023827aa863230c422c8ab108950be3f3942d8fb61bbaa15c04f04ed50a632086430f45509e31c863b0f454de634393788a6f184c07b853688df1ff422d8247087611baa12c7ff08d9505e30588070ac6188a1c4c25f0712505aa11c6f5024e052418d9421a83620f206ec0dd101a1fd2a0fc47f0c32185c255541d8dea049c38d93a70639506e4a08886a833097c1be9417809609e20d8c0f7024506b60d682190361505609e8578873b117c1ce53cd88b64f32a09c47f00d60404255429b84c201c417d829aa8234c2c28a907ca81f029c27c540d838a070427c540b8c2e05f401281bf046550262b1854b16e1501e456887d92a621f2117c21d045e048aa02c60b0c460764a01c8ff109b2524426540182f206ba06ec7990f2e195206cc0d9001603729ffc26105354ff605384faa6f309849bc53fba7f64c3c9f992fea7f74fec285850921014fee99d851520e54fe615191a89f6f3e947e085091f6d4fde105810ea7eb06dc2e653f38a1a142482d53a58c3204049d253f1814e13f29e9c60b048e4f3431193d1916a24164838904a79f011c13b53cd848e11c29e5c045025a00929dfc795037a0ff295dc6cd0fe94abe0268492a41b1c2409e8330a39f0d2c093814a91c70f6c1e48d2090d7197c138482d90c6250c4164115822a4af23c2c79b0fe91e063c287dd0f0120960fd80da822b4acc08a84d11f1d207626592a2822b4afc08a93d322d104569e593d12582195c31f863d0c7221ac906916904ae4f3c9518043257e009408a90e1006e4aec9e691cf0cf64efc4308865103a209448588e308f21a7431a48e3a55e147447152bb8de61bd495d813d24a94f369069169257e4f349f248e391c613f29e6c86b0c7e18dc9e6411590d648348b4863f0c7a4f3c9518043004a4afc7498e9505c2410416f811525254fbe1709040a72b00f408e80d6a41b21ac31f8041257e19c495193d10cae4e548208515006a4f749068272a7bb11d4245520d866e4afc31f863d0082009409292c10c7222ec40e888727ba0dac92a825d0dea0c741fc82cd05b648329f5c18702914e5643593d1272a4f729f3c24903554f76949863f0c7a010401292bf0c723a4c74a82d9241a0b2c16682f504e64f74192838ea72b07ec02093ea822b4fa40fa812d022a034a435c63f001221ac9f7929327ce19c49518039272a43829f3c86b22d200cc82093ef27ce4a4a9f7d3ef22d20b7c95f53ef90d6018c03080091d263a5433892a3006a00e482090e1023a4fb606981e303d608ca435c86b00ca473c9df92a300ce12c49554919926224629f3c06300c200247498e9527cd4fae08e80d2a7d307bc08d80d2a7cf047406981ef03ca08ca9dfc25927a24b0432b863f0c7219c48b492bf054a09c416a82df06924efc906486b80ce4aac25892a310d619c48b4486ba57e21ac9f2c2d524194f8e31f8639059521ae31c863f00ce4aac33c8065239e218440e886b00a60964152828d05d60b2a9f0c7ab0e354f7e124844ea7bb18fc31e803f004a04b40cf812101114f4633693d0a77f0b34949840324a9238e47193bea7b72094495871aa7b31d640c183b2a7af18fc31d836b08060cca9eac4c325794f4e33893d1a5464f3e26192b2a79b0bcc14d53cb85aa0b8490680a520814f260cf819904654f1e333803909154f16094814aa7871d640c185aaa78308ec10a862110ae254c47e53bf8b8a173c95d93bd88f61bcc094856ea777052c9dcc8651083246c42053b78092124a9dac7732767212c483893ca7630294069409384be098c79f40918126002404853af8c26189a9d6c4810d5602bc27d479f8f3e10529d5c0a505e60b2a9d4c165003604b408f80d2825b04bc0968232a74f221c4a08928a74b1b7429b53a38c321b7429d536b84ca0dd49b553a18c3214da9cfc7d90dd625444a9891c91972504465539d87124e6e3379386805300bc014905a91a3248c468539982f208ca9cbc69f0d3a487a9cac38304e5244e41288e290432084489488d904a22329c9c25f06fa09ca9c8c8cd12622382436c86d128622229c7c94310d94e36338931ca717097c139427784be09da9c4c94110d54e1e12f827aa70b044c9c1c903106f248c41b417d82fa0604012538182fe05ec012537f82ea05cc012537d81ca04429bdc6bf017e146a9bcc07105394dde30a84ef0a6d4dd6450895312894dce22d846ea6e30d9c0988330a6df4dbc1e983bb079e32329b7d36f1a520ef4652536f87820f5c641536da6da4dbc1ec83c117914dbe9b68d29077e2f7a9b6c3d307760f445e7536b82621c04198536997da36642da8d90a56309240bb81aea53b4da4958851525394da6286850b254d496625884cb098e3ec28a6c4cd259d0ce619c914d24b140a68148feb069241528a6d36922fe0cec9314339a29a0d4419c834d22c14da619f8355229d49669b4914da4b20d141ad914ca4b345bc1a09258a6d3458c925834925314d9e2ae85471b054d962a885550a7a2dfa9b1d36326ca00a40168fcca6cb4d8c79580331e1d4d8e0158031006e3c429b0c24708d9) (ReplayFast.packedGroup 6 0x442a4dc24f275d5166368937728b24e829c2c2450ab202fc9c28622a90301840318232904f209c42e5471842a244241dc10f0dd220ec493546f8da214e2a34c03d01a6519e0098088a8cb0924a4f545b8da21bbaa2ccd1109ba512e3c48938a893039c088543b80824e2aa12c7fd0c41508e15d83fea83b04f43848332a80b24ac3db53f58f6219843d953f384c2519a9f6c26528b14ea602293a8a7d301149f653c18c164f029e9c26129354eae232944aa6c30984a2d52bb84ba50728e7c25d28452f3e11d940492b30984a34495788b64f4a4aac6152901254e28a943a92a31e6495d4949a8de51924a3c4612891250ea388bce9283116ca12448b88ea122a49cc60d27e921ae12b886a926314149f94923807a4fa2483c039239d23ee13193aa8633097418c447188b611c2177c46105dd13b623c84ec91ef090c9be46238c16188a1cfc45f073d0a3e12c828e85170964145428d84b20a32144c25905110a4612c829085e3118417842ed88c20bb2274c47909d10e6e22f839a84e3095c138431d84ba0c7245cc45b26c111b622d846c88d7116c235446988b611a22b6c47b0ad915ae23d856a8b9318342e445cd8c1a1732296c6110a59216645c8858916f22e445b4879917221e241dc8b910750856483821490a7241c42948db920e236a464c90711ed20e648388389157241c464484b920e212a003c8ab000d21a64558868912322ac448482791f6209a472c8fb11c92486491892091b3248c46c48c79246231a441c923110521d64918874912724e444948eb927223aa462c939118924ae4a4894691e7252447948cf9292233a451c949114521ee4a4887a921b254c486482992a620a2478c95311e123a64a988e891a7254c46948a192a6228244ac9531129246e48d892a913f246c44f48cd9262233244ec9431139242e4a0890a9037250440d48df9282237a3ecc9550fb124464ac87d8921f255c3ec490d92a21f6231ac90d0c69242e485863490bf244431a485d921e18d210ac85d0429216e42d821490b3217c10a485790b20852414c8570429001e4148006904f209c00348239046001a40fc81f000d206e40d80068803117420043fd88ba0ff21ffc45d07fd172e30685ca8b3b183c2ce459f8c1e167a295c6110a5514a630885288a5f184429753678aa64d9a273c47909cd13ae23c84ea89cb11e4272456f88f615ba310c60b0c411876305861c8c3f182c30f549184c65242a43c247290d51ee231947a8c4f184c313545784c2515aa1ec617287951861319460a89f118ca27427384be09caa0bc245282d522640593cca81b1204a06540f8902503aa0ac70928294fc624093f0a78f11d49e353bf88ba4efa9fec48127f94abe23e92aea76f11f49db479f88c61e7a9c9c04b27250bfe23382fe84eb097c13a453b8c3214ea163c263058d0b2e13182ca8593098c164449388fa124a27fc48109fd13e624084f889ef120427b537184ca4dc229ac6190a6914ce30c85328a73186429c43b188ca0ec21dac46507690ede23283b68837118c20d441588c61052209c46308250a76130829c8533098414c429f84c20a7a166c26305990cb6132832c866309941984579890615e214bc261052d12a623f84a88b5f185c2d745ad8c2e16b22d5c6170b550ebe23283ae876711941d9433584ca0cd2197c265065d0cce1328332859f098c16744ab88fe12aa253c47f094d128e23f84a2894b11fc25244fb890213ea27ec48109f9169e30b85a68b53185c2d453778da24dda2eec6150bb903f623f80fca8bb0faca44544584c65112329c65328b90e263378388a86b097ca1a53c38c2e4f0a906c26524194f6623293d8a9432404424c9391091527e0ac81a8a93b190c39f4887910e2504494871890e724e4439549b82f251a40d448ef920e23ba44cc93911314e9e9d3831aa933525438c5497838607f213cc2970532002431b8278a92b230449654938be63452a48c2f501520b2aa47c843125903f60388687095503e607e80f900495236008863d04ed522e322801927fd5226232874f02ee0ecaa43c60b10161882a04c5572811521611c8423290706d40ed5481839a03c4119547f847624240ed885591722152a31c24728c551f612681a6a8f71e6c20a46258c161892a3cc6cf0d9a1952a3bc46502ee0ebaa3ac1bf004951ce4808937927224daa38d47128e62eac1e38ba6a8e70f7c1e68c82a8e30f841e583dd179151bea37898907be2802a37c3e107ba266aa36cf9d1e4a075c79b546b80ca50ae01f8088991b19c4a154bcf991a2f3aa28c48308fa163a61bd4511882108461b54698c2e4de4a2b87550b592f4e5ef842117a5519e40792bb28aa1952a32ca1d157a0f6c4d954638c16202c31093d126e5518624086ab0ca9517e02293b0a8bb191400c829c882f118c20b4c8da8ba0f6c1e28c8ca8bb32941e48d28979f2f3c5da83c317bd516ea2a9456a8b30cd401282c303961062a2bc0650539515634286810fe90c6e12e831aa8a709240d35451885a10e46a1544f8f36105a95dc80f257520be47d882ea89b09340d7544b876a05dc0bf808ea8930394178441988c61062a23c4630f361062a22c6ab015e0b3213dc25f0cde0dcc13d54438db61b5c32a4627902e189aa20d441262e12fc97c5441899612cc9984ce5a6da5104a218ce107be)) (q (ReplayFast.packedGroup 6 0x570e3a38171073d54fe22282bd2a7d57063858392ab7f4e04012832107654f2e0528263279543967c9818f21c956f62ae9594ab7715742a28c56ab7308ec0db9403a8061882962d2c525861d949af52c58ec21da496255b78d1e331a5fbd5b5180216dc5fb55b58b72170c6e255b38d1e3342ad7c5bf2b5d56c60c185aea9430904a504d198f123462ad7c5bd17f316c45fc55ad8e861dbaad5c641059956a60df81fcab4f17049b44137827604dc11955a5a68242342859318ab471aec60255a182c207f2acfd51502ee0db40d5559d8386111c0fe559b847e10dc3ff83d108d954e63ff87892a71566623181c30465565e0e18418aabf01f4aaf55958a8a36daac0c2cb0daa5602ac9c6dd020214e268ac1711a29564621082bd2a09529619b94a50671563e1ff958f26e5534612382bd08421e540de94d107fe563e45188aeab1b501c17754478896511aac5c24729a156265c18b930a9236ca5c1c55f0a8a2e0aac3c1c3289d56161dd8b5caa9308dc3fd80bd2a914fde11b883910a64fda0a9c15302ba0092ac1c03d01a555ee2b885aaaaf301f40cb552f8d520b32a80c143046a076aa7fc7890f65340668081daa94f236448154a582620cb29dfc8a1277d524e0c185aca8b305e42d64d1b8c4252943d84d198ffa529a68ac747073920ee05d883a91af54bc46b48dd90b22372688c1c904653426a8481dc9a03214c4544cf5808a034a5a8cb5119ea34246804cf596a233d4680c6031a3533d667a8b511a3234043ff86bf28b2345412395390f1217ac6884d0d9a1a11c2a2cc5f716a134663008b509a1310ec67a4ce9807e52040124bc5a90202225a8cb51178a55e2612c4392ad52f16a4995010bfe2d466128cf504722f1468d843d0ffe53ac45a885328b23404a7f8d192af602ccab59547036606dc6748d110f4210645a885df1a292d460528b51292614fc6848301022e1b4416595818d564e82abfc683095155ee6128cf5087a55eaabec2510c4d55ee5e286bf2af953fea2c8d01184a33d411c8d1b0ffe10f4a4985570d6e3454a9c87892afd51666128cf50472346ca7588b511922d44a4985f31a2a55ec68c94ff01ee5162abdc55d29252d46ac08b51292655ec68085592af155ee2fc957b1a29560668d8b512af634546128cf5047253ac45a8853087a17cc68080bd03ba06dcabfc5df1a2155f60619052aaf7157ca49d57b2926346cabe85f71a2955f667a9551848e5542abdc603292553360bb81aaa927524c61294cd2af317d468a54cd8476533467a55778cde09d2abad38b04ea002c9f15493984a346ca498d011a362f1422286bf25c9524e61295750476524aabacc252aea5504a495575921222dca758cf4aae70b5490a55719f7e3d2c1528f5caadf543c105956aaadb23cc47f556ba6e655a60ee956790a622d2ab2c0e7021d552635b9548aac713749d254cd88725332a9ec1b52a7955860df81c1004954f6218953caabf05a40cb555d91e62352a23c1c3288d556e1248159287207f2a99c7ff087654caaacc7510fe9555e26f95558d9614b2381c7030fe9554e36582eeaaa310eca66554f9042218aaa6c8b5120a1892aa5c0670115552607286c71075551e0da842303b953ae21e94eaaa8b039408755438fd60bfaaa0c7fd0c45547e21e951eaa7f06d4a9ec78b07fd4e6630b9398aa771ffca9cd3732a6f1ecca9ac92b115d54ce12180bf2a1d231e4638902aa630af41ff552f91d6167aa96c159035952dea5b86e8a9431894a508196aa1b2024a86552b90d2230aa94d3830c49549e43e8830aa4b1e5426f85cc9a1b34340cb5523a7020ed2a90c0ef0a5d547e11c9516aa3b1e842ee551b8b62125ca8cc74702e2167aa8bc563299954560bb83b2aa27039c29784bf0dd5544602280d4aa1f4dcca6a810eaa1b536ca5e86e8aa171adc3fd81b70f12137c3d994e10b99542642a894eaa0f0b8480e5505837a1e541ff5503a03e0b84922485190a2043aa80c5511a0153fe2a28d08a9fb0ca41d754fb843608a40d454f982ee0ed2a7bc06527fd53d63fe86bf294f529c31153f7a7ee0772a79c1ff07fd53c636986eea9df53549b954ed82d6065aa75c7ff26e553a603f8110a9cf1a1c25454e58446048aa71c7890b995386464894ca9bf13cc05854dd84161bb616983fe8dcf1bb43e486e6a9b708e4a6954d9848e5332a69c80926e552ee12893ae978b2f14a5d94d30c0a3402a6bc2bd05dd535641c88b4a9a72f14a5d8cf5083a17f4a698d1485cf091c4059373115e21ec17282e70a265332a69c2470aa25332a68c80b26e5533e0209386a807500c0ee54bb978a17fc61294bb1a2a08ec20e8d010aa233d4a66c80b29924dcaa65c1ad02ee0fc2a64d3d10c45531e41b8110a98b03dc9bb54c3836a0772a5cc80b2971530605380daa97f0774a018622a97b22dc49354bb8bea2f12a5bd4b30c49343642588b4978b116468d841d178a092467a87ff08a2118c0e194b71a2a091c2379463116a16c44828d0d0c46056430b81790abe06a4119811916a131fea40808c978b2f1468d8c7f083a52dc68a87fd048216fc3108909116e33d4a5cc3db117152de2fb8458a96b188ca59c905124952c626684cf057152be36582f090a320dc42854ad922622faa55c7890b9552a611481aea94f1ecca52c92b11fd528ea0b949fa706) (q (ReplayFast.packedGroup 6 0x1bcca4793c480a7014c75c81070a025a54b4b8ed680a73b9408380531c2a144c7834053820e140402987e10c2e1fb430a8619281e3b5c2bd8e371df61dec2758ef31bf6137cb5e8ec90b26368c2e08da6820f3bec0838e831d72014c3f087ed0ef6244c2918b24922716e4029410780a63bec2dc8e831d72041c77d87ed0fc21dec4898ed700a61474592c1870c26185c6df4913ad7a3b24029857b1de6164c48985271dc9244e30b86192b6a369a083c7e10fda3bec3bd8dfb1c2a014c0c382310c26185c10f8ee50246041c59248239226208a71bc0530b123bec0c78e36a8e751cc3b9405d80ba206a6dfd5a71b1913ae02987e10c26185c3f686151df61dec27596251b7d13ae30986170c2a16ecb1340018a121a744708913119a22fc275800109155a2e31c82cca83f019ca0f405380a65a9a741ce831df5014e2c4857b1de6014cb45822d043e3bec0d485931d925af630b86192ce55aee9ed88bead73142c9ee56b7820a0c0ab5ac04f270d5ace30b86150c3213e427b801b2d6319242bc5653aca6230ab57c6150c325ab605786ab09fd5aae3808332ad4f3bec785ceb91d071304772405380a63bea5fec01301a5014eb53968b0c2e1864b55847d0b12161c2bd85230a3a38dc7858bfd1de638547838ed71d0611ec2b485930062026c34e86611d9203f425184a51cca19d40298259104d5aaeb4585b12d553a0e30b86150ace1bd477994151d055aaeb5587ed0fc21decb4586130b6e3002b55ceb92d1615f477985931d92185c30c84c9094a019c6fd56a79dca1fc43f086130dde5a9cb548be90a822ffab54c53f0a962faab53c6130c322fccb52cbe30aae2fd25fec6130c2a2fecb4587e10fda3bec3bd8bfcad47100c22856a18c2e1854b3d569f8c2e185430c84a3094a190400984fe97fb16cc5fe569d824e1bd433480372d370524a47d48f0e355a26116821f0b1206aaaa9c0ef2aa5368e30b86150c2636ec30c8da31b1a503cb445693808209eab47d68f2d255a461bb8458ad175a2cb4853cd90164f34b4cc0ef0d965632b4bc5031dc95a5630a8619281e385428a8f06a96752cc3754da58aba3692b49c6130c2e18646e156919dca184c30b86192d22370e6d185471b855a46772968f8aba185c30c8da58a8a3692b46c80908d55a2e3f887e10ddd5a2626f8ed6ad0f091c4058789086e578cb42d5350f615a0e2db85bd197556d63ae86130c2e1704ada5681826615e2b3fc5bb1a1559f6ad08c36acf7120ca0a5679872e0c6ab3bc37704e959d61af82709c1b0f340a44e039c1a03f4701567380ce12926edc6170c3212c470684cb094a019c6ed556f8ab602f411b87fb087a55ba5e8c43d08622f42b38c5c10ede51cc31054e780e2539ab37c449289d59b640987828f0b203c3c25421824e1bd41a5814928420c72a72c21729c9588e2e18148964b588c592566b84a2571ab34c3f90599239642188e5029216ec2b6566791460ff2b32c2d31ef1598e19996618c920b32b2fc40328895976409877b2cb71fac377565988920b32b2bc6ab09f959561d0829c903f4e3c40f5653908a0522b28c18f1f71593e39c87c2ab631d64ad85645a71e218a436c31d120e10c438d42c1a8362182145c2c110c209c43158629063621b414542c1a712506cb2242bf85820afc140c25905020a0c413556b847255aab26c937109d592e45b893ea7e314849f84891863a224442f5649900a11c2b23d42106355916145862f0635590e006801b01ad590600980d6ac3700f4b0d563f801a006c06a563d80b2063404153e18de64f82b1dc7630e3158e644c8834ac6f1b8418256358ce24f3ab19c35504e158c60048276853f118c232846705920a7c163562f88ce0c0a9d9d3b3032957b6af68c6cac5b049c0a4562b8ec62d42b14c6490e7d553eaa78696859f1aac05782cea6d31a7c48545918b223634ad38be489d31a8427445918b224da42d985bb17d1589e2e08dbaac3b196c1a5961cac4b16d46e656238b7617045c44b2597162c942da8b92ac3f1f8c23287ef2c3d588630880ef0429587e1fa83ef0e6a1dea9dcc127068e4ee2b0ec6f52c250a7e3208013053d586e045961980260352b0bd56703b54fc62e793f0ac2b019c25456138ec21c62b08c46308ca583e09e87090669583602184929a4f35e41e68d26ac1719bc13b560988c6119cb0056078fe61f8c23395f0ac0b19c4a195603983e30742128c26ac03029416353b982924ee443555ff806e05249dc8270abfb1bec095856cabf706440a455f984e257de38c891b10c957d6197832d0c7600349c355ebabd60fc2af9c6f50e3157c63778304abdf4e0cae255edabda0f0c1e48bbaabdb2e941e28c70abd71f8c3f7877aa73701049cd55e982be06aaaf3c46508ce019414b55e58d8e1ba2af1c4371281578622e878b1219543e40482432a1d1c0e3838702abbf1e2c3d955dda1be4ae41af9166abb702f411b81dcabb319b49db55d78e4a1cdca21476b8e8616dc3b5555581de5552aeac179035123b648288c90c4607fc2e647c981ce23b447488d911fa14bc3e495c4905b20b413855d3901a1cb43bf4d1b8ffa346aae8c8150efd573e07880f3004907060e081bf2b9b021c0428024a9ab535423855cb836a1e2c1fe55c98eae0edaae3c815275d5596122854d2ac95716122855f0c49) (ReplayFast.packedGroup 6 0x58ec72d537186920d5472c8e5b07424dc2a0fc62f0c6e4fae02082768c5f507c72f80650c5e3964b5096791cc2396ca358e471c4e0104b498dbf06ae1d8c9f58c8d1d594fae37981290cba00e438c892d011e210c9f5546b8c5e3964b3c8e5b283e397cafd946b06aa3b246df858d1d5a131c71b55fb8c5e3964b3c8e5b283e1f843f696551cde584c75695fb1d9216346df877d0ec62d441b682d11d3d584e3178e592cf2396c157865f2d42398423d941f007609c443388c12c26380c4a98ecaac2700ec32f941f0c2a18649ee8501281e584ab2ac62f1cb259e472d82af0cbe507c72f806504c257ec0138ec91c0600fc09880a5004a11f4756803b04e2219c46093dd2d5e584e75f85031d8157ee3178e592d423984b3c8e5b006e0abc32f827110ce210c71b9419825257ea317d41f1cbe019411687ed061a18bc1d9829c9dcb506c12e890b063a1a64b34462fa83e397ca2b94f70c5e3b9472394cf1b7e0d2ca678dbf0cb65062a67c37f2735506672f86f51082506c4948f0bac2638da772ce5f00ca0bcc73782d31d87380c6f1c03d0ceb0474046462f9cbe009c7648ee51c0518a633a867b0cf25a046f1941f1cbe18a47648ec31cb218bc70a8e5a9d8719d433d86792d02378ca0f86291d9259e472d94191b7e16347618e368c5319ec33c96811bc618a419b86751cbe51ac78594cf273618ec6df83570696396cb2a8e58a8d70d1c1a98e5928d6396ab40c4d32d2d59fe2bc858e8c5f18a419d833d0c5d595672f83a106620054b2a4e598c2e186472c54198c520d541ab862e8c5319e433d86291c6d3b5e0218dfa9cbb0ddca1a4bf9856209c2420c397074239f4093831a8c5318a4761462f9c4e3c2a314c6290b123b22314c57b17f219e433d88411b7e1d84314862f0e3224b44218e6102523b5c0a48f0b006219c49e78e0297f32fe433c867b0cea39740c794191bc659e6b5e8e5f28d70194b2a4e5d9cba3b22a0cc6790cf621046df87610c5218bc38c8929283619d40c78de32d7a397c73e9457024e59e2420c6790cf6210473085811d8521065fc86790cf618bc33a8ec30cda2104b4096b51e1650640c3946b16a204a401b818f1bc65af472f9457072e0e8473e831b2cfe223c421814b03a65a9e3968458ad03210476196810cf619e4b4fc4d31bc55a065fc86790cf618bc33a96bd1cbe515c0329655072e50d473e8f0b02560c6c447884328323b5e01b814890833b0c5fc86790cf618a4317867506fe0e041b4837b1e163b5c01b81292cfe052441e88412836219413882b11bc65af472f8e7d2cf2515ab3fc187031e378cb5e80431cbe3a7c03282dd011204747014bf98cf619e45fc8ec91c6e397626385891cb93b0e2638e5c9cb339f407e8e5897f308b410f8141035619e433d8e371cb606443f687e10f061da43098c010c2e2fe2730c6170c32398407e8ec29bdb00f40474de38c2e18646f680fd1bc5396e30b86191d1a03f472d4e038c2e18647014f0b8c2e186478555a7814a0b2aacac1f52c4954a608e8088a8d7184c30b946b2cfe2f02a35c5b30b822efaa0cc58d1d913b960d1811d28d53aee30a8619014e13fa758c6150c32147ca074e2780a6376c6468ee51c4d376e6ed81f7008e1fa43f086130c2a3ac4303858b2d021f0a758c0531bb65064a9487f10fc21bbc29180530c261fb430c8ebb1d163ac4371858b0efa3af43b195951ba150662c480532b4e506476084c31d59506630b8619094618dca0c55a78b12014c6ffc4bb09623ad26edc0271bb637fa705c69d1215376e02985891bb6382a9b4c25b0cb24da275cc377271539b609586fb1121009e0138e33004e3ae40294027ab4e39b401356978cf619e471b4e6d8b12014cb5782db1cd959f62638ebcab4f014cad38026ac4f1bcc38c55a7ad3e3b2c25d8efe9cdb54a4736539d8346059277ac13102c93b46095831c9ceb162c7644de5ad7a391a592c67b00b20aac14640279d9202cc02987e90fc2087c11387ed2c4e009c75482dd1caa012c9ce93931e1a3a643be83510ec62d441b884172cf9009e2bf802703f2162c2c48ef51e1a1bcc20e80531d76569cb4a8e5505a639d476888c3117e21a448d8b2506f23792592cf0d2d2e589422787a508062c9438d56979d32014c3f087ed1e1a1df43b1835516a1589e76482e105c6589c7248ea12d2b012cb40c3832715589e764858900a6589ca948eb0ac4f143476480b300a61fc43f086130c321b8c37785890a4a36142a28d96804f16240198035004e3aec72282e327160e0c74e562586f211626f2c22d0fda0cdc43582af054a0ac47348e891cb637941b6806505e60ecc14b55a78cbe197432d8e4507123af2a94c4c709863b829e2c6a112153b46b5c93dd0a223b42785c67b0cf23c1e71d80fd1c8d3bee123880b08e24f44a434ef38a4a181a772c4c71c653b5e30b86190cf619e470d80fd1c513b260298e331d73134c25d8ddf2d7a38a2742c4b71dc13a0e74187630ec23a52741cf030ed23a6a46ec8dd0a59399e2a680e7048a54a40884e5d8c2e186433d86791cba03f47564e378c2e186473180fd1d89385601f81a31bf701940474dbf8c2e186473380fd1d99369e30b86152d01368e0988332964b0d24742491380964e2a487c66f070a4e1a029c0531df513ae49b890e80a73c2c2c38052820f)))) (q (q (ReplayFast.packedGroup 6 0x5afeb5a90a8a1475afc8515475814618fc31e80cb28e95106107852ea4b3510492c482da6b24cd425a934c810720b4041577980764f72bbbc5471ac95dd639e8672aee704e4119572989764bf2a02d405115d4a76403855d2e5140f694e90452072142481e577189a24862bb7cfc91f721434792576d886a5c4abb5c50909155da60c183b4aecf00ec138492591562492bb2cfc1269a12fc99757639f924c742599334aec308649d7575f82725ce2baec239087a2502badc8f3115d5d660db8d0929fd5d5e29f8cae83c3100c1c841df83be07fc0f0564f8fce1f7cb2757558412076aba9c40308a90f065ab83c116955d460fd8458ae9f0f845ee574d80da0a72645cbb319460f1464556e7a34a5b9c8d850a3a332428c1a59152ae57028cb95574ba83a0eda8d0d18d1ff6142c8d0574980c616baba3d6e7096a4652b83d707231a14447fd574586ee50eaba1c8032e195d06ba08f45ae86133c2608f44ae8746142648f4aae833d348d284c523115cfe0e7841aae7b01c49ff4d679ace15146b9572780da5c9a659c6b90d7632caaafcf4d09a246c29dac745276a557a5c8cb81172214fc5bc573b88da592eb258772a4b33f1492c8fa6ae731014199484f9126213ab9bc57d0b4d5cd63fc87110edd5cce0058013011d51c63a2816928e15cc60328063076d5cbe40182410b8218925fec00917f95cb68d5833f22ad5cae0f280d2ae5316fca505727874e0a72b92c0a303ca036aa33c00b28cd231e4638624ae4700ac7a25721880e0b32b8fc2472e195c763a3971b892e167ab8cc1fb01b15c5e2ff860301b15c5625f84cb25f95c4ea4393d111715c463b1935cae1f057c1ca570d8b7a51cea398624ae171d143b953fd8a424ff2275c4eb0ee55c26b8491830a1a3fb2b84c5150a123fc2b83c50f0a263fb2b82c0a501ad4d0e99093430a164252b81c24b03f95c0665786bf199d5bfe653842f191d5bf603384a6adf7511429256f98dea049c18e56f7994e111460656f5824e3c2ab79c01305955ae605582caaa271584a894e6d88f639b2b1ec0392d71579e153963ca7c30d749f047c98a921f229dcc0372771567e1f3959eaabf08f4aaf55498ab655229b0d5e726c14aee1a592baa39f0d2c8e7569782725a5ab78c23b0c412fe632f8bf8addf0474ac14e6f806e39bab76c0352d7138561a58e148f0b118c3c2562188c25882aabc0ef2aad54960de9524aa2f0914a8b427984be09e2a6dc43929b5572e21895caa9d708e4a7556eb849e50024a9c47512a522e640588b89bb705046ed4e6581ee51ba723ce471cc95ba6528854514b1460625b84c323015b9e26684b723255b96132826308a21164b71c1c308355b86024851f29815b7e2e784fcadbb13cc07d8534a9271d64a4956db8e8a0e72b6cc623294e14ba5becb7d0abe15246d44b7d971a15145be56d78d2a1a3c50b56d580de1292b69d6d3098a12e497c56d39f6212b47d356cfad9e5b4c2a485611b615b4eb678b7f0a8e2e42b68c6a309fd5b3e2af855d0a8a2e02b66c67f094d5b2e0358232a6cb4d94b658b770a92360ab65c55f0a8a2dc2b64d6c90abe15742a88b78ad935b245c8855316ed5b262b085551b2d5b1e2a48d64ad8b152469656a1ad4243541a090a6ad430d641a1915aad3f092c07982329f5f5b147d796a1097e5a7a7d7d6c51f5e3e9425b8fa8ad8b5b1cb5096c52d3d5b1e7d78fa0ad8b5a8426892f6ad3f5a7c98656a1898a5a82b61c4b109864642b60d6c1068e0d7c93f56c1a2220d2486856bfad7e0d241a39106ad7f433c1af9276ad6b5ad4946835f21ad5ad61a4834722395a8626584b326595a7e26884b925f53ebeb4f8fbf09623ebab4fc4c3095a3ecab4bc227044a5a4e3818332934b186407b82329347268c4d28654a82b16cca0a568195f616d4588567999be03945c955138d8a039c45a88b31072236c490951302211b5636a8654984b08ec4058c2492af202c4ab56698d721fec3745655815a175c27e563b814a0b32b09c80d0ef5344612689552b9a185468855fb8496033c0d855f98e6a1e02ad6c1b728d5551e11d81daaa5309142a69540a8d708ec0ee541f8472551aa0ac8032b594eee48493a7916e52229cdc5050a4e3612785c6f506353c1e1af834b1c7d3a1631784bb1d0a18ba765c36906611f4e2e587d310513b0e380873e9d7f00dc9dd82709d7707d4a2f43858cde0e1413a4e9f8cde0dfc13a4e6f86a609c272dc03d1cb5398e40195b89cc30dec1fb4e5f9cbe38fc1ac8e789cbf0d1c1a18e429cb70194a944e479c8e398a72cc40308ad391e25d862e9c6f006c00680d29c2b049c37a93a72c39380e2a08cb49b7f19bc9f54da78c2e1864783462f8c5e38da420c3a107e118beb4f96bd1cbe019476196bd108218bc74f88fb1c8e0b8476548fb870a4e6a317d6bd0c5e18dc47d8e0305ba4fac72348fbad7a397c0328de2908318bc3228dbf11f65af442048fb8c2e185437986f51cc2505472c4841a83e391c12b8e5f1b7e196c31786430c8218a470a8841004e3b247018da71d76398475f847b12161a8447d8e6e9083507c7238dbf0cb600dc1af88411cb61d8c15795f89083397c0328dbf283e391c70a941b06be210414b82f31cde0b547654e158cb624a470a835f1e154dc634a87189c2b24a472f865b0c5e190c76493711c2a) (ReplayFast.packedGroup 6 0x608696182e122d54a6ebd784c3096e4a6ac09d8213025414682882e122f5414e829921b05a645f2c3dd04b05c245dac3cd08125ca0b5c91f58778fbe52eac3ac42d1a7961ce007801d01b55f9e3ef97e6a9675df434794b2b06b091c11f89aaafd35fa4c1a5777836e551a6b3cd670aba5ddac38d38910c221aa3caca7715ca2b4454a8b030e8a1e52c1dc80908e15fa6c1d83df2fd10e6e3a2839ab0df34dc1e28bfeb0db5534a44586b896641b2c34c4c5244d52de40394b6a7a3091c312c80b0c4a4f44ac546e590121b92c33c7df0fd66196397877ea97b202437294bd29a5033606380cd27015f86a3d97e1289d354610c822902452e7ec10823f04722e7a619cd51084a10f46194d519aa2108c62f5863827a163a2e5c789036e172abb9d773066961863939442b0bf55ec30355bdab7a37442a38db2ae775cec6db5835b06a26cabe7c7752f9d61765958b6eb0b7088411480b126fd616610483fca97f0914a5f54e18ffe1094a9294e12bbd2d362a28b4ca97f02f4a5f4b4b96de110c5a5585780be0a3a595cb2b165a10c45af5667acce225abf8d7f12a7910ae3938392885310a42158c42b0732014c1c5855af7a2fdac29c1b72ad12cae212843d165561462a18db0b09f0d64888584da56a1d8495c584ba5664d2c3b19346afcb0f4cbf2524ba1ba492c1a39162b093091c3124b6b92561eb25a4cb4916d551ce40187430b6651caac2c1ef04a52d262ab8b6487832d241e08b6c969356141e983c716915616ac28b50b08f055ca29584582ae0e52bffc31f2ffe105ac21c745078e34eab8fc5630ab23572045c03d01152d4e1228b52ae1b2014b8f4b539006157cb864b2996a610dc21e8b2896a72ccc21a8b52b08308e4c204b858a8a2e12b3fc5e72cfd5b1eb638b68b08310d469d583f9e9a12e48c9583d801e007406a561980125862768c6f51da16036c0685450aa22b1abd8d7b117e614f45f4583bafd20f1c4c958398ff235dac1bd2ab257a12c49515835957a0f1453e58338aba151c5f957398fe61fc43f583b704665ce4bb9c7f30fe204d4bb948c7918e1362c18c80508d960be61e8d3f086235dac16d27f068246aac15d17724ba0d2497358298cfe12aac13c7010661609607b8534b047200c4028d72ae77155c2a58d869a772014b9d4bcd979a0f1c5ee4d279a76349a995d32b1f63608c26884b71f61608e7e284b926614cae7de932b097e4d1ac10c247047609045cd581f8c0e15ec2ee581db03a131c2698f94b03b4b3c2648f9cb0373ef498584cb268d6066a498bf6b02f006c19955af8cfe128a36fc6370dbd35066bd8c3f08623502aaed55d17d12fdead78bf6af7b5f14bde5815883e10d421b8c38b0272f6c11a8c3caff71c04bfd5811b01e6044589580f8b7a603ac08c5b115f9603e2db8af68dbf18e436f580d95a214f45725569847210d4ab497e4a6871adc9a144fb8d4613eac05c0a3014208cac04c04901a52cf65a085451679601e09c8405065951063a184972882167ac02c6a5059532fe66485b1197d600e0558232afa74dfcbe98024b003078c06d57ff84420ecabfec0090026036abfdc7090b1d5fe655a8aa10a7e2a92bfbc4cb1e455fd600582caafe70f7c2e09712afe34dd4aef57ef8026129a9e0c1b727815fb635282c891df23bc45a53b3a7661dca99dc54109be4ceabf5c04727615fa64cd83cd14cd5f9e39d87c2a94f151424b8625294e548246bc0ef0a8a235a0a8c1a702a2056cae757e5847210d423657d382a2069abb6c3d32ed906560a1843503291e5630895250f2a5f4a0cac23508da22c445a884910a60652beec3d116a14fce3f987e70fe21faca3c93f304c60994bee57e387660ec40bf93fead731054b5c8416afc3072c165449d893a209a195c7e70fd60cacbeed7dd076d5f7e2b985aaafbb088420d57db808a0592becc1c3088e0c7c20b57d784c209941d857d58d4a569abaac7e70fbe1f0a0cad75503295f4e47987d89a03572c21881b51a011b5636c86d4afa322c44498360af9f5f1432a57cd8022007c06d57cb86fe1f0abe4c3790f855f1e2d585a70302129abe2c48308fe169a384c26509061c2432a57c383ce036abe0c3c72e155efe0bb83eb2899456e1a5915aaf7b05f42d647758ae650f23b8c7750f8e1dc2bddc24f0c4d507e061941eaf7308ec59657b7818656e2bdac0a905955ece9a3930b09624caaaaec5c31b315426a92955d2aad235e0b888d6a80b1e240db87b12a12076a4a0c7f9087608fca028940af6315442a28be2928310ec1ef894091af125c3a388d6af5f4ad495484b1253d136e34a84daace31fe42e082411a361f34b3854c9901608fca64959aaf5b100c16457ab90061892bd4c4bf20fd5e9e18f93d8af4b48f42659220af47060c1db57a182e21672bcbc7df0fd61deaa3fd47f0c455afe4018cccad6b5ad4b5f979723715b06b6091ab214a0d2c8ab579f8b6a32fabcec33507215e6e790907f0996416abccc0670a695e5e1a5835f22b95e56256918a91af235c29757938b7e170c6e84d3b87be0f1469d5791ad86469abc7c43d2e255e362589114ad875b0c8c2578b863e59babc4c31f2cde5e1e11083b6af0b0c34b6d57838476530e21694c2af03202ca6488b89b6f36dc6e8853f1b395dfe3a1859e926b24ac49a577d900e1892bbdc8070c39)) (q (ReplayFast.packedGroup 6 0x26ac2dd8af4b22317042d989a2b21f3fac82958b5b16a1f7c0a898eb023a5f2ca5d85ff31eb4014a83d50731ea420416991a8a98317d45fb513d8a42530280bc5570a822b8a498c9310a2641627f6cfed05c20b6c89e4feda02e0b547f6590d856e21cc4584feb9fca3faac4bd89705b6642e1709146b12f625c16a9020b2132b545699442b12746dcc499090b20f641c2838511260d641e831850320f5639600e94429fcb0b8c16c82df1fc93faec6f8feb05aa4052c6fc2e131c94d9e152907ea65b4cb497b84bb26194cb626384af26594016c6f9367200a15146c25905801e005c0475903a5d2130c966590180ce5b32c7fc4af098e130499658fd999232ec2dd8bb0b1c341f499b850b2615475e97491d7054a45e2c6fd367200a365ac50c553198d5d5e25684c325b140169b385510a7a36c22ecc0ad0bb207427d9d18523be0a949864e03a00a3fb4152906087035d5cc7085571c050a6e08e81519f6605446a88381289a55f43f598a10da61b3c14d83b51286637c64698e9b1b2629426084cf1f15637e7ab97c9b146636214dc7eb31420a6cbe48680aa07540cc6f5861b1d2639a1c0cfb31aa20e04c3098fb849a06a2c30c7eb1f660544c5083f52afa1b3c6a8986105365f26a498bf726550e063f387df07025f22c30d86107e963e61ee8c00b12b6254c5c58f5aa0e48fac30c3e90fce1f7c3f59861076e0d8c3e158f386ca0edac6ac25103616346c6883c307ba34e2c4fc24129696186c7a83f48d031a0414c57e7a3ae3e6c1519178a96b201ca5a86e8af3f5e7c5da85b3175d5e7e2e0979e82a317d4bf397cb30ce32347d987eb02a2627cc7598d531da63cc7c696839f22130c7c54151afce5f2c646948d04be3ecc3f59867313e0c1436e9861083a63540a898a32d066292c78d16b05aa483ac74d13905b63fa2bf3d7e730ce5f9cc75989f1f661facc748f1531aa541c26898f0b1d35f9cc7598e8b1c73c54a8184cf2a0f638c16a9506b1c73fcc16d9140b12b3c54c4a98e3313563de16e9022afcf5f9c3f598a0b1eb0da41db4c85975a32641e28c84b1e763cc16d91bf0556483ac79d0030556410ac78d20f05b6410ac77ccb119320f1c64258ed9f264a9c26592c2b1d70bdc1824f639ec645b4c758f509ec763b4c7582a11ec563b67c982a323a563a67d9989f31d2639ac75c2ad054e44cac73d8e722d963a63f58fb330ce6352c73d04505a64842c4ac2e131293d7e7e28f5f054a3d32be5c7e70fbe0ddcbe5588b8fce1f7cc4558e585b60b8c89d58e385b66302c45c6a52fda1124c4597e09e2b638c78a589585466252a81d503228a0b6c7fb53f9a3de4fe47e05757996e5d5c66358e385b60b8479f58e1995a152c65458dfa48a423416991b2b1bb144c2829076b1b715046d957e79f66627c3f598db2fcd62e6c5c91fd236e0a8c7e458b9b1723d441528f62b1730ac4c5c58db9aa20d8c18283b701ea634c1fa58d9a5663e3c26892bcb1af328421c8c14b1ab354418283b501ea250cc69c24d024563466ba83cb1a49633e6508c89078e3322c66c081032d632e25b8f76b193151c2ae8cb4b18f3c742588f2489d3027c27458c5a2e2142c8ba58c39ff20a8c806482780be209a789cf13054a3c92c60cff905563f8ac5fd37f28f93d867b083f4b17b32ac2da8bacb1772eb465883df193144ae8cf82ab225562e689982ab236d47461ca8f6187420e4a7abd1d11eae3d3c79e82a91e813d5e7ab82af05423d827abcf571f2147468e882b3054e0ab489851d1a3a2448c155916aa3a30ac415191d09f6f3edc281850f1f7562de34093feb16b1b7418258b38d020bec9ff4f57854a3d5ac58d1d305aa46fac57c6f50e3562167bb82a51ea94766379871a9eb347647ce8f43054a3d628ecd1d922f60aac89251d985460ac48ec4fb38bfe3ecab41cd6728c662bcb27c54719691c9e3f387df0f86593c39394789f675a0c36886cf06021fac2fa97e7089a5ff4b6693ff1f5e3234aec857b0b4e584c7d957e78fce5f9ac3fc42330fd5f1ebe385510aba2b4abe3cacf0aa62c32b41c7eb31420c1417d86dd0db617d43f387df0fd61cec30187c32ffa5b34be3988528b23ece9958cbf2ae2133426784b51f6532feb418cbeaf8f1fac9958faf17ee15ecbe3588586ee62140d658abb14e62aac57ccc728c6328ac56d8ad05660a9c8f658ada56a0aac8e658a7b15a629c7a558ad854e0ab489658aba39a459c1518f8cb1534ad48e682ab1f1955c6c349570b14f0a847ae58a5a53e3e3426592b4b147628c2de85bf1769628e5d885c3199162863979612b13f0bec1824d9d8d2a1a4c6ce589da1fa131479b589bb1360aac158911eb137451c15191c2b0d361a415582b1225961a68d382a323d95e96bd28f6d1eee130c7b957a5af4a1344c345899b1323e747ca84c31f316266c4c84d109964b22c4cd2cf098a4b8a78acf1505aa3c42c4bcff90dc63fcac4ac2d51ffd624e1699246accb3c9cb328f50aa070b54a815891a6b24d242688fc6b11f4dfc0d7588d85a24baac45c3690f85622601b8f32b10f199413858858fce1f7c1c183890f85620e7b482d51e81620690382d522c961863f387df0f86593cc3058138e7219ca5cfcb9f3025315e62b85530a8e311262bcc4d0a7a315a0a8c24d024635440a8587f836a55aac3ec53f29b1) (q (ReplayFast.packedGroup 6 0x377428e960c96eb4abc02684f302f91f46306860b0c1e081c6dd86111b523adc3a685ab04524e843ef992e89cf182c103860d0982133c75b860f1b761d34a1e85ab0302163c2738de8812b081c306860b1d6e183c6dd874d287a16ac0c08b010c2236a458188691e023bbc718856b11c2233404a8eb3098a37d4273c03f011d0256308860d255e123c280817d012a13cc2738ed2840f17d4103860f0c1a37045c38c591ad5081e2fa8eb70fa2184430682070f96362c2d5943d0432571c9d788170be617dc5ba8d6318a62fc46d68daf1b5636041ef843d0d6e36f6a9b846c96eb362c2f98eb70b5608649d7881710d218345ba8b8f276e5834c6a4d8b8fba52ec3f5860d0be61bbc5ba42138b86084a62cc60f0c1a17dc62c843d102e36f43e882070be6362c35b953a970f183c3068d6b297617dc5c38c59087a4e4442688af29d54e46306860f041a576c2f98d8a9d8f38d477c8b8f099e12d42478df92a963b1a75bc57b171f38d475b4b75a7222e3c2a98b74a72315542b08d949d6f3be42608eb6a6e314cc29a87eb045216ba77ec1cf2a391f5e36893a084271f5c10382130f964eca778c0f70a71394e03399549c9f0bcc4484e358986655c7298e3510d23c0426884cd1c9e3bbc280851d1da615ac9c884e49ca71334261857b1d6513b6308860d013e1a842764e4fac1a37d2434cf0110d2656271ac4cd1df921a6338865710d2394c77c8e350af63bc271ac6f30ad6239c46f8589108a24a471a803706be04a4b11871890d31334434857b1ddd21a633886570de61334727856b11ce237c2c48869125238c401b9370b2c71b44cb0c8130ddd657e409992eb2bb019c047595b8086604ab19c2af2c656566cac84c309823be2cacceb732af133475959558082023a9b8c35f26e221aa2b5c6f30c1a183c2b55953814e009208dc0a330164f2408d808aa95b183430786f3091652b42b559518142029c9d044e58c22183434e84e4b29f010c0464f09855e39ba780cf09099a3c02099c133004965363a6943cb297205ca2d431b8df60c6aca4c0852899651e4038622af03091cbc042cfafda0b3c9d046d58e3e1cac36a594588ca1d3c3fa53b58b864ed2b2bc0af2cad54be038952eb287003c00e80d6a6eb4dd41af83492199650690e9227097e3db2a97c687094d428eb5a84bb21451026204952ea6eb42841a591508dff4dd41ff46fd8dfe1bf43fa593f846e111405d81dcb27b1e6c20d593b848664e621d9372907708dc41d54e984861524a7454af81de52ba74ac43d2eed3a4e74a8e93046564de42688af08d161b640482470aba61b2c9ac74b0e921952c99c471041e22c44249578b25b090cc96593187d653e2c97c74d0ef564b6a6a811086230c441ce577f82d616ecbbf592b8dba644c9d25579847a55e23e3c7c708e14a76040929cb2531f54375592787be5222c92cffd23760b6c8a559238da2648640786eeb23f4954960834922d164763a685acb237199c48386f5291d565e2239596ab5f128cad799198d061fd2c8bc68f18f9645613082feb227511417f5543aa860edac88c24326e5544e12188092a264dcac59d4d5021d625e0bb81a6b0cf1d0c2db971aa9df53bc0895859adaa06a2c1cc08d00c2019c29c582f85b245eac11c2cd05fd604e033808cac97592c23857df886e1ffcb42959aaf5f22c44568899114261641ce54b390021574a59574b8306524c9e188912e955dce3969612aa9b201412394890b7a5532ac7c17707ed534e21082bd10121b1ca6982ef0406082cac754d390fe21f445188ad07fe07fca694885aaa6555446d8884ad335a64ac54e859d0a014a0a6c24f2b8d051e0a68003028d5da6105852c981710946055749981a329c2188c8e98c710946314c33986660bab9ec6930dcd5b46695929aad034dfc68855e7a53e131c95a559f8056579a9f0c66127c1561e4019838aa431d44bef54c19002608a5fcc6cb2a4123960168bf88eeb1d443ba48dd8eb25da2448c6872e79112e22595868e73184446e457384ba22421bac12911c90a6e033974882a30a6c64681512d0215cc1268375023217fcb06815f0e710a6e2ff829a86eb1f9c3ef87eb2a2a05dcacf81ab06ea1f0a14dc1510ae60214043829b2d02619c3f598b3275663bcc80929b1a564fec35185e909ed4a6ebb9929b2f5d15ceb40986702a21facb9999050ae6010c047806500ce4eacbde89430bfe619cb0694c1022915ce0a8829b0ae65ccc29285ed31de5b422b9c7df29760544c82973305365a04c3387eb31de640427d93fb31165dcc5fb98552f8a169c0208573302651e4c4b58ef8dba1b441825773a5664af426192a29a5763bc69597731abd34ae1e183dd1a555dce1e58d20a5374a6c26092a48e7318ec39c839507221124bb95907b20e0abc154912eb20f46c415091f6b17747841509188a7f74fec498d9070a1e24c2c45d8bb3222622c6af591187ba0f845eb51cda56a47341529166b1d763acc88850f0a2640e2c88d03f0a2a4a7ac84c2db241563ae95b92a70a224112c72c2e12271625e18298eb31ca40f4c4b9908b1cb1b7424098e509f562d64018620b12f541cc7386e3312d622e1ed8becaf97003400a808ead03054414d98b50da21b3c369988b2f965bf4416d5032a0e133425a882d232a0b5491749b1b2225a044d85911b222) (ReplayFast.packedGroup 6 0x2a842fa8ac110a208dc468c5f713952146cab8aa50a86039c46889cb017a214480d48d1b2ae2a942a185e5155a137ca9288f511a24dea80dc0bd26e1293623f84830e8a1d0c53395b1155128065008aad149a1ff42f48ac0949b25b4cab8aa532d62a842a18245149a65c43114a4d92da65ac05f8aa09403655c552996b1542137c4b6801f0c9611f4008848101ae2804a4680bf234241ec13482df05aa1afc5269049203659645605971920620dcab2596f8c02272acb5c60132d565b624185bd0b7e16c455e899b329a2aa2cb5c01f08fa004424080d30a4952ce2de94b2b2d311fc241996782f216a2cb2c74d2f89655e36e9956b2b32a143c4951b9dfa2ab23e4c4972a3616c43e4595788fe1204080853ab2a71b442995527aaca549caa953a382024e8aca3c31f076564be4fc8433140164a61f594cc83c307841ca5709849256628d0d7092341458695c91ab069a4b9a84dd09b06b6436a84dd161215a0d1484d516186860d748b0591598f616fc5d258fdb2064b82c6ec5c30b7a2f02c6ac31f07ed605634187592c29231e403868f0b7a231ab40c4252bbd460e2de8695118d416604396809fe341647f8803523054166019803b20b1600e05684feaf571a0c3a69614af47151468953758da264026eed3751bb943561e883bf1905354e1ec8c709a834464853834921a9318e3a795d2986b35046318c35087a354a631c42318c538c66fc87611c6158a631c9628af3f1fac3ef87828e3f1c7c3958654ae9f46c43b191b4ae235c449ac56f3af3e63f2b6fccad175a170465856a983ea5f6a6fccdf9212237e4b6f907e8a1f143cb5456df9bf2143c83056a98a0a4c12b52c5cf0c0d588e30385cf0b1d580e37a831cabcb45ac3b0916e8f232ce41e38b368f1b1b44c14452d81ee1f5a24ec74d0b55076626f81b71272030c2e487cf0f1a1e4428c81d90a3615a429685290cc600e407480ed093955b611d8622aab34d1c15791a4aa970f2c670553797f664baa9ac2452f5554762ad95e4a9df05dcba6518f8eb25e8a6eecddd231d0dce1bf837327b152fe2c590cc9b17362c07e53b58a2a144c9da9266a82302bc35582caa76b144c280804f05c2455a931c34906b60d7c86550dba1b60d1c1ac9262a1b743dc1a090daa7671d3cc985391848610e405d94eea6e306d421881dc859f0b1c07d82ce8853580cc0a8429185d4d062c38392a55f118c22a4287a836096437a81271216206c1438f0aa31b41ac256905ea0cb185caac50238e060cd2672cb5119ca578a7f6d6df0b1d300e17c93fe8407029cc3b85368267349c6014113807e04ca086c10d0406044a780c801116222cc49b892132521dca5f9cf0117fe2fa42a08bf29e035aa4b524ef9843a08ac0d44eef8ffe1d4e0db956a86471d4c1da83b706460fda769c6232ada1732763c7cd07f90a662ac94be852f0a6414b86412de53ade16380a930053ace3a787829c6338c484a90650a1e420a71acaa1153e00924cfc99f133a009218dc12b063538c671885110a2a4d42718d3210a264c426fccdf90a2214549a64df9a63a144c9864df5a59e4b2425b92c69bd33fec16890229a8f10ec2108d469bbb099c9ba926f068e44026e6c6630cba199c9af4dcb8a2214548d44dc1a822144c287905e9b5f0f74ba74dad98060f6c6bc4dab9b56637499b850d20f936ae9a4908d0a0e4d026d4c6bb0d7e375a6c9c2633229362e9e193789ad7524c44888dc9ac70f4c21b871106c10ece3a783b29a6b0c841d7481faac207f2146cfed245246341699062809f013c33884928513207c14640058516218400293890511026612d80991035209e12c88269a1f04741854d098aae651a62cc6f30add314e01d803921352fee39887210ca92fc61c3837b035507361b793d881bb073406e4b8f807a654a5c3c17916eb09240d448699a121ec23a8c1ab0afe50f2273c7b12a6a60c204ac0950b0e6562109c1cf0f42105a103d68508d9072636c849f0a7103760e48024812b025471a88691df22e3c2678df90bce583204ace3510d21844306860f0c163adc1038dbb1b5202541098b7501ba1d442d580f70fba2e342b084e696eb081c75b8e350fd61f7c3bd8b868ea3182c103860d1d6e183c6dd86111b52084c24f809516022c0c71a8869274203742d587dd0ea219542788d930aa6139e3778dca81bb18343058b031602183c6dd86111b52127c304822b02f2169406e8bfb16ea3732109c5a90b4e08a43f58538812b3c044348eb7040e18343058dcf0c1e36ec9e18d350c2236a471a80951b9a1c4468782130b1e139cb0680430a3a4dc45c393a101ee604a5c3c60d0c1637343078dbb0fd650f45fd8b758b863be2273cf0110d23adc103860d0c16373c71a860f1b764f0c69a80951b9a1c4468782130b1e18446d484e71b26181c9db8555171a092c0d844e79d6e163c28e84e684271834305814102be2fec1e6821289cf081c306860b012a373475b860f1b764f0c69a86111b5238d43e5852309ce16ac3f593a1043603dc0d48b8d17f61f461e693b489cf182c103860d0c1e36ec0bc8d511d8d025630582070c1a183c6dd8eb710d21d342d580950282163c273851d0fa1139e305860d1b264edcb0685551aa22e3204aceb70c1a182c30782071b761d342d58b010c2236a45818869012a133c27387d116ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc3e09179068e43c204ec05f0eba193c31e847d0902027439f85ff2f9a2a84527409d86f6194a02fc09d04ba5234533801f08e611f4322847f0902120c148809f00be46248ce91ad232646d40958667110e1c641cb892928ae44bc33e890b1dca1a848a2405f89060a4404f809d04ba299c00f864b08e611f4322847f0902017c97c930326264c6c09586690e3224a4a0d831b063a0e5c1fc9457059a4784912867d2789017e335803b0906027c04e825d14ce007c325847308fa191423f848124aa4be49819313263604ac38c8929125e506c18d831d072e0fe4a2b82cd23c2017c912409f8df61bd49aa405f80be027c00342918cea11f414892a308fe2af24a4d48d08fa00e401b91888ceb0274329837b0f8210740b8845928c617dc52d4653a91a11f432992552311194e23e865324aa4b32329c2df05ba42345338019002219d204ec291061a11f423f809d06820d1c1a489490ca6162c87d978d2209194e19b8a6700460044556865322312526976858b21e1194e0d182c183f2059204ed48d08fe464c23e809d23110a46a468d0d05220cf419d90a70b1646d2148c291003e192c165948d14ce0c0c08e950285230b04a468653061a11fc24182eb32ae08141e1894914d627e415091ad23260c6c02f867d11124e3c14849f988fe12048f491e70a4e47aa4a4c3b928ee4b6c4a4465385820064322829d061a299c00893532916655c00c8645053a0ee4a468a6700222524a8a87dd011a093418093af2b7a5562160d33b061a523453389f923e60b043298a1d291651741798e5b2a0547ee3359766a3e74cc450e49f99a1a0e5c1cc865323f6287439a89f8800b19ac01d80052ecd0b06a468483225e47cc335831b05825d9a99dc47d26760e5c1cc865323c14cee99d830d14ce00640088a1d13f64d4ea2e808ea67711f4a469189055e4c5a686c47d067e343499d8653072e4d4c4439316a6a7120c9a948878cce1bd4443533ba6760cfc37a948d08fa120cc5d866727820e6415091ad110f221c18d53c188fa5234c5d847f23ce12b48f5533b8e160ee43c08a1ca6630ee4186827d073227ec96dc74f07613436385948d07721e0423e847f143a0abc6869188a583057c2c752638386104a92ac47d08fe41debd984ad09864cc271acac9092e2b1a686d193013b12c48d8405d813a0172560c45f08b60f8a55ed2ab095a4aca55cc47d09022a86ad28aa12606143482f44578902120c3038efd08ad2ad6533801f2ddd2ab692a834925812aa621e8170954314245504aa58ffa500a550c51520ed2a165048497140d299e23e847f24b1293623e84810a4928c611f88051a1928b63e0858e939718f4008938693371b1c362896d9462655c563494d8d8e1b145769957147d247e3f287db0efd234640698648f5b19f4c2b46118fca1f0a183c01f0c960b2ca234171860e05c456080230032007c00888850f5a1842442c47f090260923d6c17115821eb42f48aac8f5b1eb428097f9154a2ad40b88ac1040a28b426f95572a1223544698a8511e623f428d89cb288e0aec442451b92721f14ab64307840a0c1c0b88ac100320044011801f0a3618462ff8e348a37146c3d68ab512da18441228205145a120424180bf2a8a549c41882bd11a62a14aab951a8f5b05c42fa8ac08dd3091408746118ac6153455c851b90a22a920b8c51b02e2272c30086bf1541146e37486111572234428d88512ff1146e55086111572081451687ad123e02cc4288aa52aae137c46a88cf0a35247e4688ab508fa1204cb698e08f5b05c44e585eb15591ba60b8996e8c23234455a894d0c22081451686c70dd2627c4cd46e991a22ad44a68611040a28b436387fd02e2272c52686e9123e24ac3d681590e165142308c47f0902152c308494d840a28b4363896d048a158ca5a48d191a205c64a681710be62ad2526c48109061e2ccac4171955205c455e87f9149a081451684610902120c305823b14ce188447e890512225784cac4aa9840a28b423f84810d861b2c2998aa494cf16cc2e08aa932d2266a0b8d33b24c62ad43fe92db155a65b4cb28aa9040a28b423093c102d605c44cd8a670e9e522cc98533b840a28b423f848101ca03bc308896ca5b7179c4a652638be6253655081d308fa1204be693fa90a311fc24099528c2360945524205a676498c56082052cd2214455c9957154a11fc24084550d724b6c96f852725c90816b34933b24c62b044288ab90ff6655c55286c50c22272c0118019003e11f4008848109063bf455681b70f12542c71a86b929fe25344a288530a4a02cca359759156a081411a890d133629340a68abcacd3498c99d8ac1088a272a428c30110a14cee931801f08fa004424085ff1542036c9fd526390a20c049318ac11572655c5528481090659a477e8aad0c022a8435c8481267559a65608ab90ff61b14542842f0c022a842a09669123e24ac83d526390a212042f88aad32ae2a941808ab90c0a2a8435d933aa1b7498c86d58c188fe120c30786111342659c56f54a18b6a5282779c47d09023bcab2cd8c10562630a9bdca772b622bda83dc6b92bbd41ce8398b13100e2c62839c80110062c3a80dc5b5130d28062ac854315c92146cab8aa532d621445428aa10906120477e8aad09be25b42a180bf20e6007c00880d690a3280455a896d32d6) (ReplayFast.packedGroup 6 0x65a41608a2d0c9e18f41b0c47d09061cfc2c74291840e0cdc327863d05221d741b094510f821cfa1b0c291040e0cdc011847d002212042c581f902ca0d844ec85b313c217cc2fa824f0c4e274c4f689e50e224d0a1b0c20705220cdc0fc8141083a05c41e98805047211b445888b51126214c6b181db13f216cc22b884f16150a461038337083a008c008848109060a441dc8361028207e40b2817112920fac4f488b9116a214ca4281db15323bf458348b991725d7458985f5163d252619b81f902e205041dc841d1292276411c993713f31204241948503b627765478efd15e525260b8841d0902120c4a48d15138608e423488b510a652140ed8a631dfa29ca4a4c171083a226c44a8853115a22e422b894903b627b444bc7ff08d5115e20e85f50bd2278458181db847206dc0ed436185220ee410383370c9e18f4a28870b0f821cfc22b8361112e252620e8171109e2bcc5858a731a2a225445688b92eba2c0c2fb89dc912f081c14894510e161f0419b864f0c7a1cfc22b8361077210740b8894912962bfc44b8d1492975a1c3e9894b129e226445b8d152eba2bdc4b2c5f713b1252654096870fa629dc4a785f7116e5d744e14897912e225449588ad11721f4c58b85f713da08e423447d38f121ffc3d8436187720cdc20e945d02e2213c27483610bee25243e989b70b6a2c5a4a4c9a90b6a2c0a427c48109063bf42f584528fa71714b43878906c25f7c2fb89ac88af0cdca28864f0c7a1f0439f870b07721074011848109060cc419983eb1dfa05c4274836103e618042fb89f90b6a2c0c22b8b1686c31f4c4f689b71616050c0db8361109e54023e9c7d30f1227744d481432fa25d723e9c7ff2fbe1ec44c3894f116e5d72274c64f0c7a192c32289a315e62bfc22bc7892fbd0a4610383370c9e008c55682910662115c57e8c6308b1115e327833700460ccc201847f09d2162c22b87d312920b4c81d83531fb125269048353217d115e23e84830b26115c4a484af230d252624183531fb60b4c86144e98c9e0cdc01183330806120c27489490b2642248d782d32481252623f907123320b4c91944e988fe13a43e9835520760b4c90447d388fe149e89f8fef05b6465a274c47d0902120c2c9845706aa461c8cd8ff52286199c28596ed1176232c27485272345115e23e8483095e4a82148c20708fe120c1488965125e162c18d835512910c6e23f84832506164c93b4291840e2ab457e864b0c8a1f4c31e864f1346115c2c582910636409c1aa8fe68637276423e848101860c6a148c2912069115e22b814d15ed115ea2887c115fe1c2c4ec8337083a08ec3fe84570bce2bcc3c481b7052221a222bc61b0f82115a556c7d3040e0cdc327863d0c9619140fc81f30c0217dc2f5860328a21cfc38589f912ca2bfc4d18af715e664a4537817107765a1a4fcc41d0c9e008c00c801f08fa00442408331325226a44db899f135a05c43c48247126253d24b2c47f0906221c49783531293493c2c99252925f11fc24191590b26454a3e9c207066e193c31e81870582514438587c10e7e16e43e9488788fe120c8698593219d0b06011801105811f4e10383370c9e008c24084830fa60cc41998c631dfa2bfc57987892fbe05c23e9c20708fa1f4c8a8924d24de0d4ca5f47d3840e10743e989d90bee07e430085eb15ee2b2457982410c062bfc44390271fa60d4c7f348878a22145468c47d3830e0cdc011801103a6050c0b290c907aa2822148c47d09020a449da831b8a4a2b22148d257251e457c1a9858b21b1081e148820703f20c6c329836d08fa1f4c25784b524cd1f4e23f815f003211f400892650992023c7c04653804600440b2996914a90c6e327802300220c6c1b68ef5066216dc2d88b5114b60fac3a795d08b2f23c430785930b2e1f4a18dc31b08fe120424185b7095e49c48a99273205a49dc33586f329325bb218dc47d08fe120c934859324c90a46a288207883a193c011863d0902120c38587c10b16194c39f8a5f05220cc41998efd0806295c3c4831b07720fac4c781710ffe08fc103431b8636659452a85930032004423f888720763f640c8898f035a64a4126808c910f659452a88870b72263a443d929049a09244b280bb137d0c6e241847d0636488c82e82d3230d0c6e23f8483095e1304994429186360a42329c37b06de0a4218dc64f0c7a11f4241837b0e7e659452a831b0b2649a42639280863711f423f9265098e49d2148c47d0522454481582e124d90a4614884af08fa11fc240927124ca454c867902d249e314c335963d28625062148c47d08fe120c93484af24e502764f0939112f5017e23e848313a62b2c56e858f047206dca7581412c2d001602f875d061a5234327863d003e192c002809d0e7e194c0fd8447059a540a04ed48d14ce007c325860508960b349ca9502800b11f4a468005231212048ce91b30a12198c24191ad025602748b4829100be162c853894927ba22ec461941b108a383418d400585220274002467586020232002c05f291a007c325847d156a540c16582eb040a0bcc33a82e1257e4c6400291f88ceb410482f900b000b0f1c1ee8004863b089c3fa429180be1d74186948d0c9e18f419b873f0f8217fc2c597cd2d42413c975809f85c245e204ec05f0eba0c34a46864f0c7a162c04e83372d42)) (q (ReplayFast.packedGroup 6 0x120445a88af10a624ac0ee94ff05c2631228dc43d047220142e083df15ee5d742f985df116a22bc5648af310a6232449581b703ba512c28694fe8533076c2fa981083b70b044ec820708fe12043ae817103b62bfc2fa85e90bfe2bdc5798ac90a36202c56f829912ce25d421a80f714aa054429d41db861a193c31e864b0c8a10f42948a5503b629bca2e89a30286566cab389f883b71ffc21e848109060c3c1dd8a8f2eba3bf445a88af15e6214c495878903b60d2c3d84529887a11f424187350b1e0e340a083b913f2559cbae42c1840e180c2fb86010bd62bfc57b8ac915e660446298a5502e2120421b896715be14fc26f9781067645d2103c2c10b2a081c4ec85f73022180456485f715ee180c57f864f0c7a192c23e86450906314c52a85290b1e05644d18171086e259ca64853f15bd14a66298a550bd62bfc385852909d205c2294c58b0e16314c52a85eb15e60924c94817114de10dc4a542078b2a14a4103831b863618043018adc8637274c2ff89ec840f16541038aa90a5224bc443831b13c229cc2d989e88637081c2ca8aa90a5224bc44387a5030e18040ac8bcf28a22b6439a831b149d24be0118019003e0044497860115a216d44cf492fa0362782443c8870b622782443c2490c0217ac0ac8ad1159651440fe87fd0f121c2c0e187b115124efc4a24529840e16545548529156a2af45e78d010b6a221c4d98b1f02b209240fe81c316162a62443cabd040e16545548529156a314c18d898f14be056412481fd02e2070c2128a488637314c327802306360cc40b88437136e05641249928863724bc443835b0b160c6a680cb13162e314c2208a5a98a7058439a9450979f16ec2d989ad162e056412481fd03862a54585c42502e12af61038595155214a43018ab588fa120c4f085b30b6a27a44c38a7302e227b4396858f02be10cc4df4aad88fe12042418aac955317cc2fb8aa8955b4cf42c993249553165c4e94a7388fa120c0b88437137e29a639a92c08b2f11f424093fa8b2b16542db8a688a5314a42cb850b0ca529a62ca82c111aa603a51aca4d15910a662f48af3036e11f42408299017a15645e7814128a21cec52a83592341235623e84810be64fec56445958582081c240859511aa2bf440a85f30bea177c5648aff15e62aa45168adf09be542c8248af9017a55f44ba4a2db2ae52ec4288a3512ea552457c4887910e0d6449748d5945a165410385f502e216e446a4a2d8b2a0b0410380230032007c00885290b2e194c28585f30bea177c56c8add159628b4385858b0e6a293c4e18143133e093c0b8992914d2252e1dd894a938711fc24189c2945b177c2fa85f302e2074c02f49c3a1d6164c877459585821204241859513862bdc579823b1dfa17a45478aff0f16572c3fe84311a0222840a0894528a21c2c3d849c38b2a081c2d889c2944f4c042c992f48ca711f423f84830ca5270e23e847f0902120c5818efd0bce17a454a8ad1162e10c429485970a16194e9658593258d1656160820708fe12040db865313862bdc5729957147611840b8823908722144587880926e6165406f85349387194c16081710b622b7c21c896788fe12044b3982512e9259ea8b885115f1165e23f8483208e164c82645958c1a11fc24188b5115a08542cb859525ad194e526865291e710f4405823b036e51fc311814111fe5144495870b0fa5235621e8435163e26dc52f873502be0fb41ca46538b8a074c16082070c0e146c57b8ad102e2137c21c852988fe120424192d30b264b7228dc1b70476146c46a85290b622b22294c1710a7e137c11d81b71016188c47e88f10ca6234c2944653901608ec0e9847d09062bf4396858f0282057ca3f84350ca514a62e685c90f9e164c29448d58c9e008c00c863d003e192c32280111346267c26f853f11aa262c102880b0c463b4c47e87cf11a623c429485930b91235626f84612aae1b2c07788d50e7223cc2ca85c88a3711f424185b515fa2b24396858f028205c429f823b036e202c21c947e858311fc24084832b625f142d4996532d21d043f287eb02ce088411485dd0a765fa422b839d11362254456851b13662c1c576896713d208d40db9621147e0814bae8b1f0bfe17d456c8b1309be14fc1604967b2ca11fc24185a904521204be287eb0a762bb4cb489b30e82059c22b839d1136241410c87dd12924ebc5894949848218043018ad9163e14fcaa0451b840e11fc24195b132ca65a4be285a904325fa411484810fd614ec11087e50bba193c0118019003e00444b385c11352268428d89870c0207f4ad0899f0b160cc44a4898e8a3765a42e0847f090616a411484812f8a1fac29d89a104421f942ee89a90e82059c22b839d112a22b444d823b036e588428d898a92cf081c44997c50e8211fc24195b132ca65a42d482192fd2059c22b839d112a22b444d822909021fac29d82210fca17744d68b0315ca259c4f08235036e146cb108a3a92cf193c01184810c0207f4ad08ad10b160cc452d894989be49e492d835b22a922e62f985f713a5224ebe287dd08fe120cbb085a88a375924102445788fe120c2d482192f8a1f74cb499652b62264c53e85c114ee189ca5d85f70be617d453c8967138629a4540956f2a92081451342c1920a232428d4291887260c2103c47d0906081c19b829132ca) (q (ReplayFast.packedGroup 6 0x1c00f80112cd6035220fc41f0be62b6220fc2c10b6e076a1b0c43d1ddd0b0623f84830b520864be287dd275e0b020eec5ff01b5076e0b8800706c2076c0ee81f7083e314c2f5945114aa1c2c274441f8c0607760ee8aff000e17fcbe641dd8c96191431e864f06c2268c0ee85bf15ed07764ec843d0ffe192c322863d0c9e0d844d1823f000e2764059801f002217cc2ef8ac901aa2bccabe81dd2eb1076e32586450c7a193c1b089a315fa170457b85f50bee076c57f4361800e02cc4278a5510d22bdc405841f15fa0f4c1b089d90bba55a428d8afe86c3193c31e81f70c060d8220fc86915ee213c52a80070c9e008c45c88d5066229bc443841f086a2a3c22589d891ab0fac63148b995ee295432780230902120c57f843712ce2b7c4438a6f28ba0ccc77e8af3112627642a288f2912707dc0f89928910f259c56f83bb0a8a5e02434c84f14aa053400380b315fa20141e988690bfa178c4ec985315e521a657e800701662bfc4b285dd886e1c441e988050902120c11c956909ce06cc0db87870bba2bca427c0070166213c0af85c90bea177ca2885f715fa2bfc579870b13b220140db8789047210f4434484f95ee202c12384810906057c2e4945115fa1c2c39d8aff14120f7442789d9087a139c3c5878913b9213e1ee880b048e17ac57987890876139a411c24903fa08840d54007a91a001a3cac0f70a75146e0db85e915e5076e327863d0c9619144d189d90a362bf2074d43f0835001e00381db01d11ce63ff992c8b9311f42418a688b2f133497d446188b611841028a3a8b2b2c0c294cefd1529115e36286c707172b94cab8a3a8533201c2a586c5053103a652680e9000e16c4568430f81ce03944b641db88fa11fc241845703b60c3c286838b20b9115e23f8483040e2ab428590870b2641ba074c00701d2165c2db85f3029a2b621c5c59320ad0c3e23e847f0902120c51341db8a2a14240ed420788fa11fc24193150b264bf2076c47d08fe131cb9440e988fe120407488512afa17dc2f985df040e16e44c389a91342257424b84df017a419a074c0ed01d220542fb85f50be6177c10385b9135e261c4db89a90d6e2ab426f89a132ae52ec4c5954912b9081e0118019003e00442dc899e83b711fc240848320ce164c83a40ed8046006400f847d002212042dd85f327f6267a074c5f30b2e2b62003c1db32ca65a400380ed1172008c00c801f0022081c074899e840f081c1878601130d0c3e2e0860113c1081e30089e881db11fcbe28481090616a411087e50bba074c07682071de50a6648889052ad9081ecb480230032007c00882070be6267a103c4570be608d423f97c50fd6120424185a9045214ec11087e50bba117c10c87dd32ca2b645658ac715ba18340db87f90f12189ca5d8ad512e2266c073947081db17d4cb480230032007c00880ed025717fc4cf40edb2ca17fc074cad10b822b62003c47f03b65f143f58481090616a4114853b04421f942ee845708be059ccb499652b62081c239847d0a0203a40769073061e0e2c0e982350c0e04ac5898b0715da2c642ab956d09be23f47f888f1000d04ae11a85010902120c2ee830d08e611f42e08b0315ca2c3c0db84df0a821b147f880070f2a23e420b966f10aa1074a808a5a81db224c0ed40e988fe076cbe284830b5208643ee93af040e076c14c847f2f8a1fac24084830b5208a429d82210fca177422b845f02ce65a4cb2847308fa0e2c11a80e916262c1c576853f09be3fc400388f511e2236447e95550c4628fc405820481d3059c23e84810b822c0c57284df1fe224c40db860d046a117c239800711ea23e446c88592aaa039c51d830112f5001e0db825d127217243e7812b2bfa1ce447380e901da001a1c5c25d08e611f424089ad136626a44d098c1100608ec0db853f09be55b47f888fd11e220a42e480e901da04ac41195fc85330a64187c47f2f8a1fac24084830b5208a429d82210fca177422b845f0e8265a4cb2830f135a261c4d989a91342630440186030a7e137c4db878911da22d448886cb1316081412383c708e10c3e23f84830b520884be287e508ae6594186864f0c7a11f41c585c113c2180c58b85290e7e296c2c7830f03f2105c54a452982c251440b8870b0d7e25021c5c47f2f8a1fac24084830b5208a429d82210fca1774cb499652b622c4c4f48b0715da090430189490a7e137c58f88fd1212234c47888b72aaa549451f8a99040a105c2238ce48583659416085bf0b862c4a160d96932ca26b42de89b2853311fc24185a90432189a0edc1db11aa60420eec6b715f1076e0ed81dd15fe107414c8af70bee20542f985df13b22b245798a2d036e2b7c26f950b28962be447c957d10aa576c4ba4299840e076c0ee841d0c9e18f4325847d0c8a120c0b882990e6a314c2c789d90282057c4fc89a3109a22bca5c8a08853305c41238aff083a0c3423e848314aa213c57982990e160cfc1a5858f2bc607e445a89d910a65dda14ccaf315fe13a4b43945d077629ba0eec41d08fa120424187c10c0617d42f485ff0b1e276457b8af31592050411d81b7126251fc405817083b705c451a82c113b2076c57e829915fe10f410381dd15e6177c57b896730fa2b7a0eec43d0472201418681dd2eba0ee43b283d3280a29540a0838a83bb06dc21e823908fa) (ReplayFast.packedGroup 6 0x21a4240852d15ca0f340b485e9160618342308165060228ec0778829036e06f44f0830715290596456860313c20a440b84023b2d226b423f84832b6229dc1e681690bd22c0c003897b047a008c42381438a36065a011c97b07161834230889510520ce4b6d81bd061a112c54a401f800a17a400384810bea008c00f8b0312f6050c0b285ff10a22b4457284df266d059600285f5003e2c3c22b9073004625ec0a184610bd22c0c3a1860f0902120c3479339268a171c9cf4143800a17d40a18561161d050e2ff889315a1007e0118005003e157c2a885ff12e104ae1dc9414803f008c00285ff000e299c03a801f0022035c55c800712e20c3c122949f2a69008e00285f508fe120401198250bfe6032076c5450aba2ba2011c12b000a17a401185f5160606540c387a508fa11fc240848302e2050c52d873b02be054407685ff15ca2b4424b84df26464c9c88192f50ace15a401c84872d35050e1e98743000e278444398408257008c002814302e204ac0b28603137d059600388033092242445b824707a611c2095c0071006612448488b70bd204acbf28a568257001c40198492eda0594512995714a604ac26f831a82cb091c401800708fe14a446c8a531cca52cc52e412b91fa234c48088eb0255050e23e84830e764b02095d867092e083c29540ed88fe12043ca4023800a17a400380230032007c008847f0902050c0ca82c1131e26a44c3864f11a623c439f89ad047618f447f884d119e03b40a8812b02ca267c0ec8795134107664ad847303b105962ff80048257008c00c801f0022059409540ed930e008c00c801f0022257405d80ed0ab204aa076c95d000e17a44d489870c7a240c41b823b1cc6551421c80ec8e7f17d4002464f800a001c47e863d0bea26b231ec8032de10f6649491d886732784230897b036e0e2c41442c18b920b040b8816b000e28c218dc5ff149d0656301800482cb156429f895d110a26820a1c143000a001c0118019003e004430185f50bfe17a44c389ad133e26a4401843f2f6d050e19b80050f4a001c01180110c0617fc0b297cd28a206543e08143087e43c20cac00715720c6a02fcf152cc90016002805f14be2c7c19c89b707b2001c0b88805032a08fc21989ed08da22d448285f7290e2c5a19cc00500be2c7c327863d0e7e297c003847d090605c41e98a670b1e0ce4219815908b24a4a329c6530aba2c72363c47f0902157c2a28981304a2bb22cac48109062434af087890b29192e0478fae8a5311fc36386cb14ba39945294195800e0652274c3d507c22d4202fc05f087605c219cc47d0906068c2c7405f82e21ffc002864f0c7a1cfc02f8011270e001c0118481090613a477e85eb0666114c3258339077211ac45a88530bce518c568852913c1192e003946314b513a6002800728c62c4c52d8b03109e0f4c38887d3126a5cd202fc011000e007c325847d090217dc2ef85f301b62a842748a4f13a60b2c221805f04090016003801f0c9611f40088481090619140af80050b1e177c2fb85f30e16036c55084e915ba2b6456589d305961fe43c48445040a5a14a7546538a8a214457840058ca62c7c32288d50009236636594a691ab288434a996915fe1d0c401800711aa1dcc0b893a7127d235646a8a208ca7001432299690ffa194c46c8a1d11b6001c23f8481117223b447e861d0a8a609450348ed9412001c00c801111a623a44428a07150a1514a208bf90d8a27c433a8a1891b71ff400389632b8a242445b993b02e12366322996902be236457e87fd000e05c4a4388fd1206234c49088db16323bec1248019002211fc1dc83c314fa625c0468e6515da151424b8bf90cea28fa46dc6930aba253437548d991aa001c0b8843b2e2523561ee81708ca700143228653137627a4cb489d902e21a54003824707ba61b4a3989e50a8a21444eb4653888a19140af80050476001c00f864b08fa1204241858f0e16346c3c484e9059a0b2c77e8205160e28341ee978e800b19140af800708fa120c5898b170ca627842c78445000a285434a928506de4ba245cc47d08fe3eba329c6531625221e34a8a148ca72c5c2f58b03109e1fe43008ad1110e194c587488782e218042f58b0315a22c5c24088870d7e14b457284df29c222e42238a9491732b4458b84810d7e10ec96f489390a22802443c97b07162b4458b801f08fa004424080d7126254ca434c23f02e1213e23f84830e861d149bd46538f12183435b845708c22434488891d0ca62b94cab8885147654744bd465391b623242a084df2ed2538a1c5c0e701ca0e2a322c00714ce177600c8011011d14a628081d30902120ca0f85290c0d10c621894828b93001c28dc07514cd13a6003948d14ce007cb77950285830f7c0b841db96d623fa076c2051315001e16081db0b62001c07682c103b616e44d64007858203b4c07981103b6001c23f84e90b92296c0b8851b03f607dc44986030bd6514453b8b171a022c0c385894b0ca6270c4e584af068e45ca28dc00701da0b04c08817109d2172452d89e1086a278405997cd0bfe179c58b8eef160513a616085b103b5107e23e847f023a3eba103c80b0ffe2c5a076c00701da55f400f80110be6146a076c2c103b611fc20f84e90bea16dc58c8b1f0d6e081c07684af2669146e2fb80d4883f107c274c5f70be6)))) (q (q (ReplayFast.packedGroup 6 0x2ac42a5823b2969194e0608653019e193c05985ff0cf9194e060801d0c9a137c27f80f51b26146c12f82630a4a17fc30085870c9e5e5ca8395031ace56f432982e105b6451c3b0914a8cfb194c55b86b9157d194e32989e316363bbc582465390121ae44f587531611193e20e85430c9627242168a828c97108421c89c48c8b090cc1d463d84ca098413182210446550a2cccabf085e2a0a28dc5f30a35150e13282630826105411187e71b25146e060826104c6146c2cc85428c3b097c130859dacb23c4c78845438b3a137c2a145dd8542639a2a1d94304be098c2fa85432a0e15042ad89728a8725f45738ab71636039c2a195328a37030428d859d81ea61dc6c9451b92de030413082630bee60f428d8ad30b331b4c17f821b0c4d146e28d8809153d146e4e780c109be2b142a786c501ce097c13180bb10763f94a878a9e89bf040436e8d9281830c1406084df08610306060859903f661ca26fc4df147255f418144df8182154451740c18bfe0302218c25f04c6541a12ac25f04c6540a060c601018217cc51c40c1937a29042cc8455002228dc1fc84591456137c0db83370bba099412f825504c2098ca75859d2a72518c45888b5115e22dc16d82e101821ac435e887310a62324495851b226e447c21894ab0fa60ee4736942113de19ec0c782b88c1f033c18145dd9456091c11c8a390bf626f22e4c55f29b1166618185c909be097c2cc917d04c6643c32680cf22ee28bc35d86bf0a0a28f4520917532464ff22e4c4df04c6097cc879873001e007406980b3137a167452085f91472099432697e11452166408e8f43145608e4130912513de0a9c23488b510a65e0a2cec4df14561ffc7778a37002261fc51445998606098426f859d05aa476c131825f321e04742cc8f9e8b3b098c26f825f321e0c0c26f826304c2470408e8f6b0b330a8c4f744df9456108421d84331452290426f8a228b2b023c7ab45698ff61ae43d7452f9d8e0e72295c7fb20f514a6132825f02be0e4228dc7fd129e099412f843d29d622d4429843102820e4438587d30f6228dc3c58a290023073c0084431887a08ec2188e952a8e28a451b81b30021137e1328263089251ea243c6d705fd120e402992c89031edc3e287b488ff125c46988e90a5e1f54b8d447d800a5394065956088e7200cb8544619b32361c2a58db688af105c20986a92b4d107e15582b1225d0e2e179830486732f0c35c8bc6846f1ffcb42846a840b202cc964171886e3142076c67d104d027611d8239046e2da2008c26504c61e8420d4007820203dc1814005800a001c53380110dc211f4240809d32ae08141858121023a571c6d5852515a22b1c2a5841e813b58dc0084019a2d24f9495f401188ae0ce42e4801901da00440b8838b08fe3994180957d013a29dc2308a6a813b11cc13f809c88e728ec51984618a8a107a04ec09d08c228ea04ec09d000e3bea230c09d000a001c23f848315ca52bc44088491132570c57b994d0e9a16bc4d68167047e065a22bc45712fe11cc0b8800508c20534587446188fe1204230841e88e7115c4bf80ed14f2172404e8005000e26bc0b48171047e065ccb28885108e2be457488e92e39115e0088019020a0e2e04688b8867303b450c89fb0716258c19c854910a2281a19cc339142a107c0b8438b860227c4003801900220e2c23f8e65140e1b2c002800709066534abe8a0911ae285220fc09d000e050a183d8b1224503b600880ed000e00641c541439016050a103d8831f2503b600283eb08fe0274003847d306d0276322841f060e03b40b883b9000a00640088339142a081c1e783c314b629dc9d981772916655c1808ae5011a25ecc23807f0a92027220fc30701da05c41dc80050672137a1c5c08f14cd0ce60038019002255f41c54307860e05c40039462860f107ca46817106720ee4002841d087210cc210830707862624c9789bb0e5e6112183c41f291a0ce422b879b060e261c4c797d913250c1e20f948d077200142398a45137e4ecc183944688e71cbcb874457800a265c5248a63138e1cbc9d9815723a1107e0b8824706720ee40028007083e28844db8653079e0f0c3128a5f150210840bb99471539107e0b880070876518a076c48708ae107c0768b16883f121c28d80ed861611cca468005003211f4008847f0902120cc128faf01da023c20f9791329a4fec29282dd05be38d4837451b82e20ee400284df942a0f3c1e18a5b14ee1d3c4684457861605c421d847308ae121e002801908fa004423f814d0c95115e0b887ff08b60ce4002847f090628544d68b0f329a1a4c22b86b915ee4d5c3728f05266a24742cc859488e705c4003847f0902091c3128461b04a03b21c5c08d14cd0ce645c81870bb90c6e265922e861f1d3c1da430785e6522a160c59d041252aa148c8030c3907663a283c70edd06560ff86fe8047108c9b9401f847e60ea002c171000e007c00285f516261b1c4059849121222dc1239373003e001421c860313d1007e00f873f00461914cb48a0902e206541ee954c832b12042af85450aba25d456f852d15f1059634a83cb16a5050e9dd98488047007c002800708fe120c4278af72b6265a453b89ad079a008c0b29073161e180c4f08143109624f43b986911429050ecb489ad046a11fc24195b114ee05a4003814282cb) (q (ReplayFast.packedGroup 6 0x654132844b0bfa648c22681b3092e030412f826104c609a488f827f05cd125e0ca841d01822a4c5588ae3079e554c43f887d114622b42a184690f8a53ca173d92304ca005c12f82610c8e098c1738a651546463c2558aa7092e44fa173c195083a0304ac582e7115a21f4aa98605158906ce0ca841d01822964525969914a106560d98603032914ae07b93a089bb099413083b907864b6c53041b3836617d40ca4481812a39fa178d58b280e0bc20efc72d07ed06ce0d9826504c60654a3d80c1057a2a4c0ef826504c60654a3d80c1057a271431180b330e61204ac58a8289030994131819528f622d442995ad0bda2a420efc26504c60654a3d80c1057a271421c8a8283670994131819528f6077c541864b0366098c132819528f613744fe41df890210b40ef80c105d6098c18284dd13fe2844ac594d1115a282c43e9553140a5314c398a030186405226ec26304be20a2240c26504c60654a3d825f04c2272432591c1227626e4152921883bf098c12f801d001e034c7f5862304be098cc7b91488367003c00e80d304ca098c0ca947b04be192cc87419583661fec06082eb04be098c0ca81df09023fac35f860f150d12060d981df032a1664132825f003a098c240990f22fa49840fb939521ea3e7c1a392e5098a291c9a092d0890306cc0ef8a83032a16643fd85fb0bde2a4c54882472a71077e0ca85990182098c15e921b01820bac181826304be166406082bd0ff61afc7f5811d019e19343618a02832b06cc2cc87fb0182097c00e8263001e077c4e489c5057a06547f580d3023a193436189b8832b1e2c3ff9681032a54ea0efc1b30b321fec06081df15060af40da953f1152229c450885311062514c9f852b12d62adc2e6873e83bf137412f826303be3fac2f3987283bf03043fd94eb115a22bc450953f125622d442981b30b32099412f801d001e120438586e501a6193c0ef9029148d1b960d985990ea517362cc825f04c6003c296913d321d13763fd859903661b9406089c913b627143c482bd2b2206f4a6988a9114e22844f188c9110622b42e695530fa6137429689d48dcb06cc2cc87fb0182097c13186e515562a443ff82bd2fe261fc170913a8dcb06cc2cc87fb01821e240db86e515060af4a9f88a9114e228442988c911062514c9f85cd0a5625ac26e8ab70a5a1cfeaa98aa28dcb06dc2cc87fb04be098c3ff82390f2a55aa0d9c5990ff6099412f82630022104c39f81c30dca06cc53889c104723bbc3cad8df2a7106ce13282630826070c41380b301821b943fd87ff036610543c3859904be0984ab5883b137209fc3ca483b8ffe54ec3d98247047e253c4ef8985116e053423583c713cd209e37287fb0ffe09941318413082a1e1c0e1859904be3faca9d87b30472253c4dc88b70786225a372c2630e7e29942cc825f04c21b94060827f13fd16663fd826504c610ec222859924c627223fdc26504c62afc3fd842108722a6c93189ea8ff71fec4c180c104be098c50f882704fe29fc39f8a9b057a20a63618f6b023a643a413c25f04c2098c37247fb81820bacb5b47d38ffe6444a75895e83bf099412f81df09020504ae047b7812a3a8a3dad835156209044cc47b181820bac181454384ca09849b9846b2b1608fc1dc8a110a8626aa3d7c0c105d60c123cad1c105aa44923a9c0c104be0984131990f23b645f490d811d057a3e7c15189fc8e7f09941308263082a104c3f297868dcb470489282d523b51b0e12f826104c64704151913a8c9f271405d89688c9b0304131842f057a3daa311c25f04c6643a2a1c3c328ee29d229fc65104ca18fc32682610c8e463c29f83e707d226c229fc26504c2463c328863f0c9a191ca3b92db1361146e0bc991c89bf0aa415791328183030429f851b0a86137c311854d12c1137e26f8301140a152c50b45438a3614fc06089ff0a8627f421094d88a87150c20e94d88c47137c502451b8a7e146c508453f8a360304132826104c614fc36982ff01be088c11486c30dca188c55882430e7e20dc459864f162a64f4549842108d20ee41e183af14e91cfe12f8263021e02cca8346238dca1b0c1308263018214fc36982ff01be097c122873f1016255c31198a7120601d4a63473f818214fc18082630d861b9426f825f003a003c55195070166650c0699565106e240ca948605157d1bfe80393671fe51b9636180c10a7e1b4c180851b12ee1b94c9089828dcb0c04aa8896a8d87030429f83010a36137c36189770a8a25ca361c0c10a36137c2af854915c5193e3ff993a8a7f193c361851b0182137c29f8acf158a152c569453f8a36030426f86e515ce14fc58646e58a36030426f90168d87097c130830b2ae2047421846bd956226642da8aa68ca7039cc96464f8616194c35e80c10c9e004436185ef08aa097c13082631fd604747ac46c38dca1b0c327c5ef0c9d1b9600885ef08a91b1e8e992c3054a45b2361c25f04c2098c8be91db05463e7c08e90528d7b17b4329467d84ca098cb7146538ca6180406080f51b261b0c28d84df0c9e19f435e86c715ce2c342a294d88d8f08e406080f51b261b0c3f5851b297a1a443638b01162254e4bb98b148d8f1b0c11c950d0182137c2a58ae115d654e4bcb872d15dd1af628d80c109be27544ef89e30a96536233ec51b0182137c5518ab71392) (ReplayFast.packedGroup 6 0x6ce132825f04c2448484b913503663cf212ac0c105d60ad418287b10126022412f826104c6125c13f861d04c2098c1838254892f0f9c1f6824d04be098c53d86272a0616f453a4431a37a42bca1091c6856b0304218827f0ca210c4060827f04be098424b912307860ad415e87af0b2a0044541459584be125c13080c1086209fc3d8811d1e7a62ac059912307860f2c15a82bd012602240ca841d01d22aac55d8a83139206dc0a6844915622afc2678868892f1ec42ca811d092d1656060843104fe194215ac0c1086209fc12f826104c60ad488f44318112099413094770126097c13184310b2a14fe0ca841d01820af453085dd088e00444e08a7110fe2992218c08904ca0984a3b8093032a030415a82bd05a629842ee8447002214fa15ac7b104c2098c15a91bf055a10c408e8650856b1ec413182a305423da408e82b505c2404a328c25f04c2098c30e826104c60ad4183c2d505c23ffa049c0c105d60c0c044826504c21944a3b819501820bac131830704d219f404982bd0f6a298418280e908b250dcc9e47b58182097c130827f077a448a33ec30704d2022413282610ca251dc08e867d079e0ef4532430781120994130865128ee290c1838a4a8c3b3f8c30e91328ca300140ca80c105d60c0c18280e9089e116440786510c7e1bbc3f593f32ee60fc23a0c7dd275d024e12f826104c6024c88f46bd9fc6187616d911e8bbb0654530844914fd14fe53289c106c229c2153c1270dea15ca049c25f04c644e4153809289bb1404060826504c2098c16a8f551ece3cb47bd827f024e3c2c44788c1278e148c7b6449784be09841318f6305aa10c415182ad316110c613082631ed20a847aa42b584be098c2ee825584c2098c0c4d1c505a6403a044c00f002e236404482d305aa0624047861c83130304175830304be098408e98b881130304175819508620c0c182957d01d202241bd88d9092e097c1308189023a09541fa853f2362107c7a6425581820bac18297971026234a0c4c7b5032a0dec1dc80c1057a107412f826104aa14fc35e83f509ba11a4409877b04fe22c43a08fe310e6226416d82b5073e06244494089802e097c130800f11723d5c4148089023a221a45cc0c105d622e418148298182236415e88db105223b44c883d5148523b61e483bd1319236e007801704c2097c7ab8089023a19f246cc01704be098c00788d70112047446c88b9110e16562ca91389173030417588b901d20c1246cc1950182099412f826104c6236488f9147226e45142ca827f22720de41bd90991c2a452a46cc00f002e235c044811d092e03041758263060a55f446c827f054a490c29f84dd89ba1af246cc26104c63ffc17091c491af0984131825f11ab626cc428f3e91a7030417595f09173001406082eb032a0c1432882650c7e09841f783f7089e11643a793f3076e08b43c248a782a26482449c195083a26544c289990892004411c89b52a72269a43fc23906c20b6ca9c482981820bac13282610c8e098c96d83af2fc608843f2841b152e0f844ca459584be09841318828892f0994130918f092e0fbc218449784c2005c12f800f092e1652414d11f0552451a33ec25f04c6618224bc26104ca463c06082eb032a0dec24b830489bb065420e8a7514da26442da9462860f030412f826104c609fc1e18306892f657c1fa4431802e097c130800f0b290bc624b852481df463c1fa40e988626414218811d10fe55f421880ef05e203a41348887049606540ce83ed08a25ba423181c3134903a643f843101de0bc4132945d0182097c13188290cfa04648b5914711720af411080e909b920a60ca819d07da114441487e902325c2233ec67d0552224a33ec0c104be09841319123223e0af426e943f0cf9137626e8a8290ff10c4178887f114d22e6060825f04c2098c029914722625c2415e827f14c1221e1308263110e0abc45c48a784be098408e82631126641c26688a711730a8480682d32385229e12f8263112f3fe48a382db236d224e12f888722d613348b4488784c2098c44382d3237e0a949074887a0060a94821487f8c7e10c4178825f04c621fcb06811d110b0a34260950290ff06540778431033a21fc223957d05e2097c13180cf2a06221454985bd152d2216060825f04c60af426692473216408218ec225063921fe132826107e2150c4144431886221fc440cd5128c921fe1788265002e097c130864710fe3d5c1fa918f095217dc5fb8fb090ff097c13082631026625400b863f001e033c24986ef28b65b347d7460f8c76183a434c23b1549214621d889682cb1d140b2484f883a426a425c65f2c650c460b683109077039ca744829adca0652413c80b30911fee32f8f088fa705d4ca447c582f634d204ac0951c551e5604a8eae8ea702546f8473f812a3b8a372c0951ce11b2e04a8e4a8d870254707464f812a3b9a326c0951d9d192e04a8eda8c4b02547754623812a3b7a07cc00505d6030407c460f8c865fea2f7c4851f6d17368c096c28b332014be045438fca0eda24bc5ef09fd10c60fd819485e306540fd8430836700aca1040ef818206cc15e99230bfa09942258195083a03041308a8315262a2c12386cb01de0bc413f8a61231e2a3424b86250b6a16cc4ca93b3152d125e132844b32462a2c2fe854515250b9e33186c08367))) (q (ReplayFast.packedGroup 6 0xcdc13d829904ea390214cc299067e089c74d80530cb618a430a861703ba39dcb3d8e910de611ec309825706be388401384f703f2381c74586070a02148474c97790df63a3a14cc33f044e3a6c029865b0c52185430b81dd1cee59ec74886f308f618643d28e990532390412b835f004e381c2ff8e83281e1c4c7478e0b12510a6619f86150c2e077473b967b1d22089c74d82991d163a6413d80530c521bcc23d83372866381c4a988bb26d239a4201938700160034b314299867e089c74d833709ee0d7ca1a8e4084f7089c3f687e10efa0cfc74d81dd1cee0d0414c827a89ef162471042999d321e9431c80530c52185430b967b1d221bcc23d8e270ce23a2c30182990a024f1c45d93691cd2100c9eb801b05990a66094865b0c521bcc23d8dd90c26182430a861909ee3a3c34e8509278e22ec45e88df1216246462c8ac3139a2b5c56686c10b8e1d7c14c46fb9c1622ea1a0c63900a60cfc1a08e270ce23a6474586fb03f6180419f8e071d163a641138e9b00a6196c31487ed0fc21df430a861703ba39dcb3d8e910de611ec30c84f7207a3a3cb76869d1182217456d871115ad1bee314833f0c2a185c0ee8e772cf63a441138e9b0de611ec19b86130c0e14049e388bb26d239647344341867e089c74d827b9c820d7c71085890ce5089e19f81dd1cee0cdc11686170fda186438080531d0a09f41da936b06620054113899f0f8209ec31b866d09563a2c2588e8c84f71f843f687831d85089e19f81dd1cee1c0419b87ed045a3a1413e83b504f507760ee834506860d0473a8e391bb6395a0eec30d067e07741a582271d12397c75594cf1bce014c2698ea6844f077437d833f028208c411687e10c26185c10f82270fda268a37dc1dd068e0c3402986fb12ca12ec6f284d31bc11beeba281dd0df619bcb3b46fb869637f4029834b0aff0cdca1a84cb1d790776186895b1d92162c19f8ddb03ba25a474d41dd804e162c186857f12e601140fc83370fd2089cb12844f083602940ee457f8b16014c6ed89630c5215fc12e8e4d1cae11ec37d8e510ec2262c3d287131caa24a44c4890a92b7256c4c78e271c85256e2c58e248eff00249ff433f9d0a0ee43f6822d04fa0ed419f8ddb0fc2087c0d5878326d90cfe19f899b0efe162c3bf857d134e256c4d789ad06a6185c30c89ab01fa38bc2c98e28935f0aa402949a792b60f3c1ea83b9045a185c10f833f03562f623bfc3b912b60f3c1eb87ed0fc21dfc4d386130c2e35bc2d88d74935b39342c98da69357386c1a98e3a92b70cfc4ad83531d91256e19f83b90fda08b4728821f03561f8430986170f065bca19fc58b134e0ee42c5833f02820cdc029802713560d541a68e171d0e3aac4ad96892cf926ae0298141004e0ee47008e3f008a07dc77a96891353131c72249a79e060d5472849939326014a4d1c78303562fdc74949a186da256a13dc331001a09ea4cfc99f134238841a68e2493430d4c1ac8e88933f390470c834f1c850cfe19f833b1cad260e33583531305266e72883531c65263e4c78eab06823a1a4ccc4d300a5265e2648de0932b133425d84d31be65af476049939dc2134425b897b1bed26466ff86170c323ad475684d32ce637aa4c5cec9004e262a4c7c34906b639e24c6c669069262ba4c5d5951c01262634e869f1c925abc71e4987ab6a1c624c2c7612b79260ebbc952b23f526061a5991a92ff1a3c3498c1892fb4f1c01c965292f75af47624977a3f619aca95977892eb0b1422749739c2e0d2470249718b7236324b7c03d2c8202324b6c013011925ae1ee8c0e92d30d2472049678b6216f46c849659d020d1c728462f9e0e3a1c1a38e5680b7016402d862e92c7196c32f8e5692c32f445cc8425173507361bd81cc8e8f1d1cbd0495f807a2f12399c61b2e751c8e399872304a925760f793b092b704c4b5442ef85de1f3ca98494fab1e0eda4a6c74d0efd252e15a81a8929301bcb654543afb20c7c17285429283532ca324939921222dcc93493584fa3a14a2a4931a2fe0d2c8a7492f81fe009248ec3e72999244621c94d8921b032cb8148f5849208840fe80c501960ad2479c1b729565d6cbae48ed91224e94a9748db8ac60914a5148d99f8e4c64262934891af17a40e848d38146600245cc789121a23f4a12467f8cfe6462002c00520b11c7e002871e91270014a9b4113800a044a443c00517f521fe0028b8e81bb001406e481f800a207a43dc0052ac121a6002993490530014a9146d5800a1b523dac005311d1ebe00298be8e4f001439340cd800a0332382c00530b519f600297d28cab00149f94651800a3442313c0052bad177600295cc838300140e045d1800a573a2cac0052b7d054e00281528a7f00149e5452f800a510a26ec00519d1125e0029478886300149f642e9800a502a172c00527010ad6002937e82fb00140be4025800a009212ac0050ca906ce45888ad1132228429740e982d6202ca5040938e0a17442bc4089854a4d3200ec01d0b7a16c457d401d962216dc57a400f832a107406082eb003a003c0448093066e1ec415a83b907da0de41bd83e7060a03a412a80b3023a036c0d9827f0a7e29ec532880508d622bc43d82e505d20a8c26e41b3830e03040d982bd11ad06ce132826104c606cc135849705aa10c224bc26504c242dc8e494212401) (q (ReplayFast.packedGroup 6 0x1d849494a2196be10bc5b74a1da75a4fea397c72f0fca234250cc0a508ae0b1a051c0a301a5285e0099804942b18dc14e4a118326063488b4a0db2a203f2504c0a32f8516563ac81830c321652397c72f140f20343e14a059ea246a426891b694035b1c2a28b6693fb07c40f3822c80db02940368cf493f7271c85249f99ec20fda4f8d6f7087210ec60d49ef86a657fa036c0a5053207ac0368460830b061411649eda5320d7c86e49b5936a4b9a4f5c4b7232d27a68bd84cb1e85279e0d2819d0c3127960d289e3833a08b24f0c35722fd277e098802493bb047c08b822c93b70184bcc49d993b23fec32c8ff893b3197c332909093af033c4e649d5938216c45e049d3844608a409f49cd8e6a5a9a4e5c463064a186401249c9856a4f9a4e2d8dd16a126f62ae89c4878326f42af83c0932f06444cb49c786a60d5c8d541339a4e2f3409949c58a8a34ba4e1c669006e59d24e0ccef177e0f1467149bf8de657da4c8c99116a126f6b6383c12d8a0f1c1dd8b50937746949a5834924f526de5a68b4e936b0d7c87649b3a0fa26c69a482e1234926bec3d92e4935b151c2a28dd29357151c62a49a99352151cbd149a99a0e157468245278a4e26a483782d3246126a616a82e12031269e35384fe934758bc309499f82be0e3a4cdd90d08e126664cc8db50a922e524ccc55f17091f2663b8c7518da31ec3e48b34932f0e648e7499585be264e16e908c932316f42db8d0a931f0464116498b9a820d7c1a392889313113c29f8458930f442c8d2834724f526160e5897b838e00924b9cb3d0a92157c65a45a58b4a55fa4b4c0ad09f9259699697b292c705ec09f48278aba209a4afc5bf12b7157c0a149518ba2048a4a4c46502ee08b249cc9392e5d24c612584dc91cf200c122807f2305217612680f50459073e86d8931213d00160908119015e5ab4002808f067e073ca224841a8c214923fac17903551fc607c82fe8fdb0bcca0847e980da01a411647e1824208b23c2c34b2de91d7e0f1822c8e6702ac11647138fd61a0c29584a68e074dbc6368b51078e31c2013c02712911bf6013895e8cff009c33f46fb804e5c2234fc0271d6d18be01390228237009c08d4629804e5a4a30cc0273015185e01386fc8c2b009cad74613804e31fa304c0273289171e01393c88aff009cb4f453f804e1e1227bc0270e051376013959888c3009c29f4137804e04da1a0c02709b90cfe01394808533009c9f4427b804e254213cc02726c104b6013812c8467009c9d44231804e1fd2116c0270465087e9d295808137009c4a484a680a70dec22c4027804e014c10f86170c3212b426096731d89014e770899500a5009e04d82790a46009c1168c8d1ca1009e13d802704621fc43f086130fda186402986ef0ef6261213dc027043e5af411884b51d99009e04d827904623bb47748ee10cc2009c2bd8edc804f08c404d8eed0de6148c708821f2d7a3b042c985891c5a04a401880270ad909e610f96bd00a609e413d84bb1d8109ee13c87e104621fb43bd87f10dde014c309861904f61b8c786876108c21cccc6d427b84f2087c3f082310fda1dec3f886ef00a65af430986191b6e1d847668f0d27363b64b59968f0b263bda13cc09b043e014c3f887e10dde5af430c8ec51dfe3b84371939b1daa5abc7588e7305b6384a12dc1fb2ddd08c62c3809b81363ad2116ceff05c2384a10fc993133208c4385821e804f04a4379802711ce237c4228929130e052210fc22d0fc2184c30b821f0fda096c6f5858903521dec5fb425b890a026a118cdfd0b0e026a113c523276d07e61b2827283bb3a7c3bd405b86ee09ca013c05b004e089c19b87f104621f8410f86ef061609ccba2812280b707740fc805b1332378202dc1dd04b6016c4cc81f884b707e42c4809a80b7016c6fe835f1bbd026e04d805283f3077413c8e331bee162475a84cb00a50776013822703ba0cdc12d827b1d0238cc09881f9007e4e7213dc25b1d92009c11381dd066e185c30c81f9007e068c77a85891cf612bcb398e7c84b709e402d87e10c26185c3f6877b04b632fa13cc05b1e060d7c728425b8fc2016c3f6877b0c5e089c19b825b1082391a12dc053054a394425d8de48137131c4c8405b80a6016c2c38991098e132c6fb405b80a6016c2c3899080b7014c2428dff098e25ea013c02700b6026c1ac8e748137009c0298ea70b0e131c74e405b80b6009c72880530b0e26a2013c09b00b6395c75583591e0607747438e39044e0cdc0138e17008a07dc77a858903463af42648dfc8137026c0ee8e7900b6390c1af8e250262089c19b80271c1207dcbed858903463a9c74e84c91bcd026e02d822703ba0cdc1ad835d1c7e3864098809b1c8a009c70081f72fb639440d1899681370d6c1ae85891c31016e02d833700a655dc19b857f287637f202dce2706ba016c704833704e5016e30a86171bb609ecb3d8e2706ba3a94379847b00a6196c314833700b639ac12d809b121622eca1a8e9d12a63aa204dc69f1d51016e713835d066e016ca1a8e9c80b7389c1ae96af1d42026c01880530cb60cdcb1e805b2876379a02dc05300b622ec30a8617044e376c13d967b1c4e0d74752812908f60cdc40d82591c8e0e84179827884f7077473c835d1c3d089e19f82271d3609ec744835b06ba389c720427b867e) (ReplayFast.packedGroup 6 0x1458186ef0fd612b46df877a800b2cf41808b030dde1fcc3f387eb1cca0012567cacf05aa0b848104b3d96061bbc0a8943b095b29d42564aa5954a2592581cb3d023a2c2c59e811d102e204c3f187dd06022c0a5b5cb6b1e7e0b647a14b6b85aa0b7c7b54b67a47a0b548d34b5fb05e451a5a7c22114ee03140658b0494e30dac5384b4d82ee0334c454b0585ca0ad41fa4b03823e045c7d78049191a2c0413180a5169a28dc51482df16052c065808b0505aa46547a384d123212c167b7922f09a248b2580cb4f05aa2c045828af4969f2d3c25c84bf24792d3ec658af4969b0ad4c2a932a967b204c40787e30fb61f74732830100092c7e1bc83f6963b44ac7a44b1b86de3b0a58cc36d14e12c5658a8b17b21e37a416b82dd22912c56730837906c62c5458b82d3212a3f8470a9032962f480c9248e15218d2c5685591bb1c2a457a589d08123520b749724b119fee26548274b0f810a07044c2c98508a92c367f982df20951dfe13a938b0c6e1dfa4f5d01305b240da2ebc5d709fd001653a8005161a32348db89eb23512c360028aea95e302b406e84fe800b00147d78aef991a2bc45774b01896e12e47a74aef96022bba582c4bf234d00160028c8d095b12b4ba396e6895b2bbc58291a6800b17349f580410c6e18e4a7b8b0d04be00144b284ad161e130c90e82db20ad2c3e83682db245d12b625b84ad244e0b6c8304b0d808250ec29293fb161a0ddc1b28a2f2d722a7a586d3ab2da12c2ebb28b0b266a13447da4b0b896e12e47e44b0784ce0b845838b0b1e4a12dc78e4b0b89a212e48364b0795de5ea47904a7594ea2c1c5849335099a4cca584c4b7096a4d62583c267265e2c149a64a7584ce0b845838a7520da12d48454a75899a29d2583d07f15de2c1625d89b295d72bac4b24a8395061ed2581caf123222c068d284bd1e952bfe1688f9e9407003c5014afdb11a491257dd23f05a24b922f7c5ef1f552be68a082d922ed1e8622c845506c61e8257bd16705aa482a57acf7305aa3d2a579c2b5004a04b40d54af1b07e133c25a8f4695df4644170906895d72bac97e84b526312bae26084ad26652a968c684b50982415a54eca9d154a30bc2178c4295d32bac5744aed9aa263ea575c2e305b24072574d04b05b64852573c94307ea2b9c57484c5254e40e416d920695d3482c81f82db256d2b9e7b48f9305b63c5a572c94307ea2ada076c47701d92b8e37a91aa95c332646568ca9279a31a24c9d2eb132646ca56fd8f917b52b6656c8fe905c6458a56ecf171e820b847c94adb85ba411256cc2df05c240da56bc2e1254d2b568b3903f05c24ada569c66d09252b4617091b0912f0acc1568896959f3fe416d9146959b02ac2ee4acb8eb2060c1da8365231d2b2625184a50c6e58c252cca5905c60b5c9084a59a52e0b6c902431b94b20c6c16d84b2958f012c0af938a94b727c452d4ac5aa5e128cb6a95c89587463ca979492957f2fdcc0c952f231d2af65d28bab07a62ed255dcf4d05c23c8a55cd1b105663d32381c70316a20f74aa54ab7b1ce2adc16d98e4956f3fa416a9012956b4afc9f7916895633d64c5c82df05c659647884aad8592101c04d4aab975a32b4658893919312aa6195973888532a7421440938126163a0adc24d02b651f2553c29300492a96210843b18712a8e4b08ba2953f351c69e842f1ac12a7621c8445085a3512164c2c9058e1904bf74a9b901e1f0a54cc61709ee0e4a54bc433087e11046214a9597b6170c6ba49fb8b7a2f7a4e3c9fb138e0d548884a938452086c0d54a9182be1162547c5ff08b12a3605597209517100c19786492c752a2600d82c694ef116453b8454950f02ac1664a8599261e2c6654a83808a06b233ec8010ee5056e0ad867c91a701144694a81863e11520aac155004929fe46c8a7d94fa3eac2608fc094fb1324267930e946f28dc34f4a7ba53e1d8c9884a7990d21dea53bc363083529d625b906a8f431e84b9f45cd8b9a5e44bca9194864b031c067802508aa071c1924a73a7b2539a538c41b08a929be27993a094db009c2544a498f762922535c45502a2113a52cca59318e132cc354a69876a0edc1b183f694cf101c0f4845494cb0bac06081e5019628ca531d7972f3e1c8c1f74a618e9e0fa44684a5f901a182250ad38b04ea002450a4a5d87ce545252dcca7176e3344bf98cca926b24d414e4a59a0ae418425f8f1a94af094c1fa83a704590c96192841a94ab41943aa825494a75ad46ee84c7131735044c5915b236929468c284cd2315293e2d1822c9423284479c81911f8d293696297109497173cb564a498f7e08c2523c6bf2b45291633f84a694870bac06084670586101c15a822c94830b3451fc64906691b6ea048a3e8daf0bac06086db0dae221cbcb46a78d4e08c251fc559172128f62c3878094771ddc3bc82309473134c25d8f1c8eb71d6c1184a37880e08b251ad5a70c724f3a519c467056a21722d2c06f0b49288e5118a3325e21d949744a338ec61da49764a31849207f2517cdf52eae4b8c25892d4945b523c0a544b3aec65c547d584b11f690c6eca084b306363dba259c4b109663dda514ca291f3a28b47cc4a2994524b6425c92e2945328a4516c4b709a23e5a515d2951f1213449484a29897e4b52513d08b2fee417a512d3a12a5e3eba511d299252a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50b2252cc1918120f1c6064189814a569c51b95810c8208ba037c017095a02c408f811d059201bc4ee8189094a15fe00b80b1023a50da0c4c0b1095a27740f28017023a11f4a1b406f8afe0b2400b80b1023a0014110806f0f1a1bbc3ed880f03ea06240d641f583ea2c6422c457f8592005c25680b1023e045c08e817927320794a1b847d09bf05e425244ad8fc61fcc37744a5ab2a06a223ec0b1023e045c1808005112264844538a6b15520fc2174d74105aa5e92164c0170162047c08b811d142e0c0400288912c120294ad396012b02190413d822f146e1bec16482e909a2134cab889f125c10ba616482e905be469c26791b085d34b8c26792e885930b2417482df1e9613347a642e99f3213347cd42c99e9e0b7c7ce422f80de05e42554189969e29dc0078a1f019e1afc50140178162285c1808005112208bc037818904e6005cc7983f4802f02c40c4822f0012323400b8013023a285c1808005112220a44a198e883130014117806f031202c408e8a170602224416483f514d20ba4192ca0515f60c8c268924705a24bba191caff1ef10ba6002822f01620b241fa83011122285c0378a6903120474167cb6b059e2be42688b5e859f0b5416f977124290b261178017002600240c480b1023a285c1808005112220a44a1820705924adc26892c2859302c408e8189045e005c18080051122002450b80131052250c10398f109a22bda117c1890162047c08b8301000a2244117825f04e64f3c0238637285e19bc25384a928b614b456587e3101e029c1fa82e902fa009406d89dd025a04e4192838e845f02c408f811d142e0c04002889105920fd41fb8465059e18644ee8a6916060edc191819506420da423e8025009219cc24b86ef101e08ba167c2c907ea0624058800504420e8c0c1817b0f1a129425486ef32a2191c3ed880f102e009420d8b4f17ee032c54e921722f20b5497542c9831202c408e8a170602001444882c928b614b43f182cf13ba0ed44a1820709be12b4c7644df8a3e5b84a3a93b6895b620426298a4859f02c408e8301000a22447ab82c928b6205cc51852d014e203c0c48a17095a12a43239891059e250c4148b4d01961afc52d44ad83120c04002889111ba250c00c42cfa7ca45a2164c0b1023a0c0400288911eae5b3425286ef11ba205c4a197c8831302c418095a7142e5804b04827b0c82045c0529581146a047c08e80051122129c04d8aad00de070c34f83f512863d5c4f88a2a8163001405888130dde4dd405888130dde1b3c366945b1226285c180800516120624391877d2d9a3234a728d510fe600242bf938b1d720d940a88413045f2a74c4c4189aa0e0b3cc49415b831244ca058c0050162093416484ad1aa208bca72815a895b296416442cf89a2017a164c91301620b24c498aeb2a0d0b2612680050602504429682c9045e2c02164c301282214b400284ad08c60b22058ca170602001444882cf04be323426f89eb27260fd41fb837706ca0dfc56583b7044208a46a8806f02f65c0c9f580410f1a009431b80b093d7137c1678c8d04be244c50b8301000a22444f5894311ba0ed41d88221043208a46a8806f02f636fca1d93eb00821e34012836b06e218dc40f80b18dde02c4255957d101e537cb1149eb991a4a9c95b84c32585137e1678301000a50445708b3d0a5a129a167c91309be0fd41fb8397059e624c58a9502859f137c1fa89eb1aa20b3a4f5c4df14e20fd2167c301000a224450b8b03059e0b2226fc913142e0c04002889113d623741da806f0f1a1bbc40b8ac931262adca8184df2de52b2650b8301000a22444f583b51aa229c623284ac93d7244c572894315aa4b0c4f584d115b927ae74b84ac9227285c577891313d6204c37786cd0d9e1dec391c25f0cde1c8c13a4913960e53941178d5115de0014126815b8246009c078815b272606a20adc25f28fa056c4894a178fba596a4f5caef000a27ac5648b071aa22bbc18080051122516c50b87dd076a0edc1b283f693d727ac5c28b071aa22bbc18080051122516c3ee8a17076a2b2c1fb4a17942e2c1c5778c8d15cd27ae50b8b0729ca08bc6a88aef0602001444880090afe4e2ca178acb07ea250c4f588a714e12e1650b8b0715de323418080051122129c31b827515962b9a59ec00900264f8c13b4ae18c6e1904bfa8276942f2bbc646830128224fec292852d2aea0aec583822f000a22445808ac904a209345658ae1102650bc3778a1714892b86c4583f515c262a4bd880812d052c2e09681370b1d2c1e5778a59a7d618dc002825f00822c1a4f5ca5913d52c1e033811902425bf4b0a808f28b614b40bc87dd0fc608b405685dd026e50f2577cb0731c62bbc368800506022c26c0280132d992c1e577937500091a7e581869e95df1bbc57798e31aa21bbc40b88130fc61f7418080051122504429682c916020934581894307ea3d5cc518ab496070ed4c6a83b696035394091809b0c82524256ec94307ea2b72577c7e3095a541c5678aeb899a540a256c00500ce04640908301282214b4b7e84a50c820b2c05593992e650016002811d1616001408e84ad191a3eba256cb030dde0c0400297d5023a2c02002c005161600142564a758a0a41e2256cfaf160e2bba002c005095a32345758a75232d2bae6468a75161246a2256caeb000b) (ReplayFast.packedGroup 6 0x509c12a454da8122de42a68d8497cb33e467f854b19f92f461a2835b22ad142e986850b26712af6b3996150db214aa04dc09b157a2f441ef97dc97a3354c6524bcf94be0fba5e6c60912692f2e222843919ed2f160989862978362f465646a98d521a9451d4bbfac3e28ea5cccb9928210cae3f587df06552d3e34a8b4f1af12e8e5a78ca297371f3ca9d450b8a1641fa420c6410c7219244204b5f97362ecc5af8ca2973736bc6d64a71ae6637ec414497194e225c45f44b99ab264eb2540c39515020e422a7cb771b06153c6cb4b8f8fce054453b4b858fca1f6c3bd4b15962a3132525ca4b0a4926aeadd89ab18b9238e4718c8492ff25fc6308695182d2d7e1ef8ccc969f1a4c3478ca4969b31343488c4e967b32c45d685bb19552c666d08d5f087a313a58acd9f1aba23cc6ca40e999da33ec67e80e91779299648d961c853f08640fe406d853e01b202ec47700b9046e050811a903f065440f45ef886617ba47ac0c514c9239e2af88e683b320140ec479d832a23d2307c6490c1d0c9e3ce832690bb1c04765446788ce2172383c17b29f9191e383864685130dac201863b0c72605c166425984b20a2208dc0130235231e2ae88c68e4f1d64ba54709832a1c9a14ad3d9052a1c22587c35906b6439a50ec50114392c266e09319211a14449a44b07907221da580c4ff0c9259fa2e3c0a90156171a57bc3e729f12b962c785eb0af1271e4e395dc8baf175c29244ff8a4a179c27f496d801625b2471c8e315c92bbe5778af7086e10f46114aff879e0f545f04adf95be0f441e78bb095bf2f041ed8c7a87c30f8457f4a5d95be2c041e98a5d19612c0664c83d71abd2b7e6398a5d19d90f8656f83db07c235d257fcca119920f7c5d84af799e2110c61e4aef98be35dc21a8d168ba7181c2e9858e89cf1fe42734829afae20a2575c5bd1abd2b9e09c822c864f0c9c20a4ae597ae0f0c5e5446dab1a11b2570c8130ef92b2e62083cb18512b265658ac895bb08e4c218d3b0e86321a565d749087a108c64b4ac99836302c6064aad8ffe36f2554d0a313151cde39b849682fb05f42d549fb8b7e27ea54fca9f1e3e14247934a9f8a2a142c7dd4a9b99ba09fc6944a718b6216fc5f24a5594aa08c2531c44914c51fa6a77824d0fd221749ff493188b224c42284a638f361cec54d4a5d879e0f745a8441f9ebe107c8fb82a32361296e12580cf02451f0ea1787c294b33e6c97484d125c128265048a5922f60ab47ce4a59855e0acc7a14a09a52a458c1588f88940b20142354a038092148c50449eba3ae12d626684b525b11c8e409872293c7071c2ee44afa5c24b5425792c8930b285ca7c496990263aca4b2c81312c75e7c3774913929202b42ee48a7a2d24af41588f8e8fe721ec4c247e3ace60c023d7c24d0232021c58789e2846f1c443c482368f1b07944ee4723a6ea1bba38fc25102451c0e54b8c1f0876309a367c42d183d1a7e20c8a9c8cab108421c8c308c8f103c09c83348bdf108421c8c1c8b2f03744b445038a0641e22bfc3932b3a0cd2296d54f10d513a62c781e90ba6181a0c2c33f0309137e22c8455095b0c7c52e44aba80232fa192c4b5099a4ab2180c965060241dc97c84b7262d0c06c7f84b50b2d026e274809b079e0f5c5ef409b81362d42174c04332b90b3e26093d48593472c8b282a5254902c615482af224d026e1f083dd177501be231822c80b70c844b14017a6de1c0a002c301000a285c058811d023e12b400b881328b61bbc3f386cf2faa01bc6468273279e011cb05809b02a21df402d8365082a0b24c4c8a9d019e503454f85ef0313062426884cb261d01be0588301002e204c37797d5023a01bc16780b10602047400b88130dde5f540378324845f065438f87c280df005c40986ef0d9e516c25680b1142e0014037822f13ba07944e6877a80df0ba400b88130dde1b3ca2d84ad0162047c50b800501360794255801710261bbc0588005023e12b4a2d86cf0136079403742e9800a0c0405884ad002e204ca2d86ef0d9a1b3cbea82e889571164195c77b06f65e7a174c1fb009229ac17485232e490ba63f3811f13ba009c20d84ab04ca060c531406f802e204c377815101620c04bea8a17000a224453589cd10261df433983ef0656195200bc017016204740378c8d14fd06269a684c52719005e058811d002e01bc1398301146a4f3c002811f0c6e0624164cc8d034f626416c97a48313011c12f805b0706069c3d7822f014e14b2037c0170162047c08b811d142e0c04002806f03120b240248195064a0294ad39581056a1904251943d0b0606a2164c06f0162047416482ce831301bc0ca80170162047c08b811d0602062406280cb056a1374b00847c831301bc058811d0602001444884df05d262e40c442e98162047416482e889bf01bc25680b1023a285c180827b2b4e11f6174832486470c8c7a8418993e26262037c017095a02c408f8117000a01bc0248189018a07944ee9399056a191c536418988fa02c42bf95950602001408b811f095a005c0c4811d09bd020e01680828aff005c180800508fa02c408b811f095a062408e94010afe1f4c0d6878d285a07d223ec0b10602001408b811f095a005c0c4811d101e516c37786cf045e27740f2847d289901be058811d00de29fa26fc4df287212b40138a770f1a)) (q (ReplayFast.packedGroup 6 0x5e7c385824107a22ef452f856887770ce41dd89ab176216c45d7874d2cda0c2a19cc3cf06720ef24e2c6b9190125a62199462924f12d4a73490d8f02161cc7446a78afa12d22d3d8a3121a271225ad3c326f2169c2d486852e990f5617581c8879f55dc23743bdaf3e50fc1de830b102612d4b3643bd877a0f541e7830b12d22f2219cd577067211be55c82ad055e3f1219cc00513aa0ce435385bf17862eec396855d2e7a2f1c49388b708dd0ce619c8d130d721cb468b43398b7e1cb419c49d5aaee0ef41ea83cf2f3e50fc5e48bdb14be16c41e783d5077a2bfc5e481c917b2110407a8183126228222b4cca7088215a24e0c6b90dcd1f3e2378c708ad331846518ca72efa1ae447f94b712561f3c2b443bb800a64541dd841d13562ec45d9855d29b22eaa1ddc9ab17622eac2d883bb08662ebc5d3981d0b024f0a4d5c3d10b7e32824bdc11504ea229a486c2690f471e8c26984c922d6323495247a39e823e4464684c71f15185ebc980810d263e422eac55f00fa3ef225ac6090e9a12d22b8c813061513e64f6916289d304d419944b5938216e44ea449da06e458c1709296882b32ccb80441193f62a52206ccc90ac62d0a109c213082903a60748c8d060b6554181c0670601084e20b82c312f503a6b0380e883932dcc18141138ef2185c3d140e981226414b998005023a046418280e907ea0fdc10987590306524c2d5952100ce0ba46428ca902264e940e4977528c2095417f84f10a9e103473087bf2a0610446fc8e31098e13346d4930e8823302c63a8b12881b15f48e8421381d20fdc1fa8091000a0c1409081192f965cccc8282131cc20de41b1840d19c6113422483010086009446b833e881b0244be59733081a0c04b0a8abd0c8612d2206c091000a0c1409081192f965cccc828043004a37ec172833f2a86101c62a421381d20fdc1fa8091000a0c1408c811d2e6610446429615157a539c17f8641288a0c7c10984fd0be61032208c09102425f2cb9999050602010c0128dfb05ca0cfc20885f72976177c3ee8b0303a11046048811d081b2fdc04f42f1a88a4e920c2c2dd212103a60c2874f2ee606141f480912cd60014182812102320474be59733320a0ee403a82f108b224c41108183074e0e8c17283410c0217ac02180e9274a1b74b2b82fe81d313e49fd80e9200a25c44c342f1830a0fa40488005060a048408c811d05e232142068183093a08b4643838b231e102ca0e440d85e2019c047803f190a0ba40488005060a06141f4966b0242046408e97cb2e660ee4b0a94e7157a190c17f9445096a2efc208840d121a08b40b38c5d18ea2c3225ad67f065d0bc60488005060a06141f4874f2cd6048408c811d2f965cccc828ce500861b5c0128dfb067e5cc417f840b2cc50616048812102325f2cb9983ef05e2180c0a884b5089217a40e881850e9a2922178c3ef0e6a0244002830502420464be584b506f20bc41749379190a163c17f8a6713550bc61f784b506f21cd4048966b000a0c140908119023a5f2cb9999052b2613a43a6991d0b4e5ef4110804305e215c42ea8a4b14ed13a60488005060a564c25a812102325f2c0c284e900861b5c6fd82ff151a101c31c8455149f1804b0644e98122046425a81212f960fbc1bc87352cd60474b9982f1160213a225ac3ef0e6a0244002830502420464be584b500ce0ba49bc8c85011e0bfc01f83930b1e583c20589ab949e061225ac0912cd60014182811d2b26027c5868d67200a18044d5843909693396ac98b0d162e401442084fe99c70544c0a8abd29ce5e24c894ad1a1162b449ac4ca9990a60540488005060a0464b9996fd2a5e19045819822934f414497745d58a4a17544d34c8787de0bfc1d38931162d3216c77990098ff1e6c52f4c75899a1304830918b05c24c72178c37907d2024400283050242046408e959d06024de4c9597332dfa56ac0488119023a0014b998c2305e263d2634d5b71991318e93e8347234d3176048800531fa2bbcb508c5c9887310c2544c61994215746514c5d9df62eec638929d19e515c62c786070ba615c2588d903098245324c9c4c7234d027e4c9809f1621022604491ee98b30d6cc2749b5936a45da2adc55b30a131560f9845489f71bbca2d84fa8a97152c6cb4b13a34e41fc170934c8a9716d46c7854b1afd027e171809e961b2c4c58682e105c645da571cae322ad314e334935e962f3fac58b4c238c82515c2434be598460c2a0b8c17119da308421e8d028f471e8c51d4b73800a0c12307cb2316ee16d45b945118746101411640e997ca03a2221c3670c1d10d609a8430839f213c0e7417182e235842218c3a82e310d40b845038a22140a56fd70715bd310ea14867e9873595c9d24c29b1de60a2613c005184753c4181429f84420a7a0f9c1f303d208b260fc551314113a62c784e90c0e15c62b8818490f7099443d41e583de07941164ae78c6e527209ac13515cd30765d383bb17552e8e20281e908a52d3e5a78ba2977b0f5486a46a38d462ef41ed8cec865f163c7f685cf2d6104e6c13870100df04e409a806f065d306e5a88695322d302e6ce8caf0d1e32c2604c3d5079e0ef45e44adfa30a372c7f9477d901a1df2353cadf19e11a8e1ea83cf17ad153e35186a68a9b15342a74bfb995e15746564bf5b0662fd42a28bfe97f3) (q (ReplayFast.packedGroup 6 0x5763c88b42809b0064a9681c9003206b4026878107123d5c179943f2f3e581ca1b815d06165efc3e9936b179a106c4068455153a28220aec1c9003206b4026878107123d5c179943f2f3e581c0028813179a2ff414a406d82be113c0ae8a42809b00640d68ac703920c6c17d82f3001e581c00c81ad286e11f40268295086201b418592b1142e50bcc9084df0d3e2822036c019035a11f402681cd063607240079607286e10c40ac806c88631fa451980c70c6e124a036d379009a072417d82f305f20c2c5fe8cf5053a006c3218685285e6484a2c806d02be16344c894a50862104a23ec01908fa05dca2681c906360bec17982f92c0e06b414a8299014e289223ec31b26f200640d6815f002e4a6a18dc019035a2b1c7ab42d782be005a120c6dd27460404c894207ab26072200cc9690031033646e84a32daa1a0c1da40c3818602fc59340198032323410383bc8033006410380cd156a2d7c1f0855d1365033610380cd075611ba066c241040e0064c6c82d7077a012408b9607066e2d7c0e4894305d623743e280c106361aecc4580c70a3e03344148025274a1f743f2861500e511be237847d05aa624223ecf752486134491d446faabe469218dd3591f8e47e48d988e52c8a2c9216bc0190615094e36e855680330904afc8018822b32b42af8b3a8033081c1208019191a045412983ab05ae0dac18d8a7326f10ef6c0d83bd1f8a130c7d343bd89a2131498b4253822a00641038241191a094c513925911b20b8cc4c836b12860ec42d283ae84a73e3c40e92bc822b00646468005040e581c120811524b2094ca7341158032090410393cf022a0ef46468a1708de0dac55c446f834e29fa1ded3cf0c72011c00287b1014a4ec4166854312850b5e1de846f248a0b5c975446f85c60b6c90b43bda03e423416c904e8033081c1de83ab0032540a0e6c46f114d00661de83ab03920be40028207048200641df89432b0a0a4c369960729e24cac40794e7141a07340c18a66882346949a482d524750efe1df8afd05be0b5490b43bf877e46ca1dec207048210440e498d91286237420f86d326560ef417f847d0fba0ed41d896d5063e0bc223ec0051366516c4b94411840e0724208804908f9155e08082fe88fb1b4c50b98d912864cac1de8829014a0bfa208c207083e0014c6c83e13036157c5908b4307be2ce21dec8dd0452504c3ab83b4840f081c64689690482628c5fb8411077a0f741ed894327b25e9c1b58bd33039094e3d893cf008e18dc23e829d0b2a07c4129447d80262ff430080d6877b27b410343ad8b1e1684c2f4207840e25a45fb420792d2081c1d683bd1ad60bcc14a98a2877b081c4b483ad31460a5c14ac3bd156d081e4b48295075a12d42c1820712d20a541d684b50092581c00287b1048211f46b582930b2a56142c0839488fb090410380050b020e541c8960f088e148c06c42958aae581c10380050f62090414a80450c2e35ac149859503d6094a14ac2410aae0eac25a9607040e185c6b5875903060be423e83950ce6079414a827b150111f612081cd08f9185e2ab93791f5d155e4b483ad9eae628a1d5c2f303910e369d281c886e701ec5bb4207871a090439a820706e60e344bd8f570d4e0eac1204207840e09041c6873512850eae39a8bf6871b0e341d58241071e1e3418f8781040e185c4bd8b5f075a2754300988b0d76155c962871d17a653645ef49d5871a0eac1208395191a1e341c7831f153a60721d6c7810c0617fc5cf988b0d76155c684890312425cf21c6c78d0f0209041c6837107590c8e5b58322871b1e041d5897b14121e34120838d063e081c4ea8161186d27563b2876913a91e363c08943040d0a5e179829687570eac1038781128623745fb43ab8f02081c12083ab06d6250c1d6d3d917ed0eae10387812c0e09044a1830b03920bec17c829315b2047cc0c8a0d07220eb41d5831f0f1a292422a4a0d84c20db4022812d27b228340124ad9840e25ec1c583bc95730ec44a1406d808a01b4b9581f494bf072418580f505fd081e4f6897b1eae0e2c52f8587040d297e4bd8ab91eae0e2c103c9ab14be081a55cc78112f63d5c5fb857b09692a565f586b917dd299e0f28a808d0314cc9d28680893b2b6424e8adb22d9297e26498809497048c1854a11826a0cd24fdc1d1004d185e4b483e10c2e27b613387a28c2f25a44bd8f571356185c5ff8c010d2245ac16a838b241d185e4bd89690c2d0dce1b98bf693ab46e41568fca93574b0c7c982b122d91c7650890e48e2f1c74315871692f7628c4b4d5f90481058e4598921138105560b1815491b74ad47c682b122cd1e0e1ad92908c13550446d88fd041623c4a554233822e08ca243d43f2f3e1e0c304874b10d25d341628486921b0b140e44897977a30723e7c33b06aa4a222eac0a50b4f0bdcc024569a4164adc16a9166879f4ae41a49166879330241e48bbb07862ee21e4c3db079233821dfd14505b245e21dec89700bd0eee07a81c88483090404d82412f9209041dd809b12f50eee120809b0b4d0906120878086731574a6c4241921a5e7ca1f83390482645463d83bb10261824af643bb98fa1574bbd8909116e1f3c6408a5f2bd909064868339077609045d8896917550906a1f979f07a20efc6508241000a204c30485d5166d09061e88ca1287e) (ReplayFast.packedGroup 6 0xb4c384427887e17bc2138c2e888310cc21384411a89278671b97da8aff56a42bf46cf9872094a27cd71f16910d762f786cf19cd0bf617e97b486a337440a18d78869f0d74512834f13c2427a1a7c351069e42b21aec4f9161e45bc1ae909c8e571f7439547838f0645841a8835522ed1d96c25876530991e0e8b0878322cd1d963b28769269d289e12297b8944b0d4c1a6835521ed288653d930c87970f741e58b56941b04d41964423b0ba2cac5b18423166527b64f68a58941330145d0843d17b927ee6e3843d18b527c68d282dd20f927b626684cf1f391b669d085350db212a24eac065329d26d611185970a691a069bc868093671334b5a40ffa74a224407f43f387e64f0c5fb49ab88ca57aa4c9c1d720fd14f62a9853d0aaa2e024c6c2230a722bc24bdc0fb0a712586aae85bd0b7e2fb249cc02501f629ba43fc7b12c7e21fa497c96111b324bc26184c51f95229e87c910d09963cd236dd5411b9101ce039802486870d0c87692e7069649722a6c02f00723caa1a2cccb194e334449c8bb681ff14d429980ff316d0d0e1a190d106ba49fa1a1c343068a44422a0c54d0db6150210dc223043607f21dec3bd11b2229c26384d31f49229e46c930d09923efa18ec3a3074a229c18e822c92d310f46eb42a39f960a8c8ff42a585620a947b24965a2f6258e8bc876122fd24be7d684d1263d1cce3998c1b13224d1a2adc49f292515062ad8b7f0a822e4207dc0fb125d25869a7931109963f0a399c6a71b461cca4a7cbf7083d23be4a783f091cb1cac2d547338e6660aa46cc4cf098213347d448d392362632283d3050a0e418223dc47508f64c22453c22d081e13a240ec2e5076d1fa6780801e8f8b23bcbbf47c3ab66333a101c20301022b223d1d94d27860fc22ecc13b0bb11e467a991b9055644d23c6c99314a11d5e2c7920d039d1cce5e8982c8e571f943f587ef14a901be03783308e3f564c9bc82528e3b0f9c07446a7936a31648d5835d21491a7e0ac94528d0b31bc603842318e1168e40787c2894b168c2524683acaa1f5a32ac65530ea30ea30ccc0d017a2ce230bc4310abe32b22d1cacb07ba0f0c61645959886004c00a89fa8b1b2ddc05d8c4a8aaf155c6bb84451879155e21d843918bd150e4078c268a7f36642db8d8c89bf1afc38d4073856a01ca25ad51919391186577855f08c112ce05487328957034406482b48947186467a4487944e121c79284c71e35121e26484d320c111f64098c2683b71ff40ed94248187030c60780bb167511be0fb951088c32ca45a58b2c886315542a88b4087830f04653843319010f26510843b16de10845b143c1888210ec63843ad8b1e168c1d6431b817a304216bd2db052b0f2444b95ec840725845518be108462f520c9c81717c9006600c8193102a080ca5d830a8407064c00c881512c507d6b35830a835f290c22841a7b042410a0c9c1930032072407e831b0615064e0c9801903920bac06081a7286e06b416b949b0fb620440fa41a7832600640e480fd061652ec2fa87db2ea207ec22a81a706d6011c2f9972501b6029420d41a7832600640e480fd061607eca5d87db0bea045c128960707825ff40d388d308c207d20d3c1930032072407e830b03f60f04bfe85f508aa5d44a5d87df022e069c9db95d90c6e2a040f0829d05fd069e00c81c901fa63a45af988b0d7629fa0c9c1930032093c14a81a714960064bdd8192834f065400c8193039250dc0d7824f052a08b40d696eb05ae0114541846f04064ebcb6a87df05fe10c40d384b288df5eec18543cf83920c6e07a871e819b54bc0664193803217dc00c831b04a24ebc3ed87dd0bea00141e083cf0136250c5af988b2ffe1aec54e92eb25de3e7c1598192879f0f3c51598d931d21e8c64682df13550f3e4f88415252d0f062f98018877f04d419841938ed2064c5da431b80320c2c10ec1c901fb205ca78406da1763f5416d90f4809b0f3c9284019803254b4036979f0f02006414a81ad01fa51340e48d93009a0e1c2278459101a1cac243404d80da5e7c00c80fd035a1e04bdf936b0fa650fc10e81af009a50dc20b831b14be2f349bc880d159228a218dc0fd00320a54126806d2f3e07246c982d7024503f610e830a80db006410e830b049a06b407e9695009a01b4255846e80db072400c821d061609340d680fd052a01b207ec21d00320a5418d80fd061663bca268a5f02ee4de429c40fd86360874026801906161f4ca26824d02f203f425583bf191a496207ec0fd1852297a18dc195043a006414a82d731a60c2a16bc295035a0a64052824d1505087600c81ad02b20b5c18d86d100320a541e081c905fe00640d6969506361b4423e821d29ce4de425a93d90eb2137c0af853f28390f0616b847d003206b45638b1685af0c6ccb180190636072417981ad05ae1b44c908a9085af00644c2847d003206b456382d68637259400c81ad02b200640d68ac7078211f4026800506350f060e482f308fa00140268019035a285c5f294f9101e27c41e08c8d2d2a62621e0ca91161a12740af83c085af0b5c24e447d803206b40ac8005003206b467a80a7052a0a640269437285e07245f286d3101e0bfc0fa8419159223b4514421daa06017c25e8526835f087411581ae863725cca83429984c601140529609056a0a6214ac21b2951)))) (q (q (ReplayFast.packedGroup 6 0xa742c7401182ea021c0ce824d00220f9c2328119039208b431e81c6802305d40ce81a3001e0cb4202837b0b1e09e4303845508c6004213cc37b02a21efc3dd82792c0e0674007824d000a04640e48a5f161608b46c98acc880b05d4007845907e25dccbd58300865b05d40438085033a068c1dc800f151e0dec2c785ff0bce09a62b289130fe5072e33396ba836306c480241c7889e101c0e381cb080a2a9caa1422b884e0d72007c00f065a54b41158671149e0cb2115c32d02b2003c115811d035908ae126800f065a54b40ac8087010a207c2c381ab0c0217dc0b981772c1a18dc31d863f139208ac223979c845709340d5822b045202140028268865b1a1408e8685065a013c294800f0b0e057c1c8960d0c7618dc002824d123a06aca2b8173066a07840e48a5f0e3e1f7ca5d98f48a531a1408c832d2c1a18fc31d804f010e02140078587049a581c3c08af3003614a42fa93af08b216243ed834f03562d44110817714460cc436f4529801e09343428085010e0cb4b06863f15e618ec31b804f000a161c2c4826980361e040d5822102f205dc536833104d21b645cc89b30eb50cb6342848d065a021c13b432d800a1a140438085001e161c12685f30b1214742ff81ab045205e436c832d072a14a41c897530e090cb60bb817902e61e041348265065a1c14201834f135227c2134c7810f3a32fc4c88269138e5ad4ade87692bc91e763c0879d183626a49a3479d8f0226ecade991f0f9e5d3a3adcc1b08cd1c9eb3996fd0eaa50f2342c00f0031191e21d843918c906a62018a3f2f59003e0d48087010a0674007864710f61c9a323c1a9010e09340078159033a1804b06863f038215ec09f85d10827581c11643d587aa03020d4c00f0826056412681a90f3a23d40e441e5ac0e0792209c881001f162400743bf9a6e0eee2a38d2c86a31a3c7804327864e09520bac24d02470eec09140c78d2a1a4c1a8401d828631a2007c01d0b0e003c323875b191a09340ca80491296029406381a902ea53eca1c89492baa3be424986370c7653bc25483bf039e104c46a868514511d6e646824d032a01244a580a5018e06a4a7d9439072609344a493b702e6001431b863b29de0cd453984188e670b8c7fc4713813e269c3b0896325e60b8482a46df839e105c1ae4579962e0a5c5584467959e624a00ec005003a093400781a92872119c3238049171e1b7c063857905691b7e00293b70c6e53bc52f4647801e2bb2233c24d04c62bb402480a51295114e854942122b90ca6138988718a508be8d3934d05aa48f200ec24d001e06a40ba94fb2872252477c8587000a0fc422c844f101a1e6c49a81c905d60304bcb961314be290c162849110d1003e646800f033a161c00e83e7072608bcb06863b010e021412681190392581c2338647086908be2c38393032a0674126852302320724b038467026a17740558b16803b003c0ca80050af6021c0428587049a1e8c00e85f50bfe583431b86390c7612a411783f1023225244da89e3200a1cca117cb85045d00762c38005135615ec3d1800f032a093400e83f1023a04644a489e30852114cb06863b0651114e2c380050be620640e4809f162e264417b9697039d0ca627481cf1836269a00ec587135615ec3d1800f032a06741f59797003a0464328966b0c0d00760ca80050b0e093428e85f30a462af42958119045a278c50681cf1352236c2148a7b134d003e72e857b010e02140ce824d001e50f4cb387dd0fca1fbc52289a5003a583431c863f0b2e1c4a00ec51d0e25003e19483e707da003c3df81510f7617fcb0686370c76581c3ad400f8772107419483ed07ce003c95787ae801f001431f800f2c1a286c4dc89ff0be65b5c00e8adc865315ec3d180850b0e061c002832913ea0fac36f8a1f08a61e942fa85ff131658344c8863709522aa250fc24d0232278c4a449f5810e02142c3824d000a0fc44d59797170a11643df8935089e04640e48a4314bd1b7e00789b313e90ca6043819d049a001450f8465074a0ca42ff8a492c1a18ecbaf8467134a1b7a194c265049a114c5d183290ba2252250fc19d300e161c12689ab131d282eb088a809227003c4dc89ff141623cc50f457984c2297a14ec577026f021c042824d0232072409b822d0bba15e40558643053a1fc23f9c7f30e4f119c0e44575810e09342ba85d10bba4e6448981cb283a1c9c9d28ac29317262c60d935b222a46c4b4e9284802300442bb4a8184ca15dcb3d49558156297a109c195042607222bbc24d0aee25542ee49b3931626ccb604a7b89764b524f1c1cb13c52396a1e996714f6239253fc177035129ee3aa96fd00ce13c43894a738fce297a537c2d52049299e210843b192d29565b28efb16ed2946574987891ab62e446a82d91eb129367d58fa30a1a3c6a0bec01b0aea05f2381cbcb0e05292e21d8aac946710eca9d450b9f32075c790447788ea11dc97a45038a06142a515c24329aa04224f8c7650f062d422e3c5c702a5236e4f892e08a0f0aa48d345038a06141a156c8db055a3efc1578f4a855b0acc15691a693a70bfc4e987f08e571cacbe7487fac3221fa352c7ff32710bf635282fc93bf09944ef428786960a1a45cc60d1171244e1268912939709944e542a786960a9a117c80d045d2896c6898ce8bdf0ee4526443f964a) (ReplayFast.packedGroup 6 0x232354c06501191a8e35186a9243e48e426192348d471a8c7b846a9801e48e491a82e9096e48aa351d237099e48d2350c71d28ad1a26946927f099a4a22119c23313c11a163a7877c829f003c0a78e3687670fa41d9408d811a003c047465993ce519a08cc1190fc1194601e972b12da248c30946478fba23ba31fcc8f0286324a27cc4f91ab518463ee86108c7b0fdcbc583f48c4f090c084461d80fa2cea204c40905fa08c218ec24526f901be18e806e820f00e433381068c0f0104c09424d89ba09322eec5bf104d17666df80188ba7003c18545d18dea049c51645c787b611c22cbc16b0b7263322cac3b9059516161ef87e88aef08f403e85c3100a0f7cc99992c88ff039ca24847f106115d603a80188a6f14dc40396be8a6f331c4008cc88a5f459456b90388a531a8c64c8bad07a231ca16bc2d7013512d67e88fe105aa3f321e2c00f01d10eee007800517ea359c1e289bd001e00145fa83c5077661ba257c7ff0f651196330888b111a506c48c863512521b04344871488874e0c08642cb8122006207cc263056a0b3416580f90df510d61a596f8802b003400a808c820701840814429896a320a213c3ab083d0a9e6518efb198d054e0a99321260e43fc936922908f21a841fd82a68467003c119409381263e0c93e84cb24cd10163ea974286bb31342ae8c4a86af44349a7835f234d0c9e1258326865b191c6be844518810c9ea7281fc85e33d3c0c790a88557024c933429da63a1344987428f88ce134c02f4279801e0014523800f000a2a52134c49100a1093627483b6845b075c83142138cf60a3a0d7c1af0391073e8d886e32365071e252895683832a7c5264137a5c647541558f9881bb307c5fd40c798fa154c639401d969e031c00e40c1956e119c15482af0c3902ae178871e810f09840388024810b0b8c7a140118156102cb3084e8801f030408e80c1010a09340088159010e03743fa800f023206ac09b825f038104de00280110c0217dc0e38263026d071e00880dd02b209340d580c10232021404387f5001e070615a8177039e072206ec0c1033a004412681192c0e08b40e480dd03810046008811d018105d66e6815382a64c7c330931c82a7196432d932082271e7c19340f3952e1c0a078c5212749030600783bc8127024c7c284c31efd024e26884c524d5004600880c1032a024c11480f101e6054c08c947c81270304008824d0fa605d40438195012611945798949015605dc0d5815f27162c5a049c175010e00443e980c1001e0934089943b1b7e09dc0af838f0b1e18ec0d58bc52c2205e404984350391044e0ba80110fa603040ca824d000a084c089817912b206ac2c2943d0fd61fbc2e38a5e822705d404380110fa603040ca800f049a581c0e48af3038e09a40af8113035509a600887d302ea0724126808701820654b038af3038e003c0028b0d162e127405780170a4a59ac802421382ea00443e980c1049a084c0bc81ab032a581c134421380220304b8780110fa605d406081952c0e084c134c5c7162d084e0ba80110fa60724126808701820654b038af3038e59cc0078b0b000a06ac3ab858f0126088490682130dbe09a4b3589a9095d09a600b82690456492a134cc1b06ba4a52089d6d5060103060ba80850226003c12681192c0e07244a49399045a0bac0b980c10bba073e3f181c78db202bc38f41b1800a06c20bac011003105c61ab962a82770a848f14137af8e541a089c0110226088412695e88227539422781c913c6037617580c0802305d40ce8011049a581c4c7401182e205d40d1800f0022533c2c7856504be021c04283b913c6037409d85d90bba02ac09b85f30bea50ec1f6800529764fec3ef8c0b162a14dc089923d269a0b64971413782ea004412f81a3001e533c2c789e30bb208940e381370a4a174a09bc3e7299e06740d1815104be04da0e3c175287600420b8c1752e8a0042089cc570a8e36046aa88f31b1100460088113038e05c41f5824d02ea17d41f39629032a17cc0438085001e04644a493af13c6165c2be87df08524e843938a2e82e3071c1f383eb08ca00440898195000a05d42fa85f3033a068c007858f0aea2a040e78b51183637e40b88712838f581c13481750022044c0e3872906d2003c002824d0be65dd41f68195010e06740d1811903921944116852f13c615f413c838b162d09e600289d30d9e28746058655134d09a6008966b07e1044e0ba85f5010e02140ce81a30772003c22c837b0b1e177c1344011802206540ba819d0346044c1f583e704f20f9c1f5846502ea0674007824d000a04640e4822d0ca2278c2be87a3053a206430396290b2a1494ac99802853b119431387bd0f7208c4c0a830084f311940ca800f000a163c2ba8a81039e306c4c892e921160b748d84113ac0e044c0ba8011038e065400283ed0e76206439e872902ea021c042819d001e093408c81c9045a194429789e30afa181c47285950a4a5114611898c838f0654043819d0346003c12683930b1e110c5e28335141658442e889e32731044eb03827902ea00440e383f1032a06741268119039208b432886d713c6044c3548c2284f305d400883f1032a06740d189ab2f2e04de007858f0aee09340028119026e2c2c11693d312aa17720e3c3f1032a06740d1800f2ee61cb43f587ef0e9a)) (q (ReplayFast.packedGroup 6 0x140406b804f233d035e28780490a0a140416a82df2e325c1490940d590ca246c433803706be1bcc1ba9626811f0474282850f0b12442499f808f1f72063c2808278811f1414287850101aa001400780d70a56162488485f5267e023cb288bf281af161c02481512eaa58140fd919f01b6029416a86a281ab143c2c3850101aa5c64baa40d580921404c9080d50bfa035a06ac0490a020354ca885f50a8108b6116851314e908b6116907e8257088c095417d801a05f214cc00f0531062633881888237581c08d406980d2300a1ddc47908ed011602280d3076307acb03875e8467581c1194389848e186c5cf800f144d0ba6b0384a28537041430b419790fa0bb20c0c00f01d20e240cb808f001e0474b03829b2e66001480281810e9a1e04b9b84a70c8213fa14dc11d032e023c1c48005200a04643a6800f2e660ba42d7829b094e19042eb42e98afa1e020cbc389032e0334a49419780ea047400295bd001e2fd46b38943298208fc23888b1109221cc1dd8169032e5e4cc518691034e099c15c408f8712010c007808f07120ec400782e90b590eee4de83be87630e243aa96fd0086003c2bd85a9011f06040474389800a359c00283b1001e2fd42dc840907b60f441ef83bb135256f453083890876518c002964f198d102600283b1001e2fd403a8d67047e16e4a7688491162522403a8005001e2fd41d88d67047e16e4a7688491162007c03a8005001e2fd41d88d67047e16e4a7688491162211c474816b1b621f1cb8d43b19b4a370a1c4c9ad1b7215746da43839e6e130c7994371805a00dc79a413b8276462a1b6c36d234e19748c2436d8cbe19ac986434f8846157c61943418abe57bc374433187220784b0742fda2320bf488084c722390bf617e8f3b00864474046911100ce0cc206bc0d732a2150217ec2fd2239022e05387b1007a21fc04582b513f90cc625b910685fb134488842c186761a22116c50d2671022e045961b00c2018c4fe4225936e15242af8d0484435e9ca7383b084230844139837106fa0e0c1c4899f28d20062108c16104e5076e18581c90da60bfa0a5c039029650c49ee4167ac762a1c0fe40a9888202a467b842119d502a6217843b19cd01be12481593252003c3d8806f03561e04a1f82290152174cb36874b121a221a054c1c32b2e059a037c1c300de067437d81db01522e140d7841a8153076c0ac806f033a1bec0e184630eee1de41088a310152106c3f399610ba502a60548408842301bc00782490386118c01e861283b7003c3d881db0c9218ec3808a791026174a0edc06f001e09240ac992907da005419841af85ea0722037c15929f60fb41248463001e076cbcb81af0ae201ba0edc159049264a45ba817310ba06be225815916ea05cc5c394fb07da070c124800f0f62174c40981db170a1dec20d84170e961d2457281c9035e0b14248825483b7003c3d8881308c61cc43908777092e50bc11841bb801e1ec41a087b482df14cc17e853482cf04e420d414784921484ace413185520abc89440b181620b22095c221044a28da087c00f07ed042e1b68130820f199c38d40c7845a43fa037c4f700dd02de1a78b5080f30daca1d405d8e0a01743018c8080bb31cc0638249001e2cd42aa8159048a187c48088eb00ba01e45a888fd11e2041c63b8743058202da083cc730492003c59a81590ffa1c4caea4079b25231b43a3870318ed01760e981870df2051c421892d107a31cc0078b350aaa031c122861f11fe24ac0ac8565025202dc02e8b51329a31dc2b3860319021ff43c4856f0e161c642c7865727ea4edcb06841d2ab501760638c73001e2cd42aa86f9016e04a40e98187028e20f446f82450c3e240449b81590492200c02e856d0de61bda02ec0c718e6003c59a86f9016e27dc4f9807900b902de2f58c7880f305bc104820f100604a40e98187028e210c496883d0aaa091430f8903106e23f44788901126e01e4244881b016e138c08594e30996041c3b540798b36059c3a188030c3e240449b88c509aa135c346807504224764095869e80bb1d0c40186f90252074c0c38147107e227441e8c73001e2cd42aa80c7048a187c481883711fe233c480893711d6242430589f713e6167c24d81db0be231e40dd80bf270a1464087807900b9076e0e981870df2051c41e88df09324ef40ed4499990231cc0078b350aaa031c122861f120223ac3a1859f0932126c40186f90252074c0c38147107e227441e88ff119e24dc484860b13ee27cc2b381bb03b61c3c48584e10d5e145a0ddc4890962206c3b980e103762b0442c42118c3e240447588fd11e20b042b38789118a0824108859b1da622e426a84e10cee242a389c07527091be60ac8c73001e2cd42aa80c722151bde37b85670ede31dc1dc87f483b7074c0c38147107a04a463980c7001e2cd41228c810ade1be40ed456f91be15bc3c481db8d7e076a063c0c716a216f4382c5f718f5031e63980c7000a2cd42aa85f718f616fc2d88ba518ee09240ac87038fea31c4304c3b912ad031e3018c8118fa031c2fb8c7b0b7e16c45d28c77001e09240ac874d02f2653459a95d52af6159412280750c1231e21eec80507ba592a2e3c081047e2024349990d0b8d07b618096fd077904c60988265001e25440f68ef48dbf006c00582c30fe11b6603286d78086) (q (ReplayFast.packedGroup 6 0x43b426690f083ab07540eb917f05c24bca0ebc2dd05c646ea0eacffd212a0b7c82a41cb8f1222bc49586b9095d05d634a83dc82a7000c1394151824e05120a5c81329e1041e03f80811645025e002800f176501b601c84750dea049c28a806d12a625f40a587a90f4e22ec45f823503aa506c48d8785086a57cc0b4953d0e8a229445488a3113208543ec839f012e1a6c14340c78b9e595a001c003082e013c1de402b831e00ac0a84003882e0dfc0838003018e32347d640c786fe000c0838377018e4c4497393512c6a0b8c84140c789a2041c001837f191a4c7a001cc8d08ee000c0e5802b02ea054c32d8107018e0d9419b87ab03ae174493341d7839613440a941cb82ea054c32d8107082e000c1bb8365191a3e547d28f7f0f561b8c0e58917283610d41fc83fb2f4a5bec20b810702a6196c0ba8c8d06ee3e543d58fa50dc60d940e589171efe1bd412e80b30a4212247d1867b08f2382a0e5c5010d820b8c34e8f1b0a423e8a0bacc8d02a6041c20b930f09a23eaa0a9c10702a6323498e4153820e105c0a98c8d1f51054e001802b0cc2031c1bb8365066e054c971927d0f5617420a9c0030056198408380c706ee0d9419b81530ba21eac64692ce82a7133c9424107818e140420b800306ca041c9e388c3108a241c0eb83650006041c0638501278e230c4228907082e054c7c384c9250d054e0a98003020e14049e388bd123222fc48d837f1b9a0cdc3d5871b0e2e18cc34782e682a7000c08380c70a024f1c4618845120e105c1bb83651efa132492f410786fe121420b892e818f105c1bf8c8d125e072c1dc833706fa0dfc1b283770006105c64680c702a602cc0ba8501020e075e7c284c524f9041e9e388bf1236230c42288bb2836049c37a8785086a108caf9897d020e3e743fc8235031e5c2cb26937083970cdc1bf836506ee000c20b8c8d018e14040eb84c31f323f0c7c18fc10f564f1c37a81ca83af323426580c682a7054c26184cb0a15054ea3684c513264b8a063c41706fe24bc20b83650556075c23b837f06ca0df414e83bb263a031c8f2852111da4bf433c83ab02a50eee0eb8477053a0eec8f182d90756489a1ddc4770f56000c12e86f50a020cdc1dd862d0c62118a1ddc1d708ee000c12e86f5053a12241bb83bb09a211021ddc47706fe05d42908003024e0cdc245842d08f20eec47691dc89171a749cb83ab23b912261bf81750a02105c7d28fab1f523c6c7ad85210dc61eac4768fa31f420eec34e867909110a7637a825d06fe05d42808417053a3e947d58fa91e36148437187ab0cf63e8c23c869d0913242c48b86c0853b0a74001837f02ea0ddc19b87ab0912418416c9227014a4f3c31c82cd07f24aea244c6f5024e19ec26884410a424bfc23c869d085b10b42b94477882e0ddcc4c41d7882e000c1bb81d73131118e232842d0869112e05581c88883416c0eb92c88847199c09386f510d90c0e0208c8d0606023220bc041191a0f640028409b0260c021ecc3c506150efe07481a5275d0e0e453989d114e13441c14003991a000c1be91172236131c87f406d8cc21c6ca4a8952805f019c046400386fa0ddc00190f306fa0ddc0018e2300da00bc79893eb0c720f641df963a87b30df40018377191a43a47ea895306fa000c1bb833706fe0bf403683652196097437a83ab216219ec64690e908ea198445d88bf1216246c3588106805f323426590e8800701b41bf837d05fa19841b2833705c61eac64696070756000c8598fd7219a28d49e786f505d643f431c963b077e3ccc59293db10dd000e036960705c60dfc1be82fd06ca000c37a802e800701b4b03837d05c60d94001802f9fa64f3c86b86392c760efc2658f2e8007000c265837f06fa0bf419b8003005e01b43d5866107b24f3c31c963b07f21c6c494892d28362304768976b22264fc488443d986fa0b8c00184c91fb9000e171806d0006581c1be8f371fbe047432c93cf077e5a2a001c06d07560dfc1be82fd0f560b8c19b83d91e1e3f3c020867b0006004c046400384ba11d4330871b125224b44858ee511821acc001848a87b301b4b03837d279e029431c82cd077e130c79a43bf946a0bd408e97eb038627940f886fc80db0df41bb8c8d077e01b416c90e9098643b2036c37d06ee01b49e78637077e32341bf82fd0cc20d9419b8e1d217642e485e87ab04ba1bd423a83d91e5a047432c86a1215e19ec20490c10d3a18d448d8106881314849ca43d986fa0ddc64690bd09960efa036c06d05b20b8c7e843bfa1e60b64862437185be42a21afc33f32a90a1657d91a884f30dc4852802b1e95021678880851ea1095ec0a83b6845b35240558cd681af148cb8c408f8a02023c0278ff8811f0f6420485891fbe099c047850101b61714b2b846681ab1994116408f811e11e434e85090a1a035c12b82670cca0efc83086bf08ce16242bd858721163f7c8429093006e036c09486f301aa09e41af84e30e36270c83689291c9e206c4858285201910262c3909287b315ec84243bf811e1424282930d011e141402480d704ce140416f8b6725c60dd6052882484f3164c1af866502521bcc2b6822d91be1afc1ec4151824e1bd4b4d40d7811e1414284930d011e14148d38501009d023e99c822d011e035a06dc35f0cc21bcc9de88df1252137a06bc5050a1e) (ReplayFast.packedGroup 6 0x7c61aa82c082bb05741e581f0878f299cb7f43c39c6e4ec43f8435d88be116c22e8d1c860f0c1c0ad41f196862db41e18b5c82f7437c87184cd21c10036201963b014a2a2c32481f106665d7c24d800d02f611dc4ae431184fe251c3ea839e85df00142ca42958d0a0a52137c1e701960314172847683eb06d415e82ee82d705ac11e807d08fd007e0fa835d003e0014597826f173a08f41888c470b76303c03d94ed109222c4b248c3a84df007c0fa826f181e0c446238743000a2cbc0ba8c3a84df007c1888c4703ea16cc237401f8622311c0fa8c4d003e16cc62585f518a230ec2ef83eb0f12312200fc1f50eba303c5a68c4d06ba0c4462387430cfa24fc45b8c3b06ba191400f826f165d0d7661d896b03e90c460fa8c3b06220f7c1e98b9c862307d41888c4b0b7a30ecaa6895b06ba0014597431183ea30ec40283c718561d640c1875d06222e742e1823f07be11c445888ad109221cc45083cd000a205c597807d0aee55e42a48209188a1b441188787181e1a5415b827d231e2c0c1868c310caa0ff21e6c31103ea31343478c3b173a0f7c1e38c2b0eb2060c3ae8c0f0102171c13e88dd14d22c0c07486551f390f1e0fa83cd173a003c59783c7181e059423743c7879a2e740078b2f03ea1d14626868f0ac230ec18883c72e1a312a1e6c1f50e8a170c1e683db189a1a3c33e893f116e007c61d43db83ea0f6c4028c3a87b707d40028b2f0fa21a54607426f801e2e720fac26f03ea186c1ae8c3b090210cc5ce81f502860f6c607448183ea10cc2df8b9c8867174c137c1f5000a2cbc61d826f08660ee44ad443383ea30ec1378005165e157c9e8841d189e10ec2198c510e5e3082137cc3b090207d462785bf0b622e741378c46890330ec0028b2f03ea0ee42af895f09022e720facc4f189605345ce81f5000a2cbc03e85f518a212f4622854901ce303c61d87ff07b664b225ec81528b511fe2a4847e83eb313c0fa8c4a87d70fac5ce800f165e090c256c6b914650fae11f83df0d72292a1e9c3b9001e2cbc1378c4f06220f1c1e98c4b185630842af85bd0eb212b432a93d084df1d34b36826e86235eec2e9426f989a05340078b2f13a20c441dc83ed07d619146078c2104de30aa188cc4b0992242445b800f165e146c24a84bd188a273c3a6880932221954272880d0f360c444a644e584861a9462844c9801e2cbca0b8c4a897b158c121880901ce1b14b6c4481af76255c625446faf76312a220cc730d7631f21d8c4432a690d06401834086b728e483684bd1e490d267938f1105be3c62077c36301dd0b66030853a808b519c031942b00c20112163c9670a7d097eac38772842b00b4c44413581f2110400d81f102690846052958283bf003c1b481de841b35b42de8d6e83e30bd4163413d823a006207cc2f72fd9000600084ea80db000403640db8002215a06ac00110b5031e0008214814f092425980f880c7018ca15409588760fea000c6230a0e1e542c38000806b018c03083b0800300d4361864f0c4a00043ca80490a46029c325856b11c2237c46689290b1202549f087b706ea07ec37284ed2dc21932053c0010af61e52000c6250c9e198401a86c30c1a08343e5813d0d9600ec000864b014e4f7445d88cb09ca0b7c32687b70a42173c0fd8c492ad61412053c0010c961404284864d018e0b543724001807618342b594ad0002140406d80d50c9a02541a4835b014e11bc24087b7001e268209ec13d0ea61324311413d806a1b0c023825f0c4a193c10880950a16192c28781d303e2079c0fd833f0f6e1eac4c08481027a009405282d90dc9143e023850f278e22ec46584e5227a1932287c5010a12193408e887e8a1700e4023860d0ad652b446f80010a0224a432693e1014e20943db4211806a1b0c08e8210806b18943278623006a1e54283c4c70e7d00d601a857b0c9500d601a879505c232343654035806a1454a5644e58a121392282c60d1ab2182c2ef8d5a89ef02c4260990689d3137424d44e38ec6553c425439d848662ca189c03d03ce268a188c6d5046109be459892111622264439807f0ac21a4c40486e7325a1bac15c82b70cca083c07087d50d3609bc1ce831106260a020bac24302e9138625a82db05c24262194c86b06510b2688b8fdd05c2429a09dc4e1239902c616480b10275138627082a1055e47b2270c5072259137e26f82a1055e47f226bc4d705420abc80644dfa36e0aa489944d79ff20aa47f1435fac0e0d7a26ad60713c91316b038a108377581c0dd408bac0e022a259d60709650466b038118849b581c12644afac0e1442008d6070021128eb0389fc8937581c2744135ac0e04d20f9d60703e51266b03854e892f581c51b4491ac0e2a62245d60714911226b038a5688f3581c51d4477ac0e2772013d607004d11d6b03867e88c7581c3174441ac0e18a221ad6070c2910b6b0393988847581c27b433fac0e0cfa13dd60704f504b6b03812c8463581c1184405836e30921fdca010abe5b1a1eec0671bc50eee19d835321ae433425890ce8727622c57b8d2a871f2f5c03d8c9886ff4014002936486fb2aec7e34377a9661a3c2ae840486e72f5c0078b6486cb15842a38b7085cf1b7480242abac0e194214ec043005d0a1e001943484bb0e4c001838e82df564ca08816e846b0dcc65641d7a1e6))))) (q (q (q (ReplayFast.packedGroup 6 0x53c17b80750d2a07144bc8b5b07922d845ca8745140a1e2c45888ad2f5e21cc4508315062e0ae415b826d04d60afca8285eb1719071640282430906194cb2480df0416039445888b5115a104c43988391142071415c810d05a60b7411683ff2a0a1e2c6e741b38bee09240078cbf036607ac10286950b6e07b46b68d4b116222d44568483084221cc41c88a101be0ae4086841305a60714a828dba840b17dc0078dc51aea34e46a78243084211a445888b5115a226441c88a10c06570c0888dd504fa037c105878b2846076a0d9c5b10b7a08346998d4d048a2e2ca448421040a22d4105820f120a06cc186814f0db50c260ac85f70492003caea8cbf0c020b1c18485b112ae0832184c1eb00fe02fc0868835106e226445981ed1b8a35d469c824310a234542348dd5061a1cec22e41ed8b6e35b41219648814f0fb40ac85f70492003c05395d50c020b1c2aa855103d72e4c2db8b88814f000c1f381590492003c0ce82f7061207242fb81eb001e25cc4b68015099a130418981ed008604b40538639149d07b6180918b03da0f743208e03059a0b4c913431393aa4de4180430987ce112a17bc3132b390916123824516d90b5e96285ef08dd04b636987f0808f011c1398003000a04b2023c047000a2ff41398003039219d400c416b832a0ce20abc5b902d5051e0ab81468377002c0dd421780920b5a10ac80907a505f63e08b1a807700ec10a412b842e04aa008c22300210086010817c85571e044f842a189be1b1a110c31f0441044e0ca8112847704741554011842e004210cc09b12860c7c1d7417b82f6086415782a9212d086685482a1216906b62af953527060c7208ac4310229064e1dd85cc82c706b40c98cc9043217d40b14219832617dc66441ad832633240d68c190bfa33442fd8cb1194a00145a182430d7e10eca9c85e5198906b665281ad19a2064c2fa8cc8835b00145a181931992086412186a5116a02ec21c855527ed064e0d6823b194a058c0d6823b19a2064c60c423b85ee33340d68c190c3608ec20683088477186c17b8537199a06b460c823b001e0cfc48498a30c410cfe45b94db19490ce6baa87250e6d0bde0028b43035a306417b8cb10ab20c264888ca485ef00145a181ad183202ec2f68cc5080a32920d6c1ad199a00145a1855f194a180caa88cd0835b1b841858ca50c36003c0d6860319a210ecc5193d0853709142ac94f4839b0bdc1668799046106b6002855d1999064e0028b43087a17220b1ccd1194a306466681ad039a003c5da819302c6154c10cc5f3196107366668ca5087a2d0ca7595132ade22d465c8cb111921784662944b2ac60c220d6cccd183232946688cc92a3e2d0c007843d3146518a0c9cccd19a2329460c843d03260ce46644193994a3344666843d047e064c60585530d6e2e6ca86419399a23294666823f0bc233143c484ac809f064c5f78bd708762f5c0d68be9009e5362071c33f0119013e0d68be9009e15745f5407780ee038cc96416382c653aa0d6cbd7035a072e2fb801e835b013c5f5819317de53ac21e81cb0bbe2f9a0c9c5f517ae013c5f58be90aba180c488801e809f064c0028b23043a2fa42af8bd70c12013a0c9c00501223ebc083899d03262fb4409942f0dde516c23a86cd112610d20c9cfaf092a2eb40028b230d2a239c7df8be90a92652c5f1404f809e102c0c98cb10b0e1d920c9c04f191a0ab400289d50275013e2c480050326285c10c800508160d540d6804f12c2073210cc481000a102c59d829b102e5eec9d7988b043211bc2d68b3c87270e4c52e4481800a0a121aac0432d920d541bf440b8f0219b4240434987ee0fc41278a7e850b656c00c41e3814a6022042c349010a0b8416e8f9e8377006c05287f0825b006401e87b1059604b44b74161850a2be416f9572829f1cec0b0844d04b904b606489c90492078c0a781ba806b00f41088ebb006a04b21dfd1df0f5a4bda0cbc197106107c60f8804c80c7066403140ad81f6009405693a083eb21f445081f4815b02b4209436586ca36142a48b7886eb004c0048923023a5cac19f42d78a460dd205bc4d31541022e05b83c5016e0a74646808b13aa0b5c1df89eb12e50efe1df881707b102de2c48c8d0b0e02da16bd2d525c612ec970408b80860b5c113848d011a01844ed811d01150b5e646840b0c7219b424684930b1213844d7804305ae5b22270c40b0cda010c2c480b701d2003ca4d87df3071124e021800506a9102e02184930a3a010c4ed808c83d70604b67412d832a517c05281e303d6277c0128a1905ea04b205bc39514461e0405b42d7823a2c5c090800f011a37ecb99833f059a102c12e80e905ae12721b8c9bf13850cb619685bd0aad06164d38371030a46da1b8c2df0e65075e0eb837122350b6603382d8899305e43a844bd835a0654411803d139106460c889ee896f0104354433380361b7c19944b5801e250a24dc389013a30f2240d60d00310b3e23795e7059e1334952447f8d9e0bcc38f446f8aea3e3c95e92b308de12dc951829d255511be16792b288bb1074427825d16a110ce01d854c807300e401b972287d7093caea4107820e18745d643db84920564aea43d3900a1ffc6eb43cd89c212d485582d3218d0a5614a809a85cb031417281e4879712bc24d43558da260e2160cbcf07ed) (ReplayFast.packedGroup 6 0x32fa086d92505c229ba076d411300a0b62070d35f26ba13349a840df85ae1e040b1408f811e4242026c04d03e25cb2068c2a30f2102e6a75975b289502d602481e30146106a055c00f0342066c17440a7868607e4353407782b22502035ca03042e29da000c0a707ce0fb41dc85f7001e061c000807700d62ce45b48b5716da1a543a28473127a24cc4828895316a0a4410083fb0aa20e7c1b980b5028e4e92035c07702b20924000959d0166003c22381c3014e0f9c1f683b90bee1ec405580b91a4a1d1406f83fb0aaa15846ad8d73028e12ac0689953274a1f5c03589cb08ad037e650807f0d2a0ee40868835126e19f412f8a631ae502e6401855f2a6a0d041d8890101be01fc4758937085a320cb8584bf085102ae0b18d7500fe09142af84430c3d01de0ac82490002567405981c3014e0f9c1f683b90bee003c77d80770156058c03f80b901be28ac3ff8dd5035e511a05cc00f0bee0ee41f683e7014e00040e1815904923bec03b80ab02c601fc17b959d0f6213742558d990aaa3ef2055c24302b2092477d959d0166111c0e185f72c9222d441c80ab191201fc0ba81090e86037c2168d308157090cb2488b5107222c449b8899100a07642cc870b04ba0c34b6d820f0c4e13441ce407797262d045ad88050d2a1664499893f112a22dc4288471172a0804bc2966e8003029c1f383b90bee003c0a78001100a01dc07088b1126e02ac0a18b4116b61a542cc40ab900a038445889370156166434a80b881c35224235842116c102ae4028b5b16aa2cdca4482470a8a108434a88ad16b234ec45080ab0f9a1f545a29531057a082c23640778002053c05383e7077217dc007895b04865924456887d00ee038468f8c892d8a05d405587d519aa0394a6b40e18e8a05d405cc44b12e501de1219649116224dc44c88eb12b620142fb807701da1d142cc81750d1618fc509816d017201d425f951907b632ea05cc7450486592445a88391162226424188f7021a083c07080b904b20e7a076c2432c9222b445088b5107222c4439895b1a3e3224210869500fe05d424182b9021a1f34a6e4001829e029c1f383b90bee003c07680010222320c03f8b568223003c2fb80ed02222ce45b486951006065a088c74500ea17dc03f8ca1100657145a98901097e23ac1ed842881db112c1fd40b5967209fc5a34001829e029c1f38003077205642fb8249001e05946508b691a4a1a543a28001056e21dc43888751072225449d810d07361dc412f80b3061a1c2c226842b0afd00060a785f707ce0594692874519421a5469f800f16d2029c1dc8159049209f4000831502da06b40ed8167037900062fb816507ce34946508aaf156634fc0078b69000203b4141827d0772053c34a81b3014e04443a28003066e05642fb81d3030e071434c828110be06e442280b5028a097c22681d6838b000c00782cd12da107a0dec0a724f5059e1b184c50c92059a076c5f702ca0f9c6928ca104fe336c0a786951a7e003c5b480a70772056412486f1062e03b4262928481db040407640018bee05941f38d25194209fc66d827d0772003c5b4814f0d2a06cc05381111a7e056412981db000203b60768d64836702e4135810d160e0ae20d6c89b112a20e4499810d04be02cc226821a82231a5413682b910ee21d4455893b09b6199c3b840ed81ce0c5c3c780ed035a043408880b30402086cb6d841d2ccd06b641a883110e6228415c83fd05a21002076c20903fe5b6cb1c9448800317dc0b2827d07ce3494650827f19b6094c6b2814f0e8a1a545598d3f06ba029c1dc80ed037206f41408d710f261b242f89587000103b62fb816519420f9c6928d3f001e09f40ed8223029e1a54053874516d2000c1dc8159049202d433e970b0ee2097c6b987f70e161134302870903fa124412e9643066902d649e893f126e22ac41c887909b2043415c80b505ba03b43c981ec82cb053c05383e70772003c401816516722d5c34a8197ae1624f4482829082cb200c0d68e67032e059466980ab1a45065e63380ab1935053e05383e707da17dc0078163029e35d45b6824500fe157c0cb88371206187a0cbc1631aea2db46a18197048a51240558d68832f337454d831d01ca0af40cb414f82c60ee40a7807f172607140a1414f8772053c0d981c588962e0a0d9c163172634e46a78549048610846d98469015622b466f967910fa09fc15e82ec829f058c1dc814303d62e4a053c3e707da000c1dc81590492003c053830900ea067417b81b3038a16f40a789571a85053e00783ed0492056417b801507ce18245b68775066a053c6be842f0f160a6c3008aea838b05641248075001e0bdc2fb81c502c62e4c6ba81eb9a9e090c2108469116a20e441d88f71b6602ac66f41c582b2092403a800f05ee06cc00a85f7038a328469f8d250d2a1dd419a814f2b0e35dc0f581bd0bd635c20f5c5f71566003c5b481eb057221dc41c810d017e18046ad41eb8f1610bc0f6887303d60ada0f6c835114a1bb408641eb84d609b43c5842f0e8a226449b876d0e1a05b415f83ff1152228441c8945021a0b84aef416d862a05b4b6d41c582b2092403a800f05ee06cc9e98805001e09240ac82f7002a01d42fb8775066a053c0e283c719962d045428c93140a1ce432988ad0416039465a88a107fe31ac15d8252838b)) (q (ReplayFast.packedGroup 6 0xb540a5823b0336104c17a8f7309a610420cdc7b1160a0ad4165411b8392011c0008005090a046a0a2c16105e6475208dc3bd007a1022022c11b0089035e00280d682370564031811b2b0504a6036804702523d2c26991a482530f740a28047808e01b2088d34902220224014847d02c61d842c393508223131c9a440bf9306443a03ecc8d000a0812036c1c900023234014806d00fa105c265816a80fb0004646800500f901b60008c8d0052052c00281fd269a37e4036807d8602181c00c406d80064e4c74f827507e244349a78397278e22eca0d82db0f0a0b8c91e927d05124b8a000c0bf0da600140fe8a17029603f4c9080c30222541c586806d0756066c5a0807d01762ec460a80010251066e0fe83b903362ce464c80bb0c0230320cdd54d02c504465868019142e052c07e80c32a0e0eac002809129f207f40cd8249022226c20cdc41d000a07f40cd80bb181a071c60a40c383fa541c1d581fe817f030c05f4209898e2c2205fc00503fa541c58680bf075610740cd81ff827661a4036419b967253645a040c38a0207f406193fb0336541a061c005090a02242fb80c283fb41f40ff81fc840b181c180420183fa121420b979a83ff131c83f41fda0fe416c83e84d309763c8414e90688203270c4bb88650d7e234a011c2390045004608082530022252204ac095133107e632f852c83e719a41b841f198c644320f6c48d0e5506d695a92a9097611ba063c1b5018d0076c51801c83d7170c0f1d66b02c5076691e82db2699075e3c691a483a7224409d41c584a2003cae3988b059d059620e8165140d070e5fb846e837b03cc0e180a883731ae466541b38d762aaa0d4c39103c22a240d4419d88920b020c6c26705c2017c1d58f1283131a3c349816282b7056c18386bc806b047401a41718116050a0b5c06d1e41042e1d59570811300a46468029021602248d3829d028b464425d91a4811305141e289d501120b7c170808b04761bfa0a2c0430d5204ea085c2ad0392042c01441258456180c054410baae20494179810a824b55c417981612a0e148c024972508ee5c9c31b93b68217541c06b8160806362b4c548f5d05523efa015d0a50056455a014c0290216488401883ab1f6500c60149185261e04940859221005246140188337028a4b240069267068e0cec87c8099253d051619b8029230a0d341ac929f02ce43e2018c3bd00624b24014918505be4c3a018c10b2442047401a90f90422074c052803d00520db4131918506ea00c40124129ad4623ba092c2e120b5042e987802905aa461204cc37902cd00c60928ebe805306240b8802924ce00c40078105031205ac94f8385262202648ef83990f0a223c444882f271e567c7d28e53261a0aa41df409982d64a7c0149267067a050425b8fa5031a0264018819d096e35447d28189070a00a40b5929f261a28841598163097e0ecc9bc92f6813300c4007816b253e2e94159930c805300c40ce818902d601e41b58d51261a042c87c814500521dfc50a82f9070a1a14498402983120dac986819d006201e408590f9028a3e940148d51020a416c0b5929f23be0164acf882b061e4834afa847b2612100c09480992441042e025810a82e35a5487c414583120dac0b5929f02e20514988403180620c2a0c4c18920b60676018819d1a1e3e920cec16b0ae9062698782e3259105ae001827302d6416a018c04720b600c40b5d30f05c60b6c964800b244100c62ec804700624fec292930f253e416c16d92210756285c570839280634c3c988929f008e416c0b592c92d2a43e401882db244251141d5840323be499c4cb930a82d74c3c02382e320b5002e0e482eb00064e2c00582750c723234abb939300da0eac14482cd07f206740d9816b031106ce87c84cb221905ae03a81b3069605aa0d9c075012506769a784cb262105ae0939603111e2224460938f02d614549e3406d8772067420b8c8d00064e4c7d28def1f8255dc13a8f350cc60b8c16d8fc31f323dcc1448f83069601b20cec0b32a0e2c340d683d901d206bc00284d5080e2f940ce880f03e611520d6cf4b05c23f02090c12106bd06862be85aa809b1e043b2804d16a1066e2ef96568027004c005808c827f0dd46f64073801e1ec403982b5027d065e00183f6807300e4850418d9f4a063487c414393da050a0bad1f123564d3c21f8fc282db46947a584d3234d05ae98691df164a3e920b3c1f7015608ca0b2c22b0f3603ca08ac115000a03720a7c9571829050e7cc92e309a6296205cc16b3241025e1858ca30286305c04b823f0172331c0b6843928c502e62f985f50bbe32bc6678cc3087a02e41b0850d2a71050e00786030286322c2fb8cc702da0a9a0a1c14f192a025c11f8ccf0f1610940b38143012e170c2f9816482cf059c667416d812e17040a14167882a54ea0a7c14f0287050c0b14165a8c6331a0a7c14f0c06333a0a7c09707be08fc3d2814f2fb21e1c30084151495053e04b83df18fa1c4421b96710bee331a0a1d66b012e331c0b2814308de16d465e874d2ba6053a0b2c097001e0ee41e88c8b18fa1d3c468814f999e08fc35288b5120a59ac66385bf2849050eb358097198e16fc00780e90772331c4059489028622d406e8545120a32dcafd96f1182d051e11f87c52c910516337817c821b043407041118992) (q (ReplayFast.packedGroup 6 0x4c08e8c8d030203b44164063853a11bc19281b4808f19b46468f4b1f82003c9db85810be63ef416f8f9906f6275c1f94045b1320114023804b800a0e2c0b04047801e55c41e080470f06237414a8685174a2d4463b8c711f1a4ad425f8146808f065400783f7008e092c1378122808b003cc4c8063008a09cc0ca8d51076a184405480f30e0e092c193804b12a1018ec4c800f00c601f404d98e880fb018c48f8685037a02a41d5841880c7003c022c19702a64e4c193804680170014005804500c6003c0748065012e0224265822e80cb2bd47e040638016001404b8063023a042a031c0450016001404b8089090a07f41ec83ab27f20b84ba040458016001404b813d2a0e0eac09d400b800a025c0448485001e0c1400c80050392025c044804507b2054c74f8201000605ac091824b008e018c00584cb03b1018e52882f3026d011e0b280f2808b0114002800f012e2d7c0448485000a018c02383d90779011e2b48047279e07f2031c1c905e6018c8e693eb3151018e0e482f3001e00141ec81972ae10116002800f012e2d7c02281fd018600c631c800f032e4adc02382e307564a440188a8d0241011ec8492b6808b001404b804502a604f2022c11d03920224242800f055a55c433982f31cc2058201ec0cb05c900de8bc808b1e86133c8bb4023a5c6008c0458b10804727b4971401780fa011c00b8041121e1e0200bc0a500fa005c01e8467008e204c03180c1004604d4022803706a601940c3814915a1018e00b803d08ce011c409945b00fa02940028159007e018c0cf878117e2040c4ba80ea81830014023872300fa02943c080e10b9902c68ae903105c24a2a03cc7d70201005e03680a500ca01f406080df000a25b4093803d008a1ec400b8041191a01e44e494770251005e03680a500ca01f405880c101be001400a896d024e0114069801681bf001400a896d02b200fc0cf9813134604ac20381d10482037a00bc0170722078452040c1824e01140528065007a01f40868763000a058c08880c0821b02c403e803d00ca0294002810d02235a54088412781621e02081c4b301d6524452182cc81d712cc0818496816301f405280050b16011c05880e192da1ec402189c9139902c603e800511f6034c00a858b008e1cd4c13881328b61c8c052851b00ca011403680b103261f22058c0b1096204c2023c00501a60114036815d144a00ce2af8000804701f401e82670046011c1c380330591011e02280e1055e008c13380d3007a001407582fd079a0e4402381e10ec61b4c00a81631026118a075c15f01490386011803d014a057c01b40df88aa17b408040379fbe0b8488d402384ce01940a080eb05c20a8401180df00664d62011c26700ca03ac17082a105a600dc0a080d3066e0114370865f004603843b184e303e619ec8fa83312389008e02287fb10c62084432889f10ce210c430941b2712197c133806501d60b841508141066e01f420e80a5030e1b841b78033024e19ec34b876700464a1a093c26705c20a840c393b9239103ae0a0826701a600f4032804509ae03ac806815b024e00cc80541278282099c19b901106621d8c0f9900881d700f413389d9008a019426b8e6f10c6208401b807d083a029437080eb0cf61a5c2718769024e0dbc8474127830e0cdc73788612712506c433884310ca227c43188210dc219ec34b876700461da481740eb807a099c4ec804500ca135c7378867108600dc069833700fa02940c3846701d658b481840eb82820cdc1b78331210a50648454023806e049c0a883990516084c18c83e301d607d44568022806701f41b78337007a019402280a5030e0524370817b006627647e78fd31fbe19ec1cc876907ca1a5c44f891480671b841708033216e052c88d4149806e05bc17082a102e24ee409391fd032205241cc862b2c8d05c637091c902964a2a0b7c0370dc2135c4ec95ff024e4004818814b8cf61da40fc413588064f7c201813480fb01f4000803d030a133404f41298c0e057425280bb1549034e0328985014901960328de3000a275425b800103920bcc4424045825200f60028045007a02944b6823b097a034a094c00502522adc02084b7002a04b609681c8825305c4020814b025200144b68c8d04ee18e40b784fe82e300144b681710b4e65820b8c005034e052c036800102de562434a8972829711bc002814b0c0e069c263852e8297323400084cd034d04a60028129050a0b3a09fd46f020104a6036800502021b440b78ab7008260e208dc57b0a4904061bf800081af0004a2d837e814b0014048406d800a5eec048404783520e5201ac28d098e119a006c3e10aba2d7a000c001008e00d4036934d234e0b7c9718099045e1754377996102360d5c9a780d7005244341d580a5001a0d8c93e810104b655c2006c3ab0019046e1d5837b001b003432340d7800201b49a68047234e0b7c06b92e2806b046c01a8019008e08eca8341119526076a01ac11b000a1ec400c806d007a044401a80a5056a25740d5411b808e046c1779167256e0b7c948411b808e2c340b080a5000a1ec40d78299003200f44e48210822304fc03640018392011c000812902220b7c08d8029029609f406b81448297046c014812902220b7c0b880470392000408d80290092001436983c303de5cac0dd81110252) (ReplayFast.packedGroup 6 0x18e0068d51003a003c00280f903920e2c1f782c10fca1f6c3cb83b70666073202ac0630039002600e805507560724041844f001e025c0778009288a4e941bc806b0101025e041801d14d600240e4844f00aa51141d593a509160de4035874d010317fc005800d001e00141c08bf3084e0204c5c859d0a961b8c17082f080ab00740e4808301ea29ac00782ff00aa0fd41d4848a81230034044c28f2a05015600e81c901ea020c53582ff089e00241f4937900a9020e00694e500d60074005800f000a1e6c04181c90c7a281c0ce85ff05cd020e00694e5003a077c3e0944e80d717d4035408180160034023406b801a0f3c040801d001a52ec1de87db00d502062f9808300fa0224b35801d077200140078a09047e085423888b1109203cc61a809707ea02042cb831f13f6463c13e899b12fe1a544b440898106001403e8d7b088a30fa041c00b0106154c6b0801f088a01f2041c00b0aa6007c21c807d801600344f64075821e0072032c37b2c51018e001802a80b300740068003001e03bc4a7405780160014c64809680ab002c00685270972017a025c3691d85011e2ce85133171011640984fa80830034048403d93da3e62018c0052e2d00b6300810080570034042800b099e027a014c37f00150026007801d0006054c75c8c8d2cee065c0048637001a048c125800f07de1d3c22c848b31de129c180400b801a003c00e800b01121214014815300063a7c016812307de092c3a780452c265a42014c00b01121214014800d2e81002e014800b001a05b2005c00b003a00340078153000632346a88e9f03920fbc02280f50e9e584c498400b805a002c0b1801d005246a401583b9001a003c0e486bb0d7203d464c8ca714b617e45cf8377194100ae00e83b9001600ac123837702c500b600e800f032d00ae00e800f032e00ac014800b001e46a40188bb0805700a400e800b001a003c0cb816307ea0fdc7a591a9072e0cdc35d86b90d5a072435a80f5005a06cc5098a0f14b6635c8bb837b163e0d8c8d590a522ae2b8c015878508ca1612016c01d0052003c0cb91a900161ae435d8005234e1f0c2fc8c0a80530724006806304ce002c01495710d260bcc5b3402980c601d4059800b001e0b7c35d86b900522eac64c8ca7019e17e46068ca1100e16fcadc85e9193d00a600e8267039200f40168029066e018c332827110c24e2416f804700161ae435d83b9001e041422d968d116a01040418bb7009e015402b8449089a17e45d48b97173e031a020c06305be00741dc800b2d1a22d4482826700ea02cc0e4803d005a00a419b866504e221849c4804705aa1aec11f85dd008206e40f5835103c5011e1758145164a008a020c8ad114222d44298449089a0104a8294c31826178c60a4041992617e4648403d801a3efc0e482eb00520cdc031807504ce0074005869305be01947cc83ab01320dec1b1817504f23cd41948f831f7a29944324029805201d401e8267009500f608b8261003a003c0e483ef007a0fdc17d845918fe113a014c07500fa099c00e800f022e047c0148047014e5b041f782650081011e00682672ae2018c0058005088217fc4e2402984ce0034ab8802923da00347df805900ea01f488680630cca00740828117023e011c041818f268d011e886826706b207c405280228053003403a801d0052011c1de40a58e020f2c09c402980ea01f403182670016132c34784d30052576433682df25c2275c0be898716a101f60b3801c80c700347e08063269901d6133800d03fa06b458982e100c7134c9a44041895e00f422740318d761ae402785f9176d007600c800d878a00343c0801d00c6003c0208e53001a047439a8031093a0034020801d0e6a072439684590afa17ac49386cf00e900c60078528803b04740188525001e0104729806300ce023401f800d2f56641400e80050f02574c2be807509de249c03e82cf09ee025c2ae8bb1199606e46508cc118ea073c4ca82c9031654e203ec52509e21e0416781d700fa04ec343888680fb07f401482e1017d01d60208063001e394c018801d030203346c5802902760b3c0eb889712ed018e00780411ca600c400e8501023a0014c758df915be0abc06e8209005101061808031947a003200ed66b001b003c0068063060a047400581891625003600685f3003a018c0068301019a003c00282cf0266154c0e2401d823a003c031830100ce655400e8013110a03dc0078e4f043e511410c894301361694110401d80c60c04033800f023a6554018400d801a018c167400d801a018c03a800f000a180c00e809702c60c0424a83e1173e231a00ec063001e001408e83011ca60f845af855d0185003600e8063001e001400682ce8063069c261852e803b00740188063001e0014c82804106021254c0a807d274a1b7440c84990462029409d868729ce060c9ec81190846103c2ed8bf8814b002c03a800f02c6628c1a2868f09b224944e0407d8016003c0e980a48083003c0208e5314e21fac778403180fa0076002811d03fa003c4a192b5003a2b5401893ea80fb018c066830080c7018c054800f00fa03040c080cd001660640c4934681830a74ac9407d815201f2031c4b500c502a612880630086003c0098ed712861d04414407d890a003c03e800b011202960c498a3268d01f6021808d053a)))) (q (q (ReplayFast.packedGroup 6 0xc4017803501fe0402015d7bb003a008c004802f2cba04043eb82c7077a53ec2c187a28013002401780051b55002601c802b029a008c01c802b07da00ec01f8cad003a001c07a807f001100fe011800b07723bea01dc0230772033a015c02300160ee400e8efb043a00ac6568d990d2a01fc7e2403988fa028c00e8023000a065c1be4035800a011a007c00f014e02f40a7402f805e00c600e8c8d077900be0008005003a00bc05793ad288a1fb427d994b0fee04547ab859d31720ee428982e105c6002c7ac846b2cbe22c40378873088e02a4a589462805f007400280888047007400c400f80ae255c007401d802e00740118043007e004c00a804100da0404368802f008a00c429884d5006a6484a1796550c8218e427a86ab00ca02ec025811303a100d619783ad0b1e3fb42d0827a8063008c0218300805f01b41c68100804b001401a950280470234030802f00da04fa002c00500265bbc002801d8082001c00b4005800a0ef200dcac31589001601185f70032001400d8287009200c401c851f0192000450b8037004a007461381c9012a0294149817f102629a47ac4039804617dc00c8005003607dc02480b515a6040423e80d7017e019c066401b88fa06fc00d81f700920fd41fb80990642016c2c0825d03ca285c07d81c8806f02fc3eb4023809201d400c8005019602440508c27019a204c40b8096803b11f41fa400580320014003806a800b17cc00c80070002001405286d1014a654406583bc800b00c400c81870046001c000942f003a000c01b836306f20dec22a83f9000a00e41c180932842236200ec0010062007404a4037807600da011c0532cba00c403b80f3003201dc06280ab069250e4a7d8053006200f40a98001285e03542c780230da24e8429096a481ab148cb70981e818b00c422c40ab81560062011c02301da0294158896480a70064055847d00320d2403b803100a60004060814280bf0c8c05a805e8013116400440bb88f258a205bc033049e0facc2c40ad86060062040c0810031020e24f80f88103005c03140678092020a026c0810a0500ce0198589077900ce127803f01c6526c127803f033204bc3ef81a30066031403380ac80672044181806d01b2057c2c5804d17460aaa005c0b71aba00cc00597bb009d02de37080628017018c0058033016e355c0ab994b1aa902de05b80332786159405d801f0016177c2fa8d591ac206dc07540bb8bee00ca05bc0330bbe041405b8833109a17dc6b08d590206002a05bc033039603c40278c9911c6002c69081690066177c05b823d1ab2035466c80bb01cd035622f80e50bee007c0db80d501b6220c44c831081cf002c08480e708fe3552082c5f50065040e00f81b7327d03c601985f51ac217dc00f85df049e356400593af0fba50f40db856501d7172c47c8855327d00ce0758d5b0066002a075c0f101d503d6031880d184d00de4f4803681d7000403140ab82b202aa06bc19713f102de1c7800a80df204c323402d80c6001e0168007088e0f9c2fb860108960402003c601049200b403781e907e225242fb8007020101be016806f07da180c228402d816e17dccb1802c816f009c2fb860102020f9c0e485eb08fd009e300802680bb037c07680dd00fa08dc07b402782b20924075805d0062079c01380b702e605e425486370c862b9c1138ae4816f02dc02ec0eb02b20924ad4949704360a7c06b830300ce0a741f8981501ea040ca0e815914a62d4402e8695024a008a081c2490f46249c2548643049903d62be96ab124e095a06bc159043628c42fb81010d06056414f821b01d617dc124864909d2035c1ed94e70c8d03ae1f885f702021b440ac80eb043614e2075c177016f17dc08080070945020605b81c0801b02041c4800d01d5036607a80d8806f00dc8b8403b80460ac401e400d8486003201cc433007600e207dc22905f229a205ac1fb00d5001600280b481f30f540f64095800a025207bc005133103d6002853c81e3001427c40ed800a5622056c3d5015903ae002849a81c3001411a40df800a089206ec00507f50366002836481a700141a740cf800a2952066c00503b5032e0029808818f0f5440e4015800a0052062c3d512f5030e1ea89388183001423040bf87aa03ea059c3d502a902a6002858c814f001430c40a5800a25ca051c005020d0276002860e81330f545824097800a1222048c0050145020e00297048103001404e407d800a2df203ac005276101ae00280d880c70014185402587aa009202cc005167d015e0028b3880ab0f5412a402b800a2dda014c00516f5003e0028b40801b0014598400b96ca001600285f7000a092c005800d005206c41bf800f000a03149db863903924e942f584fc80531804002c005001e0724b7093a500d6148c014401d81e20722004c0f300790016004801d000a014c004805500e90016002800f801a0ef2002c00d003a018c001802b001e0024a72800b06562e1453b83ab000a62e420f84cf099a06347a7400580d6002c00280dd00fa015a007c063001e007400183ab0121003e00e800f001a018c001802b07ea0d8c6a8806b001600141db87eb00b2015c06e83bd00fb1474295406380c6002403ac0f300f9018e22c800980ea1cb403a880d0012007430881dd001201540418063162d01d6004805500e9) (q (ReplayFast.packedGroup 5 0xd8c19083a1074a0e8c18f83670c0217fc1018017091e04b4a22811b006e16ac0528bf72fcd005e00380050a4a0144a22812c8023000400583e70e3a11f410e801130325b4c00b83ab08fa004400583e7043a606400180052a05005e003848f002e001c00583e708fa0874008981900021c7400196dd083e0292008c0070036004400c848f142e0edc063822909e61f5a00cc21d00160f9c23e801b0022463c5fb871d0006001c002852509e6006458f809e803300140288017942e031a008c00b0e3a000c0038005074e0ea447694e70d0e01c4a9084f309e200840598055010e1234028400f80161c74001800f000a0df2007c00b07ce1c74001847d043a001c002981917ee1d640c193c30042548408d800f157e1b442ad84f309e212840618055016609a2007c00100161c7410e800706c60c7c2ff803d0c02034a005c0070022180423e83f1001e0ea400581c90da62622008c0170031003e00780170032003e005847d043a0fc40118543005a1162005c01f00021b44c90821d08fa002c0078023003a030450b8177076e53e40e48011034a050a011c3f711ba026c0e1400f801e285c005847d01722b9c034801f0da214e4a7381830341007e23e80b90002087400380ed01be02941eb80f701ba10dc2f3805c801f003c0028023003e0874000820701bd007e00780270b460004103801e804f003c00280239c9e2c5a00fc47d043a001407680f70e22075200ec601000d003ea1a95770b4602b4000830308fa08740cb802701826262005c47d07e2005c23e83f1003100263c882a501a1001e6138029003a008c015800706f253ec017881700f1001e10e80290046001c00e800f00560f9c001802f02021a047ac800914c600c432a4009805e008c015802907ce04043408007003a003c1f680090062002c00f8b19087a16f46cd400f804600ac01483ed02c6002400e85b70b7a003c6568cab00660faa007c0290046001c00e802b07da00241dc802f000a013401a994b022a003c2c3808f09a600e201ac02900560014004801d02be008c1f681630b6e001c08080b707d60d6c18d8058805311f401180e9043a000401480230056000c004802f0202628c07f80348063008c0158003005e0014c5c859d0a1a0b8458e4029809e00ac0048031043a00a439a995f178201ec04e4031839203f40158023000603a402f83ab000a02141bd80090062657c4b8403181de1642014c04f01c21704b6f807b005100ae015802308fa0fda015c02b0b0e00c40048005003a121c7a282e114f900ae015800080730014017976f0012008c1dc8163001e1d84794402baf76045400e97bb0056) (ReplayFast.packedGroup 3 0xfd4300800d00060ee4a1c8a770036007407b80dd014a03b403e878909ce1d84213401d8392001c008851d2749006e00c81c9000e11f400783f50c02002c224942f06f250e453b82c505860a5c00083f906c60dec0c380110006087400280b115a2006c00e80a5010632fa00ec00526c61674c5c800905c25084854401b80160de423e800f07ea53eca1c83630022001c00295932d5a123c08d80728033072436980070c02648422a4011877a002c001802508fa003c1fa81c9000e002c00282f509aa00044208010802f290c22a4011800600145468c75013d003e007800100160f9c38e800308fa087400380050022))) (q (ReplayFast.packedGroup 2 0xcb404f40018012002c00180050392001c0078011043a147400093a50af20292004c0070c0200342f484550f42003c14b800d000e002c1bc847d07ea53ec9bb8003000a4d8c1b1837b030e08741fc8001014a03b4213859d31720024170876108a50036a178001001600642248379083a0874003847d001e) (q (ReplayFast.packedGroup 1 0x11f400783f50c0200440e480010026005436c81a50dae010c03080cd01c6000c00b8a4311ad000e23e8001000e1804008800b0006087400285430116) (ReplayFast.packedGroup 0 0x318081000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34438 : (runProg 6 (evenMask 217) (s34438,get4 s34438 0) p34438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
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
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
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
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h84 h86 h88 h96 h104 h106 h108 h110 h116 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34438 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3269 63),Z6919,(R u1 Z4 1)⟩,⟨(R u15 Z727 15),(R (R Z4212 u84 84) u96 96),(R Z7397 u118 118),(R u15 Z727 15)⟩,⟨Z1473,Z5052,Z1473,Z1473⟩,⟨(R u110 (R u106 Z2392 106) 110),Z6036,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩⟩,⟨⟨(R u36 Z161 36),Z3539,(R (R Z7020 u104 104) u118 118),(R u36 Z161 36)⟩,⟨Z925,Z4468,(R Z7620 u116 116),Z925⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5234 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6432 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3760,Z7136,(R u79 Z346 79)⟩,⟨(R u88 Z1218 88),Z4694,Z7742,(R u88 Z1218 88)⟩,⟨Z1924,Z5557,Z1924,Z1924⟩,⟨(R u113 Z2947 113),(R Z6687 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4044,Z7248,(R u79 Z556 79)⟩,⟨Z1330,Z4880,Z1330,Z1330⟩,⟨(R u106 Z2170 106),Z5791,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6809,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3320,(R Z6943 u116 116),(R u65 Z31 65)⟩,⟨(R u79 Z747 79),(R Z4252 u84 84),(R Z7446 u104 104),(R u79 Z747 79)⟩,⟨(R u22 Z1502 22),Z5106,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2477 u46 46),Z6124,(R Z2477 u46 46),(R Z2477 u46 46)⟩⟩,⟨⟨(R u65 Z221 65),Z3589,Z7043,(R u65 Z221 65)⟩,⟨Z972,(R Z4520 u96 96),Z7646,Z972⟩,⟨Z1809,(R (R Z5264 u84 84) u96 96),Z1809,Z1809⟩,⟨(R u49 Z2719 49),Z6504,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u88 Z396 88),Z3829,Z7175,(R u88 Z396 88)⟩,⟨Z1264,(R Z4734 u84 84),(R Z7768 u118 118),Z1264⟩,⟨(R u110 Z1959 110),(R Z5599 u96 96),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u106 Z2994 106),(R Z6724 u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z603,Z4092,(R Z7270 u118 118),Z603⟩,⟨Z1369,Z4918,Z1369,Z1369⟩,⟨Z2229,Z5816,Z2229,Z2229⟩,⟨(R u127 Z3166 127),Z6839,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,(R Z6977 u108 108),(R u65 Z64 65)⟩,⟨(R u15 Z765 15),Z4366,Z7478,(R u15 Z765 15)⟩,⟨(R u22 Z1518 22),(R Z5146 u96 96),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2530 113),Z6188,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u22 Z264 22),Z3639,Z7074,(R u22 Z264 22)⟩,⟨(R u22 Z1032 22),(R Z4552 u96 96),(R Z7681 u108 108),(R u22 Z1032 22)⟩,⟨(R u36 Z1829 36),(R Z5303 u84 84),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2774,(R Z6576 u104 104),Z2774,Z2774⟩⟩,⟨⟨Z459,Z3866,(R Z7195 u104 104),Z459⟩,⟨Z1293,(R Z4780 u84 84),(R (R Z7810 u108 108) u118 118),Z1293⟩,⟨Z2033,(R Z5660 u96 96),Z2033,Z2033⟩,⟨Z3018,Z6752,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z646 79),Z4138,Z7296,(R u79 Z646 79)⟩,⟨Z1398,Z4975,Z1398,Z1398⟩,⟨Z2261,Z5856,Z2261,Z2261⟩,⟨(R u110 Z3222 110),(R (R Z6867 u104 104) u118 118),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,(R Z6998 u116 116),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4422,(R Z7586 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5190,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),Z6272,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3701,(R Z7113 u108 108),(R u15 Z302 15)⟩,⟨(R u22 Z1095 22),Z4630,(R (R Z7713 u104 104) u108 108),(R u22 Z1095 22)⟩,⟨Z1879,(R Z5510 u96 96),Z1879,Z1879⟩,⟨Z2859,(R (R Z6636 u104 104) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u106 Z504 106),(R Z3982 u84 84),Z7226,(R u106 Z504 106)⟩,⟨Z1311,Z4845,Z1311,Z1311⟩,⟨(R u36 Z2049 36),(R Z5724 u96 96),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3085,(R Z6776 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R Z697 u46 46),Z4176,(R Z7357 u108 108),(R Z697 u46 46)⟩,⟨Z1414,(R Z5011 u96 96),Z1414,Z1414⟩,⟨(R u110 Z2376 110),Z5964,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u127 Z3251 127),(R Z6899 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3273 63),Z6926,(R u65 Z19 65)⟩,⟨(R u15 Z731 15),(R Z4232 u84 84),Z7425,(R u15 Z731 15)⟩,⟨Z1482,(R Z5060 u84 84),Z1482,Z1482⟩,⟨Z2401,Z6060,Z2401,Z2401⟩⟩,⟨⟨(R Z188 u84 84),Z3555,Z7026,(R Z188 u84 84)⟩,⟨Z938,Z4480,(R Z7626 u108 108),Z938⟩,⟨(R u36 Z1725 36),(R Z5243 u84 84),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨Z2652,Z6452,Z2652,Z2652⟩⟩,⟨⟨(R Z374 u24 24),Z3764,(R Z7149 u116 116),(R Z374 u24 24)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z4706,(R Z7748 u104 104),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z1930,Z5564,Z1930,Z1930⟩,⟨(R u113 Z2958 113),(R Z6707 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z574,(R Z4056 u84 84),(R Z7252 u108 108),Z574⟩,⟨Z1334,Z4890,Z1334,Z1334⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5795,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u63 Z3127 63),Z6818,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3327,Z6960,(R u1 Z36 1)⟩,⟨(R u79 Z751 79),Z4322,(R Z7451 u118 118),(R u79 Z751 79)⟩,⟨Z1506,(R Z5116 u96 96),Z1506,Z1506⟩,⟨(R u49 Z2509 49),Z6136,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,(R Z7050 u116 116),(R u65 Z232 65)⟩,⟨Z979,(R Z4532 u96 96),(R Z7653 u104 104),Z979⟩,⟨(R Z1815 u100 100),(R Z5277 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2744 113),(R Z6528 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3842,Z7179,(R u1 Z415 1)⟩,⟨Z1273,Z4754,(R Z7776 u104 104),Z1273⟩,⟨Z1998,(R Z5606 u96 96),Z1998,Z1998⟩,⟨(R u106 Z3001 106),Z6730,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z613 u108 108),Z4104,(R (R Z7276 u104 104) u118 118),(R Z613 u108 108)⟩,⟨Z1376,(R Z4925 u84 84),Z1376,Z1376⟩,⟨(R Z2237 u108 108),Z5828,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3188,(R Z6845 u116 116),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,Z6984,(R u65 Z68 65)⟩,⟨(R u79 Z785 79),Z4376,(R Z7488 u118 118),(R u79 Z785 79)⟩,⟨Z1533,Z5160,Z1533,Z1533⟩,⟨(R u113 Z2534 113),Z6204,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z282,Z3658,Z7095,Z282⟩,⟨(R Z1071 u86 86),Z4600,(R Z7690 u104 104),(R Z1071 u86 86)⟩,⟨(R u36 Z1833 36),(R Z5308 u84 84),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2820 63),(R Z6592 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z483 u42 42),Z3875,(R Z7200 u118 118),(R Z483 u42 42)⟩,⟨Z1297,Z4813,(R (R (R Z7825 u104 104) u108 108) u118 118),Z1297⟩,⟨(R u36 Z2037 36),Z5683,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3045 127),Z6756,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4146 u96 96),(R Z7330 u118 118),(R u79 Z657 79)⟩,⟨Z1402,(R Z4980 u96 96),Z1402,Z1402⟩,⟨(R Z2317 u46 46),Z5862,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3234 63),(R (R Z6881 u116 116) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R Z7002 u104 104),(R u65 Z126 65)⟩,⟨(R u22 Z875 22),Z4436,Z7591,(R u22 Z875 22)⟩,⟨(R Z1627 u24 24),(R Z5213 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2550 49),Z6304,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3716,Z7118,(R u15 Z315 15)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4640,(R (R Z7724 u108 108) u116 116),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1894,Z5530,Z1894,Z1894⟩,⟨(R Z2883 u24 24),(R (R Z6648 u104 104) u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z518 15),Z4002,(R Z7233 u108 108),(R u15 Z518 15)⟩,⟨Z1318,(R Z4855 u96 96),Z1318,Z1318⟩,⟨Z2096,(R Z5730 u96 96),Z2096,Z2096⟩,⟨Z3091,Z6781,Z3091,Z3091⟩⟩,⟨⟨(R u110 Z707 110),Z4184,(R Z7372 u108 108),(R u110 Z707 110)⟩,⟨Z1424,Z5025,Z1424,Z1424⟩,⟨(R u110 (R u106 Z2380 106) 110),Z5991,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3255 127),Z6905,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3293 127),Z6931,(R u65 Z23 65)⟩,⟨(R u15 Z736 15),(R Z4238 u84 84),(R Z7432 u118 118),(R u15 Z736 15)⟩,⟨Z1493,(R Z5067 u84 84),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6076 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3561,(R (R Z7034 u116 116) u118 118),(R (R Z192 u84 84) u100 100)⟩,⟨Z943,Z4494,(R Z7636 u104 104),Z943⟩,⟨(R u106 Z1758 106),(R Z5249 u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2665,Z6472,Z2665,Z2665⟩⟩,⟨⟨(R Z378 u24 24),Z3774,(R Z7157 u104 104),(R Z378 u24 24)⟩,⟨Z1238,Z4714,(R Z7753 u104 104),Z1238⟩,⟨Z1937,Z5579,Z1937,Z1937⟩,⟨Z2978,Z6714,Z2978,Z2978⟩⟩,⟨⟨Z581,Z4070,(R Z7258 u104 104),Z581⟩,⟨Z1338,Z4898,Z1338,Z1338⟩,⟨Z2189,Z5805,Z2189,Z2189⟩,⟨(R u63 Z3138 63),(R Z6826 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3392,(R Z6968 u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z755 79),Z4336,(R Z7459 u118 118),(R u79 Z755 79)⟩,⟨Z1510,Z5129,Z1510,Z1510⟩,⟨(R u49 Z2516 49),(R Z6151 u108 108),(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨Z244,Z3616,Z7057,Z244⟩,⟨Z986,(R Z4538 u96 96),(R Z7665 u118 118),Z986⟩,⟨(R u36 Z1821 36),(R Z5283 u84 84),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u22 Z2762 22),(R Z6544 u104 104),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R Z7185 u116 116),(R u65 Z440 65)⟩,⟨Z1285,Z4764,(R (R Z7788 u108 108) u116 116),Z1285⟩,⟨Z2016,Z5639,Z2016,Z2016⟩,⟨(R u106 Z3005 106),Z6737,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z617 u108 108),Z4114,(R (R Z7284 u108 108) u116 116),(R Z617 u108 108)⟩,⟨Z1389,(R Z4933 u84 84),Z1389,Z1389⟩,⟨(R u36 Z2247 36),Z5832,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3200 u46 46),(R Z6851 u108 108),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨Z87,Z3455,(R Z6989 u116 116),Z87⟩,⟨(R u79 Z793 79),Z4390,(R Z7571 u104 104),(R u79 Z793 79)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5164,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2538 113),(R Z6216 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z291,Z3675,(R Z7100 u104 104),Z291⟩,⟨(R u22 Z1081 22),Z4608,(R Z7695 u118 118),(R u22 Z1081 22)⟩,⟨(R u36 Z1837 36),(R Z5312 u84 84),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2840 127),(R Z6604 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z488,Z3880,Z7217,Z488⟩,⟨Z1301,Z4824,(R (R Z7832 u104 104) u118 118),Z1301⟩,⟨(R u36 Z2041 36),Z5704,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z3056 127),(R Z6762 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z669,Z4155,(R Z7340 u116 116),Z669⟩,⟨Z1406,(R Z4991 u96 96),Z1406,Z1406⟩,⟨(R u110 Z2327 110),Z5869,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3239 63),Z6886,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3508,Z7008,(R u65 Z130 65)⟩,⟨Z888,Z4450,Z7597,Z888⟩,⟨(R Z1631 u24 24),(R (R Z5224 u84 84) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2577 113),(R Z6323 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3733,(R Z7123 u108 108),(R u79 Z328 79)⟩,⟨(R Z1154 u24 24),Z4648,(R Z7731 u116 116),(R Z1154 u24 24)⟩,⟨Z1900,(R Z5538 u96 96),Z1900,Z1900⟩,⟨Z2912,(R Z6663 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z531 15),Z4016,Z7238,(R u15 Z531 15)⟩,⟨Z1322,Z4868,Z1322,Z1322⟩,⟨(R u106 Z2110 106),(R Z5743 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3095,Z6785,Z3095,Z3095⟩⟩,⟨⟨(R u110 Z712 110),(R Z4196 u84 84),(R Z7382 u104 104),(R u110 Z712 110)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5031,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u110 Z2384 110),(R Z6003 u104 104),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3260 127),Z6909,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3316 u96 96),Z6937,(R u65 Z27 65)⟩,⟨(R u79 Z743 79),(R Z4244 u84 84),(R Z7441 u116 116),(R u79 Z743 79)⟩,⟨Z1497,(R Z5071 u84 84),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6104,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3575,Z7038,(R u1 Z200 1)⟩,⟨(R Z965 u84 84),Z4508,Z7642,(R Z965 u84 84)⟩,⟨(R u36 Z1773 36),(R (R Z5259 u84 84) u96 96),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2700,(R Z6488 u118 118),Z2700,Z2700⟩⟩,⟨⟨(R u88 Z385 88),Z3813,(R Z7166 u108 108),(R u88 Z385 88)⟩,⟨Z1256,Z4724,(R (R Z7761 u108 108) u118 118),Z1256⟩,⟨(R Z1946 u46 46),Z5584,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2989 u42 42),Z6720,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z593,(R Z4078 u96 96),Z7264,Z593⟩,⟨Z1343,Z4909,Z1343,Z1343⟩,⟨Z2203,Z5812,Z2203,Z2203⟩,⟨(R u127 Z3152 127),(R Z6832 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3397,Z6972,(R u1 Z44 1)⟩,⟨(R u15 Z761 15),Z4354,(R Z7465 u116 116),(R u15 Z761 15)⟩,⟨(R u22 Z1514 22),Z5137,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2526 113),Z6168,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3620,Z7069,(R u22 Z259 22)⟩,⟨(R Z996 u24 24),(R Z4544 u96 96),(R Z7672 u104 104),(R Z996 u24 24)⟩,⟨(R u36 Z1825 36),(R Z5290 u84 84),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u22 Z2768 22),(R Z6560 u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z449 65),Z3861,Z7190,(R u65 Z449 65)⟩,⟨Z1289,(R (R Z4773 u84 84) u96 96),(R (R Z7800 u104 104) u116 116),Z1289⟩,⟨(R Z2028 u104 104),Z5648,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3009,(R Z6746 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z632 15),(R Z4122 u84 84),(R Z7291 u116 116),(R u15 Z632 15)⟩,⟨Z1394,Z4966,Z1394,Z1394⟩,⟨(R u36 Z2251 36),Z5836,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u110 Z3209 110),(R Z6860 u116 116),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,Z6993,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4406,Z7577,(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5178,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2542 49),Z6244,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3684,(R Z7105 u118 118),(R Z297 u86 86)⟩,⟨(R u22 Z1085 22),Z4616,(R Z7702 u116 116),(R u22 Z1085 22)⟩,⟨(R u36 Z1843 36),(R Z5455 u96 96),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u127 Z2849 127),Z6628,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u106 Z498 106),Z3885,Z7221,(R u106 Z498 106)⟩,⟨Z1305,Z4830,(R (R (R Z7846 u108 108) u116 116) u118 118),Z1305⟩,⟨Z2045,(R Z5720 u96 96),Z2045,Z2045⟩,⟨(R u127 Z3063 127),Z6768,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4168,(R Z7350 u116 116),(R Z693 u46 46)⟩,⟨Z1410,(R Z5006 u96 96),Z1410,Z1410⟩,⟨Z2339,Z5906,Z2339,Z2339⟩,⟨(R u63 Z3247 63),Z6892,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3515,(R Z7013 u116 116),(R u36 Z154 36)⟩,⟨(R Z914 u84 84),Z4460,Z7611,(R Z914 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5230 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z6408,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3741,(R Z7130 u104 104),(R u79 Z340 79)⟩,⟨(R u88 Z1161 88),Z4684,(R Z7736 u108 108),(R u88 Z1161 88)⟩,⟨Z1919,Z5551,Z1919,Z1919⟩,⟨(R u49 Z2929 49),(R (R Z6679 u108 108) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z545 79),Z4035,(R Z7243 u108 108),(R u79 Z545 79)⟩,⟨Z1326,Z4873,Z1326,Z1326⟩,⟨Z2135,(R Z5750 u96 96),Z2135,Z2135⟩,⟨Z3110,(R Z6791 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u110 Z716 110),(R Z4200 u84 84),(R (R Z7390 u108 108) u118 118),(R u110 Z716 110)⟩,⟨Z1447,Z5045,Z1447,Z1447⟩,⟨(R u110 Z2388 110),(R Z6019 u116 116),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u63 Z3265 63),(R Z6914 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3270 63),Z6920,(R u1 Z5 1)⟩,⟨(R u15 Z728 15),(R Z4218 u84 84),(R Z7421 u118 118),(R u15 Z728 15)⟩,⟨Z1478,Z5054,Z1478,Z1478⟩,⟨(R u110 (R u106 Z2393 106) 110),Z6040,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩⟩,⟨⟨Z162,Z3540,(R Z7021 u104 104),Z162⟩,⟨Z926,(R Z4470 u96 96),Z7622,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5236 u84 84) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6440 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z349,Z3761,Z7137,Z349⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z4696,(R Z7743 u108 108),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z1925,Z5558,Z1925,Z1925⟩,⟨(R u113 Z2953 113),(R Z6688 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4046,Z7249,(R u79 Z557 79)⟩,⟨Z1331,Z4881,Z1331,Z1331⟩,⟨(R u106 Z2171 106),Z5792,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6811 u104 104),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3323,(R Z6944 u118 118),(R u65 Z32 65)⟩,⟨(R u79 Z748 79),Z4314,Z7447,(R u79 Z748 79)⟩,⟨Z1503,Z5111,Z1503,Z1503⟩,⟨(R Z2478 u46 46),Z6126,(R Z2478 u46 46),(R Z2478 u46 46)⟩⟩,⟨⟨(R u65 Z225 65),Z3591,Z7044,(R u65 Z225 65)⟩,⟨Z973,(R Z4522 u96 96),(R Z7647 u108 108),Z973⟩,⟨(R Z1812 u100 100),(R (R Z5265 u84 84) u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2738 113),(R Z6507 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3830,Z7176,(R Z401 u104 104)⟩,⟨Z1265,Z4742,Z7770,Z1265⟩,⟨(R u110 Z1968 110),(R Z5600 u96 96),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2995,(R Z6726 u108 108),Z2995,Z2995⟩⟩,⟨⟨Z605,Z4098,(R Z7272 u104 104),Z605⟩,⟨Z1370,Z4920,Z1370,Z1370⟩,⟨Z2230,Z5824,Z2230,Z2230⟩,⟨Z3175,Z6840,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3418,(R Z6979 u116 116),(R u65 Z65 65)⟩,⟨(R u15 Z766 15),Z4370,(R (R Z7480 u108 108) u116 116),(R u15 Z766 15)⟩,⟨Z1519,(R Z5147 u96 96),Z1519,Z1519⟩,⟨(R u113 Z2531 113),Z6192,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3641,Z7076,(R u22 Z267 22)⟩,⟨Z1063,Z4589,(R (R Z7685 u116 116) u118 118),Z1063⟩,⟨(R u36 Z1830 36),(R Z5304 u84 84),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2806,Z6580,Z2806,Z2806⟩⟩,⟨⟨Z471,Z3868,Z7196,Z471⟩,⟨Z1294,(R Z4782 u84 84),(R Z7817 u118 118),Z1294⟩,⟨Z2034,(R Z5661 u96 96),Z2034,Z2034⟩,⟨(R u63 Z3024 63),Z6753,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4140,(R Z7304 u116 116),(R u79 Z647 79)⟩,⟨Z1399,Z4976,Z1399,Z1399⟩,⟨(R u36 Z2262 36),Z5857,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R Z3225 u118 118),(R Z6868 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R Z6999 u118 118),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4424,Z7587,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5191,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6276 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3703,(R Z7115 u116 116),(R u15 Z305 15)⟩,⟨(R u22 Z1096 22),Z4634,(R (R Z7715 u104 104) u116 116),(R u22 Z1096 22)⟩,⟨Z1880,Z5515,Z1880,Z1880⟩,⟨Z2871,(R (R Z6643 u104 104) u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u106 Z505 106),(R Z3984 u84 84),Z7227,(R u106 Z505 106)⟩,⟨Z1315,Z4848,Z1315,Z1315⟩,⟨Z2050,(R Z5727 u96 96),Z2050,Z2050⟩,⟨Z3086,(R Z6777 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z702,Z4178,(R Z7359 u116 116),Z702⟩,⟨Z1415,Z5021,Z1415,Z1415⟩,⟨(R u110 Z2377 110),Z5968,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3252 127),Z6901,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3274 63),(R Z6927 u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z732 15),(R Z4234 u84 84),(R Z7427 u104 104),(R u15 Z732 15)⟩,⟨Z1490,(R Z5061 u84 84),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6064,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R Z189 u100 100),Z3557,(R (R Z7028 u108 108) u116 116),(R Z189 u100 100)⟩,⟨Z939,Z4482,(R (R Z7630 u116 116) u118 118),Z939⟩,⟨(R Z1737 u42 42),(R Z5244 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u36 Z2655 36),Z6456,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z375,Z3765,(R (R Z7153 u104 104) u108 108),Z375⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z4708,(R (R Z7749 u104 104) u108 108),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z1931,Z5573,Z1931,Z1931⟩,⟨Z2965,(R Z6708 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z577,Z4064,(R Z7254 u116 116),Z577⟩,⟨Z1335,Z4892,Z1335,Z1335⟩,⟨(R u110 (R u106 Z2181 106) 110),Z5802,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u63 Z3128 63),Z6819,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,Z6961,(R u1 Z37 1)⟩,⟨(R u79 Z752 79),(R Z4326 u96 96),Z7453,(R u79 Z752 79)⟩,⟨Z1507,Z5118,Z1507,Z1507⟩,⟨(R u49 Z2511 49),(R Z6143 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,(R Z7051 u118 118),(R u65 Z237 65)⟩,⟨Z980,(R Z4534 u96 96),(R Z7655 u108 108),Z980⟩,⟨Z1817,(R Z5279 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2745 113),Z6532,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3847,Z7180,(R u1 Z426 1)⟩,⟨Z1274,Z4756,(R (R Z7777 u104 104) u108 108),Z1274⟩,⟨Z1999,Z5623,Z1999,Z1999⟩,⟨Z3002,Z6731,Z3002,Z3002⟩⟩,⟨⟨(R Z614 u108 108),Z4106,(R Z7277 u104 104),(R Z614 u108 108)⟩,⟨Z1381,(R (R Z4926 u84 84) u96 96),Z1381,Z1381⟩,⟨(R Z2238 u108 108),Z5829,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3195,(R Z6846 u118 118),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3437,(R Z6985 u104 104),(R u65 Z69 65)⟩,⟨(R u79 Z786 79),(R Z4378 u96 96),Z7567,(R u79 Z786 79)⟩,⟨Z1536,Z5161,Z1536,Z1536⟩,⟨(R u113 Z2535 113),(R Z6207 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z284,Z3661,Z7096,Z284⟩,⟨(R Z1072 u86 86),Z4604,Z7691,(R Z1072 u86 86)⟩,⟨(R u36 Z1834 36),(R Z5309 u84 84),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2826 63),(R Z6596 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z484 u42 42),Z3876,Z7201,(R Z484 u42 42)⟩,⟨Z1298,(R Z4815 u96 96),(R (R Z7826 u104 104) u108 108),Z1298⟩,⟨Z2038,Z5694,Z2038,Z2038⟩,⟨(R u127 Z3049 127),(R Z6757 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4148 u96 96),Z7333,(R u79 Z658 79)⟩,⟨Z1403,Z4982,Z1403,Z1403⟩,⟨(R Z2318 u46 46),Z5863,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3235 63),(R Z6882 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,(R Z7004 u108 108),(R u65 Z127 65)⟩,⟨(R u22 Z876 22),Z4440,(R Z7594 u116 116),(R u22 Z876 22)⟩,⟨(R Z1628 u24 24),(R Z5218 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2551 49),Z6308,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3719,Z7119,(R u15 Z317 15)⟩,⟨Z1129,Z4642,(R (R Z7725 u108 108) u118 118),Z1129⟩,⟨Z1896,Z5531,Z1896,Z1896⟩,⟨(R Z2884 u24 24),(R Z6651 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4006 u96 96),(R Z7235 u116 116),(R u15 Z519 15)⟩,⟨Z1319,(R Z4856 u96 96),Z1319,Z1319⟩,⟨(R Z2104 u42 42),(R Z5738 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3092,Z6782,Z3092,Z3092⟩⟩,⟨⟨Z708,Z4186,(R (R Z7378 u104 104) u108 108),Z708⟩,⟨Z1430,Z5026,Z1430,Z1430⟩,⟨(R u110 (R u106 Z2381 106) 110),Z5992,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3257 127),Z6906,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3295 127),Z6934,(R u65 Z24 65)⟩,⟨(R u15 Z737 15),(R Z4239 u84 84),Z7436,(R u15 Z737 15)⟩,⟨Z1494,(R Z5068 u84 84),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6084 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3566,(R Z7035 u116 116),(R (R Z193 u84 84) u100 100)⟩,⟨Z960,Z4498,(R Z7638 u108 108),Z960⟩,⟨(R Z1761 u100 100),(R Z5254 u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u36 Z2666 36),(R Z6474 u108 108),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z379 u24 24),Z3794,(R Z7160 u116 116),(R Z379 u24 24)⟩,⟨Z1239,Z4716,(R Z7754 u108 108),Z1239⟩,⟨Z1940,Z5581,Z1940,Z1940⟩,⟨(R Z2986 u42 42),Z6715,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z585,Z4072,(R Z7260 u108 108),Z585⟩,⟨Z1339,Z4899,Z1339,Z1339⟩,⟨Z2191,Z5807,Z2191,Z2191⟩,⟨(R u63 Z3139 63),(R Z6827 u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3393,(R Z6969 u118 118),(R u1 Z41 1)⟩,⟨(R u79 Z757 79),Z4340,Z7460,(R u79 Z757 79)⟩,⟨(R u22 Z1511 22),Z5134,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2518 49),(R Z6152 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z247,Z3617,Z7058,Z247⟩,⟨Z990,(R Z4539 u96 96),(R (R Z7668 u104 104) u108 108),Z990⟩,⟨(R u36 Z1822 36),(R Z5284 u84 84),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u22 Z2763 22),(R Z6551 u108 108),(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R u65 Z441 65),Z3858,(R Z7186 u118 118),(R u65 Z441 65)⟩,⟨Z1286,Z4767,(R (R Z7789 u108 108) u118 118),Z1286⟩,⟨(R Z2024 u104 104),Z5641,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3006,Z6738,Z3006,Z3006⟩⟩,⟨⟨Z618,Z4116,(R (R Z7285 u108 108) u118 118),Z618⟩,⟨Z1390,(R Z4934 u84 84),Z1390,Z1390⟩,⟨Z2248,Z5833,Z2248,Z2248⟩,⟨(R Z3201 u46 46),(R Z6853 u116 116),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨Z88,Z3456,(R Z6990 u118 118),Z88⟩,⟨(R Z810 u96 96),Z4392,Z7572,(R Z810 u96 96)⟩,⟨(R Z1549 u96 96),Z5167,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2539 113),(R Z6223 u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3680,Z7101,(R Z294 u86 86)⟩,⟨(R u22 Z1082 22),Z4610,Z7697,(R u22 Z1082 22)⟩,⟨(R u36 Z1838 36),(R Z5432 u96 96),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z2841 127),(R Z6611 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u106 Z489 106),Z3881,Z7218,(R u106 Z489 106)⟩,⟨Z1302,Z4825,(R (R Z7834 u108 108) u116 116),Z1302⟩,⟨(R u36 Z2042 36),Z5706,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z3057 127),Z6763,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,Z4156,(R Z7341 u118 118),Z671⟩,⟨Z1407,Z5000,Z1407,Z1407⟩,⟨(R u110 Z2328 110),Z5870,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3240 63),Z6888,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨Z139,Z3510,(R Z7009 u104 104),Z139⟩,⟨(R (R Z911 u84 84) u86 86),Z4452,Z7599,(R (R Z911 u84 84) u86 86)⟩,⟨Z1659,(R Z5226 u84 84),Z1659,Z1659⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z6332 u108 108),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3735,(R Z7125 u116 116),(R u79 Z331 79)⟩,⟨(R u88 Z1156 88),Z4676,(R Z7732 u118 118),(R u88 Z1156 88)⟩,⟨Z1901,(R Z5539 u96 96),Z1901,Z1901⟩,⟨(R u49 Z2920 49),(R Z6664 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z539 79),Z4018,Z7239,(R u79 Z539 79)⟩,⟨Z1323,Z4870,Z1323,Z1323⟩,⟨(R u106 Z2112 106),(R Z5747 u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3096,(R Z6786 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u110 Z713 110),(R Z4197 u84 84),(R Z7383 u108 108),(R u110 Z713 110)⟩,⟨(R Z1443 u96 96),Z5032,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z6004 u104 104),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u127 Z3261 127),(R Z6910 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3317,Z6938,(R u65 Z28 65)⟩,⟨(R u79 Z744 79),(R Z4246 u84 84),(R Z7442 u118 118),(R u79 Z744 79)⟩,⟨Z1499,(R Z5072 u84 84),Z1499,Z1499⟩,⟨Z2454,Z6108,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z201 1),Z3578,Z7040,(R u1 Z201 1)⟩,⟨(R Z966 u84 84),Z4510,Z7643,(R Z966 u84 84)⟩,⟨(R u36 Z1774 36),(R (R Z5260 u84 84) u96 96),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2701 49),Z6492,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z390,Z3823,(R (R Z7170 u116 116) u118 118),Z390⟩,⟨Z1259,Z4726,(R Z7762 u108 108),Z1259⟩,⟨(R Z1948 u46 46),Z5586,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2990 u42 42),Z6721,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z594,(R Z4080 u96 96),Z7266,Z594⟩,⟨Z1363,(R Z4910 u96 96),Z1363,Z1363⟩,⟨Z2204,Z5813,Z2204,Z2204⟩,⟨(R u127 Z3154 127),(R Z6834 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3399,Z6973,(R u1 Z45 1)⟩,⟨(R u15 Z762 15),Z4356,(R (R Z7469 u104 104) u108 108),(R u15 Z762 15)⟩,⟨(R u22 Z1515 22),(R Z5139 u96 96),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2527 113),Z6172,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3632,Z7071,(R u22 Z261 22)⟩,⟨Z1023,(R Z4546 u96 96),(R Z7673 u108 108),Z1023⟩,⟨(R u36 Z1826 36),(R Z5299 u84 84),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u22 Z2769 22),(R Z6564 u118 118),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z450 65),Z3862,Z7191,(R u65 Z450 65)⟩,⟨Z1290,(R Z4775 u84 84),(R (R Z7801 u104 104) u118 118),Z1290⟩,⟨Z2029,Z5650,Z2029,Z2029⟩,⟨(R u106 Z3010 106),Z6747,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4124 u84 84),(R Z7292 u118 118),(R u15 Z633 15)⟩,⟨Z1395,(R Z4968 u96 96),Z1395,Z1395⟩,⟨Z2252,Z5853,Z2252,Z2252⟩,⟨(R u110 Z3213 110),(R Z6861 u118 118),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,(R Z6994 u104 104),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4408,Z7580,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5180,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),Z6248,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3686,Z7106,(R Z298 u86 86)⟩,⟨(R u22 Z1086 22),Z4617,(R Z7703 u118 118),(R u22 Z1086 22)⟩,⟨(R u36 Z1844 36),(R Z5460 u96 96),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u127 Z2850 127),(R Z6631 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z499,Z3898,(R Z7222 u108 108),Z499⟩,⟨Z1306,Z4834,(R (R Z7847 u108 108) u116 116),Z1306⟩,⟨Z2046,(R Z5721 u96 96),Z2046,Z2046⟩,⟨Z3068,Z6769,Z3068,Z3068⟩⟩,⟨⟨(R Z694 u46 46),Z4170,(R Z7351 u118 118),(R Z694 u46 46)⟩,⟨Z1411,(R Z5008 u96 96),Z1411,Z1411⟩,⟨Z2341,Z5956,Z2341,Z2341⟩,⟨(R u127 Z3248 127),Z6895,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z158,Z3528,(R Z7014 u118 118),Z158⟩,⟨(R Z915 u86 86),Z4462,(R (R Z7613 u104 104) u108 108),(R Z915 u86 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5231 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z6412,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3756,(R Z7132 u108 108),(R u79 Z341 79)⟩,⟨(R u88 Z1162 88),Z4686,(R Z7738 u116 116),(R u88 Z1162 88)⟩,⟨Z1920,Z5553,Z1920,Z1920⟩,⟨(R u49 Z2932 49),(R (R Z6680 u108 108) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z550 79),Z4036,(R Z7245 u116 116),(R u79 Z550 79)⟩,⟨Z1327,Z4874,Z1327,Z1327⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z5751 u96 96),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6792,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u110 Z717 110),(R Z4204 u84 84),(R Z7391 u108 108),(R u110 Z717 110)⟩,⟨Z1452,Z5047,Z1452,Z1452⟩,⟨(R u110 Z2389 110),(R Z6020 u116 116),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u63 Z3266 63),(R Z6915 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3271 63),Z6922,(R u1 Z9 1)⟩,⟨(R u15 Z729 15),(R Z4222 u84 84),Z7423,(R u15 Z729 15)⟩,⟨Z1479,Z5055,Z1479,Z1479⟩,⟨(R u110 Z2394 110),Z6052,(R u110 Z2394 110),(R u110 Z2394 110)⟩⟩,⟨⟨Z172,Z3542,(R Z7024 u116 116),Z172⟩,⟨Z927,(R Z4472 u96 96),(R (R Z7624 u108 108) u116 116),Z927⟩,⟨Z1712,(R Z5238 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R Z6444 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z353,Z3762,(R Z7140 u108 108),Z353⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4698,(R Z7745 u116 116),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z1927,Z5562,Z1927,Z1927⟩,⟨(R u113 Z2955 113),(R (R Z6703 u116 116) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z562,Z4050,(R Z7250 u104 104),Z562⟩,⟨Z1332,Z4882,Z1332,Z1332⟩,⟨(R u106 Z2172 106),Z5793,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6815 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3324,Z6945,(R u65 Z34 65)⟩,⟨(R u79 Z749 79),Z4316,(R Z7448 u108 108),(R u79 Z749 79)⟩,⟨Z1504,Z5113,Z1504,Z1504⟩,⟨Z2479,Z6128,Z2479,Z2479⟩⟩,⟨⟨(R u65 Z226 65),Z3593,(R Z7046 u104 104),(R u65 Z226 65)⟩,⟨Z974,(R Z4524 u96 96),(R Z7649 u116 116),Z974⟩,⟨(R Z1813 u100 100),(R (R Z5266 u84 84) u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2739 113),Z6512,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z406,Z3831,Z7177,Z406⟩,⟨Z1267,Z4749,(R Z7774 u118 118),Z1267⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5604 u96 96),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u106 Z2997 106),(R Z6728 u116 116),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z608,Z4100,(R (R Z7273 u104 104) u108 108),Z608⟩,⟨Z1371,(R Z4923 u84 84),Z1371,Z1371⟩,⟨Z2235,Z5825,Z2235,Z2235⟩,⟨Z3177,(R Z6841 u104 104),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3420,(R Z6980 u118 118),(R u65 Z66 65)⟩,⟨(R u15 Z767 15),Z4372,(R (R Z7481 u108 108) u118 118),(R u15 Z767 15)⟩,⟨(R u22 Z1520 22),Z5157,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2532 113),Z6196,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z275,Z3654,(R Z7079 u116 116),Z275⟩,⟨Z1064,Z4590,(R Z7687 u118 118),Z1064⟩,⟨(R u36 Z1831 36),(R Z5305 u84 84),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2814 63),(R Z6584 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z480,Z3873,(R Z7197 u108 108),Z480⟩,⟨Z1295,Z4800,(R (R Z7820 u104 104) u116 116),Z1295⟩,⟨(R u36 Z2035 36),(R Z5662 u96 96),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z3025 63),Z6754,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4142,(R Z7305 u118 118),(R u79 Z648 79)⟩,⟨Z1400,Z4977,Z1400,Z1400⟩,⟨Z2295,Z5858,Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R (R Z6875 u108 108) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3493,Z7000,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4426 u96 96),Z7588,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5192,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6284 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3704,(R Z7116 u118 118),(R u15 Z308 15)⟩,⟨(R (R u22 Z1097 22) u24 24),Z4636,(R (R Z7716 u104 104) u118 118),(R (R u22 Z1097 22) u24 24)⟩,⟨Z1892,Z5519,Z1892,Z1892⟩,⟨(R Z2881 u24 24),(R (R Z6644 u104 104) u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z506,Z3996,Z7228,Z506⟩,⟨Z1316,(R Z4850 u96 96),Z1316,Z1316⟩,⟨Z2083,(R Z5728 u96 96),Z2083,Z2083⟩,⟨Z3087,Z6778,Z3087,Z3087⟩⟩,⟨⟨Z705,Z4180,(R Z7360 u118 118),Z705⟩,⟨Z1418,Z5023,Z1418,Z1418⟩,⟨(R u110 Z2378 110),Z5984,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3253 127),Z6902,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3291 127),(R Z6929 u116 116),(R u65 Z21 65)⟩,⟨(R u15 Z734 15),(R Z4236 u84 84),(R Z7429 u108 108),(R u15 Z734 15)⟩,⟨Z1491,(R (R Z5062 u84 84) u96 96),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6068,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3559,(R (R Z7029 u108 108) u118 118),(R (R Z190 u84 84) u100 100)⟩,⟨Z940,Z4490,(R Z7631 u116 116),Z940⟩,⟨(R u106 Z1755 106),(R Z5245 u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u36 Z2661 36),Z6460,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R Z376 u24 24),Z3771,(R (R Z7155 u104 104) u116 116),(R Z376 u24 24)⟩,⟨Z1235,Z4710,(R (R Z7751 u104 104) u116 116),Z1235⟩,⟨Z1934,Z5575,Z1934,Z1934⟩,⟨Z2966,(R Z6712 u118 118),Z2966,Z2966⟩⟩,⟨⟨Z579,Z4066,(R Z7255 u118 118),Z579⟩,⟨Z1336,Z4894,Z1336,Z1336⟩,⟨(R u106 Z2182 106),Z5803,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3136 63),(R Z6822 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,Z6962,(R u1 Z38 1)⟩,⟨(R u79 Z753 79),(R Z4328 u96 96),(R Z7454 u104 104),(R u79 Z753 79)⟩,⟨(R u22 Z1508 22),Z5125,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2514 49),(R Z6144 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3614,Z7052,(R u65 Z238 65)⟩,⟨Z984,(R Z4536 u96 96),(R Z7657 u116 116),Z984⟩,⟨(R u36 Z1819 36),(R Z5281 u84 84),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u22 Z2757 22),Z6536,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u65 Z434 65),Z3848,(R Z7181 u104 104),(R u65 Z434 65)⟩,⟨Z1282,(R Z4757 u96 96),(R (R Z7779 u104 104) u116 116),Z1282⟩,⟨Z2001,Z5628,Z2001,Z2001⟩,⟨(R u106 Z3003 106),Z6733,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z615 u108 108),Z4108,(R Z7278 u108 108),(R Z615 u108 108)⟩,⟨Z1382,(R Z4928 u84 84),Z1382,Z1382⟩,⟨(R Z2240 u108 108),Z5830,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3198 u46 46),Z6847,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,Z6986,(R u65 Z70 65)⟩,⟨(R u79 Z789 79),(R Z4380 u96 96),Z7568,(R u79 Z789 79)⟩,⟨Z1545,Z5162,Z1545,Z1545⟩,⟨(R u113 Z2536 113),Z6212,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z286,Z3665,Z7097,Z286⟩,⟨(R Z1074 u86 86),Z4605,(R Z7692 u108 108),(R Z1074 u86 86)⟩,⟨(R u36 Z1835 36),(R Z5310 u84 84),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u127 Z2834 127),Z6600,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z485 u42 42),Z3878,Z7215,(R Z485 u42 42)⟩,⟨Z1299,Z4818,(R (R (R Z7830 u104 104) u116 116) u118 118),Z1299⟩,⟨Z2039,Z5696,Z2039,Z2039⟩,⟨(R u127 Z3050 127),(R Z6759 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4153,(R Z7336 u104 104),(R u79 Z659 79)⟩,⟨Z1404,Z4988,Z1404,Z1404⟩,⟨(R Z2319 u46 46),Z5864,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3237 63),Z6884,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,(R Z7006 u116 116),(R u65 Z128 65)⟩,⟨(R u22 Z877 22),Z4446,(R Z7595 u118 118),(R u22 Z877 22)⟩,⟨Z1629,(R Z5222 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2575 113),Z6312,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3721,(R Z7121 u104 104),(R u15 Z318 15)⟩,⟨(R Z1150 u24 24),Z4644,(R Z7726 u108 108),(R Z1150 u24 24)⟩,⟨Z1897,(R Z5533 u96 96),Z1897,Z1897⟩,⟨(R Z2885 u24 24),(R Z6652 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4008 u96 96),(R Z7236 u118 118),(R u15 Z524 15)⟩,⟨Z1320,(R Z4857 u96 96),Z1320,Z1320⟩,⟨(R Z2107 u42 42),(R Z5739 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3093,Z6783,Z3093,Z3093⟩⟩,⟨⟨Z709,Z4188,(R (R Z7380 u104 104) u116 116),Z709⟩,⟨Z1436,Z5027,Z1436,Z1436⟩,⟨(R u110 Z2382 110),Z5996,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u127 Z3258 127),Z6907,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3296 127),Z6935,(R u65 Z25 65)⟩,⟨(R u15 Z741 15),(R Z4240 u84 84),(R Z7437 u104 104),(R u15 Z741 15)⟩,⟨Z1495,(R Z5069 u84 84),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6092 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z194,Z3572,(R Z7036 u118 118),Z194⟩,⟨Z961,Z4500,(R Z7640 u116 116),Z961⟩,⟨Z1765,(R Z5255 u84 84),Z1765,Z1765⟩,⟨(R u36 Z2667 36),(R Z6476 u108 108),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z380,Z3797,(R (R Z7164 u108 108) u116 116),Z380⟩,⟨Z1247,Z4718,(R Z7757 u118 118),Z1247⟩,⟨Z1943,Z5582,Z1943,Z1943⟩,⟨Z2987,Z6716,Z2987,Z2987⟩⟩,⟨⟨Z588,Z4074,(R Z7262 u116 116),Z588⟩,⟨Z1340,Z4900,Z1340,Z1340⟩,⟨Z2193,Z5808,Z2193,Z2193⟩,⟨(R u63 Z3140 63),Z6829,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3394,Z6970,(R u1 Z42 1)⟩,⟨(R u15 Z759 15),Z4348,(R Z7461 u104 104),(R u15 Z759 15)⟩,⟨Z1512,Z5135,Z1512,Z1512⟩,⟨(R u49 Z2524 49),(R Z6159 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u22 Z250 22),Z3618,(R Z7065 u116 116),(R u22 Z250 22)⟩,⟨(R Z991 u24 24),(R Z4540 u96 96),(R (R Z7670 u104 104) u116 116),(R Z991 u24 24)⟩,⟨(R u36 Z1823 36),(R Z5288 u84 84),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u22 Z2766 22),(R Z6552 u108 108),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u65 Z446 65),Z3859,Z7187,(R u65 Z446 65)⟩,⟨Z1287,(R Z4770 u84 84),(R (R Z7794 u116 116) u118 118),Z1287⟩,⟨(R Z2025 u104 104),Z5643,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3007 106),(R Z6741 u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z621 15),Z4118,(R Z7286 u108 108),(R u15 Z621 15)⟩,⟨Z1392,(R Z4935 u84 84),Z1392,Z1392⟩,⟨Z2249,Z5834,Z2249,Z2249⟩,⟨(R Z3202 u46 46),(R Z6854 u118 118),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3458,Z6991,(R u1 Z89 1)⟩,⟨Z811,Z4400,(R Z7573 u108 108),Z811⟩,⟨(R (R Z1550 u86 86) u96 96),Z5168,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2540 113),(R Z6228 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z295,Z3682,(R Z7102 u108 108),Z295⟩,⟨(R u22 Z1083 22),Z4612,(R Z7698 u104 104),(R u22 Z1083 22)⟩,⟨(R u36 Z1839 36),Z5439,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u127 Z2846 127),(R Z6612 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u106 Z495 106),Z3882,Z7219,(R u106 Z495 106)⟩,⟨Z1303,Z4826,(R Z7836 u108 108),Z1303⟩,⟨(R u36 Z2043 36),(R Z5717 u96 96),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z3061 127),Z6764,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z676,Z4158,(R Z7346 u104 104),Z676⟩,⟨Z1408,Z5001,Z1408,Z1408⟩,⟨(R u110 Z2329 110),Z5871,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3241 63),Z6890,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z141,Z3512,Z7010,Z141⟩,⟨(R (R Z912 u84 84) u86 86),Z4454,(R Z7602 u116 116),(R (R Z912 u84 84) u86 86)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5227 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,(R Z6344 u118 118),Z2594,Z2594⟩⟩,⟨⟨(R u79 Z334 79),Z3738,(R Z7126 u118 118),(R u79 Z334 79)⟩,⟨(R u88 Z1158 88),Z4678,Z7733,(R u88 Z1158 88)⟩,⟨Z1911,(R Z5540 u96 96),Z1911,Z1911⟩,⟨(R u49 Z2921 49),(R Z6668 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z543 79),Z4028,Z7240,(R u79 Z543 79)⟩,⟨Z1324,Z4871,Z1324,Z1324⟩,⟨(R u106 Z2113 106),(R Z5748 u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3097,(R Z6788 u108 108),Z3097,Z3097⟩⟩,⟨⟨Z714,(R Z4198 u84 84),(R Z7386 u118 118),Z714⟩,⟨(R (R Z1445 u84 84) u96 96),Z5033,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z6011 u108 108),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3263 127),Z6911,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3318,(R Z6939 u104 104),(R u65 Z29 65)⟩,⟨(R u79 Z745 79),(R Z4248 u84 84),Z7444,(R u79 Z745 79)⟩,⟨Z1500,Z5103,Z1500,Z1500⟩,⟨(R Z2475 u46 46),Z6110,(R Z2475 u46 46),(R Z2475 u46 46)⟩⟩,⟨⟨(R u1 Z207 1),Z3582,Z7041,(R u1 Z207 1)⟩,⟨(R Z967 u84 84),Z4512,Z7644,(R Z967 u84 84)⟩,⟨Z1782,(R (R Z5262 u84 84) u96 96),Z1782,Z1782⟩,⟨(R u49 Z2706 49),Z6496,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3826,(R Z7171 u116 116),(R u88 Z391 88)⟩,⟨Z1260,Z4728,(R (R Z7766 u116 116) u118 118),Z1260⟩,⟨(R u110 Z1955 110),(R Z5587 u96 96),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2991 u42 42),Z6722,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z599,Z4086,(R Z7267 u108 108),Z599⟩,⟨Z1364,Z4912,Z1364,Z1364⟩,⟨Z2212,Z5814,Z2212,Z2212⟩,⟨(R u127 Z3163 127),(R Z6836 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3412,Z6974,(R u65 Z62 65)⟩,⟨(R u15 Z763 15),Z4358,(R (R Z7471 u104 104) u116 116),(R u15 Z763 15)⟩,⟨Z1516,(R Z5144 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2528 113),Z6176,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z262,Z3635,Z7072,Z262⟩,⟨(R u22 Z1025 22),(R Z4548 u96 96),(R (R Z7679 u108 108) u116 116),(R u22 Z1025 22)⟩,⟨(R u36 Z1827 36),(R Z5300 u84 84),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u22 Z2771 22),Z6568,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u65 Z452 65),Z3863,Z7192,(R u65 Z452 65)⟩,⟨Z1291,(R Z4776 u84 84),(R Z7806 u118 118),Z1291⟩,⟨(R u36 Z2031 36),(R Z5654 u96 96),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u106 Z3011 106),Z6748,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z634 15),Z4130,Z7294,(R u15 Z634 15)⟩,⟨Z1396,Z4970,Z1396,Z1396⟩,⟨(R u36 Z2259 36),Z5854,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u110 Z3215 110),(R (R Z6864 u104 104) u108 108),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3465,Z6995,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4412,(R Z7581 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5187,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z6256,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z299 u86 86),Z3688,Z7107,(R Z299 u86 86)⟩,⟨(R u22 Z1093 22),Z4620,Z7706,(R u22 Z1093 22)⟩,⟨Z1871,(R Z5462 u96 96),Z1871,Z1871⟩,⟨(R u127 Z2852 127),(R Z6632 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u106 Z500 106),Z3976,(R Z7224 u116 116),(R u106 Z500 106)⟩,⟨Z1307,Z4836,(R (R Z7848 u108 108) u118 118),Z1307⟩,⟨(R u36 Z2047 36),(R Z5722 u96 96),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3071,(R Z6772 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z695 u46 46),Z4172,Z7354,(R Z695 u46 46)⟩,⟨Z1412,(R Z5009 u96 96),Z1412,Z1412⟩,⟨Z2347,Z5959,Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R Z6896 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3536,(R (R Z7017 u104 104) u108 108),(R u36 Z159 36)⟩,⟨Z917,Z4464,(R (R Z7615 u104 104) u116 116),Z917⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5232 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6416,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3758,(R Z7134 u116 116),(R u79 Z343 79)⟩,⟨Z1171,Z4688,(R Z7739 u118 118),Z1171⟩,⟨Z1922,Z5555,Z1922,Z1922⟩,⟨(R u113 Z2940 113),(R (R Z6683 u108 108) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4038,(R Z7246 u118 118),(R u79 Z551 79)⟩,⟨Z1328,Z4878,Z1328,Z1328⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z5752 u96 96),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R Z3119 u116 116),Z6807,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z718,(R Z4206 u84 84),(R (R Z7395 u116 116) u118 118),Z718⟩,⟨Z1470,Z5049,Z1470,Z1470⟩,⟨(R u110 Z2390 110),Z6028,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u63 Z3267 63),Z6916,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3272 63),(R Z6925 u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z730 15),(R Z4224 u84 84),Z7424,(R u15 Z730 15)⟩,⟨Z1481,(R Z5059 u84 84),Z1481,Z1481⟩,⟨(R u110 Z2398 110),Z6056,(R u110 Z2398 110),(R u110 Z2398 110)⟩⟩,⟨⟨Z178,Z3553,(R Z7025 u118 118),Z178⟩,⟨Z937,Z4478,(R (R Z7625 u108 108) u118 118),Z937⟩,⟨(R u36 Z1724 36),(R Z5241 u84 84),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u113 Z2636 113),Z6448,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z366,Z3763,Z7144,Z366⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4704,(R Z7746 u118 118),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z1928,Z5563,Z1928,Z1928⟩,⟨(R u113 Z2956 113),(R (R Z6704 u116 116) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z565,Z4052,Z7251,Z565⟩,⟨Z1333,Z4889,Z1333,Z1333⟩,⟨(R u110 (R u106 Z2179 106) 110),Z5794,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3124,(R Z6816 u118 118),Z3124,Z3124⟩⟩⟩,⟨⟨⟨Z35,Z3325,Z6959,Z35⟩,⟨(R u79 Z750 79),Z4320,(R Z7450 u116 116),(R u79 Z750 79)⟩,⟨(R u22 Z1505 22),Z5114,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6132,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3594,(R Z7048 u108 108),(R u65 Z227 65)⟩,⟨Z978,(R Z4530 u96 96),(R Z7650 u118 118),Z978⟩,⟨(R Z1814 u100 100),(R (R Z5267 u84 84) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2743 113),(R Z6516 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3832,Z7178,(R u1 Z414 1)⟩,⟨Z1268,(R Z4751 u84 84),Z7775,Z1268⟩,⟨Z1978,(R Z5605 u96 96),Z1978,Z1978⟩,⟨Z2998,(R Z6729 u118 118),Z2998,Z2998⟩⟩,⟨⟨Z612,Z4102,(R (R Z7275 u104 104) u116 116),Z612⟩,⟨Z1375,(R Z4924 u84 84),Z1375,Z1375⟩,⟨(R Z2236 u108 108),Z5826,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3182,(R Z6843 u108 108),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,Z6983,(R u65 Z67 65)⟩,⟨(R u15 Z768 15),Z4374,(R (R Z7486 u116 116) u118 118),(R u15 Z768 15)⟩,⟨Z1532,Z5159,Z1532,Z1532⟩,⟨(R u113 Z2533 113),Z6200,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z277,Z3656,(R Z7080 u118 118),Z277⟩,⟨(R Z1070 u86 86),Z4592,Z7688,(R Z1070 u86 86)⟩,⟨(R u36 Z1832 36),(R Z5307 u84 84),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u63 Z2815 63),(R Z6591 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z482 u42 42),Z3874,(R Z7199 u116 116),(R Z482 u42 42)⟩,⟨Z1296,(R Z4802 u96 96),(R (R (R Z7824 u104 104) u108 108) u116 116),Z1296⟩,⟨(R u36 Z2036 36),Z5679,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z3037 63),Z6755,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4144,Z7306,(R u79 Z656 79)⟩,⟨Z1401,Z4978,Z1401,Z1401⟩,⟨Z2312,Z5861,Z2312,Z2312⟩,⟨(R u63 Z3233 63),(R (R Z6876 u108 108) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,Z7001,(R u65 Z118 65)⟩,⟨Z864,(R Z4428 u96 96),(R Z7590 u104 104),Z864⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5211 u84 84) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),Z6292,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3706,Z7117,(R u15 Z309 15)⟩,⟨(R (R u22 Z1098 22) u24 24),Z4638,(R Z7717 u104 104),(R (R u22 Z1098 22) u24 24)⟩,⟨Z1893,(R Z5521 u96 96),Z1893,Z1893⟩,⟨(R Z2882 u24 24),(R (R Z6647 u104 104) u118 118),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z512,Z4000,(R Z7231 u104 104),Z512⟩,⟨Z1317,(R Z4851 u96 96),Z1317,Z1317⟩,⟨Z2095,(R Z5729 u96 96),Z2095,Z2095⟩,⟨Z3089,Z6780,Z3089,Z3089⟩⟩,⟨⟨(R u110 Z706 110),Z4182,(R Z7365 u108 108),(R u110 Z706 110)⟩,⟨Z1423,Z5024,Z1423,Z1423⟩,⟨(R u110 (R u106 Z2379 106) 110),Z5988,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u127 Z3254 127),Z6904,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3292 127),(R Z6930 u118 118),(R u65 Z22 65)⟩,⟨(R u15 Z735 15),(R Z4237 u84 84),(R Z7431 u116 116),(R u15 Z735 15)⟩,⟨Z1492,(R Z5064 u84 84),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6075 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3560,(R Z7030 u108 108),(R (R Z191 u84 84) u100 100)⟩,⟨Z941,Z4492,(R Z7632 u118 118),Z941⟩,⟨(R u106 Z1756 106),(R (R Z5247 u84 84) u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u36 Z2664 36),Z6464,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z377 u24 24),Z3773,(R (R Z7156 u104 104) u118 118),(R Z377 u24 24)⟩,⟨Z1236,Z4712,(R (R Z7752 u104 104) u118 118),Z1236⟩,⟨Z1936,Z5577,Z1936,Z1936⟩,⟨Z2976,Z6713,Z2976,Z2976⟩⟩,⟨⟨Z580,Z4068,Z7256,Z580⟩,⟨Z1337,Z4895,Z1337,Z1337⟩,⟨(R (R u106 Z2186 106) u108 108),Z5804,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3137 63),(R Z6824 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3357,(R Z6966 u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z754 79),Z4334,(R Z7458 u116 116),(R u79 Z754 79)⟩,⟨(R u22 Z1509 22),(R Z5127 u96 96),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2515 49),Z6148,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3615,Z7053,(R u65 Z239 65)⟩,⟨Z985,(R Z4537 u96 96),(R Z7662 u108 108),Z985⟩,⟨(R u36 Z1820 36),(R Z5282 u84 84),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2761,(R Z6543 u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z437 65),Z3849,(R Z7183 u108 108),(R u65 Z437 65)⟩,⟨Z1283,Z4759,(R (R Z7780 u104 104) u118 118),Z1283⟩,⟨Z2002,Z5629,Z2002,Z2002⟩,⟨Z3004,Z6735,Z3004,Z3004⟩⟩,⟨⟨(R Z616 u108 108),Z4112,Z7282,(R Z616 u108 108)⟩,⟨Z1388,(R Z4931 u84 84),Z1388,Z1388⟩,⟨Z2241,Z5831,Z2241,Z2241⟩,⟨Z3199,(R Z6849 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3454,(R Z6987 u108 108),(R u65 Z71 65)⟩,⟨(R u79 Z791 79),Z4388,Z7569,(R u79 Z791 79)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5163,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2537 113),(R Z6215 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z288,Z3672,Z7098,Z288⟩,⟨Z1075,Z4606,(R Z7694 u116 116),Z1075⟩,⟨(R u36 Z1836 36),(R Z5311 u84 84),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u127 Z2837 127),(R Z6603 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z486,Z3879,Z7216,Z486⟩,⟨Z1300,Z4822,(R (R Z7831 u104 104) u116 116),Z1300⟩,⟨Z2040,Z5703,Z2040,Z2040⟩,⟨(R u127 Z3051 127),(R Z6761 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4154,(R Z7338 u108 108),(R u79 Z660 79)⟩,⟨Z1405,Z4989,Z1405,Z1405⟩,⟨(R u110 Z2326 110),Z5865,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3238 63),Z6885,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3503,(R Z7007 u118 118),(R u65 Z129 65)⟩,⟨Z878,Z4448,Z7596,Z878⟩,⟨(R Z1630 u24 24),(R Z5223 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2576 113),Z6316,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3722,Z7122,(R u15 Z320 15)⟩,⟨(R Z1153 u24 24),Z4646,(R (R Z7730 u116 116) u118 118),(R Z1153 u24 24)⟩,⟨Z1899,(R Z5536 u96 96),Z1899,Z1899⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6655 u108 108),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z530 15),Z4014,Z7237,(R u15 Z530 15)⟩,⟨Z1321,(R Z4858 u96 96),Z1321,Z1321⟩,⟨(R Z2108 u42 42),(R Z5741 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3094,Z6784,Z3094,Z3094⟩⟩,⟨⟨Z711,(R Z4194 u84 84),(R (R Z7381 u104 104) u118 118),Z711⟩,⟨(R (R Z1441 u84 84) u96 96),Z5028,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u110 Z2383 110),(R Z6001 u104 104),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3259 127),Z6908,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3298 127),Z6936,(R u65 Z26 65)⟩,⟨(R u79 Z742 79),(R Z4242 u84 84),(R Z7439 u108 108),(R u79 Z742 79)⟩,⟨Z1496,(R Z5070 u84 84),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6100,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3574,Z7037,(R u1 Z195 1)⟩,⟨(R Z964 u84 84),Z4506,(R Z7641 u118 118),(R Z964 u84 84)⟩,⟨(R u36 Z1770 36),(R Z5257 u84 84),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2669,(R Z6486 u118 118),Z2669,Z2669⟩⟩,⟨⟨(R u88 Z382 88),Z3810,(R (R Z7165 u108 108) u118 118),(R u88 Z382 88)⟩,⟨Z1248,Z4720,(R (R Z7760 u108 108) u116 116),Z1248⟩,⟨(R Z1945 u46 46),Z5583,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2988 u42 42),Z6719,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z590,Z4076,(R Z7263 u118 118),Z590⟩,⟨Z1341,(R Z4904 u84 84),Z1341,Z1341⟩,⟨Z2198,Z5811,Z2198,Z2198⟩,⟨(R u127 Z3151 127),Z6830,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3395,Z6971,(R u1 Z43 1)⟩,⟨(R u15 Z760 15),Z4350,(R Z7463 u108 108),(R u15 Z760 15)⟩,⟨Z1513,Z5136,Z1513,Z1513⟩,⟨(R u113 Z2525 113),(R Z6160 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z251,Z3619,(R Z7066 u118 118),Z251⟩,⟨(R Z995 u24 24),(R Z4542 u96 96),(R (R Z7671 u104 104) u118 118),(R Z995 u24 24)⟩,⟨(R u36 Z1824 36),(R Z5289 u84 84),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2767,(R Z6559 u116 116),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z447 65),Z3860,Z7189,(R u65 Z447 65)⟩,⟨Z1288,(R Z4771 u84 84),(R (R Z7798 u104 104) u108 108),Z1288⟩,⟨(R Z2027 u104 104),Z5647,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3008 106),(R Z6745 u116 116),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z622 15),Z4120,(R (R Z7290 u116 116) u118 118),(R u15 Z622 15)⟩,⟨Z1393,(R Z4936 u84 84),Z1393,Z1393⟩,⟨(R u36 Z2250 36),Z5835,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3203 u46 46),(R Z6856 u104 104),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3460,Z6992,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4404,(R Z7576 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1551 u86 86),Z5169,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2541,Z6232,Z2541,Z2541⟩⟩,⟨⟨(R Z296 u86 86),Z3683,(R Z7104 u116 116),(R Z296 u86 86)⟩,⟨(R u22 Z1084 22),Z4613,Z7699,(R u22 Z1084 22)⟩,⟨(R u36 Z1840 36),Z5450,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u127 Z2847 127),(R Z6620 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z497,Z3883,(R Z7220 u104 104),Z497⟩,⟨Z1304,(R Z4827 u96 96),(R (R Z7840 u116 116) u118 118),Z1304⟩,⟨Z2044,(R Z5719 u96 96),Z2044,Z2044⟩,⟨(R u127 Z3062 127),Z6767,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z688,Z4160,(R Z7348 u108 108),Z688⟩,⟨Z1409,(R Z5003 u96 96),Z1409,Z1409⟩,⟨(R u110 Z2330 110),Z5872,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3242 63),Z6891,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3514,(R Z7011 u108 108),(R u36 Z148 36)⟩,⟨(R (R Z913 u84 84) u86 86),Z4456,Z7604,(R (R Z913 u84 84) u86 86)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5229 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),Z6404,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3739,Z7127,(R u79 Z335 79)⟩,⟨(R u88 Z1159 88),Z4680,(R Z7734 u104 104),(R u88 Z1159 88)⟩,⟨Z1918,(R Z5541 u96 96),Z1918,Z1918⟩,⟨(R u49 Z2926 49),Z6672,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z544 79),Z4034,(R Z7241 u104 104),(R u79 Z544 79)⟩,⟨Z1325,Z4872,Z1325,Z1325⟩,⟨(R u106 Z2116 106),(R Z5749 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3101,(R Z6790 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u110 Z715 110),(R Z4199 u84 84),(R (R Z7389 u108 108) u116 116),(R u110 Z715 110)⟩,⟨(R (R Z1446 u84 84) u96 96),Z5043,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6012 u108 108),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨Z3264,(R Z6912 u108 108),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3319,(R Z6941 u108 108),(R u65 Z30 65)⟩,⟨(R u79 Z746 79),(R Z4250 u84 84),Z7445,(R u79 Z746 79)⟩,⟨Z1501,(R Z5104 u96 96),Z1501,Z1501⟩,⟨(R Z2476 u46 46),Z6120,(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R u1 Z213 1),Z3585,Z7042,(R u1 Z213 1)⟩,⟨Z969,(R Z4518 u96 96),(R Z7645 u104 104),Z969⟩,⟨Z1808,(R (R Z5263 u84 84) u96 96),Z1808,Z1808⟩,⟨(R u49 Z2707 49),Z6500,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3827,Z7173,(R u88 Z393 88)⟩,⟨Z1262,Z4732,(R Z7767 u116 116),Z1262⟩,⟨Z1957,Z5594,Z1957,Z1957⟩,⟨Z2992,Z6723,Z2992,Z2992⟩⟩,⟨⟨Z602,Z4088,(R Z7269 u116 116),Z602⟩,⟨Z1366,Z4917,Z1366,Z1366⟩,⟨Z2214,Z5815,Z2214,Z2214⟩,⟨(R u127 Z3165 127),(R Z6837 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3413,(R Z6975 u104 104),(R u65 Z63 65)⟩,⟨(R u15 Z764 15),Z4364,(R (R Z7472 u104 104) u118 118),(R u15 Z764 15)⟩,⟨(R u22 Z1517 22),(R Z5145 u96 96),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2529 113),Z6184,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3637,Z7073,(R u22 Z263 22)⟩,⟨(R u22 Z1031 22),(R Z4550 u96 96),(R (R Z7680 u108 108) u118 118),(R u22 Z1031 22)⟩,⟨(R u36 Z1828 36),(R Z5301 u84 84),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u22 Z2773 22),Z6572,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z455,Z3864,Z7193,Z455⟩,⟨Z1292,(R Z4778 u84 84),(R (R Z7809 u108 108) u116 116),Z1292⟩,⟨Z2032,(R Z5659 u96 96),Z2032,Z2032⟩,⟨Z3013,Z6749,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z645 79),Z4136,Z7295,(R u79 Z645 79)⟩,⟨Z1397,Z4973,Z1397,Z1397⟩,⟨(R u36 Z2260 36),Z5855,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u110 Z3219 110),(R (R Z6866 u104 104) u116 116),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,(R Z6996 u108 108),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4420,(R Z7583 u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5189,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2545 49),Z6260,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z300,Z3697,(R Z7111 u104 104),Z300⟩,⟨(R u22 Z1094 22),Z4628,(R Z7710 u118 118),(R u22 Z1094 22)⟩,⟨Z1873,Z5504,Z1873,Z1873⟩,⟨Z2855,(R (R Z6635 u104 104) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u106 Z501 106),Z3978,(R Z7225 u118 118),(R u106 Z501 106)⟩,⟨Z1308,(R Z4838 u96 96),(R (R Z7852 u116 116) u118 118),Z1308⟩,⟨(R u36 Z2048 36),(R Z5723 u96 96),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3073,(R Z6774 u108 108),Z3073,Z3073⟩⟩,⟨⟨(R Z696 u46 46),Z4174,(R Z7355 u104 104),(R Z696 u46 46)⟩,⟨Z1413,(R Z5010 u96 96),Z1413,Z1413⟩,⟨(R u110 (R u106 Z2375 106) 110),Z5960,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3250 127),(R Z6898 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3538,(R (R Z7019 u104 104) u116 116),(R u36 Z160 36)⟩,⟨Z922,Z4466,(R Z7617 u104 104),Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5233 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6423 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3759,(R Z7135 u118 118),(R u79 Z344 79)⟩,⟨Z1181,Z4692,(R Z7741 u104 104),Z1181⟩,⟨Z1923,Z5556,Z1923,Z1923⟩,⟨(R u113 Z2943 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4040,Z7247,(R u79 Z555 79)⟩,⟨Z1329,Z4879,Z1329,Z1329⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5790,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R Z3120 u108 108),Z6808,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4210 u84 84) u96 96),(R Z7396 u116 116),(R u15 Z726 15)⟩,⟨Z1471,Z5051,Z1471,Z1471⟩,⟨(R u110 (R u106 Z2391 106) 110),Z6032,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u63 Z3268 63),Z6917,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34438 ok34438)
