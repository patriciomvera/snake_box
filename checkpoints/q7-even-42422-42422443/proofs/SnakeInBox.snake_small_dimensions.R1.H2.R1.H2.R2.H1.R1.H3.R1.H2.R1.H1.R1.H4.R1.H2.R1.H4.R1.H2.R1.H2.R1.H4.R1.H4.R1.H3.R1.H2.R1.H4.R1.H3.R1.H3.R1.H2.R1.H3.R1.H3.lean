import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s38318 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309875) (lf 936839991085285384) (lf 90117)) (node (lf 1826977) (lf 1116992774085738550) (lf 1062963872409681958) (lf 1826977)) (node (lf 1581247) (lf 7527136358968959959068) (lf 1581247) (lf 1581247)) (node (lf 827465) (lf 105012487815176) (lf 827465) (lf 827465))) (node (node (lf 84122371432583) (lf 3539297) (lf 6125057699778824273932) (lf 84122371432583)) (node (lf 319497) (lf 981896882039767116) (lf 114361557991480) (lf 319497)) (node (lf 8043708269824413548682) (lf 9150548926545760272430) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 111063492804628) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 878301992559493136) (lf 91263491948564) (lf 13892706443)) (node (lf 102816485367955) (lf 7084369458605781860368) (lf 102816485367955) (lf 102816485367955)) (node (lf 12618104422856248672278) (lf 1116992771199664182) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 1004411579963850794) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 981891931620196380) (lf 7305712384087305895972) (lf 14429905047)) (node (lf 4362543159) (lf 9150404799263056248856) (lf 4362543159) (lf 4362543159)) (node (lf 2105569) (lf 927853678659469384) (lf 2105569) (lf 2105569)) (node (lf 3195139) (lf 108859436556358) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3473729) (lf 936846588155150344) (lf 1335435)) (node (lf 4362346521) (lf 1080966176089964602) (lf 114360618352682) (lf 4362346521)) (node (lf 565315) (lf 8855355975473992138780) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 105012755857420) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 3408241) (lf 8707610877302113878028) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 1080981571400237142) (lf 129756331606076) (lf 8633913991695749628042)) (node (lf 15906513101) (lf 8855274923874838855732) (lf 15906513101) (lf 15906513101)) (node (lf 7986896947) (lf 860285396368900132) (lf 7986896947) (lf 7986896947))) (node (node (lf 14026940559) (lf 1116982327450206224) (lf 114361155076116) (lf 14026940559)) (node (lf 64325524299827) (lf 927820693310603280) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 8265006138411358617658) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227553852) (lf 909832140035276850) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 101715631349897) (lf 107214061240366) (lf 90167738597412) (lf 101715631349897)) (node (lf 106115288719541) (lf 9298023787849274884120) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925349) (lf 1080987063388209224) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 129757338239058) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11074084997) (lf 3244363) (lf 74774575808520) (lf 11074084997)) (node (lf 303139) (lf 981890282822516800) (lf 114361155158066) (lf 303139)) (node (lf 98531217821735768226848834) (lf 9150395804158429397038) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314358860) (lf 891789698409218060) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 42333143932933) (lf 3187075) (lf 936849886958518284) (lf 42333143932933)) (node (lf 11142328850567594852390) (lf 1135039058432458864) (lf 129750157590596) (lf 11142328850567594852390)) (node (lf 8191291231262545068174) (lf 1080962874132201524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 122606553022500) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 918823944382414872) (lf 7785119764) (lf 3422740499)) (node (lf 101167217918116) (lf 6641530511643681980440) (lf 101167217918116) (lf 101167217918116)) (node (lf 2072795) (lf 9150666026733141884986) (lf 2072795) (lf 2072795)) (node (lf 2056431) (lf 13960208444) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 819754099167117364) (lf 765703200681836582) (lf 12550627475)) (node (lf 1531963) (lf 9298239960631389061144) (lf 1531963) (lf 1531963)) (node (lf 958565) (lf 9298239989218691383372) (lf 958565) (lf 958565)) (node (lf 3440925) (lf 7453115184498247565320) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 1062963870396416008) (lf 11208417415)) (node (lf 30239724199943) (lf 113262784528456) (lf 101159633649720) (lf 30239724199943)) (node (lf 1663051) (lf 8265006131814288850990) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 105014500835348) (lf 7584211023) (lf 7584211023))) (node (node (lf 7526974222789667537028) (lf 107214061027363) (lf 936859782563315724) (lf 7526974222789667537028)) (node (lf 1974465) (lf 7526974222785304559632) (lf 1974465) (lf 1974465)) (node (lf 1080978823360118928) (lf 9298276004821570879540) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9150697582724241866934) (lf 122606687125542) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182836931262867980292) (lf 810737553593761820) (lf 129750157590548) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 8855220865286147522584) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 9298077853035035983936) (lf 1826911) (lf 1826911)) (node (lf 8658034753) (lf 14966980676) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478020867438799962124) (lf 1116991674574110772) (lf 828753598686363686) (lf 10478020867438799962124)) (node (lf 35738222026805) (lf 8855247889082935050268) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449927719) (lf 1004379691844468744) (lf 7449927719) (lf 7449927719)) (node (lf 3424553) (lf 6567779555349635563528) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 155659) (lf 3506487) (lf 6789167505832317108232) (lf 155659)) (node (lf 1826971) (lf 864793393975787578) (lf 801734196724121642) (lf 1826971)) (node (lf 1581121) (lf 8265006121918684200988) (lf 1581121) (lf 1581121)) (node (lf 991305) (lf 909832137216704520) (lf 991305) (lf 991305))) (node (node (lf 79174032212100) (lf 3260771) (lf 7453223273088327909388) (lf 79174032212100)) (node (lf 466953) (lf 1080976073842098252) (lf 108856349327420) (lf 466953)) (node (lf 1679437) (lf 9150666020136072118318) (lf 1679437) (lf 1679437)) (node (lf 16175194349) (lf 12818464788) (lf 16175194349) (lf 16175194349))) (node (node (lf 7600842263877932630150) (lf 89619861930000) (lf 91267250044948) (lf 7600842263877932630150)) (node (lf 6863008549520194945170) (lf 9150404794865009737744) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553853078) (lf 9298077847537477845046) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250203) (lf 1062954526829281322) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759301653) (lf 1080971123422527516) (lf 828752495953510436) (lf 31337759301653)) (node (lf 8120639543) (lf 7527109335172172431384) (lf 8120639543) (lf 8120639543)) (node (lf 15101206689) (lf 1080976068271767624) (lf 15101206689) (lf 15101206689)) (node (lf 3293443) (lf 1062960575552520266) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3178821) (lf 828737102253850632) (lf 1089541)) (node (lf 6510092321) (lf 1135009371618508858) (lf 7453376411968333201450) (lf 6510092321)) (node (lf 1630403) (lf 9150593952646429409308) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 1004392886252634124) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 3539313) (lf 936842190377009164) (lf 13624254603)) (node (lf 11476967565) (lf 1008926176385433690) (lf 909835981346619460) (lf 11476967565)) (node (lf 61028197556295) (lf 7527136372163099492404) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 122606552842276) (lf 16846315699) (lf 16846315699))) (node (node (lf 114909770817677) (lf 734172511369134104) (lf 101159096746004) (lf 114909770817677)) (node (lf 33538930286629) (lf 1080943082922901520) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765696389844702937114) (lf 918836583665827898) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1056879) (lf 105015709040696) (lf 1056879) (lf 1056879))) (node (node (lf 828750302635278472) (lf 963865988708352046) (lf 1062939679261229092) (lf 828750302635278472)) (node (lf 136902151184567) (lf 1080947480969412632) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925351) (lf 1135039055815114824) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 129755190820972) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006706695) (lf 3359055) (lf 74772294172680) (lf 1006706695)) (node (lf 1351843) (lf 1008913531800387648) (lf 891810587452407858) (lf 1351843)) (node (lf 127008023109831) (lf 819750794525327406) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726093) (lf 114362028228620) (lf 15906726093) (lf 15906726093))) (node (node (lf 9887797112474236461066) (lf 3416479) (lf 909804095509331980) (lf 9887797112474236461066)) (node (lf 11745452175) (lf 5756068777307456864272) (lf 1062963874825601098) (lf 11745452175)) (node (lf 123709085573325) (lf 8855355988668131672116) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986896983) (lf 90167738884132) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013723795) (lf 963877532842246168) (lf 5503483924) (lf 12013723795)) (node (lf 12349513892) (lf 702645109585575960) (lf 12349513892) (lf 12349513892)) (node (lf 16980336797) (lf 927847081589669952) (lf 16980336797) (lf 16980336797)) (node (lf 2023647) (lf 129749620351036) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 864790095440904244) (lf 765703203903062054) (lf 14698373275)) (node (lf 67623924949035) (lf 7084333436405832597532) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 9150666042126304673878) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 738665108095533064) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3359067) (lf 1062924286635638792) (lf 1122313)) (node (lf 127005875364007) (lf 123156241842248) (lf 101162854875192) (lf 127005875364007)) (node (lf 58829174300683) (lf 918829986596061230) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449731119) (lf 105015306240020) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 119859854393379) (lf 114358605479948) (lf 3154255887)) (node (lf 1466419) (lf 6641611572038928285712) (lf 1466419) (lf 1466419)) (node (lf 63228026216531) (lf 864791188845625398) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259515448) (lf 105014501195814) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1677910023) (lf 837759151358033948) (lf 747687702123823140) (lf 1677910023)) (node (lf 135801968418983) (lf 7084360455804573614104) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 9298086860234290741312) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 129755190755396) (lf 17249050873) (lf 17249050873))) (node (node (lf 270363) (lf 864791194952532022) (lf 1062940778772791334) (lf 270363)) (node (lf 68723570860085) (lf 7084369465202851627036) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781959) (lf 860277697908342792) (lf 16577781959) (lf 16577781959)) (node (lf 3260715) (lf 7305649318299359805448) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 7453250292487068925960) (lf 1204357)) (node (lf 1564815) (lf 918836589504331834) (lf 7453313361573549899818) (lf 1564815)) (node (lf 11806492703664705601592) (lf 918820090991411228) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742795) (lf 74773166702600) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3178861) (lf 6567788564747913576460) (lf 1138699)) (node (lf 58827831894059) (lf 1008919577168183374) (lf 129749620391996) (lf 58827831894059)) (node (lf 59928551661581) (lf 7084369478396991160372) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248952529) (lf 129749620613140) (lf 17248952529) (lf 17248952529))) (node (node (lf 10035172900632860393480) (lf 927831143100301328) (lf 114360618139668) (lf 10035172900632860393480)) (node (lf 8929061901273685835922) (lf 864770298124697616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711950551) (lf 8855446061760190873654) (lf 16711950551) (lf 16711950551)) (node (lf 2072701) (lf 122606955954218) (lf 2072701) (lf 2072701))) (node (node (lf 10330320810210796666888) (lf 810743601377476654) (lf 828752496893034532) (lf 10330320810210796666888)) (node (lf 66524816023605) (lf 864774696171208728) (lf 66524816023605) (lf 66524816023605)) (node (lf 876647) (lf 1008919572671742024) (lf 876647) (lf 876647)) (node (lf 3383707) (lf 13959422034) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 936849886690082824) (lf 4630585349)) (node (lf 10805780625) (lf 107215269199936) (lf 1062963872678117418) (lf 10805780625)) (node (lf 11953832472922519257092) (lf 9298275991627431346204) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 68727060930661) (lf 860285394758287372) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624369291) (lf 3309941) (lf 936846588423585804) (lf 13624369291)) (node (lf 15906152589) (lf 1080987066810892384) (lf 108859436351556) (lf 15906152589)) (node (lf 12322920488879339913230) (lf 8265006135112823734324) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867109) (lf 1004411579561197604) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14026940553) (lf 878300893584719896) (lf 114361557778452) (lf 14026940553)) (node (lf 64325255864357) (lf 8265060158517142978576) (lf 64325255864357) (lf 64325255864357)) (node (lf 16846119067) (lf 1116994970222919738) (lf 16846119067) (lf 16846119067)) (node (lf 909375) (lf 12818350140) (lf 909375) (lf 909375))) (node (node (lf 3959644179) (lf 1008901984982138926) (lf 936859784173928484) (lf 3959644179)) (node (lf 136901614280857) (lf 8265060162915189489688) (lf 136901614280857) (lf 136901614280857)) (node (lf 1990891) (lf 9298086866831360507980) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 6051162634893771505672) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764917767) (lf 3490127) (lf 936857583271591944) (lf 4764917767)) (node (lf 1351717) (lf 1080971125838446656) (lf 1062947375842623538) (lf 1351717)) (node (lf 1035941177349128326) (lf 9297978763947629002798) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177933) (lf 1062954524816015372) (lf 16175177933) (lf 16175177933))) (node (node (lf 10537246859) (lf 3383707) (lf 891789696731480076) (lf 10537246859)) (node (lf 131403384971431) (lf 684626313029550096) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085573265) (lf 8265105214304626065460) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712130791) (lf 860285396503117862) (lf 16712130791) (lf 16712130791))) (node (node (lf 29138736029715) (lf 1080953530968047640) (lf 108857154650132) (lf 29138736029715)) (node (lf 65424633258007) (lf 9150287705672744402968) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980385997) (lf 1080969471201968192) (lf 16980385997) (lf 16980385997)) (node (lf 9445859000902036996286) (lf 12818743356) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537051025429) (lf 918841538447507508) (lf 936846590168416294) (lf 33537051025429)) (node (lf 138001260109995) (lf 9150368772665060474908) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 9298276037806919712880) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 74770817384456) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133852209159) (lf 3539291) (lf 801717702841499660) (lf 40133852209159)) (node (lf 1035923583015338118) (lf 131952334995528) (lf 101160573239352) (lf 1035923583015338118)) (node (lf 99740291233316286277107722) (lf 1080959575597318190) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194319) (lf 6375833620) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154239495) (lf 734170311808974864) (lf 801730896981164052) (lf 3154239495)) (node (lf 63225878437907) (lf 9297942718657935556624) (lf 63225878437907) (lf 63225878437907)) (node (lf 12470512453668972421186) (lf 8043645207327418089526) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2056315) (lf 105014501474342) (lf 2056315) (lf 2056315))) (node (node (lf 5838659591) (lf 89620667236380) (lf 8707610890496253411364) (lf 5838659591)) (node (lf 9076653869361651925142) (lf 8855247886883911794712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 8855419045659984740416) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 7785406532) (lf 17249018081) (lf 17249018081))) (node (node (lf 221199) (lf 927848737836482614) (lf 114360349917222) (lf 221199)) (node (lf 68723839311901) (lf 7084387479601361141788) (lf 68723839311901) (lf 68723839311901)) (node (lf 8121098343) (lf 860280996443275272) (lf 8121098343) (lf 8121098343)) (node (lf 3408175) (lf 738665113464373256) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 801715504489578504) (lf 1204359)) (node (lf 2214830097) (lf 981886984287633466) (lf 114360618287146) (lf 2214830097)) (node (lf 12953526433) (lf 1080949679992668188) (lf 12953526433) (lf 12953526433)) (node (lf 16846266603) (lf 74774575833096) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033271307) (lf 3342701) (lf 7305658327697637818380) (lf 5033271307)) (node (lf 10994736881380117200906) (lf 1135020366734786638) (lf 108859436351548) (lf 10994736881380117200906)) (node (lf 130306155323595) (lf 7084387492795500675124) (lf 130306155323595) (lf 130306155323595)) (node (lf 8255348851) (lf 860278799299035172) (lf 8255348851) (lf 8255348851))) (node (node (lf 1224996691971784712) (lf 1008895936393117712) (lf 97860561813524) (lf 1224996691971784712)) (node (lf 31339638579221) (lf 8855301925681393827856) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843353) (lf 864793387868880954) (lf 1843353) (lf 1843353)) (node (lf 70926889492541) (lf 105015306387506) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10330428900450345582600) (lf 837765199141748782) (lf 891802890870947876) (lf 10330428900450345582600)) (node (lf 4362543129) (lf 8043645190834743672856) (lf 4362543129) (lf 4362543129)) (node (lf 942187) (lf 1080981565829988424) (lf 942187) (lf 942187)) (node (lf 3293453) (lf 13960208500) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 891787497708158984) (lf 2483200005)) (node (lf 15100813457) (lf 927848738507571264) (lf 828760192534904882) (lf 15100813457)) (node (lf 1630279) (lf 810743595270570030) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 122604942229516) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 15944059559947) (lf 3424633) (lf 828739301277106188) (lf 15944059559947)) (node (lf 61026049810471) (lf 1135030262339436640) (lf 13959315524) (lf 61026049810471)) (node (lf 131405666967751) (lf 918833285130944564) (lf 131405666967751) (lf 131405666967751)) (node (lf 13724936103172250681396) (lf 114362028425252) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1543675923) (lf 864780748853870616) (lf 108856349261844) (lf 1543675923)) (node (lf 64325524299797) (lf 8265123208911926280208) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101288653) (lf 9150503897146556252218) (lf 15101288653) (lf 15101288653)) (node (lf 2105583) (lf 108858027065404) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 1116988376039227438) (lf 114360216092708) (lf 10537361555)) (node (lf 9150449853405433594008) (lf 8265105198911463276568) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1990819) (lf 8855446073854818779212) (lf 1990819) (lf 1990819)) (node (lf 3473689) (lf 6789032397843495747592) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208302727) (lf 3277139) (lf 936859782294880264) (lf 11208302727)) (node (lf 1026919682161262724) (lf 1135014321366990912) (lf 1062963873214988338) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 9297996778346138517550) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368016167116) (lf 76973599350796) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13758505101) (lf 3506559) (lf 1062926485121695756) (lf 13758505101)) (node (lf 1433745) (lf 6641530507245635469328) (lf 1433745) (lf 1433745)) (node (lf 132505178579089) (lf 9150593965840568942644) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577880247) (lf 1004403883113906214) (lf 16577880247) (lf 16577880247))) (node (node (lf 83417800140907063963435012) (lf 1134996726496591896) (lf 111058459639828) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 6862972505321892069400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1679517) (lf 8043699256020504772672) (lf 1679517) (lf 1679517)) (node (lf 8658067553) (lf 122608834625604) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537319477261) (lf 1008905283517022260) (lf 828753595465138214) (lf 33537319477261)) (node (lf 1126004372998078634) (lf 810733699665920028) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 909415) (lf 122606687084582) (lf 909415) (lf 909415)) (node (lf 3260709) (lf 1062924286098046984) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 909804095509004300) (lf 40133852274697)) (node (lf 2617548809) (lf 138549404860488) (lf 936857586492817464) (lf 2617548809)) (node (lf 129207314784459) (lf 8855355985369596788782) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911055) (lf 14965833748) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 783715955024183312) (lf 891802890870751252) (lf 9731956871)) (node (lf 92487031319405306755432466) (lf 8264952072126085890064) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1761367) (lf 9298023804341949300790) (lf 1761367) (lf 1761367)) (node (lf 8255332411) (lf 105014769451050) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282175639) (lf 927831143905607708) (lf 936842191987621924) (lf 12282175639)) (node (lf 35737953558581) (lf 819738699897421848) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585337444088922144) (lf 9298167925027583557696) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17248821441) (lf 108858027163718) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319067) (lf 1008906383028650038) (lf 936859784308146214) (lf 1319067)) (node (lf 532543) (lf 8855274910680699322396) (lf 532543) (lf 532543)) (node (lf 843849) (lf 74771019038728) (lf 843849) (lf 843849)) (node (lf 3522863) (lf 747672308961034248) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155653) (lf 3326259) (lf 8707610875103090622472) (lf 155653)) (node (lf 1269911) (lf 1116999922186387510) (lf 114360350310438) (lf 1269911)) (node (lf 1564859) (lf 7600923335263932383260) (lf 1564859) (lf 1564859)) (node (lf 8121098313) (lf 122604673859592) (lf 8121098313) (lf 8121098313))) (node (node (lf 84122371432581) (lf 3162467) (lf 6789140486433576091660) (lf 84122371432581)) (node (lf 3825508361) (lf 1008918477656555596) (lf 1062963873617641528) (lf 3825508361)) (node (lf 8634004080183119200394) (lf 8855446057362144362542) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211053) (lf 111057050353684) (lf 7584211053) (lf 7584211053))) (node (node (lf 11745222791) (lf 837759150552727568) (lf 91264028819476) (lf 11745222791)) (node (lf 133603213615283) (lf 819734301850910736) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104422856248573974) (lf 1135007169977581622) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 909820588183773226) (lf 16980598971) (lf 16980598971))) (node (node (lf 7896026202252887867526) (lf 1008895937198424092) (lf 936846590034198564) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 9297978751853001097240) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843361) (lf 963882476215304264) (lf 1843361) (lf 1843361)) (node (lf 3219847) (lf 122608835002438) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3506497) (lf 801715505965973512) (lf 1597579)) (node (lf 6509830169) (lf 1080971125435793466) (lf 93463991844906) (lf 6509830169)) (node (lf 581699) (lf 9150503880653881835548) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 76972189450252) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 3457393) (lf 6789167508031340363788) (lf 9597722763)) (node (lf 1400997) (lf 1117010368419266646) (lf 13959594044) (lf 1400997)) (node (lf 14027432077) (lf 9150422829054728552500) (lf 14027432077) (lf 14027432077)) (node (lf 8255332403) (lf 860288694903832612) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731940489) (lf 1116999919636250640) (lf 97862038208532) (lf 9731940489)) (node (lf 29140480991253) (lf 963849490866438160) (lf 29140480991253) (lf 29140480991253)) (node (lf 67626072694859) (lf 8855301948771138011194) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599021) (lf 105015306502194) (lf 16980599021) (lf 16980599021))) (node (node (lf 10805780617) (lf 918829992434565166) (lf 891802890871013412) (lf 10805780617)) (node (lf 101717107974297) (lf 918817891968155672) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990885) (lf 1117015860944044104) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 12818743378) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3293515) (lf 891787497708224520) (lf 11074117765)) (node (lf 319523) (lf 981890277923381312) (lf 97862038290482) (lf 319523)) (node (lf 98530627489893313900199942) (lf 9297969756748374245422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091627) (lf 1004411577950584844) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 828739302753501196) (lf 9887580933094851559428)) (node (lf 11142328850567594852366) (lf 1135039060579942512) (lf 936859786455629894) (lf 11142328850567594852366)) (node (lf 8781650092566125297806) (lf 1116991671688036404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147495) (lf 1062954526426628132) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 918841536568459288) (lf 108856349327380) (lf 5570224147)) (node (lf 12349513906) (lf 6715317487938654404632) (lf 12349513906) (lf 12349513906)) (node (lf 1794205) (lf 9298239979323086733370) (lf 1794205) (lf 1794205)) (node (lf 2056415) (lf 13959422012) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 878301994975412276) (lf 7453250308979743342630) (lf 14698111123)) (node (lf 33539064487979) (lf 9298275989428408090648) (lf 33539064487979) (lf 33539064487979)) (node (lf 827461) (lf 9298276018015710412876) (lf 827461) (lf 827461)) (node (lf 3473693) (lf 936825697433911304) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3473751) (lf 114358337044488) (lf 13355901063)) (node (lf 56628540203047) (lf 117660831105096) (lf 891813885987225656) (lf 56628540203047)) (node (lf 50033081294923) (lf 8855301942174068244526) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 122606686879764) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 107214597963811) (lf 909804098328018956) (lf 1171471)) (node (lf 1974417) (lf 7600761199080276983824) (lf 1974417) (lf 1974417)) (node (lf 8855446076609906966672) (lf 7084387493895012302902) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2039929) (lf 1004411579695415334) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931263069331460) (lf 878300893853155356) (lf 6272640672762163413028) (lf 10182836931263069331460)) (node (lf 135802102669479) (lf 9150368770466037219352) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 8265069192104676802624) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 12818464836) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361549) (lf 1116999922052169780) (lf 91264028999718) (lf 10537361549)) (node (lf 35738222026781) (lf 9150395794262824747036) (lf 35738222026781) (lf 35738222026781)) (node (lf 6912794663) (lf 105012487421960) (lf 6912794663) (lf 6912794663)) (node (lf 3457321) (lf 6789140484234552836104) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 765686707470549000) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 878307492936286266) (lf 801734199945347114) (lf 1237135)) (node (lf 35738222010401) (lf 8855301932278463594524) (lf 35738222010401) (lf 35738222010401)) (node (lf 13282196226605658701896) (lf 1004413776705437704) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 83572078723204) (lf 3309923) (lf 936838891842076684) (lf 83572078723204)) (node (lf 1333096278577676296) (lf 1117004870861127756) (lf 111055641018428) (lf 1333096278577676296)) (node (lf 59928551710789) (lf 9298239972726016966702) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194321) (lf 6376013844) (lf 16175194321) (lf 16175194321))) (node (node (lf 1187857) (lf 107212047974416) (lf 828755793682972692) (lf 1187857)) (node (lf 8929061901273753084066) (lf 7084387473004291375120) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1843415) (lf 9150512902146787754038) (lf 1843415) (lf 1843415)) (node (lf 16846250171) (lf 1062942977796333610) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143619751945) (lf 1116982328255512604) (lf 7305739405685070168100) (lf 18143619751945)) (node (lf 66524279136281) (lf 8855274908481676066840) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 1117004865827602504) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 1062960569982378058) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3195205) (lf 828737102790721544) (lf 872488965)) (node (lf 10805813401) (lf 105557948629027) (lf 936859784576581674) (lf 10805813401)) (node (lf 1663171) (lf 9298167905236374257692) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 860278797688422412) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3178869) (lf 765688910251900940) (lf 11476787339)) (node (lf 1351821) (lf 1117012567442522202) (lf 114362497417284) (lf 1351821)) (node (lf 43435743043599) (lf 7600923348458071916596) (lf 43435743043599) (lf 43435743043599)) (node (lf 137455464243378) (lf 105014366863396) (lf 137455464243378) (lf 137455464243378))) (node (node (lf 14026940557) (lf 878287699444989976) (lf 101159633616916) (lf 14026940557)) (node (lf 33538930286613) (lf 1116971880478736400) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825607806998102042) (lf 927843783054786618) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007735) (lf 1004411580903374904) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 963877534318641198) (lf 90167738662948) (lf 1269787)) (node (lf 136901614297241) (lf 1116976278525247512) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990887) (lf 1135043453861691464) (lf 1990887) (lf 1990887)) (node (lf 3195157) (lf 129750157590623) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1543577607) (lf 3408207) (lf 1062924286098440200) (lf 1543577607)) (node (lf 1368227) (lf 1080969471201902627) (lf 909824986230325298) (lf 1368227)) (node (lf 118211393151111) (lf 7527091332868290822190) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091621) (lf 114358605307916) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887797112474035109892) (lf 3506557) (lf 114358605021196) (lf 9887797112474035109892)) (node (lf 11745419407) (lf 6641512492847125954576) (lf 114362766229578) (lf 11745419407)) (node (lf 132505178595533) (lf 9150503893848021368884) (lf 132505178595533) (lf 132505178595533)) (node (lf 7986798647) (lf 122606553301028) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 981891931351760920) (lf 129749620391956) (lf 12013756563)) (node (lf 1499191) (lf 7526974227183351070744) (lf 1499191) (lf 1499191)) (node (lf 1843405) (lf 963875879145504832) (lf 1843405) (lf 1843405)) (node (lf 2023615) (lf 129755190755388) (lf 2023615) (lf 2023615))) (node (node (lf 8043618171440365453450) (lf 864790088998453300) (lf 801731997163995174) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 783712101901647900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 8855446081551400173658) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 747672307484491784) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13745036271623) (lf 3391835) (lf 738667307118788620) (lf 13745036271623)) (node (lf 127005338427527) (lf 123151745351747) (lf 891813885987291192) (lf 127005338427527)) (node (lf 99740291233317385855918146) (lf 927837185985019950) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110620845065368920025317422) (lf 122607894986772) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5301739535) (lf 123158389325859) (lf 76973599244300) (lf 5301739535)) (node (lf 32439284441139) (lf 783705504831881232) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618214931) (lf 7527136373262611120182) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130745) (lf 122606687240230) (lf 16712130745) (lf 16712130745))) (node (node (lf 3691192343) (lf 878304192388087836) (lf 747687702660694052) (lf 3691192343)) (node (lf 135801968418967) (lf 810731500642664472) (lf 135801968418967) (lf 135801968418967)) (node (lf 1843423) (lf 8265105220901695832128) (lf 1843423) (lf 1843423)) (node (lf 17249050865) (lf 129749620613188) (lf 17249050865) (lf 17249050865))) (node (node (lf 270359) (lf 878307492667850806) (lf 91267250225190) (lf 270359)) (node (lf 68723570860061) (lf 819740898920677404) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 738665112055087112) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 7453223270889304653832) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 936842190108573704) (lf 1335429)) (node (lf 8191210140627507527822) (lf 918841538850160698) (lf 936849888971784234) (lf 8191210140627507527822)) (node (lf 96718788228421268288241696) (lf 927827290380369948) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 122604673974280) (lf 7315742763) (lf 7315742763))) (node (node (lf 1006739467) (lf 3244397) (lf 6789149493632830849036) (lf 1006739467)) (node (lf 10994520702000933650442) (lf 1008919579315667022) (lf 7785185340) (lf 10994520702000933650442)) (node (lf 1495254455082893380) (lf 819754093060210740) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1153054011731837136) (lf 129757338238996) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10035172900632860393480) (lf 927848735286345744) (lf 1062942977795899412) (lf 10035172900632860393480)) (node (lf 1482805) (lf 7527136352371890192400) (lf 1482805) (lf 1482805)) (node (lf 15101255833) (lf 9150593966940080570422) (lf 15101255833) (lf 15101255833)) (node (lf 68727732084845) (lf 97860763222066) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330428900450345598996) (lf 878300895061114926) (lf 8707691955289546227748) (lf 10330428900450345598996)) (node (lf 3825639449) (lf 7527136356769936703512) (lf 3825639449) (lf 3825639449)) (node (lf 942183) (lf 1080977167783411784) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 14966980690) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 8707691939896383438856) (lf 1409392645)) (node (lf 12953329817) (lf 918839888039215168) (lf 114360618745898) (lf 12953329817)) (node (lf 97926681079912863791333380) (lf 6715425586424339398702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129722662989) (lf 860288693293219852) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13624500363) (lf 3342709) (lf 801717704989229068) (lf 13624500363)) (node (lf 129753781928076) (lf 1080987068958376032) (lf 114362765885508) (lf 129753781928076)) (node (lf 114912858300615) (lf 8855301945472603127860) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867061) (lf 909832139095752740) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14027071633) (lf 878301993096364056) (lf 1062950674377408532) (lf 14027071633)) (node (lf 64325255864341) (lf 8855355968876922372112) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407790235) (lf 1135009369000837178) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138689183988937637950) (lf 6375899196) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644171) (lf 1008913530592428078) (lf 8707773020082839044132) (lf 3959644171)) (node (lf 136902151184537) (lf 8855355973274968883224) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925315) (lf 8265105227498765598796) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 6124949611188743929864) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 891787498513547272) (lf 4765048839)) (node (lf 10773348927598900822020) (lf 1116998271643877440) (lf 97864320057394) (lf 10773348927598900822020)) (node (lf 1035945575395639430) (lf 7084387489496965791790) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484325) (lf 1062926485121916940) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321394720901) (lf 3408255) (lf 909804095509397516) (lf 86321394720901)) (node (lf 131403384938639) (lf 7526956208386795044880) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178595473) (lf 9150548929844295155764) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712130775) (lf 801731999512805414) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944596496389) (lf 1080971123154092056) (lf 108859436351508) (lf 15944596496389)) (node (lf 93694038668630720082395158) (lf 9297861658262689251352) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101173917) (lf 1116998268757803072) (lf 15101173917) (lf 15101173917)) (node (lf 2105473) (lf 7785406524) (lf 2105473) (lf 2105473))) (node (node (lf 33537051025421) (lf 927848737702264884) (lf 8707664934791293583398) (lf 33537051025421)) (node (lf 138001260109979) (lf 6715425576528734748700) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906676901) (lf 105012756471820) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 74771354255368) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1140924421) (lf 3318163) (lf 828739301008375820) (lf 1140924421)) (node (lf 1035927981061849222) (lf 131948912115779) (lf 1062950674377506872) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 1116988373153153070) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 14965768212) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723143) (lf 878285499884830736) (lf 828752495148040212) (lf 5301723143)) (node (lf 92484965266054652776169490) (lf 7084360451406527102992) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12470404365078690807826) (lf 8265006136212335362102) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615731) (lf 122606687518758) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838921751) (lf 107212853280796) (lf 747687705881919524) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 9150395792063801491480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 9298140903429819285568) (lf 1843297) (lf 1843297)) (node (lf 17249018049) (lf 14966227012) (lf 17249018049) (lf 17249018049))) (node (node (lf 188431) (lf 963877534855512118) (lf 91264968589350) (lf 188431)) (node (lf 68723570810909) (lf 837755297430192156) (lf 68723570810909) (lf 68723570810909)) (node (lf 7584145481) (lf 1004396184519131144) (lf 7584145481) (lf 7584145481)) (node (lf 3440943) (lf 6272640657369000624136) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 801715505026449416) (lf 1335431)) (node (lf 4362346525) (lf 981891933633462330) (lf 93466273480746) (lf 4362346525)) (node (lf 17248559289) (lf 1116978477548503068) (lf 17248559289) (lf 17248559289)) (node (lf 15906726091) (lf 105012488208392) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885804043) (lf 3211631) (lf 7453232280287582666764) (lf 2885804043)) (node (lf 12550791339) (lf 1135020368882270286) (lf 114362765885500) (lf 12550791339)) (node (lf 114912724082829) (lf 837768491569725492) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852679251) (lf 1004393987374891044) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971768328) (lf 1008913528579162128) (lf 97861098684436) (lf 1224996691971768328)) (node (lf 64325255864371) (lf 9150449830861283524624) (lf 64325255864371) (lf 64325255864371)) (node (lf 2039961) (lf 7527136375461634375738) (lf 2039961) (lf 2039961)) (node (lf 68727329366077) (lf 122607492431922) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101715094462601) (lf 878304193596047406) (lf 909817289648865316) (lf 101715094462601)) (node (lf 8120705081) (lf 8265006119719660945432) (lf 8120705081) (lf 8120705081)) (node (lf 876579) (lf 1135024762163740744) (lf 876579) (lf 876579)) (node (lf 3326221) (lf 13959594079) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 909801896486076424) (lf 4630683653)) (node (lf 15101075617) (lf 963875884313002048) (lf 828760195756130354) (lf 15101075617)) (node (lf 47834058006599) (lf 7600869301964008489006) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429734148749317144652) (lf 105012756250636) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 42333143932939) (lf 3449251) (lf 828739301813977100) (lf 42333143932939)) (node (lf 61026049810447) (lf 1135030264486920288) (lf 129756331606084) (lf 61026049810447)) (node (lf 114912858267791) (lf 927840484519903284) (lf 114912858267791) (lf 114912858267791)) (node (lf 13724918087124272316468) (lf 114360215920676) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1812111379) (lf 878307490654584856) (lf 111055640952852) (lf 1812111379)) (node (lf 64324987297813) (lf 9150666003643397701648) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980386011) (lf 9298077849736501100602) (lf 16980386011) (lf 16980386011)) (node (lf 2105567) (lf 122608834625596) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 1116999921649516590) (lf 6567806593440074252326) (lf 10537361547)) (node (lf 1116994424628740248) (lf 8855401009271242670104) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8929278100447367282850) (lf 9150593979034708475980) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 630578718649188360) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3293523) (lf 8707773004689676255240) (lf 13355786375)) (node (lf 1368103) (lf 112155286896675) (lf 114361155616818) (lf 1368103)) (node (lf 4899528713) (lf 864786790799114286) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 122604942688268) (lf 1957999) (lf 1957999))) (node (node (lf 10537246853) (lf 3539327) (lf 76973599129612) (lf 10537246853)) (node (lf 1974447) (lf 6862891436130552741904) (lf 1974447) (lf 1974447)) (node (lf 132506252353681) (lf 9298167918430513791028) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577781975) (lf 105014501015590) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182728842672787832836) (lf 1135014318682636312) (lf 129756331606036) (lf 10182728842672787832836)) (node (lf 101717107957927) (lf 7084333434206809341976) (lf 101717107957927) (lf 101717107957927)) (node (lf 2072733) (lf 8265060184905422045248) (lf 2072733) (lf 2072733)) (node (lf 8658067521) (lf 111063492804676) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537050976269) (lf 1008913530995081268) (lf 7453313359374526644262) (lf 33537050976269)) (node (lf 1126004372998078618) (lf 7527082315773431414812) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 974951) (lf 14965792828) (lf 974951) (lf 974951)) (node (lf 3309861) (lf 74774575480840) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899086345) (lf 3473761) (lf 114358604693516) (lf 4899086345)) (node (lf 319525) (lf 138551552344136) (lf 8707755016679445807160) (lf 319525)) (node (lf 129206375243915) (lf 9150503890549486485550) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040911023) (lf 108864469516308) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 878297594512916496) (lf 114360215437332) (lf 11745239183)) (node (lf 102816619602099) (lf 8855247882485865283600) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426781003847) (lf 963870381587365942) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255135803) (lf 122606955495466) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 927848736091652124) (lf 6789203550022498926628) (lf 12282159251)) (node (lf 3825655861) (lf 7527091320773662916632) (lf 3825655861) (lf 3825655861)) (node (lf 1585337444088922144) (lf 9150666030031676768320) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9482761497348356702400) (lf 122608834723910) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1319063) (lf 1008913531129298998) (lf 8707773021182350671910) (lf 1319063)) (node (lf 516155) (lf 9150422815860589019164) (lf 516155) (lf 516155)) (node (lf 7584129097) (lf 105012487749640) (lf 7584129097) (lf 7584129097)) (node (lf 3162419) (lf 747672309497905160) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 747672312719130632) (lf 548869)) (node (lf 1269903) (lf 1135007172595253302) (lf 1062940778772971558) (lf 1269903)) (node (lf 1564855) (lf 7896071240443822080028) (lf 1564855) (lf 1564855)) (node (lf 991345) (lf 891817738707189768) (lf 991345) (lf 991345))) (node (node (lf 684626317392527492) (lf 3195235) (lf 738667308729532428) (lf 684626317392527492)) (node (lf 466981) (lf 1008918479804039244) (lf 114361558270008) (lf 466981)) (node (lf 8634058123378647646346) (lf 9150593962542034059310) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8657969261) (lf 122609103093780) (lf 8657969261) (lf 8657969261))) (node (node (lf 13892706439) (lf 864780748316999696) (lf 114360349671444) (lf 13892706439)) (node (lf 102816619585683) (lf 7527091316375616405520) (lf 102816619585683) (lf 102816619585683)) (node (lf 16577650887) (lf 8265060179407863906358) (lf 16577650887) (lf 16577650887)) (node (lf 16846315739) (lf 909820589593149482) (lf 16846315739) (lf 16846315739))) (node (node (lf 1253401) (lf 1008913529384468508) (lf 801730901410463780) (lf 1253401)) (node (lf 66524816023607) (lf 7084387477402337886232) (lf 66524816023607) (lf 66524816023607)) (node (lf 17248821457) (lf 981896874993221704) (lf 17248821457) (lf 17248821457)) (node (lf 3260675) (lf 111063492870218) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3522881) (lf 8707664918298619166728) (lf 1597587)) (node (lf 4362346513) (lf 1116994973108994106) (lf 1062942977796112426) (lf 4362346513)) (node (lf 614467) (lf 9298077833243826683932) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 122604941901836) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 3482023) (lf 765688907030675468) (lf 10403029131)) (node (lf 1400973) (lf 1135024764781297750) (lf 129749620506684) (lf 1400973)) (node (lf 1062963875027697804) (lf 9297996781644673400884) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7718199347) (lf 828752497765449764) (lf 7718199347) (lf 7718199347))) (node (node (lf 114908697043081) (lf 1134996725959720976) (lf 1062947375842476052) (lf 114908697043081)) (node (lf 64324987412517) (lf 981863889644355600) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033349713947) (lf 9150449853951027707962) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249050861) (lf 105015306780722) (lf 17249050861) (lf 17249050861))) (node (node (lf 12416458905) (lf 918841538044854318) (lf 909817289648930852) (lf 12416458905)) (node (lf 136901614297269) (lf 927825091357114392) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876163) (lf 1135030259721961544) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 7785406546) (lf 3490065) (lf 3490065)))) (node (node (node (lf 90169349832837) (lf 3342667) (lf 909801896486141960) (lf 90169349832837)) (node (lf 352291) (lf 981891934036115520) (lf 1062947375842558002) (lf 352291)) (node (lf 98531217785703672605851654) (lf 6863008546213539004462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177963) (lf 909832137485139980) (lf 16175177963) (lf 16175177963))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 8707691942095406694412) (lf 81000833945388945089052676)) (node (lf 11142328850567594819598) (lf 1135043456478969976) (lf 1062963874557165638) (lf 11142328850567594819598)) (node (lf 8781650092566125265038) (lf 1135006070465953844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147479) (lf 1062939679261450276) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422773267) (lf 927848735823216664) (lf 111055641018388) (lf 3422773267)) (node (lf 101167217918116) (lf 6862891440528599253016) (lf 101167217918116) (lf 101167217918116)) (node (lf 16980336845) (lf 9298276008120105762874) (lf 16980336845) (lf 16980336845)) (node (lf 2056383) (lf 6376013884) (lf 2056383) (lf 2056383))) (node (node (lf 12550627467) (lf 837768497676632116) (lf 936842192121839654) (lf 12550627467)) (node (lf 33539064422427) (lf 6641611578635998052380) (lf 33539064422427) (lf 33539064422427)) (node (lf 827429) (lf 9298276019115222040654) (lf 827429) (lf 827429)) (node (lf 3490077) (lf 8707493781512778776584) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 1062924286098554888) (lf 13356032135)) (node (lf 56628540137479) (lf 119859854393416) (lf 114361557811256) (lf 56628540137479)) (node (lf 58829174317131) (lf 9150449847353957941294) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449960495) (lf 105014769303572) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140973579) (lf 105564055560256) (lf 114358605201420) (lf 1140973579)) (node (lf 16174817425) (lf 8264843985735028801552) (lf 16174817425) (lf 16174817425)) (node (lf 1080987069898670224) (lf 837769591081353270) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8658034805) (lf 1004413778718703654) (lf 8658034805) (lf 8658034805))) (node (node (lf 1237015) (lf 819744752848519196) (lf 6567788577942053109796) (lf 1237015)) (node (lf 135802102669463) (lf 9297942723055982067736) (lf 135802102669463) (lf 135802102669463)) (node (lf 778331) (lf 8855365002464456196160) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 6376013892) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813389) (lf 1135006073083625524) (lf 909818389160493094) (lf 10805813389)) (node (lf 68723839311931) (lf 9297969746852769595420) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 74773166194696) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 738665109706276872) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 765686708007419912) (lf 1106053)) (node (lf 1564823) (lf 102265520717882) (lf 828755793951522858) (lf 1564823)) (node (lf 70922862567481) (lf 9150449837458353291292) (lf 70922862567481) (lf 70922862567481)) (node (lf 1925227) (lf 114362028195848) (lf 1925227) (lf 1925227))) (node (node (lf 83572548509830) (lf 3342691) (lf 8707601870102859120652) (lf 83572548509830)) (node (lf 1400875) (lf 1135019267223158860) (lf 13959200828) (lf 1400875)) (node (lf 42336231399437) (lf 9298276001523035996206) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952557) (lf 14965948436) (lf 17248952557) (lf 17248952557))) (node (node (lf 9346855575561) (lf 918823943845543952) (lf 93462515236884) (lf 9346855575561)) (node (lf 8929043885775664726162) (lf 837748700360425488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2040023) (lf 8265105215404137693238) (lf 2040023) (lf 2040023)) (node (lf 16846119099) (lf 1062972119015325738) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759285257) (lf 1116999920441557020) (lf 7453313358275015016484) (lf 31337759285257)) (node (lf 4362543157) (lf 9150422813661565763608) (lf 4362543157) (lf 4362543157)) (node (lf 876645) (lf 1135019264605519944) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 111063493148746) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 7305739390291907379208) (lf 1409359877)) (node (lf 10805813393) (lf 105564055601216) (lf 8707773023381373927466) (lf 10805813393)) (node (lf 55530505183301) (lf 9150666010240467468316) (lf 55530505183301) (lf 55530505183301)) (node (lf 68727060930667) (lf 1004393985764278284) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624270987) (lf 3228021) (lf 801717703512834060) (lf 13624270987)) (node (lf 1941669) (lf 1135026963804553306) (lf 108857154650180) (lf 1941669)) (node (lf 12322848423038629232654) (lf 7896071253637961613364) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727597867123) (lf 122606552907812) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10805715081) (lf 783715955561054232) (lf 891813885987192852) (lf 10805715081)) (node (lf 64325524332597) (lf 1134986279256653840) (lf 64325524332597) (lf 64325524332597)) (node (lf 16846119115) (lf 1008908577555415098) (lf 16846119115) (lf 16846119115)) (node (lf 1007727) (lf 114361558097976) (lf 1007727) (lf 1007727))) (node (node (lf 3959660571) (lf 981880387217866798) (lf 936857585150640164) (lf 3959660571)) (node (lf 106115288703129) (lf 1134990677303164952) (lf 106115288703129) (lf 106115288703129)) (node (lf 1892547) (lf 8265069198701746569292) (lf 1892547) (lf 1892547)) (node (lf 3227925) (lf 129757338304620) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 74774575874056) (lf 2617319431)) (node (lf 1400995) (lf 1080969474624847936) (lf 114361155223602) (lf 1400995)) (node (lf 1035945575865442498) (lf 8264961095818015064110) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175177957) (lf 105012756365324) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887797112474236461060) (lf 3539325) (lf 1062926485121630220) (lf 9887797112474236461060)) (node (lf 16040452263) (lf 6715299469142098378768) (lf 1062960570519355466) (lf 16040452263)) (node (lf 114912858316945) (lf 9298077846437966217268) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986667575) (lf 860280998456541222) (lf 7986667575) (lf 7986667575))) (node (node (lf 97866870866067) (lf 1008895936929988632) (lf 7785185300) (lf 97866870866067)) (node (lf 31339772796967) (lf 8264843990133075312664) (lf 31339772796967) (lf 31339772796967)) (node (lf 2072801) (lf 981890277923422272) (lf 2072801) (lf 2072801)) (node (lf 1958111) (lf 129749620613180) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 98966985834548) (lf 801731997700866086) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 7527055294175667142684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 9150666047623862812768) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 801715503818244104) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1140924423) (lf 3440987) (lf 747674506507747340) (lf 1140924423)) (node (lf 819750800901554310) (lf 123158389325896) (lf 909828284765208632) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 963865983540854830) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194347) (lf 4228349972) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154239499) (lf 123156241842243) (lf 1062926485658894348) (lf 3154239499)) (node (lf 63225878454323) (lf 8855220860888101011472) (lf 63225878454323) (lf 63225878454323)) (node (lf 63227757748243) (lf 7600923349557583544374) (lf 63227757748243) (lf 63227757748243)) (node (lf 17249018041) (lf 1062954526560845862) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838675991) (lf 864780749122306076) (lf 7453232293481722200100) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 7527082313574408159256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 8855401031261475225664) (lf 1827035) (lf 1827035)) (node (lf 17249050817) (lf 129757338239044) (lf 17249050817) (lf 17249050817))) (node (node (lf 270351) (lf 107214598111286) (lf 891803990382641190) (lf 270351)) (node (lf 35738221977629) (lf 9150404801462079504412) (lf 35738221977629) (lf 35738221977629)) (node (lf 15503777959) (lf 1004392885984198664) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 936838891573641224) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 8707628889501600137224) (lf 1597573)) (node (lf 1318945) (lf 927848738104918074) (lf 93463052255274) (lf 1318945)) (node (lf 11806492703664705601568) (lf 963856087936204828) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 1062954524547579912) (lf 7181262891) (lf 7181262891))) (node (node (lf 1812045835) (lf 3260781) (lf 747674507984289804) (lf 1812045835)) (node (lf 10994736881380318601250) (lf 1080977173353726030) (lf 114362497417276) (lf 10994736881380318601250)) (node (lf 1495254455082893324) (lf 9150404814656219037748) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1990771) (lf 12818743316) (lf 1990771) (lf 1990771))) (node (node (lf 1224988445433233416) (lf 963877532305375248) (lf 93466273333268) (lf 1224988445433233416)) (node (lf 33538930286643) (lf 7600923328666862616592) (lf 33538930286643) (lf 33538930286643)) (node (lf 16711868569) (lf 9150666024534118629430) (lf 16711868569) (lf 16711868569)) (node (lf 70926889558125) (lf 105015306321970) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330428896601853558792) (lf 819750800632234030) (lf 828752499174735908) (lf 10330428896601853558792)) (node (lf 8120639541) (lf 7600923333064909127704) (lf 8120639541) (lf 8120639541)) (node (lf 843843) (lf 1117005965339246664) (lf 843843) (lf 843843)) (node (lf 3178765) (lf 129756331606079) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 828737106011947016) (lf 2483134469)) (node (lf 15100813465) (lf 918841539252813888) (lf 1062942978333311018) (lf 15100813465)) (node (lf 11953940559313576148996) (lf 6862999539014284247086) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727060930637) (lf 105012756185100) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 8707664920497642422284) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1117015863829921888) (lf 1062960569982206020) (lf 1433647)) (node (lf 131405666967755) (lf 9150449850652492824628) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724936103172250681444) (lf 909817291058266148) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7674566190327676371080) (lf 837759151089598488) (lf 101162854842388) (lf 7674566190327676371080)) (node (lf 33538661720085) (lf 9150503874056812068880) (lf 33538661720085) (lf 33538661720085)) (node (lf 1126021967331803290) (lf 8265060181606887161914) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105595) (lf 14965833788) (lf 2105595) (lf 2105595))) (node (node (lf 6107127819) (lf 1080959579020197934) (lf 114360215814180) (lf 6107127819)) (node (lf 864792845495992472) (lf 9150503878454858579992) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925283) (lf 9150548943038434689100) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 6272523563778688778248) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3162451) (lf 8707754990291166740488) (lf 9597689991)) (node (lf 12148056197) (lf 1116999922857476160) (lf 891810590539431986) (lf 12148056197)) (node (lf 8486466157489704943750) (lf 837765193034842158) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676941) (lf 1062972117002059788) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731940485) (lf 3441023) (lf 114358605086732) (lf 9731940485)) (node (lf 8781505959233624260750) (lf 8264825971336519286800) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353741) (lf 9150566944242804670516) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712130743) (lf 1004400584578973734) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004497941) (lf 1116982327987077144) (lf 114362765885460) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 6641611576436974796824) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980385949) (lf 1135012667535720512) (lf 16980385949) (lf 16980385949)) (node (lf 8658067577) (lf 14966227004) (lf 8658067577) (lf 8658067577))) (node (node (lf 18143888187405) (lf 963877534721294388) (lf 801732000922091558) (lf 18143888187405)) (node (lf 138001260044443) (lf 6862999529118679597084) (lf 138001260044443) (lf 138001260044443)) (node (lf 15839568036) (lf 14965792788) (lf 15839568036) (lf 15839568036)) (node (lf 3178789) (lf 891787497707831304) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1677795333) (lf 3375457) (lf 76969840640012) (lf 1677795333)) (node (lf 8486322024707295297670) (lf 131954482479176) (lf 101162854940728) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 1135002771931070510) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943823) (lf 12818350100) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 734172510832263184) (lf 90163980304404) (lf 5301985295)) (node (lf 92487031319406406334308386) (lf 810727102596153360) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12470512451469747699730) (lf 8855301946572114755638) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615707) (lf 860285396771553322) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893331) (lf 918823944650850332) (lf 6789167521225479897124) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 9297969744653746339864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193522637217886) (lf 8855446067257749012544) (lf 193522637217886) (lf 193522637217886)) (node (lf 17248952545) (lf 1004413780866187334) (lf 17248952545) (lf 17248952545))) (node (node (lf 516119) (lf 981884785264377910) (lf 1062940778772856870) (lf 516119)) (node (lf 11658900736126696718364) (lf 7527109337371195686940) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 925799) (lf 860285394489851912) (lf 925799) (lf 925799)) (node (lf 3457327) (lf 6567788562548890320904) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 7305712368694143107080) (lf 1597575)) (node (lf 6509830173) (lf 1008908582051905594) (lf 891806189405896746) (lf 6509830173)) (node (lf 1153027620231119008) (lf 1134992876326420508) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726059) (lf 74774576095240) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033287691) (lf 3285391) (lf 936839991353720844) (lf 5033287691)) (node (lf 12550758539) (lf 981902379597906006) (lf 1062960569982206012) (lf 12550758539)) (node (lf 15906480331) (lf 7527109350565335220276) (lf 15906480331) (lf 15906480331)) (node (lf 7852679219) (lf 860280998322323492) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956877) (lf 1080953530431176720) (lf 891810587452260372) (lf 9731956877)) (node (lf 33538661834789) (lf 9298023783451228373008) (lf 33538661834789) (lf 33538661834789)) (node (lf 16711950489) (lf 7600923351756606799930) (lf 16711950489) (lf 16711950489)) (node (lf 14020102025499227619436) (lf 891817741525762098) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10268893321) (lf 864786796906020910) (lf 114360215633956) (lf 10268893321)) (node (lf 66524816023577) (lf 8855301930079440338968) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 1008926169741606984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 14966980724) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 114358336585736) (lf 4630814725)) (node (lf 8265006124671490523280) (lf 963877535526600768) (lf 97861098766386) (lf 8265006124671490523280)) (node (lf 47834057990151) (lf 8264952088618760306734) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788193594314408012) (lf 76972189843468) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 15944059559941) (lf 3506553) (lf 7305739392490930634764) (lf 15944059559941)) (node (lf 61026049777679) (lf 1117024659922944112) (lf 13959594052) (lf 61026049777679)) (node (lf 131405666967695) (lf 963869282075738164) (lf 131405666967695) (lf 131405666967695)) (node (lf 13724936101522781798452) (lf 122609506484260) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3422724115) (lf 89620398800920) (lf 13959135252) (lf 3422724115)) (node (lf 101716973740197) (lf 9298239956233342550032) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101288605) (lf 8855446063959214129210) (lf 15101288605) (lf 15101288605)) (node (lf 2105535) (lf 111057050353724) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 1135002774548742190) (lf 6789167522324991524902) (lf 12550643867)) (node (lf 1116998273120780440) (lf 8855446045267516456984) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1876069) (lf 9298167931624653324364) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 630578719186059272) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3342675) (lf 909801899304763400) (lf 11208351879)) (node (lf 3691372583) (lf 112161125400648) (lf 1062947375842738226) (lf 3691372583)) (node (lf 4899512329) (lf 7527136368864564609070) (lf 4899512329) (lf 4899512329)) (node (lf 7584211051) (lf 105014366601236) (lf 7584211051) (lf 7584211051))) (node (node (lf 13758472325) (lf 107212584542232) (lf 936857583540027404) (lf 13758472325)) (node (lf 16174669969) (lf 7084252365015470014480) (lf 16174669969) (lf 16174669969)) (node (lf 1080987069898670284) (lf 9150666023434607001652) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16577781943) (lf 122606687060006) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931263069331474) (lf 783715955829489692) (lf 13959594004) (lf 10182836931263069331474)) (node (lf 101717107957911) (lf 783709902878392344) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980222109) (lf 8855355995265201438784) (lf 16980222109) (lf 16980222109)) (node (lf 8658034801) (lf 122609103093828) (lf 8658034801) (lf 8658034801))) (node (node (lf 10477894764999764770828) (lf 1080962877555081268) (lf 936849888703348774) (lf 10477894764999764770828)) (node (lf 1126004372998013082) (lf 8043591149838238384156) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843847) (lf 122608834625599) (lf 843847) (lf 843847)) (node (lf 3326245) (lf 6125057697579801018376) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4899151881) (lf 3490145) (lf 1062926485121302540) (lf 4899151881)) (node (lf 3825524745) (lf 927853686511222860) (lf 936859785516105784) (lf 3825524745)) (node (lf 129207314800843) (lf 9298077843139431333934) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 108858027065364) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 810737552788455440) (lf 90167738400788) (lf 13892722831)) (node (lf 100617462112403) (lf 9150395787665754980368) (lf 100617462112403) (lf 100617462112403)) (node (lf 47834326425623) (lf 1008906378532159542) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599027) (lf 105014769516586) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 963877533110681628) (lf 801730897652367396) (lf 12282159239)) (node (lf 31339772813337) (lf 8264961083723387158552) (lf 31339772813337) (lf 31339772813337)) (node (lf 1585337444088922144) (lf 9298239982621621616704) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3162371) (lf 1062958370959122502) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 1080963977066709046) (lf 909818391979180070) (lf 1319055)) (node (lf 516151) (lf 9297996768450533867548) (lf 516151) (lf 516151)) (node (lf 925797) (lf 74773166522376) (lf 925797) (lf 925797)) (node (lf 3227955) (lf 7305658325498614562824) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 6567806576947399835656) (lf 90119)) (node (lf 1564827) (lf 1135014320695902262) (lf 801734196187250730) (lf 1564827)) (node (lf 1564847) (lf 8043645193033766928412) (lf 1564847) (lf 1564847)) (node (lf 925769) (lf 1004411577682149384) (lf 925769) (lf 925769))) (node (node (lf 684626317392527492) (lf 3228003) (lf 738667309266403340) (lf 684626317392527492)) (node (lf 303113) (lf 1080976071694614604) (lf 1062950674377621560) (lf 303113)) (node (lf 8634058124478159274122) (lf 9298167915131978907694) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723052) (lf 14966980628) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892968591) (lf 878307490117713936) (lf 1062940778772611092) (lf 13892968591)) (node (lf 133603213631667) (lf 8855256889685120040976) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430036119) (lf 9150503894947532996662) (lf 14430036119) (lf 14430036119)) (node (lf 16846315707) (lf 122606955675690) (lf 16846315707) (lf 16846315707))) (node (node (lf 13745439023113) (lf 1080953531236483100) (lf 828752495416639524) (lf 13745439023113)) (node (lf 3825655833) (lf 837753098406936600) (lf 3825655833) (lf 3825655833)) (node (lf 17248821457) (lf 1008918473160097864) (lf 17248821457) (lf 17248821457)) (node (lf 3285391) (lf 111057050419274) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 801715508247674888) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 1116999922454822970) (lf 93466273546282) (lf 6509830161)) (node (lf 680003) (lf 8855446047466539712540) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 860277698176778252) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 3506545) (lf 7453250294686092181516) (lf 11476770955)) (node (lf 1941675) (lf 1135024766928781398) (lf 129750157590588) (lf 1941675)) (node (lf 1695823) (lf 864790089333997620) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 105014366797860) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715085) (lf 1135014318145765392) (lf 97864319909908) (lf 10805715085)) (node (lf 64324987412501) (lf 1008885487811231760) (lf 64324987412501) (lf 64324987412501)) (node (lf 12765696389844703002650) (lf 9298023806540972556346) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140754468946156) (lf 105015708975160) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 12416393353) (lf 927848737299611694) (lf 114360215699492) (lf 12416393353)) (node (lf 106115288719513) (lf 1008889885857742872) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876131) (lf 1117024657037197384) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 14966227026) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3391821) (lf 114358336651272) (lf 1105927)) (node (lf 417827) (lf 1008911880586788928) (lf 97864319991858) (lf 417827)) (node (lf 98531217821732469624815622) (lf 7084369475098456277038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484331) (lf 909804096918732812) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887797105876965343236) (lf 3391869) (lf 76970377838604) (lf 9887797105876965343236)) (node (lf 11745452199) (lf 1135043458626453624) (lf 114362497794118) (lf 11745452199)) (node (lf 8781650092016033906830) (lf 8265060178308352278580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 105014367256612) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 963859940656201752) (lf 13959200788) (lf 5570453523)) (node (lf 12148162724) (lf 7084252369413516525592) (lf 12148162724) (lf 12148162724)) (node (lf 14698520733) (lf 918839882200711232) (lf 14698520733) (lf 14698520733)) (node (lf 2023663) (lf 14965948476) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 864790088797028387) (lf 8707628905994274553894) (lf 14698111115)) (node (lf 32439015923739) (lf 6715398554930970476572) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 8855446079352376918102) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 630578722407284744) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3539287) (lf 74774575988744) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 123151745351715) (lf 1062950674377441336) (lf 100617059360903)) (node (lf 58829979623499) (lf 9298023799943902789678) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449927727) (lf 122606955347988) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973575) (lf 112163272884259) (lf 1062963870664851468) (lf 1140973575)) (node (lf 131954281660560) (lf 9297861653864642740240) (lf 131954281660560) (lf 131954281660560)) (node (lf 1080987069898653840) (lf 9297996782744185028662) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121131065) (lf 122609506500646) (lf 8121131065) (lf 8121131065))) (node (node (lf 1677910035) (lf 878301993364799516) (lf 6789149506826970382372) (lf 1677910035)) (node (lf 100617327796375) (lf 6715425574329711493144) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 9150512907644345892928) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 14965948484) (lf 8657838145) (lf 8657838145))) (node (node (lf 87971467575436) (lf 837769597188259894) (lf 114360349851686) (lf 87971467575436)) (node (lf 33539064504349) (lf 6863008536317934354460) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911015) (lf 122604673466376) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 738665110243147784) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 7305676339897124077576) (lf 1138821)) (node (lf 1826967) (lf 107214866546746) (lf 828755794488393770) (lf 1826967)) (node (lf 11806208975238779568160) (lf 9298023790048298139676) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449976939) (lf 122609506254856) (lf 7449976939) (lf 7449976939))) (node (node (lf 83572548509828) (lf 3211625) (lf 6272640659568023879692) (lf 83572548509828)) (node (lf 32438747488267) (lf 1135019269370642508) (lf 5503483964) (lf 32438747488267)) (node (lf 59928551710733) (lf 6863008549512073887796) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175177937) (lf 129755190755348) (lf 16175177937) (lf 16175177937))) (node (node (lf 18143082815497) (lf 918841536031588368) (lf 93463052107796) (lf 18143082815497)) (node (lf 8929061900174174208146) (lf 7527109330774125920272) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761433) (lf 8855401025763917086774) (lf 1761433) (lf 1761433)) (node (lf 9298289549712696230074) (lf 105014769909802) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84626873552489231146975240) (lf 1134996726765027356) (lf 936849888569131044) (lf 84626873552489231146975240)) (node (lf 35737953542169) (lf 9297996766251510611992) (lf 35737953542169) (lf 35737953542169)) (node (lf 942181) (lf 963883575726948424) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 111058459811914) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 7453313342881852227592) (lf 2483101701)) (node (lf 12953329821) (lf 105557948653632) (lf 909820591002435626) (lf 12953329821)) (node (lf 11953940561512800755778) (lf 9298239962830412316700) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 68726792478797) (lf 860280996711710732) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476885643) (lf 3277173) (lf 801717704049704972) (lf 11476885643)) (node (lf 1941645) (lf 1135026965952036954) (lf 1062958370958917700) (lf 1941645)) (node (lf 12322920488879339945998) (lf 8043645206227906461748) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727329415221) (lf 891817740586237988) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 114909770817673) (lf 878297595049787416) (lf 909828284765110292) (lf 114909770817673)) (node (lf 31339638464533) (lf 7600977371862391160848) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698504347) (lf 1080966172667084858) (lf 14698504347) (lf 14698504347)) (node (lf 974959) (lf 1062954527768805432) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 981891932828155950) (lf 891802893958037540) (lf 6107144219)) (node (lf 136902151184565) (lf 7600977376260437671960) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892515) (lf 9150512914241415659596) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 630578715964833800) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 7453376393276635529224) (lf 4764803079)) (node (lf 1466531) (lf 1080969471201927232) (lf 97862038356018) (lf 1466531)) (node (lf 963883583311200390) (lf 9150404811357684154414) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980517101) (lf 122604942409740) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940491) (lf 3359103) (lf 76973599064076) (lf 9731940491)) (node (lf 96218744414351) (lf 7084234350616960499728) (lf 129756331671660) (lf 96218744414351)) (node (lf 132506252353743) (lf 9150512901047276126260) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130803) (lf 1004396186532397094) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944596496403) (lf 1008913529116033048) (lf 114362497417236) (lf 15944596496403)) (node (lf 31339772796951) (lf 8855139800492854706200) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843357) (lf 1008911876090298432) (lf 1843357) (lf 1843357)) (node (lf 1958079) (lf 129757338239036) (lf 1958079) (lf 1958079))) (node (node (lf 15944730714125) (lf 107214463893556) (lf 7453286337776762372134) (lf 15944730714125)) (node (lf 102816351084699) (lf 8264925057125391384604) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 9298240000213807661152) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 828737101985120264) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1677795335) (lf 3490139) (lf 765688905285664780) (lf 1677795335)) (node (lf 1035927981531652258) (lf 131948912115747) (lf 114361557876792) (lf 1035927981531652258)) (node (lf 99740291179273090748661770) (lf 1008901980485648430) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194343) (lf 12818284564) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 136352529055779) (lf 747687700647411732) (lf 5301723147)) (node (lf 63225878470707) (lf 9150368766067990708240) (lf 63225878470707) (lf 63225878470707)) (node (lf 63228026183699) (lf 7896071254737473241142) (lf 63228026183699) (lf 63228026183699)) (node (lf 140754200477880) (lf 1062972118746890278) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 5838659603) (lf 878307490923020316) (lf 936839992964333604) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 8264952076524132401176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 9298122889031309770816) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 12818743364) (lf 17249018097) (lf 17249018097))) (node (node (lf 221207) (lf 918841538581725238) (lf 909818389160558630) (lf 221207)) (node (lf 68723839311925) (lf 9297978754052024352796) (lf 68723839311925) (lf 68723839311925)) (node (lf 1108016365720617126) (lf 1004393985495842824) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359023) (lf 8707601867903835865096) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3309885) (lf 765686711228645384) (lf 1138823)) (node (lf 2214830105) (lf 963877535123947578) (lf 909820588183748650) (lf 2214830105)) (node (lf 11806492703664705568800) (lf 1008892084880998428) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040960235) (lf 1062972116733624328) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 3309933) (lf 747674508521160716) (lf 2885787659)) (node (lf 10994736874783047434250) (lf 1117005970372755534) (lf 1062958370958917692) (lf 10994736874783047434250)) (node (lf 14027432139) (lf 9297978767246163886132) (lf 14027432139) (lf 14027432139)) (node (lf 7986913395) (lf 14966226964) (lf 7986913395) (lf 7986913395))) (node (node (lf 1224996691971784716) (lf 981891930814890000) (lf 828760191729549332) (lf 1224996691971784716)) (node (lf 31339638579237) (lf 8265006115321614434320) (lf 31339638579237) (lf 31339638579237)) (node (lf 2040033) (lf 9298239977124063477814) (lf 2040033) (lf 2040033)) (node (lf 70926889558077) (lf 97862910705714) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10330428900450345598984) (lf 878301994572759086) (lf 90164517371940) (lf 10330428900450345598984)) (node (lf 66524279119897) (lf 7896071238244798824472) (lf 66524279119897) (lf 66524279119897)) (node (lf 843811) (lf 1008923970718318664) (lf 843811) (lf 843811)) (node (lf 3244301) (lf 129756331606111) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 74771354583048) (lf 4630618117)) (node (lf 12953329809) (lf 927847087293972544) (lf 828760191998033970) (lf 12953329809)) (node (lf 11953940561512599404548) (lf 7084360467899201519662) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 110016824881924623630630988) (lf 76972189777932) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1155085) (lf 3375481) (lf 801717707270930444) (lf 1155085)) (node (lf 25841409253391) (lf 1117015865977405536) (lf 111058459639876) (lf 25841409253391)) (node (lf 114912858300559) (lf 9298023803242437673012) (lf 114912858300559) (lf 114912858300559)) (node (lf 112434676557187077582389300) (lf 1004413778584485924) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1204243) (lf 878304192119652376) (lf 4563894292) (lf 1204243)) (node (lf 64325524299813) (lf 8855401004873196158992) (lf 64325524299813) (lf 64325524299813)) (node (lf 1843419) (lf 8855355991966666555450) (lf 1843419) (lf 1843419)) (node (lf 2105591) (lf 108864469516348) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 1080971124630487086) (lf 1062963872275464228) (lf 6107389979)) (node (lf 1116998273120780468) (lf 8265069170114444247064) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990851) (lf 9150566957436944203852) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 6567671468958578475016) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3227987) (lf 891787500795248648) (lf 10134560903)) (node (lf 15369412773) (lf 1135012670153392192) (lf 114361155338290) (lf 15369412773)) (node (lf 4899528773) (lf 7527109347266800336942) (lf 4899528773) (lf 4899528773)) (node (lf 16980484301) (lf 105012756643852) (lf 16980484301) (lf 16980484301))) (node (node (lf 10537279629) (lf 3473791) (lf 76971317428236) (lf 10537279629)) (node (lf 1581231) (lf 8855121781696298680336) (lf 1581231) (lf 1581231)) (node (lf 123709085556881) (lf 8855446060660679245876) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880279) (lf 860288695038050342) (lf 16577880279) (lf 16577880279))) (node (node (lf 29138736029701) (lf 1116999920173121560) (lf 1062960569982205972) (lf 29138736029701)) (node (lf 93696104730989123407855638) (lf 6715398552731947221016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2072781) (lf 7896125303430559924288) (lf 2072781) (lf 2072781)) (node (lf 8658067569) (lf 108864469516356) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537319477269) (lf 981891933230809140) (lf 828753594928267302) (lf 33537319477269)) (node (lf 855786745484361882) (lf 7084360458003596869660) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892455) (lf 122606552866852) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 114358336258056) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1677860873) (lf 3408225) (lf 76970377510924) (lf 1677860873)) (node (lf 3825524773) (lf 136352529055816) (lf 7453376419664914595896) (lf 3825524773)) (node (lf 113813212455051) (lf 8265060175009817395246) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040943791) (lf 6375899156) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 878287698908119056) (lf 90164517175316) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 7600869285471334072336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512453668770955282) (lf 9150449851752004452406) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615675) (lf 860288695306485802) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893319) (lf 918841536836894748) (lf 765702100633337892) (lf 10268893319)) (node (lf 1515577) (lf 7084369463003828371480) (lf 1515577) (lf 1515577)) (node (lf 193520556818464) (lf 9150593972437638709312) (lf 193520556818464) (lf 193520556818464)) (node (lf 17248952513) (lf 122609506762822) (lf 17248952513) (lf 17248952513))) (node (node (lf 86441664369572614215221262) (lf 981891933365026870) (lf 91267250290726) (lf 86441664369572614215221262)) (node (lf 1564735) (lf 8264979100320919928860) (lf 1564735) (lf 1564735)) (node (lf 991335) (lf 828737104602660872) (lf 991335) (lf 991335)) (node (lf 3506479) (lf 6789149491433807593480) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3440961) (lf 7453286321284087955464) (lf 1204363)) (node (lf 2214797329) (lf 1008913531397734458) (lf 909820588183814186) (lf 2214797329)) (node (lf 1597507) (lf 8265060165114212745244) (lf 1597507) (lf 1597507)) (node (lf 16040943819) (lf 122604674252808) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885902347) (lf 3375473) (lf 747674509460684812) (lf 2885902347)) (node (lf 15772115115) (lf 1008923977362178134) (lf 111058459639868) (lf 15772115115)) (node (lf 13758980237) (lf 8264979113515059462196) (lf 13758980237) (lf 13758980237)) (node (lf 7986896979) (lf 1004396186398179364) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956873) (lf 1080971122617221136) (lf 909824986230177812) (lf 9731956873)) (node (lf 33538661834773) (lf 918813493921644560) (lf 33538661834773) (lf 33538661834773)) (node (lf 136354475983000) (lf 8043645209526441345082) (lf 136354475983000) (lf 136354475983000)) (node (lf 14020102025499227619388) (lf 1004411580500721714) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12416393367) (lf 878307492130979886) (lf 1062939679261163556) (lf 12416393367)) (node (lf 8120639513) (lf 9150449835259330035736) (lf 8120639513) (lf 8120639513)) (node (lf 1892581) (lf 1080983764853276744) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 129749620613202) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 1062924286098374664) (lf 9463472261)) (node (lf 1335331) (lf 981890277923356707) (lf 909824986230259762) (lf 1335331)) (node (lf 56630687883271) (lf 8855247898978539700270) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429788191944845590604) (lf 122604942295052) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 42333143965709) (lf 3539321) (lf 7453313345080875483148) (lf 42333143965709)) (node (lf 11142112669538808283150) (lf 1117024662070427760) (lf 129749620506692) (lf 11142112669538808283150)) (node (lf 8781650092566125297862) (lf 1008905279020531764) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724936103172250566708) (lf 105014366978084) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5570207763) (lf 107212584845336) (lf 129749620326420) (lf 5570207763)) (node (lf 101167217918116) (lf 6420169582758764707864) (lf 101167217918116) (lf 101167217918116)) (node (lf 1794253) (lf 9298167921729048674362) (lf 1794253) (lf 1794253)) (node (lf 2056439) (lf 122609103093820) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 1135014320159031342) (lf 765703200144965670) (lf 14698127515)) (node (lf 1116998273120764056) (lf 9150666008041444212760) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 893029) (lf 9150666036628746534988) (lf 893029) (lf 893029)) (node (lf 3391773) (lf 7305541231908302716936) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 114358336765960) (lf 13355835527)) (node (lf 3154436103) (lf 112163272884296) (lf 1062947376379822130) (lf 3154436103)) (node (lf 1477220814650114056) (lf 8043645202929371578414) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584211047) (lf 122606552645652) (lf 7584211047) (lf 7584211047))) (node (node (lf 13758603405) (lf 107212852977692) (lf 891789699818504204) (lf 13758603405)) (node (lf 1581201) (lf 702640711539064848) (lf 1581201) (lf 1581201)) (node (lf 1008921229322190992) (lf 9298239976024551850036) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577650871) (lf 105014501081126) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836929063844724740) (lf 878297595318222876) (lf 129749620506644) (lf 10182836929063844724740)) (node (lf 135802102669491) (lf 8264925054926368129048) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266031079580) (lf 9150503900445091135552) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 8658034785) (lf 13959422020) (lf 8658034785) (lf 8658034785))) (node (node (lf 10478020867438799962132) (lf 1080971125033140276) (lf 8707691956389057855526) (lf 10478020867438799962132)) (node (lf 9224227823600260169882) (lf 8264952078723155656732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843815) (lf 860264503768612872) (lf 843815) (lf 843815)) (node (lf 3375401) (lf 6272631650169745866760) (lf 3375401) (lf 3375401)))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 76973598736396) (lf 79791760533807327459983364)) (node (lf 466983) (lf 963882483530252364) (lf 8707773031077955321912) (lf 466983)) (node (lf 8634058124478226456770) (lf 8265069182209072152622) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8855513644349823500462) (lf 122608834625556) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 819744752043212816) (lf 828753594659684372) (lf 11745222795)) (node (lf 133602945179827) (lf 9297969740255699828752) (lf 133602945179827) (lf 133602945179827)) (node (lf 65426781003799) (lf 1080963973643829302) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980599019) (lf 891817740988891178) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 981874339434151964) (lf 801730898189238308) (lf 14429642887)) (node (lf 66524279136309) (lf 8855256894083166552088) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843409) (lf 9298276011418640646208) (lf 1843409) (lf 1843409)) (node (lf 3187075) (lf 1062972120894373958) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 1080971125167358006) (lf 114360350031910) (lf 1564833)) (node (lf 516143) (lf 864776895194464284) (lf 516143) (lf 516143)) (node (lf 8121000009) (lf 122604673794056) (lf 8121000009) (lf 8121000009)) (node (lf 3277107) (lf 7453232278088559411208) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p38318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x201e45d8806a837009c02e8212a8330a6c1eb5417837a079aa0ac26d04de00342cf8258a8271aeca08c435281f20c4458540d827a4f62850c1db2141502e3d888b08c9717ac37746438c86192c2dd42d38ea20b4c109540980ca17b422a5407849e1c0c37e831081ff040c07f8026886b108421a54058b5a00749b645798ac61d9c2bc53c9a80a0e649e4540597220e1c674540384360f8ca00c1ad03bd4ffe10e888103be1f1e41387c6a7fb08a49f153fb846206a29fcc70307b115f62b1857ca7ef19bc33685baa7eb10140bc836ca7e721e445cc8bb11714fc61cf838907362dda9f7c39f073624ea9f6c48b0922438a9ecc4210076057c9d6843499ef33dc9ec53e1a7c226329f5c1bb01a2079a9f4c76b0c9e1c9a9f3cbab00ee2caa9f2ca550732255a9f1c5630ece15e49a98414a7c329541f18a2687b7100c1ed53df83f2080c0d453dd8c26025c2ce8297111a1fb640c87ec99ef0e641c38cf6a7b73fe47e581db1f654f665c08381173d4f5e00a801d01094f569e893d380b209ca9e8c5eb0bce1d4217bc24705ed4f3e11581a8a79b1c0c1ed53cb9abe308c1f18d38883b1db420e53c996f20e045c852fb880208cc20e47efa5f61fba9e3c0e905890f7620183dca78b100c38183dca7871d54359871ea7834ee49de53bf8cf619dc2dd53bd848a025c14c53bb88ba170c21a53b9a5ea1e521bfc37f27724eec648839d19294eee1c1838b19694ee61bf8b7316ce0e145b453b78eae1c7a979c4250c2a4bcc9d953b5806e10da9d9c24501420a6221bc5c9086d1dfe24885c90c2610841228097006e1dfa418c87310614ec609f803906764c3c982815e8f6321cc3d853af873e1aea9d6c8330f6720643d953ab8b5216ac387487d8ece0f8c1fd887510fa234443f880d10464d2496882e906ee0d0a96ec5ed25b94ea63a287410e7e09a41ba820b05a909ae3a2874104d60b529d3c4010ef208ec20e53a58cc60ffc07482c2a7471a1c46388c911414e863ad8412a73f158c3b1857aa73b0aac86353378b8e4cda9cdc5cb0c26091404b9331052e4e6697a87d4a72f1fec3d45395885215c42b78454a727028414b47fb91821fea9c8c231271f03f409a538da352171c8d5538ba7164aec2e692cea717171c2e492bc86af0ff41ab5389806210cc03f879310554e1e018802b21a94d361fc934ca70b00c421953838852017c083845484e3092c03282cd04e14e060548480a6ff06fc0dd8480a6fb0fe43b1934f26b64dee40d937991a21fba9bbc1ff042204d29bac5630af607749b9c87726e323243df534b8d8e4d2a9b7c6ff0dfa16ea9b6c24b04e14dae0548482a5bb092c96e535da6d64aec9ae92b2a6d74dac246848b21cd4dae964849121c14da6311848308fe008438285baa6cf09e48db5365a08e41842459058a6c7100420e536183e2045a9afc1af0a514d76247848b21a94d6e331825d0589130e2b8810709854d660548484a6af411c83084911f854d562b18229269a15ec9a9c82326a321fc43e534f87fa0e049a6c229082d4d2e1fe825d0cc60b140f98358a6931bec0db83caa68f100c385866d0ea14d162b684030e1a1d42999c59d266618fa9a1c327027a05829a0c399070e33aa3c9c8c30f254cfe4148434a67b1c0c3a8533b91261f5a99cc85f11a21ed2217c421085d4cde38d863ea66b1674999c8911182220a998c241006a094a997c6110c754cb6120932b866e094a994c421086d4c9e309863aa64b1c6c31e5323830a057a990c4330c7e4c7e4168893916a224a98ec337262b1c6c35e47e5a62a1f9298dc8910c751e1e3c388af0d791dfe14c87e50efe20a421b53198dbe06041b853178262022241ec83d262b230441453138b9a00ec21b5311827e0582987c5cf0676094a986c21d261707dc2bc87c911a221d2984c4270d3604fc27b530782c24c163ec87af913a1eba981c1f710d623243e5408f8f7621fc45e408d811e0034046464188564c0a31ec6410b1a18f2981c6270166120a421c2ab1085130e33e84c2a60315c433e84c6a5ff05e41d181a8a5fb15c4261483990e620e2976d2ed0fc94bee468889ea5f3230441e48358efe20d297bc17904254bd646087e4907f20dc41f48598f0e2162447c5dd08891e0e3c1888e8fff1e1c3ff48378f0620da979c46f0f171e2c3f552f18c7e4bbe41e92ed91822242421c2ad21b11e2e3c58842a5d71ff43f3c8b50fcd4ba6111856300ee15ec973c11b25cb21ec3d1c8a50f454b8e0be817b004d4b860bb8175004d4b7e0748118a5bb01941394791901a2344462441587f210523c7c6630ec6159407482270af621d443d87910f1e21a43d188a30a52045c2478686859302ac16482a0a5b70e341ca837b19ed0dfe96d92dd072e0dfc5bb52dda5b633dc1be8b9ea5b70e441bc838f17014b660dd81bf090949fe39d8739085210ac263526da5b249fc248926ca5b3123c2469272a2f710ac8bd929d25af1244945517b891e12349484317849616ac1838274862b0c5496b92d923420c5c9234315a2f60cb418a832923094b6618d833122f94b5e96b917ba5b20c8419b917aa5b3465418e923aa5af461c91b832524d14b561c7839112ad4b4e39e873b00ba01841094431884210c27d7d2d31f5e00ac017906a9f5f4b4c7e480351f5d4b4e016803300723ec2968c2290825) (ReplayFast.packedGroup 6 0x52e61bb81a8a96f03d425854b584364f8aa59c70d0a6952c632685baa95f05cc28154ad8dee06b41fd8759043a158c43a8877101a4dc445783cd0796077c0f087210e3e4d5404b86130d3a04f405f863b11224bd43fd87d3052e0bdc3658667110d52ae0bc8370a8d71984a3554a9882a51cc08b53e5a94e207439693e4a94f51dc4548686a90b18d43ab81af0dea118c39094850a5152969b887caa9471c84a50c7c7119950fe0f0943f022d527e2658cc3199e01ec9ba549d836e14a2a4dc17906e5526602c936ca6c34d840f05497834e0232a4ac16d032d524e3ad841499a7142c66954918cc212baa47c07b023152362f68452a917081409a54898dea14a2a43c28720c1521640c88caa90703ac1438118a903172ca3fd42d267618faa3ec82328f74d442be545189ae2bf410c807b28a151e610e857ca8ef086ca3ac765082951ce3d28822a8e31d9c20a546f80820962a36d3510fed51ae07584aea8d303aca33d459023151963d18118a8c707849b9857ca8c3132426a8ccf19ba03aca2fc661087612c2454c825115151763be8828a8b70e6420754598f4621ec2be54578f76208aa2ac19d04254b0e231843b2585514e9ea8088a8a3046408d80eb017e333c2648ccaa89f15f4a26d351114d51161709444a8970b7c046544982620232a23c2e3288b181c66e544385b63102a20c669058950fe3d187c2a87b2164417543b8dea149aa1cc48d234d50de0b08009019550d62be94338e4250664578876a7e34ecc9f7d2e502314f964578720a6bf05b49af53dd90621f3a3f6c7ed0fa14f5602a805704254f1e3c487cea5cf4b9c9d953bb83ee222a3d3c1170d0e1e9c45453b58ce213129d8c01701094e8616b8c40a7271734a095389913a16729c2c6710d25230e37a88c2a6eb03ac08c53698eb215f240ac81511014d7e3db8196a6ab1c7c2e38720a67f173499f42d3880e0b4a9a7c24527b94c362b1930ca6431084990534b84964f529a1c21d26e94cb62109388a63b0e249a5530f8b9e4c72979c3f926a94b46201941899ef12449da48db80624eea46cc0a125e5235e9f793e491ab0ffc9e348d3a7e233da468c3f92741233e12093b0886f108421b48c988424e12463c6152725230e2b2935e911f108c44748c180724c3a45dc5cf265922d63b3934e914b10ac9b4487f80764d0a179c24705e5105e1fc841685870ffc1614295848a0a5214cc24505310a5e122829688e710942394873844a4b7a220c4230881111e211844686b30ff41ac42c587fe0b1215fc3ff057d11be212846e86ab0ff41aa435387fa0d4a160c3ff05810a4e122829284a7090412942f9848e0be217ac24705e921be1fc92d088270fe4209441187f21042207c3f9081d10ce2108432904f00ec21844f5884e13d2221c42308851116211844489e3109c27844f3884e13ca294c5650a5112be2b484ae8f93209c3e44825904e209240ac8271029202e413880a8ff3209c3fc47a7904e1e9a0fbc87f03ed1f1643f87c490a321fc428481990fe21ba3d2c87f0f491eee43f87ba8017206400547dd90321f723cdc8190f35200e40c88028f1321cc3c4479990e61e6242dc87310b5228e45288a2909f229442747f5914a1fd23f1c8a50fc5218645d8860907722ec41d48af9192231a435c8c910d5211e4648846901f2324407488791a2221a3c6c8d10f1921a6468886890bf234442f484991a22122406c8d1101920164688804913b22744574841916a21023cbc8b50f2d19ae461866a8fa723043e9477d91821df242ac8c110a91cce46b87329137236c399488d91a61cca445c8d90e65222646a8732910f233c399466b913619aa2cec8890b392216443859c910722142ce47d3910616723e8c88d0b391f3e445859c83ef1f440fb47cd8f9e07da3e4c7d303ed1efe3e681f68f1b1f240fb400b8f1a002a3c4c78900151e163c2800a8f031e04005477d8efa002a2bdc21d0ac615ec43b88c90f7e06b40ef88c70dee1c7c43a943191a2203419383caa65709042e3932a87970fec1e543cd87f60f32295c5650a55149e2b285268a03159c28045038ace140a256c569095912c62b484b088db10942364471884a11c2235c42508d513de21384f68aeb158c2ba45778ac615da2bcc2290af14fe620193f8883b100420e53d384964f4a9e6c403279950be1d692faa767089c9cf534d8ece4d32135c6152765040e081826aa6ff10ac9bf538188564e029acc42b26b14c4e2109312a85b172c998534987f64d229b5c42b26d50b5620382d484b3092412c44c78ae2131a243c42b090d1206215848088ff10ac23f44c18ae2130225fc571097d13162b884c486df10141b74373880a0dca1bac40506e90f7e20183de87b3100c1ec43d788060f5a139c24b04e509be125826e84eb092c13a42c9849a0b22184c24f06110c36127830c84db092c13644538852114a284c56f0a110db6202836c86e310141b84311849e0c42185c24f06150c3e127830e85430934150445588521152228c42908a11136214844c889f10a422744838856120a242c42b090914d62b68534a5b310ac96c54098852502298cc405263150ae09e82f7272e0582a14c8790f6f22ec3db54278bda09c23e5c7cb03ed509601d8434a84700ec09f942182c2507e9d68434a83b04fc9ec47e191761f82432c87f10c9)) (q (ReplayFast.packedGroup 6 0x4f8a405c80b110154fe10e81af28c554ce1c59532aa7b0e2c0b586c706b154ee0c08508aa731bd4a1a55378446065aa9ac6c50dd154ce0b59530837306e40f355318ebe532611194c8aa5f0eb40d4552d84420fbc3ad838f082554ae20181bd042554a60de83dc86cf01e4a804317862e0d9aa7ec67d020e1312a52c173294951c61149470a9bf1beca4e47a7837a4f3234cc2190eae02fc3d346978b9a10bc417882d113a224c35a85990d2e1a6431f888729f91f0e33180e90f7a1f0c9bc87a329bd4d8610c87a50f8a4d82a93c0bf043254969b49523a5ca045aa83c1bd2a0d54863e68116aa3f089ca33530b8ac605b4985551d80f2065aa8dc155042e077aa8cc21d26d1545e37a8720909f213c43d551586da1b6418754ef83e20f2aa0cc57d28321c7aa6dc80b113550d63ac9434a99f07cc08c54a58d9a0d5aa51d2c9032d511ea67884c90a71f24429541ba94207829f1c1ad0dee528c0f052c98f6e1efa670d4a503bd337602685df278d33660d883ca99ab031c669c79b1065333e3c487ea99971e0c4154cc38eb632d6a5e841699471c2c14f83dc992b4f540424c41a83215f25f1c7b7103e105a5b9d1e904f2467a57ed37905811e3ea23878e93c7218443c49e19fda09ec80047ef8afa4b94a28478f93c233843c78afd17c61fbc65a822501b602dc068855529de33624f0c78f054a2f8c06880db016e2bf43f78cb5044a278c4f0875b1986337416d8c4101d25144a5487a31946208420181bd07ae0f7420b873f0e860ddc1c08399192a2dcc0bc830506e608aca0d4cc38fde32d43ad8be30f1e037c66582af054a034405b8afd044a334c31a87a7254231041f28ca3037a0f74386870b19aa12142618cc325911e3e57e87ef196a08945f193e30aaa33643b3878f19ba0b6c620857d25e621ec1bb838107321e8c64a8b7310e605e403493ce8f1f334c57e8be327c61574665855519b215249d98cd510ea4de43c78ca3037a536c9e2478fa76621d443486fb036e53043c78529199e542c62054f790d621da9f1cbe30a9e338457e87ef196a1d6c1128be327c63362453c22b03cd1fbe16b8c4105c233745f18afd0fde33842aa94f519b11fbe1708cdd05ae31043318afd01d20ffc5f194f70eae33649d38553199618d43f78687192a229c1d387a516e6544e10f951180ee0462a87c415293f0784a22c7c510454e8607581169987118c6674be3aa1e3384a888ccb288a2bf45f180bf198632d410c87672742527c66e5511aa1e155c670550f998632d457e8be30432524c411935126d23364a878afd0432524c41187c50f4a0fc49b0550f817e152c66554458a9a3362661d44519855436a6384348f4f18d43d3550b88c2130aa84c6a70dc1541e14d93c4aa0b05a40b382f70ffe1e12a6cc1ad29b11fbe331935b0fde1a1aa81c1b90376009a669ccd3288f511c66154d987d65362a80c16b032d4d7e03b935e86cf0d9c18654ff816e079a3e6c7a30f994bde435884a99a74bdc2a78cd2a9fb227c34352f7a5ee2bf466c822705c20b6c65a8c410ece03a42be887b0f46046403d8cc2a85315f4a148198a5ef4bdc67084e70aba334aa7dc63f29f31e6c44c543385420aca97bccd919ba1d8c6698afd29f2332c27186350ae24ecc43d888111462094343872d0cc650cc620840705ae041c65a88b525e60f9464a839919462dcc0de822b25ed53e666e876329ee0b5c65a8cd301be2bf411393e3a5e64f8c1cc83e516e6328c1159416a9ef337457e8c4129eb089ca79d4e1276553c628c808ca9531d6c1f294a8a9df32d43b389e313c2078c0f2857d25e621ec3d1811728a2038c0758c41199e101c2b8821325c64b841bf46d78dae1d42a76c46329d719a425754e98d4e1d42a73c669058552b696c84c6a88700dc06553e58c4a0a82669cafd17c6334c66594ad27ca133c6679443043202fc07581170f4620843ce88490cd212bc2318cd505c232d4a49853b19c14f9666993e519c21534a5653e599ba2bf45f18ccb017e08643ab86350f4e310416b8cb507e24f94a4947a781d2198c3d354e5835a0f8c0f0549387e2524aa56cafd17c6334c66580bf043233649d08cdd05c232d43b3949f8afa21ec16d949ea74302fc10c876327664b9c43b887b00d24dc43d19361022e07c4074934318824e8465a94dd25e60f8c6708377031a328c5b9829b27be4f129d0c219017e4ecc43d87a3022e03a49d0549f988251f63d19450a8c30faca56545181d2045a669cafd17c651f466194510f3a2124a308cd2a8fb2f8c57e821919b251f4a4f94e38f4621ec2bb547d95fa3364a718ce113c6278466e876329ca32d4173947d0cae0f8c651829b278a07e4101820503820714979837707320e045b98c9529ce009c13383730e8e0b52a73c0dd056601040d454e599ba2bf43b182190afa53849d054e384324da443d87a3293e3374a6e94e1274232d2a70c87b0f4621d49bc80e90cc6537e46a8281023153761f894b4a8fb2bf466e8cd90ece0864a3e9474a9b70a6c14693a51881536637b83cca9af1d6ca6ac41529a71c84a68c8af1039533e4308502a99b01e408c544fa89e1a1aa65c22700f253262be9429032d50ce3b194332765529e3b294a6a98f1f7441954c5a6f21e72a61c20b0351530637d84630a5152fe20994bda8ae065aa5dd2e306e5) (q (ReplayFast.packedGroup 6 0xb9c0858f092b62394434186851bbe0a2420382ab1bea122421988330f36100434082e7021656c471a82ad1ca238cc3718dd31bea12241fb8e570e361a5a784c5c3086620cc3cd8e2f1df203340ed8e649deb2f9c203840504da0ab4201826f0b52005c15085c31bea1224acc956d1c0a10cc41688931dea3c2477c863d0e363c3a77ac40717ce101413785d72b3255b470285c31bea1224219882b0f06182c37182ab055a56ec41492f51c660a24ae68e151bbe56246fd4e3397ce0aac15695bb1bea1224219882925ea38cc7108e8f1cde56247344e33848a2f9c203840504da011cadd8df5091210cc419879b0842561409e800b012e38cc1258407080a505418984011dea0ef2ac2ce311e2a076cac54fa38806101c5f3840504de16a413680170542175c2e18df509125664ab68e05086620ac3c188330f3610046f48e9d05123a8c7d186810c161b8c1db83132b853e8e244840708020b9c08580d92b62389a76dc3c31df93a2601e80311bd139ee04b80991dfa56a47ad4df597ce3b6cae3956d2b32092c2028407282a56ec1898e7b1c0237d47028de31c3600ec09e8e891deb06149ec4e7b8806101c202826f0b5209b400b82a10496505418985d7008e56ecae395991cf63d5c78c8efd0846116c1238e751ede3cc409e869d0786573c17c8f5b2b66200273dc407080a56ec12594152b8e55b4acc8e0500623bd473d8e892b0a1a947d155858806101c202826f0b5209b400b82a104965054189843510521fec74a8f0f1ea204f4ac24f2190721f3a744c313080a100434e8343077a1b8ca094e7b830a5664ab68e050496101c2029415062609bc1368017008e3a24a068e7a9d1300c421084030b52101c15085d72b8239947378e9507861a7479081471d11573e30a87ed04d53c8620184070542399412382f9100220e43c484450142129c2418e809deb00c4acc956d1c0a10842018407080a09bc2d4826d002e0a842eb80472b76571c78e8ef5048a10d44148835088a111c25384831e42185405087d30efa13b479155cd8dce3c92ae5c7e50865572697a82989c0b115c22e8e04ab8f170c2e08f6e9db73b6cadec5c50b863aaaadac8070f7d55be2d486589db72f9cacc95b517ce55bcadc95bd007a3b6aaded5bd17cd5716ab68be6aadf56e4755956f2b323abc22b95c3ab765714ae18ea0ab8b101420088d3077a3a8aab7d5991d5e115c371956d1bd256ec0188ea1086a3b1c417869d2add570e72e95c1830a50321bfc6e306fe0ee479455bf863a3cc2adcc3132b7256fc7508ec7064e3972adfc3132b7e0c74ab682871bf556feadc82872ada37d2aded56d050e3802ad9c8392b66120a317c62f0fa556ee2018405080e09b400c83110b5609baadcc403080a101cadbc30b061216ac00c8274ab6b56d47ab845b2b5956d6acc95ab88ae1174ad540a7814e0a82ad9c4a7088956c604b80c6ab5f15fc27355adaada3802ad5d56d1c0956a620184072b4f189c05982a0ab4b184c3e955a38f620582ad0c61508dd567e2d48482a8f754f4a3d8808ab3b1d9c9794781906e1e02acdc85b0fb5566620284070bda019413a5597810e565600b80e0ab234ca4aba88329de31f6c776c79901953ba625986409dbf04c40434edbaa1a094a220c5dd08813a6602d84529cc3028430a84709c5702640654be79db63bc45f38e990b8a3b7c1898e610072094c3ec889d0fb61ec4ac88ee92622076c9878e2b055e3bb2ac9c61b0cb1564634d8ee8ab1f224c31c53af8002000c14c92eb05f13b5e3fc889a97cf0aac5f34ed18d3a04f476882f710021fec3d888ab02be0e7435d4ed1870a0e0c5f74ecd8d3a04f476682f710021fec3d888ab275e057a766c38707122fbe0af940b0d752f9e7308e2b1dbe1d14201873d03fe081c15682a31dda3b6c0f38ecd03b62fbc5f38ed7067a3bc43938ed10e360f0c5fe4bef9db63bb43a2873d08023bc4393871b181d2f9e1c08edb0e8a100c39e840517ce0f943938beeab1b0f8c652558b812e032aac4c3c32b0f184c9de558587860be2abfc7970fad2f5e5eb8bd507ca2f92abcc45b0bba013c22355718d4a051c27a556f913a1aea76fc405080255c4abc8e991dbe3b44ab78ee91cc2324477888cf030a0e64ac2557d913a1f62abcd5831da23b7e76f957d2ae210142008ef11cc255e401d957f19221a7417b88010ff61ec4455815f0d7606141ce9585876a3b5aac1c403080a560618583090b46004412c557faade0c9c768557d9de2173476f557b8d3a1aeaabcc403080a04dc09e83091da122ce35d88b32aeb1f741295571aae2101420095752aef146c1da5575aae255ce39e874b0ddd55c6ab8840508021e3c1db83891dad55c6ab78ed11de20c9c730556f8806101418583090b46004473082591de20cec74c556d880a101cab5c05904d955a63318686a76b134c9da556787de2342ab2c3fb0dee221aab1d563194e0f9464d556387d20fbc68c556197b233141f58c9aa9d31aa4a74555f8dee1c82aaed131250a0cec8c7555b8afe137aa75c0f529d5556642c859c83d34d4440c857d03d214a2aabc2232aab064c3db955390f215f2a0cc759283155460418081004d553ea398416aa9b06b437b83caaa971b741ba55498ece5512aa3c22727415516113857caa871b340b98358aa830ba41a353e387d6) (ReplayFast.packedGroup 6 0x3d4a73407f8f2601faae2c69b278d570e0f5857cab831d9420855858d3a04f421a8829106620bc3fd87b32b0956e62e9946eab67390ca048e2cab5b15b42b895ab8c3611faad4c05b089d568e22d8502ab331c340e483dcab2f0fc41f58b84a9ab1d6c37a94d4aa771844784c5c91e114fce9f9857ca91b0194a46533d8ed64cf2a87c13d0d3a0c9c0af9397a72e0be2a45c1f9291552a617c92eb2b0d3f867f08325064e3f227f0cfcd06763f829d7c7470d254df619c81db26214c563138484a5e3026424780c69ea306940cf82129cd302643088e689e4f177422d804f08893c96308846e9e470ce471981db11621ec49884f1586b609ca74ac7030e4d39be09982129cd3123c2374e6586b60c3272ec85d1c431ecc0af4c97892210ca647c73f0e6e1c9a5e9c6df2a751fa600b84828c3b0264308848f25e211ba1dcc035005e3ef21a6c29d038a0f5a179c147063a0be4a54825284c300e41e1813d05321fa497a87ff0faa0be42c78252814f029c27082f30ba200f4201840508020d1c30e8e2104c23c5479282530fb61f643d8889d069a2f4c6478c910ab60f9464b434d9e2a39a41a68f2326221a6ca87434d87ee100c9d742618ba200f421083f70806101c1a68e951ea204f412987d50fb61f743d88161039a2f4c9be81cd17a60f0c1308f0e869b0fdc2018405080e0d347378e5d262a39921a6c69d0ba200f41fb8405080204f4acb82530faa1f6c3ec87fb0f62227417b815f0d760d340c286e307723c9aacbc13d0d3a174401e959704a5388630e85d1007a38c47108e351cae04f4129869d2b2f1f543ed87d90ff61ec4ac2c89d2b070be443f950f87d61af2794c5d1007a094a74ece270dd1187674e8e6906763c92179c0a709c238ec78c83f71cea0bcc1a68f29027a0c8c01c8f312a1e094c2c6858f0b963da430e8efd07860be412e87fd0fce0a52a87cf191cea04f419180390fb61ec40af8185080a10041a383b485e704f41918039055e3da415285cb1e623bf412983c30faa1fec17954a98ff61f5277ac48b1ca13a8610d950e9d3b0c941918e9484c7122c308863e84c30fdc1218403080e100417783e3186e098c13087d10efa183404882a09d1f002417c4e5d8ba200f4ad4861d1d023a3c129848b1de9377e2518dde9c4f209445f40a789c23a8471383471cba3a9c18f8eab07ee100c2028407014e3a7498ac3c3186b30d412e8c8e814f3a9c18f84212b5218740538eb31d861834763848b0b921a7498a53af880e4df612e8c34a62b0fdc12187450e7a1014203871b0e4e310c9998263192d225644e88949d7f0be440187d09d5f1d8420b4bd3880610142008c8f19220f8c5e94e4981d20894a5444e19c0239242708ec6994b04ac07044e19c02392471393af1c02392475f937d1c4e32941898eab09c239742018405062204dc00c8eaf1c663a9a757c69b084222ac458889d10aa13d427c8eaf2b064eba757c3f7048618342d4859d08a6178c757485b8efa1ea2270d3af0b62029c74e8ebf0d360c4c21083f70486184c42d80031d4e1c6c35e9585115622b441887d311264ca42f186390912122c75786811d723acc09584b309c1216e2d880a71d3a184c75f869b06263a9c38d86bd2b0a22b442d889309ee4cdc29084892629560e34d9582994b100c2028309026e3292ac1c8312b061224989558588420fdc12185df0f9d560e42d883109ee4c4c290931589164d647594ca59d8e3afc7558e5d1d4e4c5465293af855e3b0a98ac7450e7a393615787269c933924ac14ca58076100c20083390e3638cc6528cb711620f8cad14e49a62a56149be93af1c920aac7104e498e7a18ac3a2872706263934155813f0d3607fc1038e3503ce38cc45588b110aa20c427b93130a4212242af857f1c9139361558e4cab0b0ab41558e50a6fb38049be85cd1d564ebe1558e3aa6fb380476393158556395a7d1c03f2b2d3d5e008801f01c13c26994931f0c753bd63ed88312651338e1f58ce29d13184c31f83eb04d538ce34d9314814f100c20380a69c0b128c2734e0184f60fda6fac6e70d75377e09295ae8c3b100c203861d014d34ae00f831097cf4cec31d43f787ee0a1c6958ddf1a560fdc2e28df509122f9cacc87db10623804ad68be69c0356ac2194ddf87ee17141288be72b72094a695cbe72ada0fdc017803d1c01315606c82e687ef2f9cab683f71a5631526e9c3c3275d34ae15595c507ee3a247554c5598aa00c40158e3a98ab380401b8dde87ef0fdc62a8eaa907f20fc2374c5598aa100c2038be7080a09bc2d4826d002e0a8477e4c5597ce55b4acc8c551c02116c7ab4ce5ab121fac3cc958a98ab09145f38407080a09bc2eb826d008e56ec6fa84892b321d3c39e82ab055a374c34082e30d2613542658f1918aa0f0c7a58f371c6a16fc3098423012e18ec702889098ab100c202840708022c3468c8ce518aa34b4695866911aa4dec45a4dd397ce56ecab68df5080e1004173810b26ee133426b8dd31e3209142038be7080a09bc2eb826d008e37d4244959907863d2c79b8e350b7e184c21180972b621e54702c77d05e21f4a6e9c403080a101c2008d1919ca31546968d2f1a561a5e07a937c87ef2f9cab68df5091256642018405080e10042e18e05086620cc3cd826d04de005c2d482a11f460ab41558ef50d02)))) (q (q (ReplayFast.packedGroup 6 0x3b8c191833b24b53b8e8ae832522413b7676e83250646454a76ed11d0676495276cc45720a13b5610482071d9f53a41874eb18ae203f410949498442064a4a3c947129216ea564c21b044a08845644e9b87c20f8c5ef4e938cea16ea746c0e92a464eca742c0eb0cc212c273fc4971ccf02c429784849cc700f4ac84e2d845e4d8a712c1af1bdd381e10e81de9bdf08740f04dd98436539252dc75f2a69119621188350fa6119479342f78d3a0bda433c45728491f3642a84f48bb700fc2ed4595807e16522edc059024602122cbc05100523b8422b85970b8610d4417889d10661ecc7758ef30bb61f3419c8edc8f9b1a6c2b5856d26221af435ac1cd0e22157a2edc5db1dde128477345db9dd600a477084570b2e170c21a88291de61a6c2ed8ee510661ecc211815b091618443e98ee714b6128c716937d1db9176e014842302b613ecad68ecf2b4a3bba2cbc03b007a57ec74d4593848223049cc88c6805300a42df88670d6a0ab429240298ade1f340148def08ba1ad429295fb005a15acaee85930b2e06142ed95d32825176e35a85250bb657ea2cbc7cd005237bc22e86b50a4a57ec2cb93d90bb70ce42ed45258ade15c429248678ade15c473147cd8ade15c4af046b580520a1c6f745f986b60eda2edc56f0ae23a12107d3051d1900a6af38f770262579c7bb8ee300b2083c2d4856b0ada15c427284df0d02122434780891efe003c01484871eb254ec7ba4597827e381a2c9c69b1c0d083eae78ee300b2083c73f85931c0e399c2cb8eb12bf60104aee83330dce3d6434d813f0b8600ec35d88b101161ec49914597841e39fc2c982851ccd083eae78ee300b2083c3a482e90b2e0dc41394597ab9e3b8c9e994990b2e3ac4771804100b2069c04545d7807e048c044459780a200e419185c5056a3b8c2cb8e25058e3c0404b82530faa4bd43fd82970b323b622cbc03f1dc6165602c81230b17069c042415b8bae177c2ee815b1bde573c2c580508b27573c76a458b8bbe17740ad8def0bf20c4c2eb8ee30b261f34a3785a32bba0ccc1938e670b1639fa2c9c323065e39fc7498e668b173b8c2b0c35b061a006478a415b82b657ec14387cc82b717742ef95dd1e3e578c22e80310bf20c4c2c585930bae16442b5856d06760c9c21a87cd106620bc41687b3113a224c73f8e070ac204fc0ad81cd0bea17dc35a87110abe12242ca800d04b2174c31d95ec8b2b4e5478a8ee28ac3177c2ee85f91c0e578c22e80310b1610d441488550b26054427b818b0bba177caf195dd0bf20ce40a88f2b1bb2061c2b085db0b261174018858b086a20a442a8e0709ea140c43387c90b2a165c0da806f0ef939fe2b785711cfd3cae22e80310b1610d441485950b2e01243be809b013a57a427d8efa9e3f17742ef82891ccd17e6af185dd0bbe17e4aee4ed986960d6c78f813d05ed17e6028803b0bf1377601d843510521fec09e82f72a7a4f626ecc56f0ae23774a048dd88bf3162c2c985f90bee504a76acee31d27016478a4e8d8072057a742cf3b28123b7273fcf1f28123b52703c56f0ae23baca048f7a9bdf15bc2b88e07281237ba733c56f0ae23caca048ed89c4b15bc2b895b28f9b15bc2b887cc80a301447128e67055e3a4a733c0511c4a4e047338e7f1cf1399eafd8e5f0482399c74b8e8d2bd6171421287cf106239e401e848b0865399e30886131d0a13ec73353819d0a4e047434e8d8d363a32afdc2ab00a23892973c22725cd569612285bf2b4957e6a2b8412abef051c3528ebe80a30144ad6805109f63a4c2df95eb1cce09143098e8d1d2e39e421395f69997332c21955f78d364f7467b55f58d361aeaaf6c56f0ae2177c2ee8e629cff57b422b8e7eabe720ccaf8c79b2b6157be0a382f8abb7576c9944e6b88ba2322731cf7f28123bba6eac45d08ae3ddcaf38e0e9b0b04c426f47cd8bbe1774292ce9b28123ac2255d3530af110f6669843280a33a147318e871cf236142508e8d006e170c2468457086620a497c80991d26184423885252bd620cc3cd8e69084a37540638051087a09041228e5f0546399a028c0370b86123422b843310524be473484ab10661e6c41a80990ac2111c0278051019608643e681189b0b39e401b85c3091a115c219882b0f0620bc44e88330f360264af5856b0ada15c474b8e8d0d36361430586b50d021c44271855f021607340624d859cf200dc2e1848d08ae10cc414883501321094af5856d0dc61b9c73595ef1bce013c79384471b0a296c21e55ef8ad615bc0d3851e89df1df427787d2abdb15bc2b8845d089e016c6f34e638ae215bc73f94092bce398c1408de6abd715bc2b885df0bba398ca048e7eabd315bc2b885df0bba3b94a048f7490a7214c257443d89d610f43be55e78ade15c4ad455e581d6547aaf1c56f0ae2177c2ee95e19dc250247ac55df80b2022aaeec56f0ae23bcca048f82a89b513434353318b8a4cc2aedc8330f36032aad6c49d2b595766ac58cd3086d4e062b6857109364e02aebc69b28164c42aeac12b09bd216642c8784aba71b8c28f555582da088c3ac9554aba31d7c98655cf80b64e52ae6c04d0ef91e1e3c3882eab8f123499454e78b560c32710ce21106513f605b82b289f715b42b884a98166189c24340f389fa13ec25584a9277503be07780f30ef9502ea0586bc8f27) (q (ReplayFast.packedGroup 6 0x50d2b41c42b2d065b1607e84c0994332846598d2307ce302ab61c0f900cd5b066a88da7073a2ea2b5fc229043a088c5a356bd87e635fab5dc62105415ae62f2844cad5b167cb5656b7863e48eab5acd7d18160fac6915237a4d244a41939236ad672da45a383f3174133ee0b6816b19f52ff61f083ed07de2ff2b58cb9b042e3022b57c7610eca369ab56c5a10cfd5aae66f83f117c15aa61f683ef18615a9e5e283f118853286b538be107c63282b53c3ed07c22fe2b41c5ad2d055a963a087390e4e15fc32b84dcad470fb41f78c2eab87187c241484d887612c4426884910c221d4ae195c6ad4302940518212ac6b1b1421d96350a0559363af821d2c995a7e0b99696ad3b0bec9e6969b84060dc2b4cc39d019946061ce91808f231e44aaf54a18dea06bca505697835e4c32b4ac1fb06e15a4e2bf92a0ac0705ac3639602ad2324ec1c589eaad1f389c437568d849e0dd2b45c25d2a855a2621d857d109e52dab43c21b07da104ab3cc3a32cf15a161c89628ac2f16ac2d8867eab4705541f69616a30305b436282210ec20fc44689181103e2184ad15617842e104c40f88230f6e1f14b0b54a183be52849e1417d86e20dbc0be936cacfb1d640aa967cac27584c3df4e9d873a54b43598e9cacd71d5410e966aad0716cc33f5493848e524ab40c2fb07b559fe125824f06dd59ae1f9966aacfb085c2be887910ee1edc9b89617ac2e064ab35c6b32cd615f2749c6791d2559362be967510f1564610f964ca53b4a74ac89290acf70bfc1b856758e821d1c4039674acf30bfca5556778df606dc2935675a94a0ba43555673860e1aaa954d04f08ba4aa2b38c7590ae959b6359875f2cd959be10e8adcacdb15d4b35c87910ee22e445786e90e564f0a429c46310a559a64279412a5ef4bdca094f7782d63ddaa23c0f502e6511ab33c6f5035e1c7cb32d4a103bd1f2e40787ca98833104aaf544788761b34a23566397a6147aa64c759299149e693c845724dd59861f780ccac9b01e4b26565f8f4a204ab2ec75f0af9596e00f80190211596622e9220acaf06041ba565582aa0fcca8c887910ee1edc9b8819103de381a76ecedd08b63f829ffd3ff0af9594e1d486ee9dc73b8c8dc90fb064e460ab04c7632a5d3f867f09608aca33f0c22e90d4a9b70ff436694db2a85593e17d8346a88f511c258564d82da590c99cd339032d592e1f880ccac931b9ca984ee59dca4af2b23cee7234d59160b594c8ac8705b4b1c564185f64f34b1fc20306e958f60b58356ac771d7ca3d5639887658de3628502a8f7088ca3d50f98ec615d276ecedd21f158d60f984b0a347117422d91a2ac673fb422e91a6a5934b240c956318ece5322afcc22102aa0fb4afc8194ac5f052c109562d8ec65322936d26d218a42ec24590beac571c4c443562987da0332b13c48b086d589609f84f4811f065c04786e8ac471eec0cb562183020dcab0fc75f2c3d563eac787d6ac3f089c089c57d25ca044ab0ed3510ae9586e10d83f111a15866435881ca83706bca0d95169fc309447f08fdb0646409a0ccc7410e721c9a0cac19903d60652b0bc1ef03bd585619d8e62ac27201c1ab457b8eb215eab08c5090a3d583e6a88cff07062ea2a5fc761230146ce1cf8b9ca35f018413951a9a06611749395181844252fa87cd1af21f20c9c8c0508da352423424691b2ac1b07241ef560b80ca4db2af4c0612bd158267f08ff0abc73fb4af191a69a1f05b40b58d0ea0af415c22b904cac0f018c2838452ac0b088c363816b0ebe15f443c96038f6e201c45c835703260c9c37456018eaa1acc37455ff801e005c04555fd8d8e05ac9dd55f780b2015c1ba55ed8ebe088c2be55e1a31257847f155eba1de0c9c8b255e986c209ca9d8c00f2761578e22c91acabc311648c555dd805a3f9aae9c6cd2b8f10ec281535388b6117495740cd8af24d4c43740c98a2e1392000c0cd00020322168c2d10cfd4696864848b218d422684491a5091e421a844c49109164222ad9d1a70922422aac8c48d219955b642d8160aa9b4b04966848d21d954ee11681e6aa5f05b4a6454ed80b61142a72c69d027a0be2a60c13d05ed4cfe210933ea927109cafb42f38d4a0bca130c31f04c13b361998ecc9da30ccc7685429844650a2985c22326154c862e493209beb17046fa4ef3844a3bcaa2dc03b2b8d38ce19c8e329e47171c7915451891654ea18bc061062d0d9e10f83668af70fa42bd534baada4d2a7bfc5c91efd3b6622e8ed89dab052c76a4e8d844e3a32a17c0372b8d219e2e18866a67b100c99e537d80664df2131c5c904c55056119952ea82703d4a7653b5836e53029cac22528a14e0610f945aa6f70924a0a535b87fe4d6a828c5d120a10ee601e83b8a6470facaa652c78436524a67bc42119ed236e21088da918f091446348c184822302437c76710dd4aae07e93b4a4ab1db4a17511d81ae28a2828c03d086528a6828911d14520f8c4c7511d87ca0fc44b450519412295c1f5896c9cd7170c7354e638ba2398a14bc0970c260a5a1abc6c706ad410e14d95988253128c00f8011025207940704f7f891610ba7bbc07d070e54da795c063089d3c7e30f84869e03017c1094ef3881e4dec46a4eef9dde116c76c90469ddf3bbc76c90429ddf11749554eeb874a09ba773c45723593b9622b92c69dc7) (ReplayFast.packedGroup 6 0x30be1f28c2eada75c14b69575f8ec61d646be4f239b4a353c1f88c169c67171c719462180663c8a18bc149062d0a7614e975e85a3188416856dd8ebe5b72b77c21f2ddd5e0e37e93e8ac7b0e2cb1e54b78cd252dab3cc6d92cf1588636f9620ac1717b4b0544ef884e13ba079c56901e511962ee84649d7f091c75f550582d65412683d0bd08ae42ea675cd0719d6357a683c3810736341a675c38919d55e06bc08389073633a2bc0cd010702354a138c7410e7209c4393577fa6ba5de6bbf97791abd5dfe1cd839f172547768ee827b231d5df694190c1092249ba138c27127b557ceaf98432aef7478413d9194aef30e645da427185c609c2bbbc0110032022abbad6bb056509c61388198aee7357469b83e318415dc630f847ea33f47a413d919ead07004c00d808aaceb066c109467f8fc61ee2138c2ad0a9a155c138813104e20ddc31581a705be185caff8541090a59d41a3865305b25d8c38883132d065dc433f85e51dca5ca437196472c9a173cabe8f28aee3093c13881a70cf25b147498e9905fe14341de56758cb659d2bb7d1e704f64672abed57d0d7d5d960cb9457a8ae103abb1c0592e715d7e0e283dcaea747ac13d91a0ae1f478c13d9196ae1743dc13d9102acf700ec01e90faac9b469c13d91f0a823173401d94110d7d09c6171854d04e1513610d88a89c9b08e4268938e84e31d0439c82710e4d344eba983810736344a138d44d0cae194c726827105b20ab4b879735280a59eaa26c65704e20ab41d1865307620ddc31582df0cb61d1c0cf97632ebe13741a3824f0a12156cb269765289a5c2c6bb5765ae4a18246e6564d8cb6567487c8a511af633d46b68c0b2c9a3a4abb1c271055a0e8cbb189e0a89b22a410d8605185143e63b1944d21f15d8e16c85e6ae570f8c69a42718e821ce41388726acf719f43a3824b2e72179c74980612cf559d6b9597252cea5a966a78d45115159d6111944e84e309c49edc2ad069109c616f8e4d06ee09c41d297632d4a19f433c85e70ab61434b58862b0cb65d94b3a93db11525b9e3038d4ea7b75c946418d11177a309c12e807d27b559d6315865b2b3a15dca27976d10f233d46b696752dcd5db6526860714595d8e13883a505b20ab42f389e084e3194c30b82df1c9a5ca421485e504e25d7c16c97628bcf179c1374cef82da33babb5ccf3070e2e6abb4ccf5070e2e72bb3c6150fda231abb2d765149222a45595765ab3a513c5285763aec619fa454c8a92d215d8eb8487470cf24e441de837505fe093c2dd42d18bce0b42bb0c27f1fe53ece13f8fb2a0070a2413f9002a6cf48049b39060a98f18541304fefa98e3fbc13d9002a98f0a1ca63575f8972128426e575da0525d6e14091d6aeb3179425c867eaeaf22a4a3a57559f72117485d57539aee0e24679575180fa065aba7c4571f7d5d363048607177d22a6454970cab430284ad0574b846e1072141c28304f24782ba4c27d22e55d1e13d8fb2ae8b0a04840574383b6575aba0d2e127f5543679485d1007a5432b9dd73b07794f6609f85cd27b15cfe140916ca98f0a048b850519e52531c8284e4d8e821ce4726573d86925cee1ad8346ae6b459cb9a8fdd04fe3f8ab9ac2852e69459e14482870502459ab9cc5e726d95cde8db848b23615cd613d8ff6ae671a6c34e9022ae6345ac1408fe6ae5f1a6c35e572dae5a3f9413d8ff8ae5b0a1c1409168ae572e9cace8b90ae53598c1de57278736351ab5fc3e32d7d5c966a8959d1b415c8e144828123b95c866a3839917455c7e8ee828120612786b8d89e09b7f18243038dbeae3b0a041439162ae370a04143916eacb359648095719a07a1174946539380764e4ab8bc69b0d6d5c562669390ae2700e47e954fb8c26025ca7d80c6ae2340fc143919eae0f261452483e3143d5ac6b8396b0ae1f1374118970903515afe0d68ea0ad635afcb584d45845208845d34385870a3512703c1af1c0d5a463b28416870b0e141ce9690ae1b1d94343544f8ec6513ab85cd750c06353ab84c1fb041604d2b83d6bf0442086c5a65705ae0a0f941f88bf6ae0b34fc1f18c2aae07036425256658dee06b4b3257018dea06bc29356db8b460c3ab32d6650e412056a8c881529b13516b6d895697f735141f283f117f5351661883e31a894fce246927c963b1d7c9f98a5a95b72b6c58e56ff8406082c05a92e08e9b1d3c3a6862105425b5c0558212adfb089c05f94629c4f389cb0056fb963a0fcc579530b835e4c2ab7cc7550af92b6e56d8add07d62c2ab7bc6352abd1e463c894d8981f0f9c1f48c0eadbb1d84b6e4c7f81d603a463f56f5807e0382a50c3f329412b6e1f283f115b55bce3598755044a0e44ab38e272a695bc619a915caddf088410b8adcaddb185c32c56eb87225a1ab74c2290af95b9e30b96e58ca616eab71c64f03315a6e3a0874705f65a6c1ed4aff807e021a573cae707de0fc456c4ae795ce0fb457f444b8896019ab70c61126655b7e009802101c156560069594a78f025c30993c6abdf1a74af748538ad2214a1c2d691070a24cab6ec7551af15b6e52a838314055b661f38d18869b0bec1a656d7815e5aeab6ac76108255a0e2149682ada7302469083eb1af15b461f28bf4ad9f496c18e91b8ad9b592c5e0435382d60d4ab65c3e517e55b26246914aaa7318d4a9c56c78c6a))) (q (ReplayFast.packedGroup 6 0x492412d83db0fd64bd43ea84ed203604c4be5917f285a446c19a923c89db20e42ee84230b7e1244247924b091200ac0278f272af2129c0b186412412091404b934f249e13b43c443db84b6122424784912496609c926982b2932406cc1488372412189c73f83da906f1244247924b249a60949248f27106e177421185bf048a184c441924f0d36494ac14c48f0922492c24484a702c61904c14582b89220ad41639829852e4822c13c6230a5a1212c12c4b300c90f6e1ed95a6b04714b4bc5462f8b8e1a6c317972ea24f0c9419b833b22310c7618e8323066a491a18ed141063a449ac10c6d52f5d56d60b595b52c7951de1f1947687070e0c45452ed8c7e4bb4135581f835a0fac0f057f78ee65fdaa80c3832a012f5e5eb8bfd181e2fc217bc10b05cd09963fd82430d3a04f43e9877d04ca0bda36bc56f0dad6076a748310b037168c32c4bef8d3604fc5f741ed85964db208ac11503da046ac0cc3fd02d61f2238ec6b10c621c72c09c20307b55ff63ad81af1d415e7e23194f6adef1b641b9837505fe0efaa7bc57d29ee14a2b4fc75f2d3d58be3ab96f6ab7f1dccbfe557f87364d32a54c25d01d2198c46a94c5023151fe2d485b1061e05f27b7cf6f21d150e61c9839f0f1d250e51a8a33004d25064a18941004d2f8e0ca822117c54fce2448e3b05e946cea1c91b09edf4af424892ce9ed3186c2424f638e7e0f6a7add0c127e649ba798c24d04920aca78cc2512f82494c191914c9dfb12448db4eed806a094cabf80c29db70e6c8d94eab977e0e646bd4e7b87322f0a73ac5b50b4e196271dc5b30b4a196261ac24d2f3d05ee202817b2c5e22ee36a837086ff540c0f342f58afe4d72149cf3106fe0c4ca548eab0806101c1498efd2b4e0a9c1528f5b1ed238ec308848f0b9651fc38d8f6e85273dbca54829307863c642708eab006a3d8c45d87db0f624df473a4293a9523aac1498f1909c23d8c01a82f51cea3dbc3ed87b126f90a4e14994a91d560bd401a80a685eb52a475588bb1edd0a4e1bf831307ee1f5497a87fb186a166417c82f5001209741494c35a5ea52a49de80a686ff52a475583f708061014203837f1cf63cc418e8c349cf70dfca548eab1db638ec01a95bf1cf53b6e1528eda9cf70dfca548eab0806101c79883c31dfa569c15382a51eb63da471d8611091e172ca168e7b28fe1f6c1f58eec86ff52a47558403080a100478c8f6f09c20c2c7b180351cea1a54467833b030a0dfc45954a9b0263c6473a813d30360c4c7b7869d30263c6415682a3055660647b48efd295238eac0dce7530263c6420181ff040e0aacc0c8f3103ce38ec18f81db17a960661518edb9db63cc2c09c4e1055a3da4c098f30b02f00cc0ed80cab02b1e6c44c9336b0273d8c7b786211ce960461f58d1a95ab08841128ad4a88f19a4a23580fadca1c9ac06c6130c7d602ea7c958ab013091404b877cb00f33544645805a85e503cb9758038d3613daa90c21d283119ee0749520838f101c33d87508387071c0e157d7807e5f5aa68c71f29a25b52c00cc17174e055465f57ffa9661312bfec3a91c595fee1d093a6aff3072438683daafef0ecc97d57f591224c9abf9c49d2f555fc61d982e68387070c01357abaf5616eabf7d371103a4b1abf6c4bf09821d1ca59c20b0a111c260e494b28e0b1c1438485baafd719c497e559bab36094abf4c0fd098950f62e6943cafcf0b1cb0557e585b2582abf1c03708da20f421957e1806a22ea239c5690aca028430a84729beb0ccc6fa57df8ede1a4abeec6132b1e230299fc6712f2111062208835267d11b62b4856508d950f621a943d09e15f6e020808aa637184498d44f18d3615942b384f0afb321743ee88c0afaf02a401357d58aca159c34d8437287a13c2be9c2ab1d9111ae2b485650c2211aa220c5690ace11027d5c2ad1f5511b604c846c89e715942b3813f09e506c61558e58813f4bd404f829903621df2be8c61108e1278e9cf89e30a055f3e38d85c70c71058e07a8162af9b51bc2cf9498aecf0914bb35613827604e409e9612af97010402c8088af93569c97e57c5880a1b543a854b18c8a52c298ac0b32629019603297c4af871b4c37757c1af820cec192911aa43b487422d900ca347468cbe14edd834e3b72be3cb6b00ee2bd2be2c5ed08a15f0e7f384571fd12b2e03e807b15955f0687b832722fd5efea74830a9167173c45957bd80ee2d22bddcba300ee2c7aa47c225291d510607a9440af730fc470357b78da21b3c2dd57b5882e07cc40f87b72a395b9632396e4af671dcc1d78e2c8c871dbc32186cf0ddd5ec63308686aa9f0894aa757af8756526abd6c22500ee553eaa78118ac6f05b4b1b551d843e5472b16c07d2c595eae0108484af530fc475057a78b9a21fc34e940aabb31244aec55f9871e57e2bd2c44d2d725e8e2f48750af43167c12c579baac65e6abcfc24b05a9017e02f844eaf3b089420a579b9aaa0f8469941638cd253ac0b182c49daf15a41ff86691dae0b12bccd54f022d5e5e0bc81a8af2b4c140ac57938cc6221abc8c08900aa016c262578f80b60222bc6c20501ae54eabc5c62308fd5e261d68e2caf0f08cc20e52f38ec24bca0b1c8510fed05760b1800302b912be0f884aeaf0b04fc09e924ea29f451c22b914eae0b0e641c08b7c9a3b300c68e83eb1ad1) (q (ReplayFast.packedGroup 6 0x2922b4bc89b14a205cc4b79841133e21d44249413147260ccaa3c20503fa079aa91c0b72a4604ac48355238d3229243ac9841133e282e07489eb844e548c2be493b82e625bc2a18a44918b05ccc22489b8d322924c20899f0cc643e2444c663289d1a660b9854f12dd05ceb4b9841133e0ffc215869902e62954c23875525ee551c524888907d624ec44388c51136086448384d72e0618ac390489bb082267c1ff817314aa611c3aa96970d324bdcaa38a491276226c44481ad13d524ee2b2853914892226aa38a49306e085c49d9839306e07acbd7817314aa1d5434c92f73082267c1ff9697308e10ac5058709148a159444488612c7228c2c1bd6970856282c3848a45035e05cc52a8755308e61044cf83ff0d324bdc2b2889b2a8e29244f5d86b0f9227ac51e816d307927ae2148bd30a2627ac0b5893aaf5f10ac5058709148a06bcb4b817314aa1d54c239841133e0ffc34c92f70aca222c40c94890e661fd4aa38a49091210a451c986909922944b62890711b24e92b4bc42b0dee60daaa3c69925ee05cc52a8755308e61044cf83ff0856158c10e857d10ea4d444459565306d4bdec20899f085210ac32d86630cd22944aa38a3882e71a64c35851714921d6497b817314894c0e981852682e7143451e9841133e0ffcb4b816d02e624ec4f586d5280a5ebac35d841133e10a421580e901ea241c51c945f899a5b1297bc53f0d331c4434c8e3b28be61a451c853725ed517e38886991c7610a4215986d0ce21a3c25f469988521a64c35986d28be4aac528586d949208743ac8a353082267c2158a390afa21d443b884926e222bca0994eb148a1c24505981f091e60fac35c699149208743ac8a35039a1c4421589070afa157c43b870926e26124505545f8d32292410e8759146a0734388842b0c6a4e7c43b88af307e282c870c7090abd1a6651a9841133e10a421590e107d6282c38492f7147261a45288699290a241a97bca45146a61044cf846325ee230a870ca35039a008c00a842b28be2944870935d05c60382870d869147228d40e68023002a136c48380e1017e43842318537148961a6214842b0ce2133c25f545fb082267c214842b0d32241ca2f8a39290b1344b62545fb082267c3318757085615a407a9485148a1c24505962f119623144289565308e2954518945f0a2228f2c33d127063961961b18272b0c70e9c20e586192961c2449b4a0f8856283c3848a64ae8b0a1cba2585f885205ac0b6985d93f6616e5e98a9eb0b318ac343585791161b1c362891592022f4c48a5855b0aa2adc3b18abeb0ab1d743af8ab2b0a708bc20e584185ae6102c28c96717a625f2c27c7a5023161361d793a6b0971984a275461aa3215eca3050e1885615fc8705849817e607ac23c4290d8e1b144f58bd31479610616d9840b08b15644b7584385f60d02c20ca510c0e28c2c1fc3eb2abd60f628c893ab07702fc97358398a2628f2c1ac67d306960de50586f50e1229129f8c22727e160d6214842b020e131ac19c429085619c426358318ce212fac17c3e527f9551e26584bea98b551ca628792a603041c98048bb85f622eab7cc6d506de192c0be508d8c6a513a405c2232df2202cb1e5089a1124232ac6c3f117ad2ff65eb8bfd2b1960b61cf839b174160ae731926ea1e343c419b831ca1e360ac87e832121e160ae18f8339230960a639287230ea11e461f58790af830bec1df57858bd21b7c74c56b5874e4fd2b2bc3e52abd3e26248848d1f1157163b486ee910b17a43698e988c335f0444246178c2e18643a8553782d60e2ca9b5593ab32157a6a1c6550c9216ea617c7590f212fe6b5a8c2f17f20fc46a14c2f87c630ba93ec48b24f952be05580ad0c514e362e285c32719349e1f98d26a8ab1b4c36f83ba9d2b1db474a4cd599ee00dc66a541f8132031a9a7c03b086503de07e80f709054ce634e82f883a3074409d81609d1f0f0c7478298a5a756843c588c6a4731274ac9520982da4ce4b1b44d381fa19c426992fc8a47118436694af0a0210e429184c70cb6221a427c0eb28be213c9d951af8712324278dc2272cb93c660bc91ae9dbf507c0ae4e6f8dbe595a442cf192355220e1199796906f0a8c16a44ed802e003c04443db89663caa097c491091e492c926888307b602b40588017001e0a4c78d84ed106e04ba276c49109da4924247924b07b602b40588017001e49341498f1b009e04be80d812f0426067476f412f825e068c9d844ed89224934247924b07b6005c25984ed089d220e2ef85dd239a6094924483780561244247924b07b602cc9048613048a02442df888289db1244926857f091e492c1ed80ad01620a4c78d84890966141c73784de87b716fc248924d091e492c1ed91cd0486177c2769209012e184c41b901b00560134441d11b249e494cbc284272b8920e626f82e309b920de248924d091e492c2448131106e120429b84de906f12449268131091e492c1ed91cd09da482430985df048612242df84b32492108c927857f09ce1a04929869b110a224cbe7923c89db12241498f1b0c4e190473f84b70502406c098808d034651521edc491091e492c92698252492096c244982705263c6c1ed85a927a239fc24185850d2212dc27381330262084c969901b09da1facc15826d05120d8491c43db8922123c925924d304a) (ReplayFast.packedGroup 6 0x10a416f88fb07fe198cc2b413b8f9a01c43ac821d0afa21dc9b8887510d20c4c012801d004600544ab813b128214fc4a586f5035e230c0f7852711e605c4bdc987e82e3255c0b883f130fd05c63ac821d28c600cc04c817083df1d6410e857d10ee4dc443a886906261bd40d788c30a4e07bc05e80b902e25ee4c208113125e5384170895282e323743ac821d0afa21dc45781cd083e04fc0ed815f28321c849aa87a90f5a1ab430888550fa61df444984f50d8605c421f89e3265d07be3ac821d0afa21dc9b881af039a54fc0ee83f1308251f4089413b8eb208742be887726e207342b9842b091204ec479984921c224da09dc42902762514955893f03d3180c4a9413b8eb208742be8877115e4dc443a8869109210acbd7894b0e1224dc1f5981f307e58bc247895329d60b7449740718f9a1d64012801d004600540388957125615642a1894112961bd409d894508c615d40f4887510462124a09892f02cf55fcc20413bb06a24bc1ff89570ae6158c214842b0a3e2f4c2ba893310ea21ec36387a3110e196c26380e3040a07f407e88f3044e53fc08b40718f9a1d64214822300e215f443c87b702762a8c5e98a031eee29da09dc57309f2147a038c0710f6e21e4af640718f9a10a40388bd3310901c61cf82230eb2158c20f84290afa21e443a88b900e221a4a9b819712ce238c0b281ef03ea05b40b385590a8627cc4f789f70a121bd4a44943b0d82221c23381b50dd2176427a86b12ab101c640398810eb201c40da886104460c4c20f896711c615642a1857d13de27dc43b8847027604fc01681610f521ebc3d88855105e22c427a963714b6177443386b10c5e119424941b58d3e1ab4374413b84461d642be887510d210a421581932aaa05940f789f32912142423189ed0e8e27c403c84c701fa2402038c80704460c4c2148071032605ac8a4915108b227b2038c2230eb2107c016857d10ea620c09d81610f521fec46f8a07036e06d44b588e30efa01c44f6496b8d8e58f499c86e891bf107c21587090a8625ac46f896703665734a9e588390d250ec503854312ce6206140953c940f10a4532845b08ba4ab23e6c3130852256c56382230ebe23142be88790f6e201c45c87cd310a2f4c5038a7b071658f4a9b98833102064cbd3988788b64ab2c41c8c504460e2ca9b9881032600b42e095d68f9b256c1118ac70ebe15f443c88b9100e1edc18984293106053cc4284f917a6281c53d838b2c7a54dc2ff98810d3a116c22e86bd255a1f3445558858ae6147ac41c2230ebe15f443c87b7118a0e7c0c948c5885205b40b588c4b1031d7c21486e914b61b1c46257938852265c5e989aa92bf26344af8981131261441ff86f52f2551f63ac892b125e51e410e81db05be21eca3e88f2b0a310a436286c730a1548654e8bd313ed5066a909419044624aac31c113046661044dd968b30c6280ab45c37b2d15214e0d78852b0ff0b7c089587d804600542a5854f01c161ee1f897fc828f1a940a35879885210acc3bc4dd09ce61d607e84c6b0e71d6caa758718dee1bd450d586f87f20ffcc2089b2b0db0a34159586b95521c2450f584d8cc2198cc23ca93306a26ca51cc0eb01d228e2c22c54f12f560f62a7898cb073153c4b95837875a0cfaa22c3f12a365114a96581380ee52a2bfac3ad274d5ebe23188c2ad2f1bd43ad871eab93026424680350ba2185499495c9105159a616e8088ab1b08243a855238daa0dba0a3c14725d70f0c17c92eb04d550be97c8829285d52ce0de83d6a5ef231c24592f52fe92ff62e8942e94b30b840894a55ab1a2ff2528c611091618ea524c2fb06de0db439f9812948b0b8c53a4a3d85b2268251cc9a5306a29f251ac6630cc22a5c518d8351375267e2e4863b263e23224b7c5a5002a613412c494384420e64b48493b8e7e1c9a483cbd3154523165038bd3154d226e215869326ba19cc4d24699925e54cc4cb449587fa0ffc4cb4113b082009400e8023002a10a44cf83ff0d3212545248a311136241c4b7821d0226250cc3592f7099a231426c8a3914a21d8cb44930d147a059428486d30c062952089c11314b21a6421484951492241c4b7821d0aee21d44249841133e24ec5229413147203f421584c7255629443a0865b24fe1c9c31590f89277044c2a08a58920f044c2ad8a589137044c52c889b0ab625ba44dc907146a125452484290d3210acb628a393082267c0898a59043a15dc43a88492826226a483c495149228c4214869908565b1451c9841133e03d43348563022629641ff88c50aba25bc10e857710ea21243c684b102ca10ec51e85090da6182452a48c5822629642a28a45035e15744b7489b8a822912425d4b3098d1a660898a59003a005401280230d32155c4a1469982262964c20899f120e03a424a8a49044e15dc43d87a30ab625bc05f8116892b044c2a68a5882e7089c08b4113892a05cc4b79841133e10ac2ac8543146a291431a8a510226241c2698a392cd25eba089c49502e625bc2ac8a350c6a29442a18a450d3229243ac9841133e089c2be88751092504c51c9833040a07f40f38699149261044cf8759044e28c407480b700f6044a24ac8c5146a226c5289841133e24eca919697016e60c451c941308c6212c4238494b06310a42159830aa4724ec51a95232d2f5a5cbd7c6992ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x214e3ac857d110220943028a7505c255fc089480b901625cc304898c901703043ac8071043a15f443c8875100e4de440583f13082044ca028233075a4d8c39b87772936610442388531342180c4db48538c1229d498e89ec908f29dc3038abe901703043ac821d0afa21d49bc80710a1e211c53b8aa310a62a5cc1a89bb27fa044c405819305c20b7c5018abf0a464d6a429c759043a15f443a8849087652dc4dd93fd3081211e03880c10eb208742be8877115e4dc443a8869030a0c4c39888470abe1f3424486f5035e230c703953f2a2e4d54a1d8033027e057c3d688930c0a4cba423c42b0e12202e2db80253082044ca028233075a4d8c1a1873729360c423e6c60914c91cc61cd964a8d870b9408940c1956e02763048a6c80e301c404e80c1130a1b0c2a18aa88d87027403880c1156e1b0c5598a59129e0b8c4c2873115761d5448d81692f591cc61bb839d02261c763bb8e2c8d8701c40608ab70d6202744c28abb0eaa1564257c4af15091ac621486c50d8e6172257c6f50aca18d4c26986f110e222c44f84af152660d4ab489b2895f214440c8463095e5222060c09d0182153c4c689730c06262234fc57f1ddd18be3ab8755157d148e4918a9701d228c2274c5670aca2a72147c42908564aa2060c0c1036a153c47b41b5b0d210a4215854f09b6152c4bd897312ee14dc2858981258625f2060c0c10a9e24aa060d869308a60e40da80c1307906d6285854f12f9030603c80eb043e05b4b1c946510c5027603881cd01822aec4ad8ac7042e23142a58a8f013a044c1fc839d036a249c1478ac30c0629ea147d86905ba2a6c29b89bf01ea2abc3348852836b2a3c01180150216038409d98691536256c53d95910a162a9a09dc42b27e5030603880c10276253c55b8a8509d2246c14789b305ea2a4c07a866903690bd6214842b28bd0a3e274891b0eaa085cc2f88eb083e60d4c208a9307e20e7417a881f104620743db87c5103222bc4a4814f02a60b74559984d036a07c40778795051e230ca8b92f103c113a6c2f8169036a61345598493152619a44d9984107e20e74a5f807914d9124e265983085eb0e74b0d41b5836a0a3e29f8aa8836b1d5410b985f30de10a42b286f5035e07dcafe888b13f61b14c2d416981d603a4c23413b8182142c2a58025003a008c00a8a8b1282297c53f918102260b843038a88818301c409d80c102260fc410d842b0a1605a40da84930c560bd405b81e1035e062429b828e89270fc410d849329aa0622249c42b0926283c1478709144e460450b449387e21d6c10d842b2a2e506c46588cd016e206441293f32f5e586cc34839d152d0a3e5078a9d23022aaa0dad7ef02250626215986082d301c4060811303124dc440e8168831301c409d80c102261d6c2158dd9016e0bd4315983f119a20940b4c8d72c3504ee060811307e21d6c10d81cd129e2adc1ce8413104620743e288af0276287cc24962f12360b8c559413b891210ac87040c1839a027455b8755129e085c0e6809d085612242af8709143e0fac06082e109122acc71d863522f64332060c489039a008c00a80b701c24f8c1728635156502762448023002a10ac17082df01c24fca038c42b0ae601c40e6809d0912438404e813b0f9a01c43ac821d0afa21dc457937110ea20340e6816902260fc4b259699144e1bdcc0f9323280650649aa80c11da105a63ac821d0afa21dc457937102d2289c1708605144505a61f5981f307e18ac8bd409d82761f340388759043a15f443b937110ea20340e685630626107c215809d02d26104089818911ce269454083ff0e12284c1f586f7303e4c8ca6c81ad02e25064019869d051e54143c68a3905be243a0c4c759043a15f443a880d039a158c189841f0a7e2aac47489af07fe06240a981b530e2286c1f5932329b206b4a0c869d051e54143c682df01d2245a0dac759043a15f443c88070f6e064c4fb953d050254da0c9c3a105f60d0a0c4c759043a15f443c87b708520e7c0c9955502d654820b8c3eb280105a6b25839d151614fc555409d8eb208742be8881104a02749638112813b1024c20817102a6053c37a8759043a15f443a8869035e149c461887910c2158c20f849309d2062424a816901c607cc04e80e901d6039c4708997134e002c405852310ba55c20c4c40930821d6410e857d10ea203417083a106860ba417d9323144653844cd4169843a1d642be88810ac660640a9814f10f222e420f849511c64c340b681690312061c0da84f510ba587c04c800a89d31024c2084e905be23ea274c759043a15f4440856307fe13a4986981902da0b7c275c429122913a607a80e305be244cc19891f0c0e242a249c409308226ec1ff81f501d2119616f892283eb08742be88810ac610a4986981902da241c50141718eb208742be887726e25ee4c20811302e226ec16f892329c20b8455f41718eb208742be887726e25ee408998410dea21e43db817103ea11940b5838b0325119610e857d132e538417089fe83eb1d640d7821d0afa21dc9b897b930821bd4089817103ba02f443a88691186026429388af10f221843db841f08520d2c5e982e103de05b4b1b84e909d60644035810d261a0ffc39888e1136e513c3c4871d0bba18443e741ef95425384bc9417182e20b7c170891e82e31d642be93510ac6) (ReplayFast.packedGroup 6 0x214c1ab41698852021c5e9813b013a01c421581892fda1d7c2ba842910f21edc1ab8eef00d207a42a0842b2a6e27dc4ff89f102d2155c4f743578ebe24fc4f6947b050254ca17ac42908561cfc3a0884a831310a40438bd302760274038855709ce0b7c08983852b3905a6af688751092118ca4881f32c924b2a0b3c5c310ce17749ee409d804601c42148a9f17a6143c4fd894f013a059c0b482210d8505a621584d315260e2c0b5854115521594c37816905ba26cc07a878d035e06220b4c81b0182287c0b481898ab626120b4c2e502260f8cb6a40c18e064fa204ec50f129e10a45e989fb071605ac2a08aa91236087c04e87b506ce29b204ec91b02d21594c3788050f1a06241ab81b705d21e9c50f402385ea0304011809d00e214642a08aa9123605a42ad8557130a2a1405f81af043250fc9f482e10e065c1a17ac0c10a32008c0b3cab30c0629b2011c0710aae1d7c04e8071092615d44408825018214640b38023002a156c07088f705ea08741cb449382ce1d7c04e8071018214640118015044e55144408825036a156c07082f5072f1dac327801d002a0e5cc1981fd04160b84089808929724d321cbc42b09be4d7444d880b14f90bd621484e71dde3b940d386e724f1059e04e80710aae297c4858f1b110220940b38f1b10f61e8c11389a105ea044c9ca80bf0ab625ca17ac2e129c229d204ec0c10a320274060807105ea124cc3f8397095a156c4b144ad8ebe5ba4440882504520e4420b43978ebe5ba444088250a820e5cb7589d6872f1d7cb749685095a264cc1a89d3072e118c2ab89d0895b08a43af84291016274c955860313bd124e17a89cf0ab625ccb42987e872f21d4424887910c212b217ac75f0a82156c92a827102265ba42ab887910ea218442482f509261f341cb897b12e6118c256d639087607cc25644938c12297a1cbc1af0ebe5ba443a884910f2218411483972f3e504c396963514790e5e13882f514c209c417a875f2dd221f450a870327d2180c54a42f5885210acc3a41ef85b224ba0dac55700e106264c2986f123606bc0b4878c8277153403840c189f2021e038854d0a3d01c60388ac70c1229ea038c863072e0ad4038850f0a32021c06086c102762a8c3668a030312044c1f793fc82771b0428786c50d8e27ccb388881104a04ec0898189874e5014a4d413b87de0e4443740c190c60e5c038850f0a32021c060813b117a4d44b3840c190c60e5c038850f0a32021c3ac8aa314ee030433480f510990306431839700e2143c28c808714ee0bd4555967110f6228c3d188ef01821d642b1841f152e06244918523044e06d455f849330662a2c10281fd03de12bc5138227022e549c05b9417131912be113886907d25274a1a848f022d0bd621587090a86289c2bd898c83df10ac37886f50a6a2aaa0dad37907fe198c9d29569110e559408b95870c2617ec2f986f30fd90626214842b2d8a0bd49558a8b30f22afc31a865b0d0d0306431839700e2143c28c808710ea59c2043c3ff156e2a7c35887550ace030404388b702770e54b0040c1956e10a4c26866915662a4c955891b2de62962043c42b110e559437a986a80e30e5c1ff886300e216dc2d285b30b5a03040438957108e1d54b0088b70276253c28589470ace06d44439565031106d6331866912a661a44a2413b908e580445e93510eaa15d2043c07110c603041cb888b0e56044c317808705c2088c3598755056a10a42be88791172580c52d82df09d607bc5e994e113fd021e431839711161cac089862f0eaa01c406082b5010e61444c296010a1615fc2a58537307222f445b84e912fa25dc43287bb12be05b409d9643036a5474571408790c60e5c445872b022618bc35984af05c2007400a842905be29d4043891f00f2415a257c5430eaa153c2ac86b1095e2aa2317c98d045e0b843178abf117e153c55b48bf844615f445f83e9144e06f4a7081e701ae248a45fc543155654e42ac8a8a8e57222c038886301820fbc39588c4911701c443180c107e659f4445815507e61acc8a0488b803a00542148ab70afe29dc429c08b1ddd062637a8188872f218c445885325aa610449783971375214e4458863117e255c4dd98410eb6214a462d83d019a2ada45fc88b10c61d5435988c507de233436295351d3a22fc412968710de24ac2a7894e919b16dc2d285b30b5a1cac4a3850b2cc2253a395c3ef0d661d5474e82210e565342462d841125e1acc3aa84290856268446289b30a1626ac0b69535117a21943dd96432a3a269ca4288fa918b610449785730a3e13e4b0297929117218c2878519111623143aa86b3119a61044d589b32a6a587445e48cd8d661d541f788cd306a26ac4d9968f2a692336b3086b1153e29b45499601117a22fc43288252c7207acab348c593762adcb30984091170e544dd838d3081218e038878f0c12273a09dc429085661a4b62987d0275214ea96882326a2568cc1e8579156d211e2db85a50b6616b421486c50d8e251c5e98932818350e44ab8395126101c60388519018229ec0608609158d202e33496888183030440580710a1e214c5518a77108e044c2bc88751092181c55f959d0456007400a842906ee0e04501979701124aac54b843b296e59a44dd4847af121ddc42348538c1201c4429822902265e243bb860514e9)) (q (ReplayFast.packedGroup 6 0x550c54f85150da614244a781650442065a00ac023003a005428e84db01161192172c1ef004610a44f6890b25560b7453089a101ea19a412e82c50fe64de4403881b2a8622d4531851114d9044e08982f505ca242a17ac113308200742d68273002a10a41728901011223ec12e8ffd08ae3fea0d9c025123e06ccc3f8023083e147455941b394ea009448f816913fe0e2c0f7802312a605ac17a811306ae088455981970a2206cc3da8aa1152a217cae942f5804a0b7c48f402582160e2c00e81690b5a09cc01185a5002a022401289ed08ca125417a8113075e270c12c84932e590bd620f857f13f507d63d182f4804b005400e810b01120e2c0b485ad04e607bc25680251fee09744d081f53081009600a801d021602242d68273004616dc01285a503ea610408989a1075e09741868259139e40147ee83251fe907d60858023070a07d2256c015003a042c044838b02d216b4139842920ae12b422b90531ffa09ec7f482ab055a3efc81c90550c423f52256d0491ff609ec7f382ab055a3ef481b904b0c423f4a232c4291ddd0e2e011851b0715107e0f7959c87170e2c522801d02d216b41398429083e0b74232807d125e0974499446588ba116c8f6441f80fa254a1c5c465095a24fa0b4c02302d2169400a83a504b20ea4089838b08522f4c0f7801d0116107c11084af1542277c53a816d00fa065c2499456895f044c00a801d011607bc01184af13aa273c0b6807d2c62145c4ed44af85c6044c11085a5002a09640f78429095e207c3db8465032e06540b68a6323460cec82b44af822608842d2801504b207bc9a6840f095e01f424944af83ea008a249c42923460cdc82b441f82d2008c00a838b003a022c2d283a504b20ea408981ef0852254c49f893123460b8c16d88f3125e089403d887320ae1e8c19b82f59042103a0b4c38b02d2254c0f7801d002a10a453a808b00fa124a0b4c16907160b8c01182f502765014c1a93d708522f4c20f849500fa12b603d88f2892b07bc2148493851e40aa20fc93f14c605b420f42f5a7ae10a45e981ef0b6e16942d985ad02ca082cc19841f128e23cc4a2893f00f60bd220fc221083e119603e80771215107e0f78429205640b40cb87b90f46115c530937512150e5e28b891a86af07bcb1842f5887640b2147c457205905a601181130ee661040b441ef8046146c20f839705ea0ddc011801d002a10a4045838112661b54147846506ae07bc3778eef024249fa232c02305ea107c1c089330daa0ddc215c76f0ddd107e52c811330820ddc011801d002a50141c5808b2e6a0b7c4b78356872f0bd449f838b8a36008a1c2c90b044a1d9c2be946910f629843d1983510e626821abc2f5129e23cc4a993b3044e1d8ca70892f306a2514144946883df0bd44a7894512a608a49cf887526f209fca2081ee846f08dc9b142f585ea50141bb80230732044c3b982e1070e4d8c0fd813b13da181c4ff42f587326102147c517004507d628b8a6c83d31dcc71641b5a5ca21ca0d9c429085652120c4c20325a105a69b181fb280a04ee36a8372813b1d7c2ba4071aa9a4fb495b848f21b5008e038854100462aac2b2816912ae0274491821f0276610408989bb07fe03a40c48ab70a1629dc551807902da04643d0879d0f6e1e340cb81af06ee614c4c641898ae60624c2a813b14b10626011816912ae0274491821f0afa008c04e892300e221ec3d181b51516062405f855b13190626011809d124604ecc2089bb01d205a44ab821f022d04ee011809d124605a44ab80710a822aac1fc81e9036604ec55b8767051e2a5c075954503ea26eca83818913190a3e011813b156e1d9c0b48957013a248c10f9835137615f40fac023013a248c03881e903661c0c0b48957043e53849f48abe83d3008c0b48957013a248c10f81f5152e60d44dd81e9156e61a455f8a7728ea01e441187a510e507a604e802303ea148c0f441f58046027449180eb02762adc0f4c3f90812008c0b4895700e2150455584290ece03341c28bd30ab62a8c985898c8367102401180710ab64f820c4c1af03e905a60118169022611940118169308226ec07480710a322adc113811324aa1e3c53b850f1546618c03d984f101105a60118519156e29dc3b396e910f61e8c04e892302d201ec16d8873137505a6011809d124601c428c8ab714ee1d9cb74887b11461e8c114850f15461c4455f8a35109e5c3429185fb0232045c30e806908b60a3a04ec02314ee181c1718abe810f0e6c97940238046021c287860914c5021e09d809d004601c42a08711085210ac0438bd302d206240f495ed10ea21241cb81b309a613641ab84932bda21e445c88070ebe10a41c586c72c0a58f437485ff08b6117434e86bd255a22ac42a9570836757b443c88b9100e2204111876b08522f4c3af85630e2212bc0b5838b28f65814aab8243009a00b4256963d071610a45e9856f083e60d4c19867105ea125407182110ea21b04c0c86e92c261a742e086bd11561fec3be81b312d512be4f6807912010e5e038802302760274214808717a605a40c481e92bda21ec3d19533072e240425698350d3221cc52c44ad8aae137a1cbc5412a6627dcaf68875109210ac26984d9072d124e4fb839793e227bca0982d92f2507a6304893e831304ec214808717a6027400e80150852) (q (ReplayFast.packedGroup 6 0x291a1fcc38127ea27e208dc3f909c60c74047811b10162a442b482d9123203ac11282db15621d94a3a8823103620843d288510d45138e40586e9063a023c08d85b7143a211c52383e507c62ae44c182d90aba138a405c08f05b2023c16b884d10161d9cb748881104a093c124824b269a0ddc1c69523067e213a405c08f0b6e158c08d8905146e282411380eb07f6202c5268763276621d443d88490f461a8e45186a2909b023c423884d0dd20c74047811b04521d9c2be8881104a139434088532699213652986051099218e124824b2e59217e1278249306d214e127824b06ee0e641cd838110a64fd4a91895490a70b6c4fe44e385b6138a427c3811381213616d8a4c90970ec4529484785ae023a351c119049e0924125824d0cc23a14bd894912906108c2df85f505025c748b297670d421a8c443480b85b6023a3f9d09d04f6422a374c08f05b21ba23e6c24904964d9a374c6e90f77092412587a7a3ba1cae13f828522dd1ba600d824b0492004c2c589e08d9b093c124824b23a209ec8c146c381d6553a358c98307c6287234cc90512060f8c47a4687a3be09ec8c9462f8452513a2ffc2252d2117ee03d807d11e10c762a5831c8b6f093c12683d707b208143a08c348b5b14e4243431d811e0c7416d82d705b2046c12785a70b6a092c12685ad0c560abc32c93f90aaa16dc2fd85ff11ea261c4b682250cc222a41bb839b0702262ca9189648bff02fc48e8905120619841f194a68bf7244405f89788b6f1694124824b0b675d14ba38fb08b5b0b64798854f2dbd169600d801301110de600d82490496004c1bc44d387ca5e7218ec08f14ba0b6c3038a86862b0e64bd6411b820e19f461a408f82362574047899d062a0c744de437981125cb218ac31506f226c408d8249049a193c15982e30aa25b7a1bcc11b12ba0c54047899d049209343b38379137a134c32789990b4a0aca1bcc08f133a1d9c08d895d0436093c12683f106f226640f783d9135a1bc4bfe94d7016e18ac7984379811e267408d895d04360de42d2c0b72d7d148e0aa80770329104e06f86511e61046e2758999062a023c4ce82e311f208942a789b106f202dc047899d044a1d9c2be887b0f460924125959d02360ddc8b34379862a023c4ce8f310c56193c4de83e50dee535a18ac24f04920c54269899906f225742d28413011e26741f08555019a26c2209c24f049216b21bcc24f04920d1c4c8837902aa24b428c89b10a46023cb14899c86f30c542698999011e26744c883ed043626d43b285230826208c3e29402862b023c4ce89bd062a257418ec21b07e214244c883791046206c3e2880d0b6e26b40f78999264616cc193831c8b6f023c4ce821b06f2207445788230f8a207c403852307e2092c0d786f52d2e4f0ca2281df137224b419398210a2a2654a5289a88b67023ca01899c862b093c12483150b5b0ddc2d68523811e0e344ce4315937a26d4047899d09d626641f295c1062a13ac4cc86f7011e26741f2876529a50de6047899d07de093c12588d12a5a0ddc1bc892d27ea2652275c24f049a52ca18ac249049a18ac31a82b301be268a047c3150496023c00d824900260b7c2914315afee16da047c2e1136a023c49697f70c0a26e2047c2e1136a0b7c47c85b306ee0c54127824b043e01dc27589951cde0ea44d489b90d8a05b43ae808e89d713ac4cc85fb1322006c00982df030a021447c8077062a093c17590268bf716cc1d785b793720b8430289b48b67093c12485ad09d626641f383e912ba614c4de45ad8682264218ac24f04920c542d2c34713210c5618a837d849e0924878431589d62664127801b002614244c8837d137a1acc4dc82df11f20c541d483b3132a24b404282eb00ee406218ac5091322093c124831486fb0b7c1be895d30a614244c8824f224e23e42758999049e006c124801322fa0bac4ca83a7125a021403b8fe486fb0df416f801b0492092c0098523810a5cb21bec37d137a5e1c1be89bd24aa26442758999049e0e9c4ca82eb224e093c124917c89b3093c12484d886fb148c2d2837d125913661d7834086fb0734275899906fa0ebc26c437d849e09241259523068a26544c8837d05d6055488b45a58a36148e4dc86b31322142612784f984920d1a275c24f04920d1c127824d296625744c893f907ae0f644de81f90e6a0fcc9b184d9063b093c124831d234113a68f591a104f2410226cc95d13220fcc12782490d6626e41d9892d02aa449c87a41ef839207ba269c24f049a4fe2258c67705a912be3b0954e895b085c991881326a24da221dc43b1092217c258872f2b8d06d60da9548892b201caa0963c89275234232d785293510a636885ee883f32fcace8ca687bf0fbc6124397920601ec506438b91ea01ec4b84385ae66409c352906686af249403d8a7885eb00c499042e587d632da16ec21d0436086458b41ef849e093438683de8367086c10c890482d3060436f9610804b115c22d90368047173421a40158046145c00a816914d900560b48015004a107c48598412766089ca7089a082d3181c00a411388b649aa012c41f30fd007622b90bc802b06cc012838b02d2008c08982e5002a107c1cb401588524aac16e8015003a107c4fd401d83de097400e41ef883e26ca00ec41f136607bc0118429152651043f987b7100e) (ReplayFast.packedGroup 6 0x16363b38229011e02dc2c683e50fde240a2c6c08f0fde2492294c31d011e0ad4173831d145209242d385b5049a035c29482b28a570c7451482490b4e16d41268a57148e1d641fc82b30a220b8c294c5590cb1144604782b50492092c48282e701d2089c347857d2e364fba0f7c2f303ba0c740f7896d1412291c18e8a570eb21bdc124824d07f20acc315955f11962064a4e854314810fe604780b701ae282c48241ef83de1d6c1fc881d115e144227cc08f09f22872208c24904962dca1fcc24f04961054208947104420ddc1fc894c8a231d6c17981dd011e092412685110e4218ac15980b727fa28744c180d709f1144637b93fd143913e6724891885e70774179831d039a28a40e6831d0492169c12584f90a1248e48f2827b2335142604782b50492093462a82b289f30924125824d0d4639d41bec2b302465cb2179c31d039a28a41718378841f4b1c40e88af0eb606b4124824d2cae13f475041efa7fa2ae20eec31d011e093c12681ef07b20f5c1be86f1035606f40ee8a57140a2ab44c7838104360974107852910da21c440388252a864d3420b8aa515721d842888ac4841f07741be8a05063a295c1c0824f049a0f5c0de898f0356092410782b3016e0bcc1f6850913c90bce10d949f081d09863e281e0841f0f040ee837d140a093c12683d7037a263c230808f04ba0c74124824b055e083c8df9169212a09ac9dc85a70b6a00d42dc8659151a0b8c05f8924841f077418e8a57049e09341eb81bd131e0fb427c89e483bb093c12683d7037a0df418e808f0bf6213412e81dd12da0e04130820f049e09341ec874107ae06f418e896d0eb6118410282f32b3a260a179c08f05e6105c40d9379288225e42bf92fc85e7088428c8928841f023c0f7825d055e083c12591fb0e3647f2130c31d049e09341eb81bd0bf60df442681dd011e07bc12e81ab07b21bc41e08249056616bc127824904960934179826121010bce4b683ef011e25fc127824b049a1a943e38035109e470c8e78097277a163433282f31dda14ac46a87f910e1213e01a824b049a09ac04c91c11e52123477847c78492092c126916304d645b2352d2f50faa1fac3cc93310492092c126916322da45ac2468527806e562a0eec08f063a093c12683d7037a17ec1be884d04ba07bc1e0824904960fc40ee8527056616bc3e3916322da420413586a50fd61e648b580370b711f1e127824b049a1f1c130d091211e426c30a80a104c241b23e3c3f107e600d435285b90f321f6c99846a58b4e16d45198659017e0b8c48245b9811e0ad4125824d09121944173810b2b62031c04c91c28b5f00542dc85a70b6a16bcbf94527855e07bc1278249049609348b891d3238e083c8fd86150142098488341dd863a0fc41f9837d049e09341eb81bd109a0924315871b0566149c0ee81b305c6036452686351465149e125824d23910776124824b03ba45ca107c0150b72169c2da85af041d07763098249049a18ac15980b7049e092c2e581dd23a9083e24f97aa83bb07bc18e8a410aca093c12683d703560f6437883c1011e1a9429388710f8e07741308039027a03b41299819041d1a963528dd305e521364f483f112c917ee18e808f109a09742fd484d849e09341eb81bd07b21bc41be81ef049227a44fa884d12c917ee125824922d2093c8e585fb064a47aa426c21b2ffa13f4a6b45fb849e09341eb81bd049217ec1a389608bf70054125824922d209348df824f07ae06f410283d90e821bc40f783c1063a16e42d385b50b5e17ec8f4884d1482213c51986590abe5eac8f28463146e133c97e484f893a47948f1826b27323ca2426c21b29ad17ee124831d03de093c12683d70c560acc05b81ab0bf629043ad97a88bf7092418e824f049a0f5c31582b3016e5ff42fd80b7035638940f08a47042e146449c45fb849a092c8df83c1011e1ef49bc88692882230c46c848b23c50c7616f831c892b093c125886686fb093c125824d07b20f5c39f963e863b023c1be831d05c2125449294f5158112562fd82e106fa0c74426891d044e1d641278249049609344319735092a27741f483f3144252cc4c344958492136442f83a1157a25444fe84952aa521362fd837d063a21bc431884d09b2213a437d4f5011d13f631584fc8bf70b8400d8013010a5fdc42f8853101617ec5628605158117ee047824f0492092c87897530d66449c2fd8a0090cf0ea4a914853849e092cb5a48478492092c12691bf04f245da2fdc25d22d10df61be82e109d72b043038a7886fb0de4275837d10be17ec484807712790df6275884d00f60df44e644eb85c2093c12484eb2fee217c42344eb8a2e13aa426c24f049a23f41f483f3120652cc47a44eb85c22134275891d109f1814490484d92a218144aa44eb85c2006c0098085049e092410f84eb108f43c4405c9dd0dd318143c744eb85c25fec275854b0d4709242d385b5049a1964b6f82b28b6f18144c544eb811e093c125824d09d616dc35189fd04ba3fd41e18ff28d47023c30294a9140116de510860514490c761708ab9063a16dc4ec84d9156a181455845b7849e09341f483f3143a52cc4c1431d8036092c00982e115620c7408d8ff9010a5fdc271c60515690c7603488628237023c127801b0496004c12e89f910c65ad4042408f811e0c74405811b05ae)))) (q (q (ReplayFast.packedGroup 6 0x77448c82e31562198c3b28261016e0acc31594a684c3093c12681b327f25afc50e41dd86ae0d04523898304c22a0c127824d03664fe450e811b011e0924125810b017e5b7c84a82b30572193c55881dd28ed0986127824b043609340d993f9143a06b41248657056602dc06c891904c2208cbce840f0ec20ddca918ab486fb28240d6896c86af0d040d9808f056a0924126835705ce193c15985572dbd0d5e1a082e306ae18ac9fe8379811e25b4526821d11110d5e124824b049a0df21a0c01b0026214c16f831d810a218a0f7c24f04920d0208dc1ef05c207bc127824d03664fe416f831d143a260c558811b07ce276426c84e28237092c126811b237d0c760f7824f049a06cc9fc808f05be0de451089030cc61d8c9d29379063a227cc2c835686f306cc047824f0036092c126801306f20214bfb925510a6202c1fc825d05d646ea1fcca010c0a27f21bcc249049609341bc83979fe609ec7ef43798492092c126971c86af07bc16f8249049a0acc25196de863b0924125824d22f209ec8e241ef811e0ad412480210496093400981ef12da291c10e831d05ce083c526866306f2513a18ec1b3011e0924126801305c6193c48282b3016e5b7ca628a370ce2132cbc88a2d00f6404a0f7c1ef049e09340d993f9011e092418e83e3130608a43b3835705c6193c34c82b3016e5b7ca6289790996023c07482490496093408b9179238a1e8c13b838b9042105a1abc1ef063a0f8c04782b504920084125824d00260b9c107898706ae0de631582b3194a048c8e2901304f245e21abc08f0cc618bc4c1431d849a09248bb824b04f646fa107c20f036507be127824d03664fe450e824f049a06cc9fc896903de282404782b505ce093c12681b327f2023c48180e912d20874124864f056602dc18e82bf04ba279c19f88230f4a0444423807704f209f41f6893522ea0e8c4e2433f849e092c9a6957f06ee548c512431d811e240c07487f705e71e941cb811083df093c12681b327f2282404782e303de2882107c6570a1107be331821d273e567443a827f15f9077641088a310461e940478249049a5c3427e9394836706cc17981ef03ba0c7410781cd14520cfc171808f0a1218ac1ab8a09149a198c3ab83792746545a1bcc10b0912290429c8a47043a30bcb3293e31cc200ccaf8884486af142431592c7103a22bc3ad87210dea1bdc29f8a18867f06cc17184ea841f0bcc1078559131d083e17981dd063a083c2ac8a28841f0bcc0d981dd063a0b8c284862b041e151c295833f1412286450e86f50452535a19fc6f705c61424315976d29ae08a4558860714d1083e18e82e30a1218ac047896d130e14a4331898304525d5a0d9c2f303ba0c7404782b50492093417384130ca228a415980b7036625b44c788f50eb603a4112841510461e941c541b383ba023c15a831d05ce0bcc2098249049a194415980b714521a0424481ef0366083c49280e906ae0cfc088884708223984977863c867f0c7452b824f04921e8c410840f06ee0e3419f89e486af023c107892501d2077418e8a5703660ad417382f3082609241268651056602dc514835702221e7c3d19371104238949c08ab90a3225621abc357041f0c740ee82f3041e24141bc808f120a03a450481b304920ad412682e70ca20acc05b81110f3e4dc4c0f437980f628b2107c31d0366077404782b505ce0bcc2098249049a194415980b7145212240f792c72ffa208c3d2820f120603a408888470c2a0284730878b05310bce0ee82f303de0c7428885a709b6295c5208463146e0fe4514837887f3023c15a82e7049209342d283f889b70774288808f056a0c7417385a705e607bc2d785b5155a118c54c85a50b1a13e455c82af0ece136a2d2c2490496133c2d245b5811e093c124875b07de0f944e2890301d20cfc1bb83972a9d16be28883788b4f0c740478a8d142228cc2d7890d0eb6134c41187a510c601a4439451183de077418e851114660b8c2dc87ba8a2307bc0ee82e3063a09242d385b5049a19642dc82b3223a1a92179c1dd063a09242d385b5049a0bcc3518a57146614441718a4d0cb218d415981230f99144618e8a57049209343e38a290a7a0fe652387590a220fe415947c78492092cbb746a385e607bc0ee86a30f770c7404782b505ce092412685a70b6a196415980d714521a9418e8a29151a284410789748d4b092412592a123ce467424782792196048c81e46a385e6092412582e30b4b16944f045fb84f6421226dc08f0492092c126971b0f761b341bb84db013217ec8bc916f233a0adc1e1954f120517ee366824b049a09ec8e291e7298e441226dc24904961fca179c5b90d1e0bcc124824d0b1a136c159853d2dbd16360ee868f09f3092412682e3056613e42c68ab889f302dc27c858d8b1a4ff2179c31d04920084126801314ae16e434782f305663294523875907f116e618e808f056a09242d385b5049a0b9c32c855382560aca179c24900420934009868f056614f465241ef83ba0bcc0f78553063a153c514452b8492169c2da824d01ae0b8c295455386f214a612485a70b6a0934171852901ae14ae15985530cb114a617189870c0e25c21c5c38b022107be0ee81ef0a5614a455c83e5143916be54683e5142114a62958249049a14a4171858d05661a3cace83770f75) (q (ReplayFast.packedGroup 6 0xe345c848a38b52526244fc5c3113700ec76f488b85aa0b9a441c69b1d8121f635e8599266d21be098949690db0c9cbd3481990323072433d577076d218e2e1803b26511b16989803b1c410e4611486c50721217e16d8c7690a701340278028909f1a6c7b3484d86e60dd41d1830e86ab38041aa484b87ee09ec75348478eb2532a40cd6cb17fd202eacb8b4507ca2d1a3fcc00f002e02bc04281a12ce91fd601f8c948fe71a742e3871b0c261af445592f50ff63a3a3f7d59906211f36331908c8f8f06bca8d47bb81d24fc23c5c21930911cce10c96668e53018c78047218ec651e2382c0bf26c11b360e4870d2d011ac611593df03cd1a968d0832722f90d4e40383528d47041401340d381a654ea34cd60b09860192333c1af043a53da321c2db2b4d18be79084448b77358c6308cf3288e35aa2dccbc917d2300ca238c048b6f1d1c39c86ee8b6b1794bd143918722389cab34015802a350a2d7c0152dc9169e00a97d68b4b0054c074597802a1c120e1c01503850dfe00a837e8b1b0054a814539802a190a295c0152f6d14a600a94ba8a230054a584509802a5d0227ec0152dfd13e600a8e9289d70054aa844e3802a4efa26dc01527ed136600a936e89a7005497144ab802a4b82013c015004d125600a85ba882b1274ad54413891e12448f744118a2e0efa1fcc16d06f90f1613d90f2872f04f434e8ebe871f5c741cb437d84425d921bcc03708610d5e1fb859704250d561fb827f1d450d4613d9092869f081cac6424d843a09321a0c225082d0cfe3ad84d2863b102452a42f7891a5f8a179c0eb291d0bbe1d288ba85d70e9c44142bb84522b5215cc7672ebd03fe00a82b5011e03fa148c3fd2bf9098610e93fe849b1d64620423f843a5952107c2472a0907be1c795a283bb0fccb3e41b38ace536a08dc3e1181d00160d9855b0009044607e92fc804308943ce87a326f2208446a8729082d006e0b694a2802701dc0884005800a15340d94005849e09340d993f9011e0ffc125811b000a006c00982df004228744c18919078a0f0c10c83e704ba03a44ec8ed309b2495455a95b51299008601083410ac6004c16f81dd0036001408d824f049a06cc9fc808f07fe28844c3891d078a0f0c1f380e913ba136492a8abd2b6a2542010c01305be0014127824d03664fe4047824900420acc05b8e8d120623d41f3860511fa13644904021811e198c1a0823e8027083c002824f049a06cc9fc8a4706820774526808f0492098415980b7002603640f74013849209341a082610566008412580132dbe329409189e084c3023c331823f8c56513a107c24f049a06cc9fc80050d62006c1c0959c83df3a3434c41dd8036001408d824f049a06cc9fc808f04920b8432782e305661a6405b81dd0d6207bc4b483c304ba0e0445a881f1036201c9bc83550e5e23520f7c225011e03a41f188b505e6208a0eec2e3049209340d9864f05665b7c24482e10d02006c002811b049e4fe4388808f049625b450483c307ce09748e991650c7a22643ee8f292399006e002824f049a06cc9fc808f07fe092c0ee820f00360b8417189e912da28241be89051cde0f9c0748a3b139207bc1d183a51272294c0b695d0841f0774002824f049a06cc9fc8a1d130627e452383e7041e276200dc1dd000a093c12681b327f208fc00d8a2113fa29341f389dd041f0e840f7401b83ba001408d824f049a06cc9fc82490042004c00d8a090786098434c820f06f218ac1598ca50d99098604782b505ed006e0ee823f06820014127824d03664fe404782df003653cc47f401b80360924125801310a60214130890307ce5cd41d088fc84c353cc047423f92da25944c384950b6d0776127824d03664fe400286b1049e092c0ee89652b3a0ddc1cd95231315077612681b3000a093c9fc83e313ce12ac19f400583ba0984002823f27fa27a211fc341011e0b7c17088ff29e627f2002c2610682093c12681b327f2023c124824b000a4ff450482df05c2240c51094a904ba0a1c8b4400584c20d042b1811b03661c4404783ff049e092411f824b049a0a441ab91cb22d20f1c17782eb0572198c33382bb063a51c441181f702d60d3c8eb83510c9e0b8c15991e92dbe172c244863f26662264002957486a327744a883b1157a1824538431d8366006c0098351149a277416f925506390d46125824922d206cc388823f05c2193c47291e908220fe215cc24f04960d5c8e582eb02360f241e3808f052209841a0856307fe104c20a82c50fee0d440fb875f057205ac1a782e11272475c42589c886a31fdc3fa81f706a21cca20ac261068206cc04780e9082a18ac3278379289e24721bcc2df06f11056125824922d206cc38891e90b96104431f88990fba3ca48f144118492093415980210496004c2084413a7fa0982208c489194a479a1fcc5cb26650d5e12e808e868308a4113821d12da0b7c47a42b98ece1d7c3b18a4d157a13644ee426183ba27e408d808f049e09340d993f9143a260c13082b9052223b4388801b049208fc1258013055e09748e5916923d20bbc17585cb13b20a1c7fc8123010a5b7c48c92550912291c99983810cce3bca15cc08f0496097484a42618366023c124824d016e0acc31586570c9e2a0c55880bf0cc6246416f94a7148d0776126808f04920d041ab8a471306) (ReplayFast.packedGroup 6 0x12cc9bf4947852611746fd4945a51a115c94a4941a816058249fd3532096115c82a493da43a115c22e900e918b2314933493988ae49ea49bc52b0ddd246e012891b251124d697e893380ca3bba498c9270e7e5712497c703124d24b636a86ee925717acc32492984b60fdc2b583690c2e125229ac55f0b2e14d2493c7690e4d09ce139858d09a6059a492c50d2919248e39f87350ddd07960f281e302cd248648190fa923f5cec1df491d8306059a48dc45d20712466934833b2251245e22e8fba91fb23f495145078a0e113a0d0c45d1fc9066e0d0819b02cd24560ce81a302cd244e19991a0922316340b3411d824e04740b3490fa78256c2486d08b22f200ccad8447b88f602d2485c59711e9242648287da920f0a7c314490580661ec43cc943692070cbc19991b8920300d4a0f4795ab6260243ca48ff879e0aca47ec33b227923ee2b5830c91f3336c1f88cb091ef14cc47ac623090d23ce17083b691e3184c97648ef8a360232476c3d5054123ae38081ca838b07140e0802691d302c424248e783fa530a472c40502f2059a07dc23101f6059a352d8670d4a43d2471c3a3279d2386287816891bf018402e816691bb08149bf92d90cea1312468c2df07792316144903e917304b40b348838b9a5092431c3272981214e43f93ad004503ce203840501e60fda427c0af02cd1fe636a96528feb08bca0b472986765432014c0290e511e0e0148c948ea300a43fa45b5805216d23a4c0290ff11d0e01497be8c2f00a430b473b805260a2372c0291ea11aee014981c838f00a40e3417b805205ea35ac0291d9d178e01496a08b3700a4bd245718052514a2b7c0292f8915b6014933c8ad700a4a744525805254aa27bc02927a90b4e01482d289bf00a49e8441580524d2a109c029268d0806014875082cf00a410940038012000c063415ba9320dd2028c39d2b3900a626f815b1baa22e42b8856f005256a422b8e4309ee3dd424685c300a200ec034816710c63e0c7bd8829106620bc34d813f10aa1ecc44e8df50d8a589498882010d75056e2b5856f02b6149428f81850829149626f81670ad615bc45c851f030a01442928e4f27b2396a292c4df006e01442b5856f0a3e06140b385c3283a1d0a0adc51b0e761d2437783770dc6137c01480690ad615bc028815b0b8600ec21a882b0f06182c29283af074a15b45d38d4f1a8a1d9420b88231b2e05b4b11456d805201a4ace8763172259146744525805201a40b3856b0ade32f465f960916d5137e0148f61026214947568f610052579c7ac88c51ee6213c2b5857109be1394be58489092e12843408ee11eba3db412185e30b8e18443e9931a8a4b3d8445c8e3f1ee6059c2b585710b9e149426f84e50912125c25086811eba3db4a16933b265d14967b08131005113ee0ed8eec89ef00a42b58571092e3612079ccfd04ba31ba014c02911a23ab401488d11bda1ad47148e5f084200ac6eb816710a611742e188dd031615b424484351d963b044148833105e220c09f92f910aa1ecc44e93932c4a13dc35e816130121b940d786f51d3e13ec75b80990efa166c121846f01e61492468c2871c061ad46f0816711a22ff467b8e0b2b5a385a35ac6b51c1e22e6251856b0ae2575235ac0290d6a0a1c75e46b58052128c45c8051050e15b60b3856b0ada3ab42e188db1d963b04419882f110604fc3d9889d0d7a1ad40b048dd82ce3ab42e1845d283a3b0246bc2c70565234641987dd1e5122ee2e688ba8e873b7c0ed8f46882b059c7438f9d1f264f647b0420987362fea100c217241100a61008029055a23447b9420180520ab4afd87430e7622e47b68f350e4e3dcc2df871b0402128c7b0420182ce15ac2b6855f039a575c7b34029855657ec15680291bc2396c72a8e4f11b620bc44e8e331c7100a6afd803b08420ab41008829005213ec1048853082a3c347d0813f301110561568421040220a4104885310661eccafd803b082a3c1c7a381db2bb110560b3813f02c260240ed8efa8413056c70f8e131c2e37cc34d95a48403236c67b8e16805357ec156803b02ce1d0c39d856b040208242b681e70e4e10542af885308ba236c244882910661ecc3cd802903b60584277c009302d00a642a92f90b8600ec0ad81671bb63d3c79f8f551e8e39a404c86110d3604fcc02931130065894277939302be1d543898217039e090c0798028882b37fc70f8e131c164df49d6841491a33cd473c8e3f1eda18847b348cd9062008a462c42108463d6245ec4252dc1059e45e81671d963d5419a8e96917b059c45e8ea9067639ca45ec167066e0ce472f42b18e364c820b3c2a30562059c45e95fb0066076c4628fa71e22387c7b98427027e091404b885328ba236a462c3132b723c447b995d91f5922f60b388bc882b170ca2d42b19eaa059eafd8339118a38e41548efb048a57ec19c88c51c720ac47a78f470d36109c0ad84152b4a20a40b38dff11b63cd20b3d5fb06723d1c34d8427062651bc79a859f02ce573c79d48c5abf60ce47a3813f0d36109c2e0815b062600cc1518efb048a025c20a87d30f9e20a43c488531bfe56e479a8cf71e9d10562b685710c2618547a784151e7d22fe12c800d26d922f61558e5a91770c9ca0648b9917200ec0188de6917339e40168e02904f00ec7108826916f0b8c04648b58726))) (q (ReplayFast.packedGroup 6 0x17bc4a74ac780b65f6a520c1bd1481242e4a884292fd2242a560cac12b4d2b1698a97f92b4d2b0e3a086ab09f124160ed890495835fe42544abf8afe598a55ec0cd0c952aee11681e7040e1cec4be4ab99e4656745ff4ab787e2346255ac6070c1230b2484c1db12112ace27c84c495631d042624aaf9b1618146c44aada4c6115c9304aab8e7e273a554d3ab09bd2a9e6e18d5f07e2308a552c5b130352a8e9e58aa18c0a5dca54fc75b0d852a768bf90f7063e465a54dc33720a12a660fd81e689f70cd427d484d82f221323f9c3210fe5267e248899e870708841c1437f800a0dfa429c03b10a5299601b95d88e0f1c1c53249898eba2622471c17911c527f635489fc89bf096c26f4a978bd6080254ac031300d267e309899e8707198c1c1409f848a027a549c5c925ed2a461fe969e951f0cd419b9134951b49f494145ad8b5a12923a4c0ab0e91240e1d1949a8fc7240caae438b8fc60e2a4e2c9c50949121e252853f090d29869a08a6092f7085c4bd4a8babee27ea53bc1ad2a3529d653a8a7707de0fc45ef4a8995122e6c1c98cb095130e341cc8b6e950f0e645b54a85adba1d646bf4a8386e259fc26948f991f22f7a4c7c98f04960db2540ca8114520e546af4a81945232a253fcb9102aa2ffa53ed6bd181929ee00b936c94f30e6c1cc8b6294ef32c41f98c0894eb30ac6bc83ed19b529c63af8d7e8a5359fc2944639a63e18e2536c9f902cd29a60a5816694cb0c0c1ec4a63a5e253e49974a6197260e045bd4a5f981a0e245f44a5da056124481949f393e62e8252dca5b14ba32c41f38d2094bb3a6c1f68c9e94b7302474d8bf694b30c041eb4307860e0f62509cda5174e353c60b8a13197d26464c88d8694af264c5d34a558a62157a172c2e51931046e08d8d2694a7033440c83f1149b0f8c6994a4798b609746744a319abe18246a340f581ea28c2522ca451f82122c7e24a458922123482d4a41815e0a82334cd4b18b633a46a487590cd206ca4f8cbd9194e0fc4662464b93e2192c3ac94c92c8a33ba51ec2e926451b5e36b8200849b0fac1264147a30646d48d89179028e467207dcf190462237c07d936c9477468c4ad8335123528e60588480946f084c1884a3591be4db2519c71b20c525f60df897c94631bdc76b4a2d82d6330a514c38d07361e3a513c703132d28961cc959c94470a04a2045398a7224c2510c16d196925f6103834f037a25f250fc3d30d6928767f29051206d286e95090cb09224a3250bca1714330a141448fe4942f461c1439028942b0a2413f8ff8940b28148c3827f22d128161428a0494271d6cafc44eb91ca02c42754a038806280a508d58f04a514e629c86d12b89283e12d826f09bf0fdc26f4a0b9e56282a506ce6f2c162f4a505d60b2a96113239ac7350e821a4a4dec9bd17220e6c5d54a09a06e0a048f14a07a3b20a04815430786060c1c1da4a0584f6475a501c08b038a245205ac203016a134a500c01f016224724ffcd871a8e3634b258c1093fb0f4c0a5831093f71014269802702ce052c1ba49f9838623a24fbc0f51dad27d61a39417062127ce1c38cf893e335546b48cf91ade511c63349ef93de27c2325c64b1721182e2e18ccb0c1527c65be83f91a1927be0b5837c923b13dc48e49ed84ba51024b4c2fb12d127a6054982693cf00f484149e5807641aa4edd43913b60e341ca8b9e93b7276c3c749e38a96147a4efd1d904f646224eec27f050a45aa4edc39f07362da24ecd1b321150d461a8908293af100c0b3499da5b626724eac45d2575274e39e874f0d25274639b93ae939f0dccbe08374939b0a048df49c9ae7e3faa2fdc5fb21292716297848693874b1422b92ba93830e7c1cc8c0c937f14bc24049bd873e0e646a949bb89064d724dcd7271b1526de663959d195126d64da8b911a9e53246aa49b586fa56745d349b3997e4ff465349b193564692283c0290a0e059a4d7c9232f86166a4d6c3bf129526ae24792d693534a4422e903e934f47a4140903e934b499c4d1d0b9092249824d0c065089a3cacaa5499d8f1e0e6c8d7499b9b0e4ff46a3499990162d4a4cbc76b0e4d26562b5834693272df45db8b5f288e2ee24c8cd051b6631dca238dac8723360c6c68cb91a8e362c1c88d869243351cace8d8692072484481833122b9263e36c8370931b1b64a55498b835a09824c0c98119ad08360ff820d035126263af87551b9d1b6e05484c68427100c10082130db5260e39f8982930f49cc819845924f5261648a93b08c972ddc5cb8b5b288e2e5213ac64b0dde1b5413a49838c521b624c0cbbd02aa309a4bfc70d2c1925f630b870e8307005c0c1497b82aa52824bcd319291925de6aa8ca70d66354a3fcc7730ff125d6014845292e7237c136497183fa4bfa4b7c6d90401259e4b3845d2e9d25b636a83a52b8925ae3b4856e82ef05dc0334969874652aa4b3d0d108b63ef236dc70709291b5e36b86db092925961118ace92af16a44ab4963a29611747ec4961ad92455a4afd07720fa122c83c495d8b6a11424adc95b08ba115c7ea495b9fa6116c8a146d98dba1b6424a49598c4608024abc5b10dc107260e4816692ab462422b918a92a7437422b90d48c33186422e8fe08307007c0c149518dd61bb41004917922e431a4a7c00509b2249a4a6c0ab0211252eb10851e9293) (q (ReplayFast.packedGroup 6 0x2eac1ca8b6a89f324648c3421194d20c3a103c77326c507fea1c8395170107760ee8405077a145c0698ac703ba08443a78405077a023409884c5055a1d1449381ff0556081c0f383770a1a100c202840700d213e46f396d2923b2fe46ed86050d2d242e0ed891c91674a3490c92a114ca432a124cc9f07ca336a0eec08d01a60a8c0ee83bf04ae034c1df833d077a2b1c098812d023e0ab402082492bfe5f6caef84d309ee57dcb7b87471306278c55989be8d2f303469283eb1afd077637580d3158e023416c8131025a047c1718041055a09241bb80690d2e0ed428697cd2bfe5ddcbed84d3151613dc69388b30a4a066428b81dc82b7056c6aa83f317fd07760ee96b1128a3b9453a82b92b3a15f4b59887928521edc19c949519591a5e37580d3158e023416c8131025a047c17182ab055a0ddc1d282572ad6253cbed84f71216264428b86969323188c733469789824d7449089c3128a3b9438d8d091b7a36c46e08d610d2e31f2485c08d025a034cbed84f72bfe0ab416c83a52ad61bac5638257067a04c41558249094a188c4858ac3138924760198ce481a7023409880d307ee09ec75c40d3a892034a484d5e5172923d66c68d4707e230420e4cd530c0a3542069c0d3077e0d1c06983bd077e0d7c1ae835b011a047c09681672c9e0b8c16c81230392221615995a70e835c0c9ae8aae87f334ec6b083e318490726b27808d02465ddcaff81c90a9e14dc0e541c996f60b8c3bd86170392399c55789d904f62e5a0e4c55902cb14fc0e5415b87de0fb460e41119ad6114a069c08d02b60b6409195ff0dda2644376808d110a0ed436a815b05b204b408f81232eee57fc1bb85d501a6072408882b32d760a8431289508223143404685170daa047caff968302ca157c87081110e822dca0b2c08d0a2e1b5416c811f05c657fcb4180692e0614fc47a81dd0e823b8cb05837502ca24246688a7519620fe45b74909ab3a2da4b168cb283930d7448e81c91211034e1da808d05b2048cbbb95ff186a150c48495f7011632f41ba820301a5264615987270c4a30ba48ec35d02ce23fc0e54909aeea1ad23a0d7e915661d04b394885874a056c1bb86ed0a2e1434046812d023e5ddc48e82d9024657fc4428909039604442a089908223023402d811108a614b42da4991811a048c48497772bfe072c29f82d9023e01a40e586750a5e379c9ae899089f326d427c8abd13de264a4dac9b5157a33ec52b490991fe0d1a442cc352eea26544fa415b82b6016c442808d2bfe1bb430b850d0222114c2da852d093a1212459c6ed143e2542325cd2107d235e22ddd5632f36331227cc64b0b75056e28b84f9074a1bb41bb8c0f0daa1b8caff815b0cae22cc2a084849167195c38886e3011a0b6409188b3128a3b94b238dd70b9e55f46c148b3811a048c49089d90e7609ecbb18b9682b70234bbb8123023e0b640ad82a705c622cc32c85a30abe566418786a5121225145dcc60719412426ab089b291670234091810b00d212240ee89451dca591c19b85cf15aa398c6c188b30fb61a6c3cc90d72b62488a0adc2e32a7630d42ad82030ab219d46028ccb02b513e62868517011a04b408f9777123a0ed416c82a72bfe13e41a382e313fa25445dc85a32d5a1fbc7b484c089f30234096811f2eee24741da82d92ad60a9c09195ff2d0601a432b8655068e156418986e313fa254427c853f0e0e072a27cc48906ee13e46f38dad1e46242456a96469b5b25146d649099e463b94b2388b30b9e398c34d8d832292242486b4de7ab3a192a6f0d19d2a1a4a326edcbf90c0a2fea69bcd371aba0f946e04dd984f648026ebc3372de123f647e919c9bab356c69a83e51b7931fe63f954e9b7f1a4c9c295c29b6f193cb7186928b2741442c94db39a72537c6db4dad9b5a4672666d10504f643ea1efc3df19522f6c1f88ccc9b5b4144b8746a5a1e21a921efc3df1ac20fcc60043df87da0f7a6c2cd8513b130365fd8c0c9b0b5434b264d8395aa094a6b7c2ff068d35ae9d585b49ac74c542614593a57a4acc9108593228d2a661018a989a87190c159467589825fa433a8e6693c71b7c4f14d3384461f32693c6d506ea0e94b6d946e9a1b0cd47944cef8e8e260a5b6cb6d0f1d332e18796170d69330e01d9420997b24aca4c976327560802534c14914d132d633785ee985705541304b6d873e30aa4afc95f12c325842478491228925664ac8b6c994b187c23f4b6d96da0e6465449d7829605244eb830a992b1e3c304860519812abe6df8aae98ef187c2424b8186f62e02630c393071a0dec5bb4a13a34e3bf4845495987260e345c9461f8c3e256247ac8f51e3e15ba0eeca132b3a329c6aa8b9103ba2ffa62ac1550329188e30f862312a1243e309890e9883463c3f1982a986b08b4a0b4a8786420cdc8c142d3916a2a1c6534111ab523a6433c8110838f071caf482d2985f1c0c1504c2b87122d9a607c4050daa185a602c59f2add300e329893695ab00f456a44138826425a5fec6090c0e35ea5fbc72d29ad2fa6259959f29d925be202896e97bf0e641c08b82977309c4b764bb78c8e1b645bd4b97a3e2427424691f896f709c439d4b73ab86609c1004b638dba52625a9cedb1d552d16aff95df0a512bf673d8d7e95c72d3cb668b9c93cb00dc4f24ad5806a00e483b494f84e2) (ReplayFast.packedGroup 6 0x2eb2554caa926d9349e4b391a3046a24f404b85cf1dd934869d482e6897b0c243a1830b14d212f4b0b4d1d9c9a293656182e68c9729346aa42498492192c1f783e11a7d09261248cb0972b198c4544b15962a01dc5ca4cf9ab76339a14ec5b5053933ce381874284f346ac826827923ed339e137897313fa137a671cff1050245ca33dc3ff0cf532f605f811498b30cd419b907f2e1612348ac40d381a6525a5f6c4a109cd034e15680d296f3444483d91552b92451a5bbc1a715792b6e731914721aa2b360ed8ab4957b512c0ee40d385be069c0694a8798b209746734a6da20209ec87a4a5f950e5b3a50ac73f0e8e1d2c36b48e98c3623a24ebc9d70619281e30d84b714d923f647e8dd723720ce487d49bf91ea266a4d7c0b307a20a824c1d46d288124ee1448fb091d70bec4b4873f07b1213e6ad972b183d1c26690863a8d9f09bc26f870304b60fdc137826d12e6137c00b801911d50a3eab984b3135d08d682b845d08b64ac2104c2090a360a3a104c005051e0dbc104828f0c9e1dac11a893b293508d6104823505c2342432787111ad60b8c367955b0e12044442789671236252e0ed895a909f0b8c1708209046a34243278d6b0e221b3caad8709022233ac259895f136a076c50a4709894e5d5408991a90966281c65e85c30c391b3e2ab8208846b0824147823505c2193cbc08c8f293510beacc86410e1108d61048d6b0d02193c217420992960822088ca5f07360e045f640298222005c00c8028841308d44278209051e0b84b9a82a30d9e15fc50a855f2b322dda11ac84f04120a3c1708d6b05c65cd44da82a3142a260c11a97972f01260e47a855f2b32206405f8ada909f35e48d48d6b2eaa0b84340973516f226fa217c42f2e69082614782e11306338c55e8d6b159a122417186812e6a400c1518a151a02184c36784cb0b7e4c9c44892f5277a0f0434b96d315b60824b6e807b2bca3472367ca1505c21cd44e8949b109e1b3a671cd6b130612241708681136a46a4b9a89bf8546281c4df975d0b92184c993889125ea4ef41e08b778c121a5a4c1c28f05c200146d68b770d165e045cb973529360a8c12b849713052dde6d6828f05c22744a4d9780957b35ac55e431b88fa1b6218cc31906660c6c88c4319a2820c64923436f86de1ac2524c2352f2d274e26c8726909f4f7c1ee470f8db2526a367c69704120e2452f8ce319f10dbe06d80d105ff12ac9e740ab8156213a147c6cf0a2e274c32686450c9e0a3c3678775000a1a2417088d313b6292436c836f12de0bfc29b870e93a71b3c28b828f0d9e1dd45bb82e111a658842bf89d296ef0b844de49d38e6a4e144e9859b1ddd2dce226844f0fd316a43f44acd8eea1354252938513a2274c693861f002e16b2147c6cf0afe5c7a089c11308ba0a3a4a5c2ad2e691b3e4a586cf12131b5421546cf9b621b3c17089908e3312dc0b346cf92961dbc496894b2ae61b3a368c46126011b3e4a580050ede1bbc36786d10a22252c17082e3000a14e45b982db151a27cc38c8a6127922424b828399159a01ec1c08df292132ddc4848079043e33cc07481190f4621ecb38976a99e70e1c6234b7796b62b3c5bb89b5200601ec12e84911ff524261c38b008e330b845b9894b000a14e44f982db0b6e1dbc34984cb279226bc49f891b0e3224225b9ca8d0d025cd45b989b492130b8c26593c912120e641c3807d160233ccaf28cec92132b3403d890907025c146f9c1b516ad24264848b9a959b2b3c1c08acc981f0f44607485b90b605626f6c27f2009112e24d861f26b105fe0bf844a9bcf4a3494d848b2541376e12a80449b833e6438d8f409b6f37ec70d871b1c291b6e05186da889704142254ae795ce5bec56e49f182b627c252eca5d1f71252e170894b1b61044e089902a9b635cd41568dadae6a1a046bc8d6b2eaa2dce1518b7916e6281c4df80371b07184c7844d79ae6a1a046b5842f854610ba6b5c2ab2e6934ee05684849297252c4694d278e6a3bbc9c2895c9a434c7c2194341868251cc9ca4d098ed636da05ac20b01693406144976099f702b40b34cd18ad60d0a665c491226532f68ed8281205d327e4cb85412f1529264698a4913b5084e2f7821299230c8419c911696db1cfc2f741ff83fe2db2180d59d17610a7614e83d906020f740138203040a019a63ec017304d318616d960a885f281c4df8b790b8610bc4168893264e2dce5b99032985f178c0704c2584ae17525fdc00509b24fa25f3c5cb17ce094a5efd03506763f3a5d0c697073e202a56dc20915b518e62e4863908692e3e6a7839b1b452a36155834893332a34937480b901626645d083e3171d1a5e5fd869693df00644f749f397be27ca607c6250e1d303626f8a348bd301942f44bab84661ddc9b14b979452354c1ca8ca697032e047dc447b804e11ec24a4b81850e420a5bcc9b5140e29742488b738502477a2f4d621089a3cac2f48372958719f45614b67870e0e7c6804ac3820e0b524dac9b5157b0a247d94a8b80ee2cc252bcb7907122eaa50fc2010b6a1b824f7c0170396237a4f1cba90c0a2eaa4dfd009050246f24dacfb90502424a35fca69062100a60e580288d730f3c0e5458f8d7e163c35c4993a0620a1c8c7499198c226445b4838116cd26461cc83871921253e141919492331e8c96f474fa872)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92624c82a709ca0b9c56189252601052e03080f701a60ab4157862b06ee301455284e705b204cc0a583b1074a3bac0dc8383137e5ac4b968f232b3a316c3e68d508297139c099837710ce107c26c814b2e5a079c0de85ba829727c4b9640f3863a0b945eb4061855a034c0798061049203ee77792dd13c1018606980f30492052c15680fb05ae0eb44f092dd04de09b42f580612c2103ee15780d301e635ac12480fb02960c4c24480f7054e0ab43bd83bd030a0d1c24e845505b208c467389e088ab0b9c15a8de10b2643ec84591a703b6227a124c0f301a60ab44f0814b055a5cf20a5c24901e6034c156814b0802106420d82d708a917e647e8c9488ab32544f08ce71dc5092607980d3055a052c16b824886af138c777414b81f6122407980f701a60ab4157855902965c64b1988fd15b5052e1bb89f1083e5cb42fc8ee281f703cc07b80d3055a301407d835705ae0e840a5435786ae0ef407d80f301a60ab4b9e89e086af03ec07b8c0501e6034c15683a306ae0b640a54357855a0abc06980fb01e603dc55282a705ce35ac1d18347034a06e42af87ef1bfe29a207dc0f7180a03cc06982ad01f60b5c0a58249874e35ba07dc0f701e6034c15382ad055e0efc6b58c050a1e0924a4580fb13c109261db83bf05ce069449994fd08aa2b0a0a5c26f13c103ce250824901ee034c15382ad055e0ddc6028aa509ce0b6416f813302421a9c468826f033e143c0dc83470abe56643f78019029629a422983570b9e291c52980f28d4f03dc27382df0ef604cc16c84dd154a092415784050746147cb3181810dbe12e475886a7060d1aae48d8947060d092625084e705be0b6407b80d3054e0ab415783770d565cb439d8c350b760924ace8bfc8e77157cacc8ca10c0a1a5a355c5f92c160ddc2e786a5083d1a9e55d8a548d4709744fb41b9837227d233cc9890eb21d8c6e845af82021a8a26cc35b0d490c1e30b9759040103de07b851701a60ab418389e109b20b6407b8723000a191c329852b0ed2137c2d7826f06b61aaa26cc0d3060e0ab44f082af01a60c1c6b580f70e46001432386530a561da426f8dfb04de0ea4173430781ee195c06982a7055a0abc31584e709ba0b6416f813302420c1c26c972d0b661c8c28d84dd0ed21c441bb855b0b9e5ac47d784b9096625442b78403052656f44338e01091a0c4c6fa44d9854e03dc32b84dd09ce0b6416f813302420c1c00286470ca614ac06982ad055e0ddc49084d9080a380a26cc73b16f612d43534307800a1da432b825b2c160fdc28d830709be19e438084c71ed2003c00b8a0706c209b2183c25b07ee194c00285af09b24db418385410ab627ba707cca918020f9c68d4dad84d642aa5f9c3e117e51b3e95e845d20c503de2a680f6853b0ab44f040f781ee0b5c20d841901a60a741568dad0ab61b3c4f04dad81ee0e9c16b80d3053a0ab46b7d66309c7582c4f040f9898a04047b440f7855e034c14e8d6b0c8e195c15382ad06ee383c1898dad09c60b64a458d6f077a069428786e512e603e407b844f1dde36144904d6f854e0abc14e80d309c60ab47078005176d138e15782ad054e034c14e8e0f1ad60b9c27183bd0a1e0d1c6fd89e10bd65422271c2e7055e0ab415380d30ca6191c14e8e0f1ad6001436c80050e7635bc2714dad855e0ab415380d3053a383c0028dad05ce4e445db83bc9b5b0a9c56194fd25ba001432986470db20a9c6d68ac29c1f0efc0d28e0f12670ddc47e841f12662782707d38f05ce2b0ca7e850f291938067078d21ab3a213a14ec57f0539196e69083bc853b196c32386570ca6034c00282a7055a0abc27382d905be0a741db84050db2173cbac873a853b195c32d84e70216137406982a7055a0abc189829d0966246c4b38d279296349a14ec6570cb6139c138829d06260484099871101a6001415682af0e4a2edc7d7834718b20a4cade80a7128e37d42468aae9beb3e3474097431f09316653486ba8d4f1a9c20f465b8afe196c16f865709cd1a9eb9685b31bea3164700465b8d4e191c32980050c5615342ad87230e4a0ddc1db896f0cb65c9487c8d4f289a305a709c519077d383e6ae8c5d1112356a5cad59d19ae2e5461e4bc39942296cace944f0cc630dc62983e717911a9e32b829d0d4e0b7c2a684e6853b034c00282a7055a0abc20187070e0616bc022872509be0a72353c54d17860ab41a386a71ade195c1bb84e705b2380c5bd4bc38afe00142d783130cae034c15682af0a821c8c39284df068e139c085813302422edc1de83110b66067c00f814b14d23da41ab82932b7a2f0c1408e089ad7101c6b54e0b846a0cdc8d14c3998722dac6608af51926087cc0947199cce1c62701c3f701e656745234d7984d635e49594e01891a27226b5c4011ad537fe16589e09bf70b645f682ad0e760b344f04455859a0b2c133940925fa127422a4df584f20ce4b854df384f63fea6ebd70926ee522c116978d02cd2ede2028653176d36c61268d18978702642468a9520a237a25a8cb9f17860fc45a84dad84b60fdc5bd873b059a0b9a6bcc45d20b1173e7778967046a24f48d1891b12b615fc27385cf012e042c27d4d6ba6ee0b9a22ac405180a11549c18ac309860d8430d8e6702cd34fe354952887a7059c1e982109a07134c1ba43839aaa31d46d48d030706) (ReplayFast.packedGroup 6 0x2f9c4728c3518724fec60182e309ba00141a482a304aa13f425984f90222192cbc04c0385c6300c1ed89b1155d30e69fd823111ca5c545b68f2b02225e043258c02986b08c45f388e50a3614644ce8b6c98070b8c48d978109f12f9e5ca93de97b32dac6d14bd78a5e28e25e1c0f32e590b56a4682d515865ae24d8c9b1253927364e6900a8f0f17343c34b9585be2e525cdc37709f12e5628d8b798a320ddc5b6c2e309f1263e38d893e89d70bf427548a3a7ea228c4c746b9815e1ae227cc4f9162f56740e44a919a962a446a641c997fa072227ccb6b162e13e25b5c6090c0a368258bc6071b452c56341962a91f70aec47d4abb85762aec10f8b1692af06ec96c895718ed0536105814d0b5d2c06949923d064e44da56dc2e1077d2aee15d88fb1735274e3938b6d13a52ade873915b03b64a82558d225012e4362555c48b139129f61c786131e1229f254bcc6113c129f65f3973094f3441c248906c92cb412c822848f1f7923ee11389648d4f1a9c47d4a5f95e6567457c4a559f760a0484a4a53a07a076c7e14a158eb24ba24bfc97f06be4d12505cac9168d251e4a38cb0940f09bc2f393ab152d27de0d3834893eb474414090208bdf08042f78596929b32a40668cc6859f0b3c4a649ef8a5610aa4eac28721e9264e4c98289050a3fb24d7cf5b050a2762392c6470e4a300a32cd5950cb11cee02e873a9253189c4d746798ae619e232fc0d7186909ce125827284cb0c9c132462f884618ba2e9c5d313a913ae11884ea849f093c4944397864e0e5a2d2c0050b4914e600285388cbb197432f87d293131ce49b149139ac62b0a474c8e919f63da227ccdcd2b3a35ea25fcb95186e12fc658432f89f20cbc4c4891321e92626196832b21f913e627c8a8f232a0ce48794975ab3a357a4a5c7371429251e1138af2926729e46324331844e59ba197c32f06520cc48a04319863248da47bc39b07122c0244fd131250a463c394926e903329a4184431d863a1e3a3f7cbc1169e0fc45ce42e5a5ba4c0417241018986582c080473b859e09b2383c0111cca16ac78a46e18afe2fb2355c74d098d1a9e20183088cb703a42574659800a3d5c2d3464b9296259a324c2fb15560f6230cc9ef26d9185e22b901c8bf3413c22b90448b9f39bc50545bda28e11747eb45938b2632fa07bc0f7227a4a8c19392408b272dac3c7963b1925136600782588993334c73544c1806200ec7e4414b8296355225fc889196512868289084804f034406d802689330d6cadb43b99936329c1f18bd88297353c6d88bfe820733146538cbf2c962f62080c4c1097e0414b9c40f781ee448419c925a81ef0c7c190915c80c301842a5814b02060e8420d841908020abc030854f0626142c28b82a701a603dc08082ad180a2a9437086170cb216f42bf8eef2c6659644ba83b90a6e399c129802909b21f52081c2af054e034c07b80610202145c28585190942040c32486550a9e00141de86d909323bbca468d1d1e56273c48e449980c2146428b82a701a603dc080850b02961284081854f09ae24741de8005054e1c1c17d849907b1040eb8c891b128e161c26b84c9089a166c227810305cd136697a83c11af1128607b8c05055e018428582a701a6040434f948d1a3a11320a5c0610a96128416b80610a32145c1dd850b01a603dc08082ad180a2a9426c8c95080a382c226814b11f9136648d960b2e59128603085171c25052e20d84191c1612ec25c861902370d741af83d3069e059a080c0610a9e052c030850b0a2e03dc15382ad055e046c200841908360b5c2a58537180a2a9455785f906260e841a3826f0dc2361430b8f69020234aa08dc0f7023601844f884550a32145c156964f077904062018e671ed256ac1ee897502022ac224cc65b0029115640c864b156e0f041f58818870735446d483f118310c76b548a7c849336ac1f98c1a842b0a1c13d9004823701842a580610a32145c0a582ad01a603dc602811b0626378208dc3bf192a0b5c08d972c829715fc030411b89b209ba030c06101a6052c156811b01a601840a582152fee0ea41d782d708360b7c20c82af1ad603dc15382ad04922782183c27b1f95092696e897319ce09bc13685e7040a301426f8017098a23dc0dc8c390a7e4eac1e0824923060c7c87d4249866a2de210ac21501a6052c03082ad023727844928eee81e703cc5eb831d023508560a580d3055a2784124862b055e0a9c06980f700c2052c6b58377060e0b64a45838312e6375c10a8f232e4a56744448c5a860f0184286948d049218ac15782ad01a603dc0a5851b06ee0b9ca7e972508aa0ed41898307093215642a197bb2b560a1c4ec4499ad623c8cc25959d162911561bb83a506b6297c20f4383874a0d6c1eb85ba860f3fb4a86904684930ab4069814b037340f4143919c82970e0c25082af055a0a9c06980f700c2052c12482d902662a9418383a503721154ac9860717f11156602891b128e143437686eb12ea2954355430790ce052c26e80f7154a301415782ad054e034c030824905b2115409081330c560ddc1d586d5060e1bb424c85cf09722aea24cd6b10abe56645e143078daa101448d86ed2c0e0c1c1e9837488ab582c085891b2c16259c7058d2684930924273414b82960e0e16f8bec85cb582c13685e700ba131a0a5c4a10295)) (q (ReplayFast.packedGroup 6 0x307c9e5818516960f84bbc891907c61d84694807d011a2f8c0ed8a8d1f71246648c8db12ee5307e5a58bf59aae0f8c5fa85171a692fd66ab87671696085c2bc8881104a37d25a5cc1f18463424570808117ea2d2a60fcc011a122b840408b4b06e60fe4028854d183d34260858d092b5e3424600837307f2193c7078c23124e248c2bf83771a41383e60082db179a03a41cd84af00f63042684c37307f23424bb98c9d8c0e30425facc01073256745edc517183d0f867078c9d17ea0f845ed4c9d87c60fb464e491985c62c4c1b983f91802085c6ab93cb0a9a213cb2e82db1a8e21ec62e807d1231391616d8c5c9b63355c3408aa29aaf145c4278d471aae181cbb94d5786e60fe46a3850d1aae300410e8d1b07ce32a42bb88790f6e146c5c982e3162625b45308db0954339145504e4985b631740748d471c5b1d7c7164e45909e1d7c1718b131802087416d8c5d01d2351c716c07b28cd38a61b9854d07f10dce1b996d118010dce1f8981081f303e4ad541d99b1a351c1f79050816b02d46778372812b02547149010812b025414091c2812b485c71680950512484204ad0a7243e0b8c0858f051e060ddc030922d0922172416c960b08ba39ac9148a95105220cc02785dd0126025441a879b265a111c000816d03b2076c9644e2d825648aa714c1312455092e12591d51c5209ec8c2498d80b2175a125ce29230a263471491851c5a092c16b892a8fcb1f9414b4e2d850a48ea125ce29230a092c4c6c287204d092e7168e29230a092c1439027293255ac2cf85a9034e2632721c6d52b8938fe1d382e69c7710cc713882c81170164044c0890102022a71cc041262d38b6a24925a9c530ab492f85bf248e494c15182ab241642dc09780371c4e20b467b48b99a1a4c140ae411f823e22e2713c0970fce1e5c449958701960facc064e218c2618449174e1f807600dc83f4c9199225adc89a4e179932537c6574e138ed61a4a705cfd71f86418c310906085770aec20b488b854a222a702d4f90a4d046e08d89d68ac3168c2cf85609c070104bc74e018946349a6fdc211061e007c084446388c651aa423c7591bf6211a6ffc87b03e651924a0c69d027a25026fdc1f32a3d37d61cc84169bc3133c9c24db182da54726c2c16d2ea10e7610f80790ec20e74bda954e887703ac9ba843b0f3935eebd0936c9af30b7c4694d6f865e26da14cc6130531279686d871b218d10f601b843d28851ffe56a89e48d6f020416f81dc8be33e2477a8e448b3b171c3fe87ff0ff6224c2ce88ab0c6e17c435b4d63a5ca0452693c57f1071312e0958e04960b0c9ca7249fb989606d4582492b834e077246fc01100320222468c3ad0119042602a81089143145c28c83bc86c70d8c137474d91be24aa35cc6b902fe234419e82d909ae02044fd46b9825623441d0817f068e0bf417d835d06be135c17182b305b20484099874d02ce23b43bd855d0a8a1ae2435c86b114123962488a5491a30204468439791ca4b0495a914b24a24894212861507860e5a0bfc2df05b202041de817f067a15fc4fdcd271ac5161e0ed8a6482ff02041de812b05b200141a3973d2c9e0acc022835d06be0484099874d02ce23b405789fb0b0e05fa6b5c965050e42226b1c0810a3d34ae3038dd09a4f05a4b058e6e8b9f582c2e74d1da08211749494b6f8966246a25fc08105c612fc26ec4dd16de08846584cfb96920fc45c84cf38ed20664679892689bb088c1148b6882ff020417184dd02fe147a607c56b181e0802673c1db21b1336e14091f499a73edc097902486370c6c6774ca18332274a64dd3fd1951324e03889b10672257a5b1c36d16c652aa632c2052dae5f225f9c9f1279a0ee2451cfe1050e0a04af58ce28b6b16d422943b98772228c1f68bf2948b5cdc8d34965948a25921a7c4b50161056e26380b18162056c1a74c39ab3a336a476c0af069e18944764ab5889e113400697a089d72ad42754c358c261422601ce5d26112c5eb618b1697fb002c422846e97cf4a0c5cac28920c12de69fe8da08a6736949fe8d54879f621c82442318162120a0adc533090903ee60b93fd17fd020e53483cf0d7502060ad8081046203ec04180d706fd056e07d80d701f62e5435840fb82b6048c07d4b17ad1a27ea07dc0fb0a3608c4bcb82eb16f1280e1d3949b0e6e4d8a07dc15b024603ea478c5c311cb16fc2e092c08c97192c8a548a3adb22ffa442c3cf10311d0624588f08c970ce496045098b8e18fc98f931281f7056c06a80cf000a142428d851905be056c155812b05c60ddc07d8b1717b113ae60d860518310836806826b2089056e5ca815b0416047c9fd415b841a2e549ed815a841b2e540ad82df05c6146c1068083000a0204501819d02620b643258257110a228c2758740910b146c28c82e3172a2214557855709f25e04689891d27fa2ff2442d77d1ede0444bc08d130dce2ff49fe83e30c0e3502325c15b172a0d220adc20d02b656e428d8b9505c60c2e1978c9482b7083404180050102280c28d850f172a08c4171813105b20b7c32597cd28de167c2d18e9902b6101410893f482b72674185977d24f22abc64a855702b60c62325c2d902620b8c28d8083000a02045018884841b192c1188b9505b20ab4bcb8b95046208349ef89732e69192e16f8231026a146c28c850f172a) (q (ReplayFast.packedGroup 6 0x510a063c48900064c4c417889d10661ecc41487fb0076108415688f116ee0cf418980c7021a091c09e869d160a21bcabd86c51696093481f8f4b219a26a43718e870d725a4c593410da48a076c85a40c786260cf400182ad16ee125c2449313105a224c417889d11e21f2c063887d2159031e2448003262620cc3cd882925f200ec15688f116ee0cf418981cf03b6075478b90191e2648fc22e80990c225f44063810d0a1201dc3898827283a04e49814b158546481a3e5d313105e227441987b310521fec01d8247027a1a744318b0510de55ec3628b4b07fa1b1c0b58715042e06b43e581e11c6e43243de8b1528a11f2e10b86f7035a1e6c21087cb01723a1c0058dfd2076039c9dd868328a11f2e0d680c72b624bc404994d91e7a1f2a743c0b900d6002a523cce50546489a436c86d128200b482587f3054640324c1ca4718b6260c6a44e8180ee2e9a601c13f180539ee34e942a9cf300cc7394e758e3618f444ac8950b1d39ce016803b1f7905160a290a4906f20dc1734e65845e079a710c5c70b9a4a426d6d0d519c3076c946496384363aba485c2a3245d21f638d85c710f9241645685990a1122c60ed8033027a1a741e1939702c118fe09e8071116218fc913890b21b518fe710803b0b9210dc4148833105a4bd43d9889302c218fc0ed83eb1b5a438a458d23521da4b341e189050fd609aa437c5cd027a1a74ac147ed827a330a3c3c78700451f0ebde8ade80070aac00182ad20fa0a8c1568b770006258c7ec833d062603d48a5802b004644fc8929113078603d441487fb2bde457a001c0f50626000c38d886f0f861fb4456c5c70d7a503c67b47c38f861fb615580f500060cf483887f3054641ba3e1d147067a446c43787c301ea000c2e38b771fa622c48a184230bba22b412386130fda5622458c4b300ca0a0488148ad8546443a437c0f5067a1a7434d91228f870aac07a80030e36171c315833d12be1f0c2cc869d0c7e41c488f911b112e00dc41896268f8718ac155895f01ea000c38d85c706261af445888ad1062224c31f861120f233dc8a241458e36171c309980d11224bd43fd869d1d1d000e155800310de44f20a0c2a32219000e89b9075054644347e880f5067a446400183c7012e171c248845d152a043c04b85c70922184c01588c9087a1c2441481df25ea1f0c14b4003a0ea3f4407a833d22321a747368e710626124467b882910661fec3cd82f9001205040018145288604340878ce09cc31af4a0788da9cbf13dcbed436186c225ca615c763035a30aa72ec91b046a0ce44ad4e5b8cc60b1272ac89d261d34862e5959a8417080c0fd820b14d20d749e2830895770ce409e869d25d52ae634584e694a35f649844a13800a284a3a6c5c914a11d2e3a5874c940708cc50143d38e8a0f4a52cc4971a4107b602e81ec8383070452c48fb95760cc62b988fa859f01741674229845215ccb588081066103ee55c80fa8c9323ac3244719892e1c62384c5c90e11148e1c9852287a71aa41e94675840a19d2727c1f12df938ee20f82d30a362e5a6ffcf1b1bfe54c23aec75d0eae36aa714c2170432086c5674e0f81020ed24a5c94b0a56147a6fac9592ef225b45304ddf9bbe1d7c3b08d4e9bbf368c3b38d529a6b17142e191a69a130b8467540f5a2ba453471d91611a1203d4248907f1bbe37d47ed4d218966349a07ac0f51c9e383a07acd351fb6445407a8281221103d669a8fdb229a393c87e8e6b10524be412d80f522a60aac0328e2920fd03d68a68e3b22c2172422c88c9105a224c414883525ea184c21085dd1e4e55e4ad282ab0d9241fc6908297277a1a1407a980c813f569404f86f32775393e69a82871fb5393625195ae9a6b04c469a90fd050a525c89a4e49896653b271dc2ad21fa34240308285226938a68a684a70966456424695a09c3f171497c88910c0e4cba531c48f14c5383e15190fc9beb0aac14390fc9a13383c8b08df51fb61a0414382810b7e43f48848c6122a6116c6844e0f8d1e45726facd3521fa0a1489a8db185c224aa69ac2ad22c216fc15182ab2282445483f8d35229a387c6abc4911c7534d6020808900b6454c22b914c9a1334248a64d25a5ea0a62690c6131c3e1c22684c2a30556445483f8e1f0c2612443844cef892e4c02673caff1f46015402b81e499b33f0c823848d20b10b5629b851e849f4c64127962080bf5234561805f05a9326e1e190168df333bca5542f18df20bc466c4c5786ee56724d9c5bb1365307e01b95da97eb00ec0b093ad26512f8e04097f0971b326c66349df837a100c2b8803f282d27764ee89de971302041df4b4b8b9a1af2587c2e300c115ae673914a823715ac08d4aa38c264cd49934aa1a50643049329285226218849404a13838a4f1248cc2851425213e4278399073e3492427cb8d07362e121fcc51b0f1d0d8e39f873709be0d8a1f0c6071a8d0dce5a5837307c6355c5518b4b06e60f8c48c8b930a322d2c1b983e312322e4c0408b130432355c9e58e49109d0dce48c8b8906e6146c9e543738dc62a8c68d837307f20f8448c8b8915424f2c0408b0f05b6315c1cd80e9095e01ec6944aa1876214e248cc919030a2d2c5508bf507792a861f08919074a4f2c55080511c52213a550c3e112320e949e5837307f215345504919983e24641718aa29233) (ReplayFast.packedGroup 6 0x10841568e211bf237f409e824706ee402c309833d26261b145fa8829105e20b410b92f50ff61f4c44e889310c62c1435e957b02d60f241e38715070a0784c049327052e03c432e8290870b1b2c3e087bd100e221c2f08358867b05fc00d8b77206e12441cb401b803605fa17cc5c90e810746310904882ff00240868b77055a000c834903f209605fc80a81d110fe1ea43d78855105e4c4c1548965262a1484984906482ff0ab45bb90690006002482585cd021a385481f8313078622c45828fc510021fec02187b1115621fcabd81cd0dc62aec82d80a901c205fc83041d183b60aa47e2415f891e4cba097c03b0f0d026e2488bf48037000c086813d16ee0cf41898385079a419c00d8fc70066076c0b087af105e33dc826401b96ee386470e8003021a04f41898377025e0be4401885d2ae2142409e82f90ffa1f9c40087b10c26374c14c815f02c2074404d8217003504be0868b77025d14261549016879b043400183130b8e1c6c15e82ab021a1fcc5bb82a31f690af601981db128104be1548c9a821b0cf40048b77055a000c189810d025e4094928824b0b82236c414885510661ecc417889d24ba00b409f980326225cbc29081cd0e2215fc2af412f867a092c15e810d00122ddc1568003062604bc80d83cd0256010c80d803b04961c6c2e382a9200e30d4245901f015203840e695d720450f3638d8fb719a62412097c12f067a1424125412f857a0cf41258003005a0c4c22e85c7086a1c6c730882d1126504434d85990c0a18dc09782ab21650af619e824b16ee0ab40019245203248f41e6859d0bee1ab491e845d005a49142e384351052108415e459d8626117401685c7086a20bc44e95f524850f365bb833d2032092c15692450b8e0c4c1e68e60821b0cf4156810d24a20cf4125810d0a13493c001923d0c420aac857410d80060cf45bb8509055a170c189859d027e330c2ec82ab02191766125869b00761e1c38d92408b3b0cf492b450988ba40821e6c69b24850af6ad28b1481df214c45d82170ff62c140d688630d3a04f4123803b084203bc1e686130fa601242ec82908093012404d877c81df1b1c1fe816b027a091c01d84211022204c407880703ee22346ee80ef0bb21a0c30782bd0cd5127e3aa8145835a557c9f187911196602402481f6818f1fec58240c5a1d23394919400989122ddc06280c7001205141558fc6828b0ab45bb90692082000c19e824b0066339415190168013000c19e80c7049603140048489055a00b495192cf055643a467282a32465031e063814500124a320a2c003093e00b40a285c1018e0314004833d06261c6c4a0924c893f031c0048b77208d0e5e1558fba828b031c0628b77055a000c19e83132522412c928802d027a05843d487fb160a0f0c1519224818f002419e8003018e0314244931310661ecc43f82ad24b2051400180c709124c4c4168893105e2274189887c828b000c06380c509124c4c41987b310fe002419e9240818f170c00180c500122ddc19e831304961b3c3f640c5818a0c4c19e800316ee00241558489018d032e151921a818f294c01d84211cd61174419879b018e432c92092a3048e04f445d8e87054656c490c40c7905e227441987b310521fec0ed90e910de42c2062c0c5018e0aac86d40c780120cf492680c5273a0ab4004833d018e032c2b591f5093e1a6495785dd05460e5a065c0c5273a122418982ab05460512063c2ad067a031c2b5849f0bbe0aa41cb40c780060ab4478871b0d3a091c24485df1b5a127c45e92b2818b0024670800280132ddc1568003067a23c400480c7018a1f2c28481db247a4a449498497048e04f434e928b084a02643088cdd23c6002c42287d11cd2177425380ca801704f412388030016218c027834b25ba4a2209cc2ad25224a4c19e923d0d3a091c30884250c3a04e499945098006002415688f109120cf418984a3092e436c86c90af21a62794123869d084a18442ce886306964ccc2ef85dd212e142486847cba06e128c0ed8fbc818f00cc2518e72818b0cf400182ad16ee00240628313018e412c92884a3092e091c09e90d9256a109404c956d1cf60134027834b23ea4abc284c2e500c9031e19e8003055a2ddc00480c511e2122418984a3092e031c9459037247a431c21280990c22091c09e869d00d701ac42287d11cd204e62ef85dd094e478c065c0652511031e24b84a3067a000c1568b770012031424480c7215e492c04c8611302a032a063c33d00060ab45bb8009018a0c4c478871b10d90316244824b25264b0482684a3005a291c86d400985560c4c00182ad16ee002419e824b048e04f406380c511e2125c09c8fc7086f11746614139855a23c42448b770272417404c8c1e8273000c19e824b027a091c01d848902724a7c672890a827300ec2108313013201ac419843680d71ecc3cd806a818b00ec210848920d239ac2518497106643b496687b30f360264035c159001601ac06240c7818e4a9c0ed84a321d9031e125813d048e00ec21088f109120aac24b80c71a3a433c820929f269e0264414883300164be4026804f1cd247ac94c84a700c9031e0ed90e31f8e39ac414882d25ea224c74482a321550026251848900064c4c41987b300760cf418980c710fe4c44859800309124c4c41987b3062600ec0b080090f36)))) (q (q (ReplayFast.packedGroup 6 0x30c01680a706aa01843478e0d005a029c0698354818b1a3c37040a7855a00b601684e1014e1cf43a2872707ee100c202840705560a8c71a8e311ca2395c717871b07862a1a016c2930806101c05b802d2b4e0a8c2f880c5018e3b0c7d48e151e96117454d40c7852602dc2f88037018e032c42583f7066e0a0470d40cb852602dc2f88f2920a21f5c44980cb08ba3822065c3f704c60a046db40c79d663a9c7638de908ba184415840c5805a0a8c200892b06a901be38d9480805b02dc14985c30e7a1d1439383f705660314037802d04fe3cba037c041092200dc203840100de3be4787871b018e0b9c340863d112e20c421984572f1e3bfa063c4050802020435b89f31ded01be248803700de042c0988dc129f501be30983f70bbe124401b84210486100c202840708020b9c340863b15461c24448869508ae4bd446f978f00dd031614980c50922030c6f88e1b1b6e30d46f140c587ee0a0470a40c385020fda042c71b13e501be1888f372b123c72016c4011255006e1e290fe8013210c15192252522002401692c1257e452c0e68245012e00cc9be80c50f5a011c3cb80c30216006c036904a803701042c54009a2960a8c912929100060024016801b24a20f0c5ea81db1085006e004802d0036000c0d3904b021a5602016c64b2521006e016904b0012000c94882a3244a006c5ea80cb07860a0492891f505b21262016d291054648948a582450082077432582df055602144218ab10ad6011c01980c48013000c94882a3244a452c12282932b32031c004804103ba4b0432582d71d2a0b7c1708419055602143c18843156215ac02381ab00662f745e28be517c202ec38b943b10d655a2004c0c72522000c004856b005a192c5a0402da52200242b582a31562452c825802d244a0914960833900de0312065cb4100ee2b62063d2c10782452c94880030b820ce40639251019603bc37181a7209604341db82e1192904361ad8cda81df06145f792be8197452c0198842818f0614a87802d034e412a062d2bf0177109c09f956c812742848f4406baf7601ec03e8ad280370aac2b5400b8b9a5612001c2ab0005002605b884280070434035869d0016000c00d802d027a091c00482ad062623c404980bb03b603144588161244a1ea441a80c7255e108c02785dd1e4e55b43e984a708d2190495a40c7855a4aec001800b03b601ac00d802d021a04f41238009055a0c4c4588e7b02c248941a587af1dd24b7495a91f5084a02640268784818b02ec0ed813d086d02ee34e802d027a436422e8cc3086a026c0eb88290e2e4f8c0634093801601ac38d82ad11e2043434e801b00060c4c151809301361fcc852409b88ba04ba049c71b057901ae03582ad05564b04001800b21da076c00d810d027a0c4c478843680d70aac03582a30016000c00d810d055a0c4c04988f114b2026c85590df0786184c2ee949321d5026e52c802d027a076c04d8247244e4ac41e18613012e4ef4211804f199d024e1568f6f00160a8c001801b005a043487481db018901ae15182ad0556002c001810d062618fa005c00b16ee347415692a725261724001810d027a0024189806b0922122c95190cf253e010c054812b01c20734661406b801601ac15590ce80d7002c949801b1cd620a45bb8d1d0842000c016810d027a00241bb92a30afe01ac026804f23d64a6496e83a1124101aec0480ca80172ddc035891b0626000c004810d003605fc1568e2103ee024c34e802d027a091c9468a591a4e4a2c25384250c2202647348cdd108a002c8f1406b81760c4c001810d003605fc15681f701261a7409e8247251a3884016831301de26ac94584250c22026403540ef9c4200b40778a59251103be211804f0bba0a8c9e3921481770c4c001810d003605fc1568e2103ee024c05b869d005a04f41238139135602ec50d8a592512108c02785dd0f121f3c15180ee827306cc1568e21021a1a7418980030d7a22ac00d81f701264a3441a831300060024086801b02fe07dc049802d027a04e49458a592512108c0278f273012129c320921482730c4c001810d003605fc1568e2103ee024c09c41b38626000c004810d003605fc0fb8093039a02dc0168711036636b42bf855f0a42300c94741b380060ab47108313021a06cc455957b0dc62ddc004801b03ee024c0c28293251a1ae4bdd41b3800604343fd8863069620d40fb87130e2a0c4c00d82ad1c42024c34e824706ee0a048f192dd2512108cabc85dd0fa6183c0d941f782fe006c086800916ee0ab40018313252207dc4d4885283ef02dc94892a108423d247a68e210d3a04f412381cd03aa07dc05d89b1042e2964388929708b204ba10bc02d2d2629642af9297254a14840278859261107de210869d005a04f498986c5105220bc0c387fb113a2c14abd849f0d7905fe156817f055643320bfc10d0006006c189939d012711740168093287a3d12077c6132429024e2e3869d005a1e1c44193930e2a1c4c41480ef1055006e001810d16ee0ab4189837702fe006c8208dfd1bf2388481b8291051a024c1548fba812700ec210869d027a12444568cf70d8a2fd438a8713105220bc10b81cf0ff622744318b052af605aca6c86c71022204c407880703ee22341ac80930c1e0992148cb77003640dc0bf9041000600ec189810d0d3a) (q (ReplayFast.packedGroup 6 0x187604082e32ed20204171839907022dfa30cc2a51482079a307c0392f2a094a2f8c2252f31178601f81e30561074600284bb00b607422dac5b513b9030e56e80c315e5170603c821f10f221ec3db87a3032e07cc139442387ce29da1e5c1ad0795104e0aa805286a30ab45bb91dd055a1caa049cb7701260ab43d3809302c304c406240bb8b820d42049cb770bc2010415580932efa49b409894491c720584bc78185008e39fc2d0862704b20c4c05d9261241e42ec935912b24e2076c1228097084600cc2f840bb8b8602ec66590728177104c24890bd0176430a209d287017649ea049c5e10556104c04985f784fe178e84e84912401024e24485e1008204c4a248e3902c25e3c02a80930b4205fe2bf8d271cce05fa049c5e11c72011ca24818502620104bc784130556096418982a304fe29e42e18093213e426405dc4572839024e01d84910126471c9028245012e02ea209c5e1055601042f18131289238e40b0978f030a011c209825906260a8c13f91ed212e440c8f191c1084600cc0ed8245012e47cc2f8c13f10b5104e2f185a104fe104a2f7c4711a4d104e8fa8e7f0825178e13f91f08bc32ddc4ee8b770bc21e9a2ecc2850bb117865bb85b50246122401f94490bb70584276819d040a0794b7a45c1850a17022dac5b5050a170424885d984fe45c22e0c27f210116d6343849106a1169e48c977c805b00b472f420b805a082a1b0c02d06c1066e016819a8b3b00b435f459b805a26122c5c02d140115c60168ce6823f00b408f456b805a37ea2b0c02d19e5149e01685b4823700b408d4083805a020a290c02d110914460168c0e8a1300b440c4507805a28d227fc02d12ad13de01685ee89c300b447444bd805a281a254c02d185d127e0168618893300b425e4471805a1c62225c02d089500a6016802883cb00b40f24469805a3342223c02d181910de0168a1e842300b41084427805a31da203c02d14d110160168622880700b430f4401805a2dea1fbc02d19490f3601686d6879300b44ca43c7805a141a1e2c02d12290f0e016895c872f00b44a84385805a25ca08ec02d02390d5e016875086ab00b43a14347805a1b9219ec02d0d750c8601686b485db00b42f142bd805a166a158c02d0ae10a5601684f6840300b41004167805a059a149c05b0bad0a4617480ee843b0874a8c9373303d02ae01680ab054109ce10f94cc84cb0884a804247ac165ce4bf442439b860e6c6b04217aef2240c67541f7846a263c48d41d9828e092c19c911b08ba3f320a3c31f064203d2065c54f055a1a34344868f05b60abc17182e1028e0234aa381d906ae00b471d8ee3132627841ad80cb0235076601682af2a8e051c171808d055a1a34344868f0ca2001417089950a22278463084df098a608c0fb806b03b107de4ec828719b1051e28d802d0456193c32882af114e191496c868f2a8e505c0c282ad0d1a1a24153800505c207340fb8313132a14444be86dd0bd63164b268ccd2ede22e40a341f79daa1a944d981ed8c121e3a0ecc2ad0d1e193c32889e103723fb48238c611db207620ebc07717250746016822b122106ce2598b7282ff2ae4263416fad4e30da0b0c02d0102068c2b84141ab4e1aaa09cc33909221c6c4824129a06e043e0e88fd2821b000c2b0825881df0d1c0018342813f000ca374053a26e44f40878fd1021a014cbe5802d21ea027c89c8457021e3f44029803d01de44fc2e4810d027216a4094843320a220a4419882d050a4be43cd8893225205041638749054a0a84ab5907506b65fe48938161227612a424284cb1c7e02320b0c6110e9a098c48080990d0a11c43999442828343d404f913908ae04e42d4812901de44fc2e4803d086620a482885dd0842443430993212b4a1abc07a4129805a043c7e8805300b203bc89f80050912122c248913b20ea00fc2ed80a90b4e4dac25581290e3104e6016809f2272177422b810f1fa2014c01e8059021a03bc89f8005293207b415a82c7221a04bc89d81390912124483a803f0152169c32c812904e504e6077913f0c2600f40878fd100a601642e4842108664144414828525ea569489482951e2a0bb488c412f8b92122cae588c6813f043c7e8805301de44fc2f6960b1c920194bf382b52276129c886848b25a5014e0878fd114da0104086805308ae5e3c89c405394da04e4086810f1fa229b4020978f227203bc89f85c9025e00dc219882d112620cc3cd8829106a44042ef8a6d1cda39c4029844702824bd401b85df0b9210843099327052e149cad895a5301260343418685056e0864364816f013d04be53680ef227e124409c410f88ba03bc89f85c902c241d424888c9105a224c419879b10524be441a80311cda39c4097913b0c22026473492f10e9a098c238843d01d619840878757035e1bd40ef87bd109221a43c688871d0a50ec27f9578825f03bc89f85c902c241d424888c9105220d497a812f21ea118414091010546443414b82b502c6582c793913882c304bc15590f4825f09444ea410d825e43d408682871fa104be0868fd1025e04e61559074825f03bc89f913709221724085845d152a0a8c04b910c821b04c489e40efa27a0ab487a868f00c20a1489440d385c65aac204860713e1032e115822f0769031e71496ef1415030e1f38b0a814f17247029326805b) (ReplayFast.packedGroup 6 0x349c9c685d5098e274c082826d06b61a9420f893f046a256c8d197dd127909e62b282090a3651220eeca8d0626128c03182af0ede1b8c17180050d020ec41d283af0006077428b86eb1a4e2ae42ea86db072e0f2407789fd304e0b942148ca109b6125429a81370c1a07349c6972d1fde15c407a8235198609e22b8c71b112a5f3a181c30301dd15a616d826c8acb1a4416d81b28a4f16ec079895b234628ec0e680270072094c09b930683671bbc49186d5141d052625d81e4824b2aacb9840d1867a03ba031c4a30a2e20e425d82e301a2018c0f2959481a3128c28b8839097614340d9948d05c604943b785650a4e114c2d5820906ee0b8c28b8ab90a361dbc00282a505560b8447d80d11eae13c40a480ef0d4a107c1da972d06ea080c1eb8a5b2b3a030c2b48b688293145c08d83a50252501c87040d1804e034406d8571029207922b8c0ef1a060ed22b4c5c10aed136e00284db146d159e34582008acb1cfc36985268ac7015426345078396059a017c02f2e2514169bc880d29de396a279c01f060a0a82278c5890479137e0998121080d12e62828436890b137c9b6434195f20d0461e4473897211320a2c00509b500c6018814488db00c433d446b80625592220c0310f7d102e018878c85ef00c43e442a98b7652cc4f8424386b6283a0e8c1a70ae1049610b8125000a090c01f84ab2dea14640e888388487016c57f4217814602942cd41b18d220802027c4970966016c0d84031806239dc10b8f6b009e15947b2930910aa22ac7198f3280630bdc242846d081611040188a590486379422c8e7c8487115c2368a59042e013c2b28f7d1ef24c2442a88ab1c663ce2018c48505ee11040278565055200c47418f8714a20aac75a40318062090a154c2171d223e2c10b804f0aca3e7c984885d10ae1f7442088c108e63b141548f0a888311b401f81250bb615c2205c46d0afe159c2b1840b024a15c42878d96881711b42bf8217009e158c018943d08163de452c8d8708d6122c7cf440b809e00c4a1e8e8b110620a441a840b1c2100c6018803b1bc90bde2208e3d1c46110410b8e530076013c1218e4708da296417b8e408487090c41e9626890b11b42208217009e122425184971ca638f4723824325f220a49898e2288db3d7c02782171f2e11b475d8f91007a13c469083371e8511b622082ab1c951106220804f042e3e5c7c88f5f006e1212220c04f08da171c279803709225f542208f8714b20bdc7bc44f3809e3d94278885d0f6639dc9be8f32890b1244bea446d842e3dac10b846d1efa013c2e6844114b23e2a236c03705ee013a235d43d1f0d1106246942f08d9085e156821685ef115c2204217842e0abc17b80c51c950bde10b82f7018a3d0a17bc217009e0bdcbf087d510aa13c40628f9085ef031475d4217855a0b8c03082171d763a9409882891bd5085e10b8131050a0a1c6fb4217850a3cb20d8c839304616141e1404f842e3b247d58f9b009e06c47c78f71042e3b241558e59092212cc2358569092e36020d8c46b042e3b247b885c905ee06c2235c46b1c3a11747b8446b809e085c7648f9b0887016c71c404f9f02013c22b8f70809f085c764804f1c3a110c41a88291ee211ac72c840d806e1032221c0410ad2159c2218047011111ae10b97d2809f085c76481b10ad2159c0278443106a20a40158f71081b172464b440b8ad2159c02784590885090e245846a842f3dc47a980f51f4a34343ea885509e505f616b937a825303bc1a483a50b390276094817d06ee1c74049809d042e1b8c1a48a80842f05f41bb81290e3a024c04e8a050a3201a405382170a36357a10bc3810816103410b857d10f61e8c1218b3510e631ea121c381304227ea10bcdbb3042341204ec3770e3a146411580a7000a010415182ab03ce505c0d581bf090a095c28d8ceb042e02d464784610486141c4388869104a21d404e8d5f1a720cfc59a409d873602746ad45079b6652241cd8d58890b146c540417d825205f4170812882fb0ddc04994492ef205ee4e8842a8253024c1bb80a705ce07a455740a785be04a4091813106ee05ec2ac80a7055a05f44d7861b25b254ea0bec12301020b8c1bb97791bea301416c94990c6d029e053855902f604a40918131045a02041bb817d2fb62b1c016805711ba04ecbbf417d814e04a4098872a814f15640948123026202040e6837700b25f6c2d3972106ee169c14296470c0e46dc84591a72fce029c8bc417b8102187430393c8825308b404082e301ae04a42ad82d905be05ec1c2826f037606fc2d4855914c23014242863e82f7020409482df0c3a156c4f983772e6a0ab480186350ab22982094c2df025104d65a98607137904a611680d72f1a04d42ac812909a2349a094c55902f6035c16c82a3055a18ecb0580810ab60b8c0e6817d127e259c49e823514ca0a24094417dae42188c0be83991a8a2d745d487cd174d05f66a88d4f18b634cc5c8417b8102192c4ed86d505b2156c31d80d7045a0ddc2ac8dd7024205ec32c822d05c6141c0be8203037a51fc0558211154a0aca32cc0d70ab60b642ac822d05c616a460286190565192eb9e863a812b025c04c80948c7f0a244b2463b8ab2156c06b83772e6a0ab4801863701020b8c5a997790c6a60b457e4637953204ea311cbad0732355230fc5250421))) (q (ReplayFast.packedGroup 6 0x24ea086c003021a003438346bba8b232f231cc3f30d750d66144828106b10cb6309863886330cb418c46bf86ee4e9a35ed2c72c32230a35dc7591c9e549a280c5190a3635dc3048d4e83d721943d2850103e607ac08b46b980f61e8c08a46b59a5636aa357d61b07e2527a356c2a3069118666b185768a4f0acc065806088b30e140de845886a302041158351000a0dbc35682d70a4e178417085190ab2139c04e8aa08a4f26340459499056616a430c435184560b84bfb851901020eb41d386af0ab2139c35a88df0a4e0c241a887f501b60ac2357c55904560eb43579547074e505c28482e12fee146404084e70d6b03dc64a46af83c61464040822b05c2037c27383a705560b5c1c289e08d5b0b84030800502c20dba355d0b924ce4984532920c8d335454a4d43299236468c19481128d131d9c542468792ee1acc0668da28cf71b9c8dc41c78e96071a2dac4970b6918de385890688070fcc3e3436184060d82196c32d1921020e10280828163100c058460d8ffe18322f2c70b0c6d11ce2f28472805f00f4017464982625e3a2c5c2df11a10d46102835081370b8c04d4521800a274a27fc1930c91056e102815a888f06fc27f41c7838e111a26ec5d90d0d02b6056858a869f100c1a7436d82f22d8a041c1f901050d460fc852084eb276c469820785f60db20b7c28521f50536bbd828502990586156816f034e068c0b0820705c209d20b0c16102de069c156834902de069c00284dd0c8a19344f782ad065e0d440f68b9689bb05bc04084dd054e0b9c287805e89bb05bc0d382ad065e0d44040806905ce0d24a7e8519097e33046538af5197632fc3b295e4897f0a14b234351855a05bc0d3801b030a463c94288cf250105be04682e3055a2af40b78275865e0d2464a416f811a0b64a2482df05c60ab455e862b06a2016413a826d2e7a1da43b8832f09ba12fc2b18a89014e034e0b7888901a519ce1138e2c8cdf26f45d089448cd70b6cab5466185c623ba32ecbf72ead19661f193fc8caf542c1734655ae9a278a329c07d15ad0c0656597c685e71d64aa242bd837a0bec968429d853a2ecc3038ba2853b0b8414e8bb117260af45da977925e50af614e8b9306020ddc4848a60853b0b8c5698b93044a145c5da97791d5e208c3d28ba305e62ebc26782db17460b8c0468eef2c1618245da876f053a1cd49c2850d05790a76171808d0539034e0698cb2842f048c10b96f489c31384325d3150565191e23a84e68c7725e4a914637853e0f6230dc225081e208c3d2937510e630ea306cad5210e00cc87b45299b4a0756ace8d54830f19cc337867114f6570a0c1ce67084e34ec0c18166827b1b54294409b8ce619c4b2d40318d3a00dc2108327027a026c4418853089622ec41481d50eaa061c3fd8031160917b62e095448bb7582c2f384c48b6b190431384708b4f0b8c99f4563a33a0a14932453596ee281223bc68f0b69016e02d8562880313942738477098d0c2e124878e811701040454105ae96020408280050a6a2edc082974b0102001439288d2820b153415681050102001439286530c8e176c4a58401061504162d38105055a227a082c1050bb71c8c9f445c784520b7460445a78b3a0ab41a4832f03d9167600287248b371cdc39f87472a520c82196c32d065603d21a2cee3068a1e3a260c03d098100e601d80392bb916264528a3909025dc4a57816686af048c1ab458585b62baa2b2cb2b165a2c9c588873115bd14d64ed8e431321149e1848d3f0619101e20d877a86230d24077840706ba0c42289c335066e03d224ec2871fad11be3ba8de0849f23dc1274459870a06fc25e444396e218d45ba424f96360e04584406fa0f6451c248915a809f602c993401ba256006c899824f1f9e0ab424e401b809e3f3c00d9073050e144a027c01b20e60aac293401b80de3f3c22190f3092244c429a8457225a013c89780990c22387c23784a700ca006a037d13100de44bc29a845914b244b229ac49108861592037c491088644a430890f301ea0cbc0374443806e110c29a4565a1e644ac19790508a4f263400d4443a262117422b8fcf088644b228ac83f1e4d144e15590f2893b0a1c8794431859a5d8a127d12b055e41cc153910b012e0ab487980350b8a44a42898489049e10f4218905110520f9c24e92f504d644ba127c2ad08ae44b489881310036093c04645138a2a020428985190a4d1456a2491308a271a3c898424fa84e5f9c96e960b0bda020463082d700be144c29386570caa093c28a877a8a6b0ab415582a3226644a4839910b0b92355a293c4e7226113de12e88d50e5e0d62225c69d064e4e4a21dc7670eb229c2214d3892e2d0c160b6821f00f210ea13cc64f1c2506d60da8609182106d60da8c9d184106d61708c1118020b8c570827905b62f3403d81b484f32f6c61141dda4f204c408941d180ee5912014c29b0051053613f9172820b15345f6410389ce33bc27240638946018c28b883880c70abc15585d5271a018c34586db099e09e437582e112560e5c0e8837703ba128c3b78005304e131c082851b076a05349a284f706b6150c35285271236040a0a6c105040a24ac2af80db004e05341ad83050a4e5cb20e8c27906ee0b8415582a50d160abc16d81dd0946018c3b782e3000a1a0438889270e02323c0e8857f0896) (q (ReplayFast.packedGroup 6 0x8b40e4964b00a230b2116cd7d00a237420efc08105c62b8a03fc2df03be01fc26896e683bf13440ef807f0c0e36920efc07f008e020426896b103be08b41cc8b4d07e21972116c4d11152198c30382d918dd077e03f84d10c6a077c26686071b0d077e03f822d00fe250c40d9379073213440ef86071b21077e03f81df008e134409886071e460b6463789ed288233f414083a5205108b626880810c0e2e9a0efc07f09a20b8c0aec60717b101fe26882e31aea011c04096b105c6011c2688c271b9e02045de83992c362074457881b101a208c3e2881f0f6e042c0ef8dcb1b4201fc03e8d851b8e099468886cd074a4c6451e8d3c80ff13441718b6b1b99011e116813101ae2a64a9d81bf04a612240238061000613846b54047814e094c244813101ae376c116837f008e54ec16f81cd0626042c2ad801b1cf21c0452e83e10b1205744a487ab03ba01fa1f0c131014e297400d81cd09a20b8c03e85292e4a18d42fe927328464a1a087c113127e256c4b3818d021d094e2ac82530cbe0b7c26882e30ab634dc6ea80a72b3a0f82129c7070a4e035c09880531cf20734189810b014e12840018252894340a485c84c924c1094eb88825309411c1e0988061055a285a293c70101ae2a641168131136216d429388c5014e268a250d0c7122e1282129c0010f321f6c12991971fca132626480008a4f000c293470180c24f6a26fc4df0821043e248810f2099137e1388397074a03bc26f94068dcb0b8c9fe8cb30c0e329a370cbad16922e44b258ba68a23144407744d781020b7c5cf4411800a1042268c4d109ae349a36dc08127911b5e159801727c91b2634692648d8b4184519903c8d6f3f5c144801a8d2743041448fc28b971a4c90942538b96094a0b7c16f00351a4e14490128d1b0a2481e4677ae465c7c13f90008cdf0d6c20c841b19f1174e2e991a70cde4aec030828524dd19be95e91470ba6469c46087d9113a4ae4719928c8ba70aac15690d525764a348a392bd0c424ae2214c69b085100c604b8ccf052d002e01580611f2a00248ad92cf0ba60a04900810d24b20c9c00580308cdb56746d2447b84d20bf423d465189223352327c6c51701193646f82b109da072a125cb01028e092c19c911a8c8b00bc129463fae92253a221c443053913a6274863f01ea0cdc7e4463f866a0ce47f844e980a613a419d8fe48c2f382c82f45dba3ce4274900910523fe188490145ad802e003c0444589a4da04ac4cc4583a182076c93245819a160e046b3454b8b962842283c003077d00e601c90f68027087c00940d181a20eda176c0ef06220bf417685068a63160c28444f389e6213225fca1b26b2379a11bc0e92a21077e37a875b044206bc1f886bd30f6535411b81de802703a400944118e4a24c2203cc39196d0dae37684068197316cace8c6e80c3018417080ca81f30d6c67c40cb897e0dac0b080cb0d1e0b6c156960b01f206e401682ad0c9e27c428b86c886d7032c0b084bf0c9e1a3c15684112e5a0dacb2788a08823058407c8411097f12fc0304509883208f225fc68f0ca2193c58782a7055a032c25f808d0abe56640dc836b85c20daa25fcb0f292e03e2217c96512be01c44d88339083e01ec52f410185362b0a07cc68f0ca2040434680f900060e8c32780cb05c2069416d8431085e0dacb968a0f0a620e12218c5190abd0dae22a8a970059040607c800307460b6c1b589e081f31a3417080cb0c9e03e415689e100ca06e401689f081f30b8407c851b076d03e615689e10ce21914326800512de19440808c610a5a03e21fbc20529590dae136805d0bb50d9631f926c8363139c55c81b0868b117430b43098832046a16ac4c50936131a04dc09b06a909d614d88ea846f054c9aa8a6282f7354c1f88c1a815b597c08c4085810a254a016ceef02f600b4a4b80ac82f73bbc020808900aa00b404681a30562022ca4b927909da058411c808502f60b9c41b94fd0cee1d1c2db89c5293608da0bdcee5005a3bbc04681a300820ac4045949724f213b40b08239010a05ec4e8949b04ea19c433689c5046f08dc675427584723bbc016949724f20234045816113a2526c127804100d25e443498e130ea61dd468995e51386251438d8d690736371211cc085023e00b4777808d229e25145d582392fee115c86e8351159908e6bfb8dad06a213aa096c041011a068c4c49790810b0aac0428eee823f2ddc777408596ee015e4c687a6805b3bbc35b9279097e3bbc08f86b700ae270c1849279025a0204045802d05be080c09d89311dca02144a2423797ae4d72056c4bf24f1015e77786b7015a145c16f8056823f058477740ad9dde5fa409185b7046d015e77781611dde048c02b8309025a49e4040850b0a9608e413a935d0b020b5451c83f709020d1408f836b015909d604097788473152c11c80811dde09d414e86b7073e49e213ac54b0a163bbc9ae858105aa0fdc23f84811dca16a42d080ad0dce16241b2977c846f0b7c777816100ae0c2493c87a7010257fc21897e905b252642d485ad13765de202bc309010249e4777808b008214242a697db168a015c39b82370a9e09d433745098a1249e2184d279061214260408d7886130204b31409b8612026c284436d86da55aa369c08105c62e74605815519651b2e0828c8e8d93247c1a446c5850a) (ReplayFast.packedGroup 6 0x43c1b5811b02560b7c15183d72a7603ca04ac133008e048407e82e309a2043c1b5811b019a0ddc03f82d902560b7c05381310216034c058836102aa269c5048a550546194441c892116de0252058c133008e048407e82e309a2043c1b5811b019a1bac04082df076a01fc0b3837501625f94c3b4155821e0b7c023837700fe0b6409984d102620d84451894c81a71bac4d8840501a6059c1b089a7026b2394504410f8256029c04082df00fe011c09a8959021e04c41b2410f808e0b7c040813505a601fc268883912b22a2409580fd014e04c417184b3046a24fc4ad83330886043c372413580fe0b7c26882e3026a01460288607124104d616c80fd05be134404082e303be29640ee9725019614a4331863521f25a92066c04705be02044ed84d116d901fe16f804709a20204171807f019a13e4286807e819b14344ed407f8a7e04cc09084d1010204d403f84cd078e0b7c2ac80fd008e02bc0664135814e23c42ac84cd091204ac07e82df008e1344098808102160a8c55a80cd12ce08d449f891b12b624f438d8e7929f503364f880cd00a502be0538131046a24fc48d8e5d0e3604d203fc559099a0b6409582df014e011c09880af00fe5f942278019039623fc2e78e0f2e6901fe03f80af814e02bc2a9407f84060b6409580a702aa50cc26880810a3e001405385d50a5604ac09880450406133416f804705c623fc0e296c3032a0b441ea839706e201fa0cac0a70aa5055609584d1010204c402284970ab2147c16c813302420b7c02385a902aa1bac1da8b1706b6179424f41558b520b6409980a7026216dcb9a8637093d04d607e804705c6181c66f40cd93e260040ca82d3019903f616f8047010204d44ed8155026a0ddc053804709a21da449785570b6e20e44b580fd0dfa04cc16c82112df10556040813505be011c4c841358ab60b7c053804704ca04d44978b890036020402382df032a1b4c0aa86030f1d0556040804705be0654369822d02aa180c26b419594fe329a09ac265026a0b7c023808105c609c40ca8bff1a3235441dc8a7f0461065616f808109a208742668135008e0b8c0ca829d036a0dcc126419584e2099409a80a702620654130906908ba4b020cac27104ca0b7c09a80470552065430386d285530b7c04084d12d620b8c5ce8b47170a15043b1939f07ce06b45cc88770df64dc4333848f1bdd098616f808109a25ac417182a9173a2d1c5c285410ec64e7c1f381ad173221d413086fb28610aa616f808109a25ac42bb8875101a065419c8155064e2fc49a48541180d065616f808109a25ac42bb88790f6e01f40ca427184ca0b7c04084d12d62087426681350e22029c02382e3194e32a44e589c7193232cc9cf887510d2180c2a08caf1c2e59dc2338271055217cc21442a9826a0b7c1328047043a1334654808109a25ac41718cb3273e21d44348ca716d2150470b81310552122c03e904c85530b7c13280470102029c6538b69026201f48344271885a18cc9c6800924e50996ace8134843b155c10e425388fe12042d084d8849b56745c68d5d1856346a118c763131508762688838826b156c02384d101020b8c09a89810c0e60020efc0a70b1104d600d855b05be029c02384d1171224bc52d8052820b029c095895e81a70d3c11840a785b204d402382ad05be018431584d1026202041719735142e5f9408289db05a6029c54486d506525ac4ae280d2820b011c156806102625cd4bf28a1705b204cc09082df054e044c08282a913e216ec18b8524826b011c156813302420b7c1538061026202044c882d9142e5cd409a97e504de044c2d589d7055104d6030810480ff26441978113083d01466dc959d1ab9011e028855700fe0184095800305660b7c09a8c8f04e2011c268813101020b8cc3b97e71ad65cb41b987032c82249c1de41358256014403f8061092e000c2a0864a80ff04d4268805100fe0b8cba584f8826b014403f808105c65d2c09a407f89be014616c807f00a2077c10e82df2b3a18143038d52843b0204023807f00a2077c16f824d09a25ac4098826513820e7c4998d7f043a094c42742658c0a2e7a126c39b07322d449fe41df83be09340288399008e020416f807f27fa181c67d8622849b077c023808109a20b7cb58805100fe04c4126866304ca0d34846837f099a1d8c2be887504fe181c9bc94411a910dfe68d81b5043a0a721a6c0810699099612681df05be014403f8047010209941a6c6070c45099604084d12d62094e331908d07821d8c2be887504fe181c9bc88691cb6510416081f1051a2364acc94891a9909360ef8377008e020426882df2d62014403f81311792319c5ad8387188e1b5410e8c53069a0bec541825506910876a8c8877115e4dc41f5824d043a1bdc2568171276e18c405b8e791d9908b63038bfe83bf0144023808109a20b7c0ef86070dc1077e03f80510ec6011c04084d105be5ac42be8881104a5a4443a93790c0e316c6aa8663211a26fc266850d1a92352ca2082812a5d014603f804709a20204171805105be5ac415c822d0afa21e43db825303be56746c2850d1ad9094e03f82e305be011c04084d12d620ddc30e834305d20bec5fc82b90afa4ff443a8d7d1816348c4069322845b02041718da918322ea46a883992c95014616f82e300fe011c0408b5303be))))) (q (q (q (ReplayFast.packedGroup 6 0x4e2c001906108ba002c21e8281039a4804079810d07b1002e069803b0ba6418422e80030046043c0058258821f034c9ae848900764a8417092cf0ba64e2c001800f1b7e456c55b876f06720efc0c2889a8077008c2e98491006e1a041518d83222248cc09c9218804743a401d908b00464394467907a820b4cac03787d90b32395201dc10520f6000408790cb2182174c2e18023065600ea087d6510217380c0164105854642a486590e900c2439c30982450ba6170c21087f32162043484e90e520f6177c34d93891c6500eea0e90e4804741ec09381051f860634860810f0ba643a408586e3030a3f0c0c690c1024e000c1dd834b0076218c40088312ca2008a082c105073e042a093c10b024e0e7c860412796ee049a085c10b16ee042c86082852116022c13f909c8217042c093d0e921163f0c2e9907b00fa1ca2085cfc321d2042cb28907b0ba6112c087d0b10502043484e410b9f8643040c6907a820b2ddc8604095817e4e82009c2df165202546d485550aa230646c493a705ae02fc1bb8c71020a155460c821900ee004c3d087b7292a03e204acd9f012a153c60c40f98a16366204acda705be2ca410c80f902163304bfa97fb17520b5c67f8c7107fa05ac12e953d01d20252085c97b020b14645d440ff86c223b40b340f9835e367c07c81d3039e014a07cc23b0ef203e407f81ab035a34bc3869599274e0a9415181c70bf503e611d8779274e0b5c29d8da907e60fac6608d2f2b32162c00197f9054a03e42d940ff85be2ca410c850b0a3236645d4816d08da0b5c638409181223692047c0fd2d8100564de8519137a5e0407f897106ee020407e82b5020a19f4087810b04d20b1cb3c8081011e264c273801518960aca087c1050cfa26f4bc080ff12e20ddc04080fd05560a8c41b82ad021e26e4273828926ad043e12b9679056a023c134849504ce09544b884750df24f7c23d4105971e26f4bc0817906ee03fc9e7808101fa13944c982a311d607240938659025503fe07f898d0116058446b40ffaf0226f404080fd06ee526c232874701fe0414087810702061312087c4e50e5503fe46f804101fe20da07ec10f073604146d1813105c601a408780fd0af221ec3d1887305b631ca098c105021e5e044de817906ee4f3c09889b90aae0e6c6d180d71b5504c608789bd2f0205e41bb93cf024e04146ef82e301fa02fc9ef8b97137a5e04b5f812b12d20bec7b1412b873634c2093c39b1835043e4de851905c62c446a78227021e377c2be887b0f465e044de8b97024e132c4dc812b17fe238c0348119024303a4090412b851232f2093cd4905c62c44113857d2bca21d413e937902475104090c2db18b504766309620821f0ddc5cb810f0691046e06982b2821f26f4bc08b972cf205e4069837704ae0a8c0a288eb13a2384ca4d808b279e1154346410b906e5cd2082c519137903f61cd8b2a81b357946ca40d782f652d460d40d58a5a157a069c06102c20ab43478992819f142c6cd40a785be354204ac807088102466a78b271b4632fcb798d9680df1c6c2a5400784ee4012000c0470ba6034c22e806f000234d403480cf05be0b8c08582872e36422c8db95b32fca10342648a9500fe46b441481cd000e024404c91790bba20d48d884450c4e06e42538487021d01be023800101a601a403089928003011c06980cf055a0a8c08585d3271603540008a1b219601fc90c4001808e034c067806905460ab42e980d505b20b7c04082e30002029c04a849100de2adc5e58b4917fe30645ca8663031622a2053c0471bad025602380d300d2033c15682df291601a414086930bc6000c0868bf28003011c2e9938b01aa4e1c2198833105a1e6c44980a7000202548544001808e042c03f800103b6444206ac45d0ba5033e0698069008e0b6415584e3008e0aac069806913c20b8c06b80d905be0abc02382ab01fa467406980692bc6043c00282d9019e03540828127023a134c1c2410f86e623d44978aae820b011c522867517ad03f614380d3808e174c06980fd008e020409195ff157a0b6408282ad011617dcbbe41058246122402389af0f4e01649b682472b3d03f606980470102042c09195ff157a0b6416f80fd0f4e526469a97e52ad616a40b7802d269e20cc3cd810505a622d4c21905105422432082d34f10661e6c023810b2182160c00040fd810257fc55e812305be011c08582ad01162b1c02082a3271600b407e90c100fe484a07ec0810db604f44de40d3808e034c7f6906301fa0cdc81e40fd81fa011c082935701a6398c7f64105808e03f47e180d31fda174408582a7202640f404b84fb1fad03f6157804701a63fb48309063207a1b142e88337007a4cac3ec889d2e5e417a069c2ab008e418c2e6810b1f860a8c15680370d8a404c830935729f50336a8680b1a33a46dc8bc91b9015f1c6c19640a7808e042c87395b124610256309933721d101fe01b95f280e3582c3d34051ae422482023c2e309a2029c16f812b00fe043c1bb8095107212d402389b100a1011e04a807f09a2033441c84b50a1a11cc08782df008e0ddc09580a7015e248420f80710672041204ac10f01fa0b8c268836b00fe0b64099812102560b7c05380470262046c04a80b10406034c2a98ac51ad6079c1ef40d3812a02c41018133008e048407e82e309a2) (q (ReplayFast.packedGroup 6 0xc5405ec41703e652f2040c51b0101023e07e959c8103089420480fd082e207c3db866d0a322eb403b9495019d0136113821f1a9e14645c8404b81a611bc2858d8e802700040bd8d9f010236a437a80131b421d645948227009a012c6c4855f011e354405e979f29ee364c23084c318e203a4a92848d0ba502f611780131b42089c0f881ab29fe5492047c17b002636845948227010236a402593691102209443d87a30abe10249fe959d067e0fbc1bb8d2f198202f40f89525023202dc03486b11532583c177808e817b0204009817b009636a46c48b291b42367c1138409009a1bd43ac979f29ee195c6c9404b802636840408559009635441c193fc809702046d48b29009a12242ac8c1902f6367c0d780131b42089c5378a7326d221d443d888110d21e8c16b970118e2174c1ff80e905ee045c08c804b028602e405e945d06f101360098da11652089c0bd8d9f010236a437a875914de29cc27384e526d212242ac84a710ea21ec4408c1926f221a43d18825035e199ca309701258e23646a882d718e20ffc07482bf05ee045c08c82c3009a050c05c80bd0cca2ff2040c0130aae0204053c04709cd02062ab8d890ab630640098da101022ca405f85d300460abc15582a511fa59ec0664081814e02045d484090ece4ff4ace81ef07c60ddcb078cc11a5e1b2cb4e401382aa145c6d380131aa214645d4808f01f20884757935f103d004e28b817b002505fe10d987b0d7a0fc424794d482f714dc0bd85411b5105ee0bd8d5102aa36842a18c1905ae31c407495270a7e36220bdc40916f215042a1838282ab0004594414592460f7209ecb6714ad04ce5d3839f1b4504c60988133092202dc12d82b3051a0b1c63c813d008e2ccc07482bf0fee1e9408c8227043e36e428c829c827b1244b8c8d888267124401b81332e3227442068709143a20b42c886110c260c4c449860b2076402c31e86e30c82061cbf3871105c211bcbff839082673184348868b12361c2450b86110c2640ec8058643262a0b1c1b19344826312442df845d1cd6267c414882d106a224c14391772fce466479384a70c8204c2093c491024e39ac4168893050e46742df84970263057c8cd4127892200dc05b82b32fce246c38486112076125c81e4111b04a246a085c2d70cdd031600080c4813b22dc115809d037a0a542eb9416813b04440858489021e034c08f809d024e5df204ec131021e042c244811f0ce2198417188df116e0274348832127ea04cc2eb8e3908ed04ce45b867102161224115805b052a143c223413182161224171811101a62634936977d09da609c02c869105b61212088c661022222dc11582e313bd044645b809d05c6044416d836d293216ac46f830e822322dc04e82e3022205e446f869882230b844ce410b8216027433082e10ab22a02085c559021622dc170809d021e001445389b702221634020832e822322dc45381bf033a043c08f86710456016c04884e082170b8404e810f055635ba07dc58107120e6c676409d86920246020808900aa22dc0d182e30562380c15182e101160274a3785a10b46002c33082e311be22dc08780d300d203eca4d962127ea323c2cd817f09960b8c04880fd1452182458d8d770216359a048c0b101220c7455692690d0e14ca048c609012214a44f8966c81f70b8c46f810f133a0c3418c80b18f1e182420f409d916e146c12b88b7068601040d182e30562380c46f82db05560a8c045809d13fa4fa40588cb500161a44345846909b502c617188df116e0b840d1810f01a601a439b874713a20cf4a0b95990862132c171850f016202d617180fd049e344c08882190d1257942c08e2d07360e240748c468163006c05a80fb0262032c06b8565016203a46748a911a9d035e6a980d71b4504c668381db155903ee07d86090b72567461440b58a52341c556860903b630c204ec257116e0b8c16d82ab05460b840d1808b0082043c00280d3293623ac05a870f191e04c43268559039a043c0698093013a2484355860912ea3752098c00501a60c6c23c811e8257034c2659384824f00fc2d3411f9072002a087c2e329e102c63b084af0d8603a46354085801613e2038c3a32cc500ee11281f480170b6c038803b010a002c058816f0b2a3332058c085093a01c2042c07104f60a14058810f066a0a4c042410fa3ce165493240858ba601c405b80848163174c03880b7001627840dc960b066a0216042950c807700ec2e940718162008c0058071233a43ec2e981392371042e34495e48163002c05885d31dce0a4cb1940b180160a9406986810ba659ec05840718016034c03891b680170aac00540718ba6094406991b700e24a0c6ec803b01a61654a43407181a60a148db403b804600ec00582db01a6264c4f09487093a582c248811f20a20cd40dc403b9b6200ec00582db00e200b201dc00b01a6008c01d85d31dfa0a14bbe403b8016008c06986810ba600dc01d91b7231e1c242c8867b0c1500ee3f1905080171a04011800b0076043c2e980370922042c15181270ba5042e171810a824f1c242c88613242648cc373860a821f008c01d800b05b61a0415185d30b9619dc01b84910c26582c01687088077002c0699283172a002c0699283011609fc900400b85c224ac01180d300760a8c918809725421cd44cb82e10ba6) (ReplayFast.packedGroup 6 0x18c3c783bf076e18240654035a07e3f9481e80011f760acc01a8a632076058c4948af709962b12010c0e9004221cc08c8227043e14045b4402181d21e740109379057e0a34159806303da329a01dd03f056a0b1c805939b05b6000457d82d7022a00ec65940c79fca181c02990410e5240da060c69d208102f6163836305ce0e8420c841b0e76179c07f408f827218841e740738a9a156c17180730aae5652039c08f0ed6034c03984a302561cd41e1802c80e70aac05e85410692156c060978305c61dac06982e10556002c0318ab9023e3d5c06883a30a12247c17684bb00e502f62a082e305c2002c031808f0ab602dc05e80cd071a171c1ca8d77018e2c6a066c78f0736033205ec2e305c2002c031808f05b6156c05b80bd0f1e0334ace8761068103362e38cb1018e2bca05ec2e305c2002c031808f05b6156c05b80bd019a182458d40cd85c602dc2ad808f0016018c17082db017a171c06386091aed031e03d8618817b567405e8bcf15ca30a403d865a817b567416e83ed081e208c3e2936103c206bc59c408f8ab60b8c04a95950bae023a04ac4a30015023e069876b05b6156c171800b0096018c251826d1eae2ae41708209144e0342039c5d50a4101b61a2924908b6406a025c2e10002012c036800b09aa14642678d4916222e4403b80eb009a04643ce9379011e1e7c9b888691092351c3ba868b00e6355416d8c5b28261e4c6a6828d12fe34643c5853d17fd023e000804b1622002c03684cf1a9203ac0268519172201dc08c879d26f20234104825b024501ce0698541144e35349da8d1880db0b84039804b00022c446a7806d172223ec047407380e60b8428d80fc80e7012c00580d3000201cc1708b111a9e013405e8b9102860eac1d18ddf194e02546aa876b144e15742a482db0d1634646a38d4d18b606dc37d80e929ee27ac230848d016e123c4b088a71362002476a83351539025603982e1009602f45c881430746329c1d58d5300022c440268d4f0d662c7404a40bd809601cc1708001162201346a7808f80ee156c6aa875928ce00040908b1080e70b840258d4f17fe01b403987a310f6146c6ef947880e701b428d808f00962ffc0008d4f1a92171c0398ddf00962ffc16d8c5b28f202f443a40958a1e352a047c04b17fe00046a78b110016132c6a380bf024205ca039c001162201cc005406d8002012c2e38bff1622002c5c8807700da01ce65e93751a8e132c6a4406d80962e445ff8d4f00022c443d087a30f6e21eca8c95ed1aaa354c4b68523194d012e0008409011e012c1bb80730196031c0368b27174e305c03b818b0f462084207841707da377c1d28cbe80db102400080730196031c02583770016135426780f90a9a01b404a87a31042103c75789f1074a033204ac001012a1f0c9ba8c12812b025465e40f98016133c26a8409000201cc06580c700960ddc56f8b1f164203e408b8b2b1d5e208c428853b164a504c2c2411795a20ddc36a83a515ea0fb420788230f8a1a2c2b68423161903e626a8b1f15be2cb40bf85371649032e28c808f00e6305c0008b2700960eac2048ddf00160e8c65f83ed1b460ddc4b188230196132c07c40cb80022c9c3828d8680e701cc28c808f0096032c2ad8da4819714641d58da306ee000459382251d5e207445783a3197e0fbc35996970a863672039c08f0a9e00045938ba700ee012c1bb855b1b4a032cc39406d800201ac6c08a9f1b19012e04784090016000403986e30ec203f40368143022e133c0258ad116420884757858510364de440f87b70002510409f825b292a5884591404b8016133c025876108121b8c07e82251d5e0b6caa78315174a04fc5ae404b88121b8c07e82251d5e207c3db84cf01d62e9403b94950095045e0008b27174e0c54065c0e9022d01b620480730dc603f43b0806d011e002c000817b293652ac065825b05d20894757881b26f220340c68c17032a3644a208116832b089400586710996361c05f85f103e21abc6d2876b0ada080469686f107c60f2a0c5d3750315063626a84cf030d062e0058c171b2232f42658d8682f7102403986e301fa023c00080c71d5e208c3d28155164e2e9c03b8873022d05562bf800a827f206c05ed3791445025604a8077174901ce047800100e62cac28b8b2680e7023c1128073028604fc5d3855b073201dc6d298730eb602f209fc0730286002c26785550a2e033620480fd02f501ce112806d011e10240058073027e03f46d18c1b09aa133c066817b0d161e8c2b688211a620f8c207413f80da10aa039c51b00e501b604780010daa0554065806d00e701cc6d140cb964e01ce0878a4880db1d840aa814308121b5407e86df0d82023c005822501963abc25384cb099e207c4118d8714ce29ac6cb8c1710c21e9405f8cbd0be201cc03681f301ca006c0f58503027e1e04447414382f2050a065c4090daa03f41128eaf0ec20554047800b030e13540658d90830f146408f415582aa002a0bdc001165636ac9f38a9f1b29055636a86df0afe147a0a1c09d279d023e204808f0ede1b54ace83770ddd02060408b2c822f0b6c63740f9844a102407e841710464d4428c80f91b2a3c6c6c840f9844a102407e84170197206c9bc86c305b6102407e8a230195033660d8d8b012a3652040c225081202045d6862300ee))) (q (ReplayFast.packedGroup 6 0x29644d540c381fe02141b98a5b050656742bb8a590186170472e8b68844b0ee46f3899a840301842ce41ed8a6a5cb20f2c0d3193d06860d0919683c7069414a41dd80c21752026c2250099075e00581a28383034cbef41bb83f60d82004c061001106c606993848283034c23741378a0e247a083c2ef09fd026e04d849881eb075c05e4049848a012203cc079108d036e2e9845d26ad01be36785bd06725c62036c51b0016050406d85190ab2047c0f1822b00da09a41a38201026e0e8c083838500e6000c18982e106ee07340c284b7054a0704062938d005e1a047f7972d071e077430981250c1e01bc07a4141914e06ec28c80c500da000c54c95470456505c2ac811f0ce20e8c15982db27ca29040a08c65036216c434884b883bb3754ace8a3080db15640364047808e069c48d406d833e01b428c811f03ba079425d800a83bb069c54c9547045607742d1861f008e092c0f641dd85a2146408f88a71cce551cbf5804711e6077454c822b03da092c1e981b085a3002c1159547153216c430f806d0a32047c1708377018a12cc023824b050626da125c1d904961174010406d85c20edc28c811f0ce20b84062822b02f20b44453954707ee131c2d886270c3e011c495806d127a246c49f87f304690b4611582690a320b84005807306ee073c06281f71cba101a13fc063001509c63488566839f018c02340ff839e03fa114c77303a503fe11480ff04fd03160b08061055a03144c941c5838a06a20b3c27102cd024604890a2859f4d0c0f889ea857f0c440b342bba6f6082202bc04100ad0ade1ff80e905ed0ac65d682af80ee058a07fc22501fd00e61d082d704d900be260802f0071011e02588f280030004023402580020092056c001015900d600080348103000404042a98002194a150c00106010a560008530836300040d8429380021422141c001085d09fe00085c684fb0004b2d427780021592081c0010205009e0008a8a800b00140134271800213c2061c001018509a600085e084cb001417f426180022ae2127c0010f85093600286f8848f0004726423d8002222a11dc00111bd08e6000856a8463000415d410980020422116c00111f50886000833084270014109421d8002251a10dc001059d086600084a884230004b7a4201800a16ba0fac001049d07be002836e83d70004573406b800201aa0f3c00127cd078600283cc83bf00144fc41dd800a1b620e9c005126d073e00082dc838f00142cb41c3800a070a0e2c00509f906e600095948193000406441b780022b220d7c0011ead06ae00284aa81c3000407041a380020b9a0cec00109c90656000823c831b000456b418b80022bca0bfc00115e905ee0008af882e70004578416980022c420b1c0011659057e0008ad082870004581413f80022c8209dc00115d504e60008b26826b000459b413180022c62096c001165d04ae0008b30824f000459a412380022bea090c0011655045e0008aee81ff000457240f980022b7a06cc001167503360008b068197000459e40c780022bb2060c001159d02f60008b1281330a048f44091ab4242fa046c2890041022e0b496110e7e283a003c08b206a001c7f8408b850618fa020c041010b00040464055ac4204ec28f4041810a010412c85a30002237c045805514060c340d382e12fee026202ac041010a09642d1808900aa000446f81a70116024441b87470b6e526c186809986323252042c1a7012202640008e03010a495428c80bd0472004c3ae80c1002600040348bd90c0a036459540c18002069c09640bd810a068c00080410112069c27284e7131206740d1805b08ea11c2042c5190132010404480550002380c0d3808b000a0a8c17380ad04ae12c4272870f010a00b4bc040998082022402a81a70116000404897f70b6e20da023c0050b5216c42298ab30c8e131a012c3db0801008681b80211fca02f47dd8037055a0a8c81f900b092200946c14021817a3eec1288a1700c240fc248903d00425cb401b85c3008e03043408685004a181c8058433058e20a4419882d05ce4be43cd8893083219bc1b090190b6a0c94191903b013238ac97882630e665f42060c061024e04c205ec2ab00423f94820833b00a502b61518a4c804b16fc30982450c0e17d401280bd206d009606080b70c560a3415990190c0e16fc04b80b70c26009408690371ff204d401b840d264210f403f88290de6086497a82972b0e0adc05683ca804b181c2df80970c2640a413f9037092200dc012840d264210f43f88829101e4bd49919586817b10849ee840c804b12442df86070d06103403f88d50fc9008681e8fe5142e5cb40638021004a0ad4163900b00c240fc2e29037007a3ca454987db207620c40888434804b018481f8fe50b8a40f400083632c1600947dd942d0fae224c0af903b006a1a443458201017a122448d8a1c817b0184159803b92522b1201ac061017a0aca012d60b00c240fc000802500760b9c20d83a1006a283a01dd03d2c1600941b18061207e1a443458201006b40dc50e8489091627a481d4025804a40e2010c0c7142e01847f2972d143200ecb059039004200940094021ae5a3f9450c8a1700c2031c01d8363207a00041708021186e2ba430d84cf2b3a30f2010cfe505c240f434586910402018413d85c5143200040108af3006a) (q (ReplayFast.packedGroup 6 0x5dc0e181df0b5216845fd8430813b002c001809d04b2007c17085070b4212dc73f8346813b002c00f84b3000612dc00788f3304e2afc03683470a5e39fc34884310b5216c42d240998bd6526200fc01f01a6190401f82b2803f0274001801f05b60264241800f002e35ea04cc5a90b4222fa00fc2e1013a000c00f800f0906061c20283be803f02740018187013e094c320803f01a61a0412c859f0b42168c2418017003e0b84acc81e5077e0ed418786d506ea114454c80f30042246c04c8281237e42544cf91e2813f027c2d085ad0905027600e820918c20b6c04e811f0d3e012a04ec26f0fd209b2045c2db141e31f4136401d807e034c03485ad00822ddc045809d03525df49368be9304e00742488939009613743488414813b022c5bb810f023e0214020800b05b61a44338803f01a611dcb05836d2ad652641b485a902b602741429088813b12dc1e2408b96ee1984087809d00820494684808b017a2a040a493fd015d0526c218372824b1984087811b05c202f208dd59d1b7618246c340af873636ea04ac0bd02560254074885e812b36ec257812a8087046c01fc043007e16b4057809501c102be021809d810a01b404e4073867a0e8419040639aaa36943b38080808702bc021800b00c604940aa851f05c20ef40c08095023e01cc0a48abe80e7055404a800b00c6010c0578073023e034c2ea851f077a1b7c55f855f0892071c138412585c2141a021c0af00da025403980430016067c0d28e01086211f42f74043824a02bc0218003012a00bc069938d00da06e40e783a307620c4c17080730d0206d410886450faa1f5c97a889304f6085c22a83c1041a1d342b48ffe842f182434b83c1041a1d342fc92dd1ffd0836152820c84233fac7f3861109161c243048aa6836b034c2b48fee824b0a1c04a80af00da06e40e780430746000c17080d30ad23fbc09289c92e620a9405e81b52e3a0fc41f182f8839f02bc04a80430746000c03681b90ad25cb2021c00b094602bc0d2819f04220864021800b00c60b8403981cf0342182418e421180da02ba0d0c1a102b30a1c01040af84fe02bc17080fd015e0aac1048c61050a468a057c20918c20aac152802f000e034c340832f02b208448ca95e1231245d4057918684231a041089275020a4982108c45d2a1905669399193130e5432094ca290251009eace8026825f04148d140a98152038206fc1a3058e037c1594091810a001a01bc1db0f621e642778158803b007410e80bb0422085c85190bf0c2a420c12080370b861084862926d025e10cc8288709056a20a432785f506261a040d192f525f21f4c042823304d6024434a836d0782129c11c421d81760a9c841821124da42e454790508423420c24b821100961a4414380070b5a609c20a421782c2193a108c57f014d05be265800700b606a40b780650422012c335421181a61a0401b821128a224e20b7c1a900b605bc01bc03713cd05be0b781a88423115c93b416f81a61a0426e945102dd016e25180070422001ca24821d0936085c003803f0c92175c0ce805b26021ce497d81a2843b029c10bc0070a3202120d4d271000e06a42e99449003646240c288cf24e9084604e821683530104003416fa3b609ec8c64007800e03148194007800e06a415580079fc6006c315902b042229740b79615000d084600d82111fc640ac81a96150e52122c8179031304a044a108c209048e40c20d4c2a320123ee481580370b9218ac52e8cf7105a389c010416f8c5629740b7902b0c0e2f7c828416f8c5629747dc902b02de3f8c01b802103524c9481a41a991321f74995903482df40ac01b85c90546402430993270e12224497a8297056a582c089408ba74e087404587731259022e005808b046605e41a881a9008216b4108802302de158c0ed84ea81174e9c042851f2c42174c06289930d921adc5f3822b0546008c2c385ca80ab4e9c3b6978726c60b5c0fd80c30a3e0154b05808a845726341558992843b0b8405340bd9a8e18246af8517017903d63d0879d100e4de427b40bd817a146c07a40bd9ab602f46a38d5f0ce608740748e44843b351c3018d5c81eb0a7405e8d5b044e03d410e8d5f2ef237fa10ec0f5017a356c11380c31ac20bcc43d87a3023203a462e82db1a8e181c6ae41e385e20a620c1cca70306062e094818b03c5083e265800a84031a2c00541e383c6329a0c5c18b02522da4653800b099e32ac182850b195904a628c8ca7031601ec09441838c0e32ca094c129030632cc30183f8825332c4094821d28ce062a0f1ccb10252062c5b4954510f61e8c1398183831603a416d8c3682531d7c3ac878f018632da018d3b310ee22bc9b88875101a22043ac83fb307e4c8c0d6981f0dee205405c871f0d3a083c15b80310815039e089804a8063039c01840f780f60aa2061c41100c2249c37f86fd018624bc00183a50762156c2a68557052603bc0949407059206bc15940c384d2080411587f90ac2156c493892303c6030c28d80850ed2150437f8c8f0aae14340c180f705424d9465c8607199109a6061854d0aae029a115c5570402249c061851b0ab602142a0854d0dfe1c0c053822b00a20ee425f422b97725c62061c51b010a153410089270e0606642ad82e100e614e413c83b506ee012c2ab80c30042245c48d89a900d6) (ReplayFast.packedGroup 6 0x1a402084930352398c8c889552839005e00b802705c200fc0428179008e01b4249823b0b5a003400c801d01fa00b4265804b040e0b6c08481650789012e01f804b05b60262025c03f008e01b40428493003203f40168691001a25a416d8059003a14fc554403f8096006417080fd008e003400e8489007e034c340893f12ce256c4788e790d5a24f402781db123501b65e980470239012e023801d041e17a2022c0451fdd011e00e82e10ab200fc00680030032012c306806d0016005c038831301a61a0416d86910d1630940238303056603bc14f83d10486078421b8b7703da00ec0978fee808f002c345869105b6006402583bd001a01b400b801d099612f404080ef01a2020c0ba8046810300340018313010216b400e800b0996006402583bd011604240cd408b801a000c18981cb04760202038c15506ee00646ef801d0016132c07f804b003e035c16d80652b3a260c2be406599fa36446ce806518dd01b629f801c80cb1bd436386a280a33a0409c404b80960034001805105f6007401f80d31a861292028c00d074600640aa851f1cde31840aa801900e20032025c155001a0e841d18019007e034c00182db0566007428f86df03021564b9e8271139e0a4c31280aa808f09f4047400d803a083c006804b0016011c028801902aa00fc06982b305c20b6c4d6806506ee01b404586dd0dbe0d7c2268edc811705e413883750d5218941e884f280db00640aa878f03161d84979817b00f631fa032c00b001a055400c804705c226b49fa82db007e0144069868b0d225cd42d6823b02120c8447f83c4808f003402880470d4a0d6c197404780a2034c00e800b0baa125c2658065001a00640aa82e10116005c0239319012a147c1b682c70499011e0c580190f1e05541bb83bf25e6011c03688f88117002c00e84cb00ca0b84006835b01160256006804b0032044c0948abe8117002c006835b00a2006403480850252018a028c00d0096010400e8489007e034c3408051127e259c48d81f7054618f449e8897012e02ba028c00d001600742658019156a17a42878ada802f155c00e400d8016003404a82db007e034c00c82e1133a1dac028868b002e0aca028c76b007e034c507826d0e061b5a006c01d0016132c00c88f3007e034c170899d012a0acc348868b05b600340458017803a132c00c88f32e6a459c11d816f0d4e2b02006c01d0016025416d801911e60b844ce8155001a459c028400d84b655ac1368a17001a005c4f8832f04ca164a04ac01911e6010416d82ba80330b8400c80278ab2007200cc019012a0a8c020802700ca0074244803f01a6030c16d809f26f6012c49f893d1236259c04b80f30782561c3f580af8f32605c4ad409f85b61dbc00c8095000606ca04ac2db004e006410081c10ede00fc06981b30dd606ec159821b11da023e1a381668117019403180690225018e00e8051892e05ba00cc15501a60064028866100763fbc06180630e3607b2028c01900960104028886704110146020808a8033006402080510117000c1044051803201040aa820906ee030c04580510041022e07f81eb14ea56742bb85c10a365aca028c45d14110066061876f04021984b9a83970dd6009c286805110ce2f0c00c81dd04250146330876f04025cd41cb80510dd60c4c2888081807e3ebc0698fef003a12243408a7c80a300ec0698fef0dc6007424486810a8a1c345e183131cea5cb2021c6691a9d006622789a1156a006419083d10085011638d803b842a338a013c20f0039007e6d58d550ec2020200ec04505c200fc00e80d3003e4d742bf803b16ee000c0134045803e034c01f801d00762ddc6b5402786ee0a0a00ec0270116147401d802701160ec4170808f008a00740368d8700a201ec010408f80760b8405e83772b3a04aa045c03b004e0b8405e83770a32046a022c03b05c2315c05e402785c2011428b82e1053a00ec1bb80bd004e02f4116829d00760ddc04583bf2b3a027c66383ef018636f2045c0bd053a00ec1bb808b074a56746dd812b073a012a045c03b017a08b414e8377077a030cace8d05145a36f2028c0c307bd0116022803b077a012c0288609024d0146253803b077a012c08f80bd053a0c141ce850b1b690116170803b017a0a741bb80450282025402840459b0204b41ce8dae8077007c00e803b0412011408f82e50096022c63084a7007e034c34085f912ce24fc73492f9112216fc997408b8016007c00e803b008a047c130806b0116239c263408b803a31841044045803a00ec1708045000e146403540458a3202f41cc829c8077007c01d803f01a649b201dc289003a007c01f80d312c9007e00f803b003a00fc069820918c201140d8808b12ce24fc0888235011e256a045c045009600ec00e808b0411011601d801f003a082463081410ce200fc069876f0eee1dac34884c5005a081407e80072efa01ac45389fe8077011416d801f0ce20e5c01d80af0006010a057c0450186007c1708671028202cc1da806d015d02ce022801f0ce20704259876f0dc6007406986810ade012cc1380b3123624fc49e82350c2639742b840af81aa0e5a04fc40f10461e94ace837d299e04aa04ac0bd2b3a04ac03d8094813b01f4060404580161a4416d801f028212cc170972900da12dc04e801d007e0d1c022834f06c6)))) (q (q (ReplayFast.packedGroup 6 0x29c087857510f61e8c244804d039a036407286070169039603d811481b3029c087857510f61e8c43c883b0c0e02d400f807b0dea4dd408c80d101c607c407480e529ee0364230867d098e10e422f8601183d01360ba805f014e04a40b48013009a4ecc43a94e11092316c2ac8d4d002605a405e804308c63524a7e89251225017e094817900be01ec03b851b1721017e0bc812902d2146c02f417982f205ec5ff8607016105ee04e80a7021e089c2be887b0f46045405b811901c606fc2a38175018a02f4021817b20c20f140424179813a029c08781790a7e02f2053c1752dce029a0c1c0c50ab2010c362417f86ee07ba0bdc5d30922008a0bcc2270d7505de020898d02bd027605a860702d1017e03d809c805300a402f41758a2e04a20b8c0c520c1057e46b80fa8207106c184402d820600b20a9c5d90082400a08dc9230c52074a073c54f0ab2010a06ac32f0692020205cd51910ea20342bd932305220202057c15f0c0e039a054c1bd0289020608d851701520204303817e815302bc05480fa816718ec26340a9816602bc0548c4301861e3c302808081530204374851b010202a405980af01722f14a8c887b0f4621e43db822716aa01dca8992e703e653240c881db2896023205cc0af016602a4040876306a207a4adf8b5506ee074461940b38152089ca798080815f020405493b31102209416b81830bfe28a416b808101524ecc4408825030617fc28d82d30c0e0202018d3b310ee4dc4113803102a605c2019c6350c5a18c49d98877115e4dc443a88691092381c71286f52e02230c019814f01724edcafa869b11564be442a87d30efa3c9427a843f1d09021e05f89ea810302a4040878f0166021c0c182d701aa03a433980128103021c0c180b3010203a416b80d4810302a4043818301860204bfb80af0166089ca8887a310f64da2043c1750f1e021c054417582ea146c0574175944a02a20b7c6d1118502a60548607197d059e08194fc82cb0a840b1c3f3049d057602089f682b701941c380cc8283033c304814082ab0ad407d40cf81be369406785191759033e06781850c46037c6d286bf019f058c10f80df1b4a004c1578155019e037c2a78da4819f0abc067815b198a058c60e8c550f721e8c16b8c7501d2544a0adc013075e18146d540cf855e058c10f80df1b4a033c0094155800e0554067cd550eca28840674155830a512a06fc0df0562058c00993f101d231d416b80df0c46075206fc51b02c6004c6d58f1b1102209411394e12afe31d416b8d548017002c06f40f7801603da012c00b004900060058000806b002c01a40138016004a056c00b01590526005815c8283002c35a41038016040a09ac00b17c504c600596ae825f002c123412d80162f62095c00b09d504a600581c8824f002c3f74125801619e2091c00b0ca9047e005891c823b002c557411b80163252089c00b2d4504460058b52821f002c15c410980162fe207ec00b1a1d032600580c881f7002c0d140f380160672073c00b031903860058b8a81bb002c6a040d98016318a06ac00b187d034e0058b6081a3002c6b240cd80162efa065c00b184d031e0058d108183002c09a40b5801604c2059c00b024502c60058c0a815f002c5b840ab801633d2054c00b19ad029e0058d74814b002c69140a380162eea04fc00b16fd02660058b4e812f002c6b8409580163222047c00b01b1022e00580cc8113002c06540838016031a040c00b19bd01ce0058dc880e3002c641406d80163732032c00b1a29018e0058a4a80b3002c527404f80162e72025c00b1ad9011e0058c2c8087002c053403f801631e2013c00b1781007e0058d7c803b002c6e740178016345a008c00b1915003e74a876d074e0d52006c0c30a9a0034008800f002e00743b6837700310076062819901de0ddc06187270e0601cc00cc00b09f1005e2a6800d002e0314061800f077e1db400881991d2a0c8416b80c30776283428f400f8556153400680dd002e15040628c8f0022003c1a480190eda1074152842703f24f140cc801c80330d2406189db065e02c200bc00b001a03742a680c30556029c47e8c9500160aac1a483ad17350036005854d018a0aac152800d0aae156c0dc80e10152284c051801700325e1c0cc823d00160d2406280a7126a089200cc0170ab6155c15281b9142606bc054854d018a06646478019003b007406181ff13b61db420e83212d29007600580c50556029c4cc8c4080332a3400bc55b0aae0a942a680c305560064077801705260eec10c81810a9a030c28f40178ab6155c00b80e08033038405280a3068e038405280a30372284c06280c305260864105835d057e0ef40cc876d0791005e05180a5068d003604485570ab606e2005c00b001a00640aa801d09960b842ab802701fe007c03480171a2610ec2be81f510f61e8c9ba80fa802f01040348016803f009c16d8691003a132c0068047041200fc12d92dd141e044c378801d0aae006402382e1003e05546ef800705b6003406b80430dc201dc13b40438a1e010cace853f00c900fe0068047003a155c16d82e1099600640aa80fd03ea234c0f7807b0169005e0238062801b011c00c8155001a588463088e0801b005c023801b01a623c40068209291a039a006c01702aa0064023851f030a0034189801d0912) (q (ReplayFast.packedGroup 6 0x3b400482450c26008c24b8079084239ac41480490fa639ac41492f500ee078a03cd09721a6582c28a90d080ef184c73582f510520fa4692407380060204020806d008e4e7c43a93790022198c2fe944f29e6012c303825f05020084039807705864034076865080ef0204020848900fe174c24b9045084a3f4c0ab81510f2901ce0118fbd1f6a125c7e08f7f014220a441692f511260a641f4826280130044023866326f20b0414682c503e6012c30383770ec6031403685fd0bea0acc1288041000601fc040800900e601d40ab828b0cfe063a039c0110cc64de41608613048a0b1407894fb121e0fa437b846b0a0a2824350960b0c5e4a22031c3a90285012e02380af002201b4a79404781f6012c008804706ee01cc06183af07520204031801301fa01b402681970f6a4de440280792d1613dc0604073808e0ddc025809d002201b404780cd00e601dca4a87b90f4608da023c04b013a0044036807d011e0334039807702da011c048407d80fa0244026801280fb07a40618085011a01f40408393004e0fcc04c407d8ee600040d9973480c7030c01380a30752027cb45880926a201b49b44047a872018c0c980dd00fa011c2ad812528b208da03ec0e907fe01b40d6840b0f3a08da03cc08b00f2005a025c50d013a15cc025801280e30bec177820307ad019e16b8010807f02145d3813900ee0e64003400184ae03149d382d7054601043b9936303fa07ec114850d036616dc01f8677051e03240338000807f16dc08d401181f60274008807d007e01c40628083012a045c31a835117a218e4c1d80bf01020a241d68a8d218901c600880fb2fee004404e8519190900fe04e8071007e020c646854d1909020e00897f701f501c604e8117018605ca01fc011013a03ec01f92552f0e02041bb83b3074e313c038835117a101c604e80950ec6004403e8087017e1c840f882cf10f25bf4403831f294a143c640403f8022027407d97f71919004605280c3007e020c5b280710186145c64380110ec617b40674071814a030c01f8b65070e02cc628403f815603ec052808300ee02d404883af00e200fc06185170a1a025c3ac80792a5e31b204bc5590102025c5e740b581f6029428b80c50ee60ddc1c3839303d202049b181f901662f1c62680b9188a328c61281d2816703ec3fc80a4812f025c20940ab81a6181c5ae407181f6029428b808300e2034c5af806d211a4e7c3978879100e1fe45ab80ab167e60eca9381f306b102ae07d80a500e2034c31a851716be01b43fc908d0e5a5b1c06297b3010202ac1f48b588163269c020919e815708bc0de8385014e3fbc1ab87f4814f0aac3fa4071810601dc24480a50a2e021402185d302e218d42488a1500e1029604e800518e5020e04186070275027630286e3000a004a03ec0fb00fa0eb409a8005074e0d4401f85190aae02740404097990e0fcc5e7407d80fa025c28d808101f65e1c1a880050a3202766248c7318de31d45e5837b2cd5025e0ae809701f65fdc0028351018a5cd415582a3136a0274003801b2eb6076c5e5409d82a634040468613052e4bd44489337051237b204bc0fb046601f4ab593df070901f607d807b85d6010406a406d844e088c057403f807e181c634406597062df4a6e8b4280c7056c1cf8389013d0116022972c80bf18140f340598e9e07a4169404f87e60232002c0050a32013402c8609009e0014303812305ae4e9c04a808f2ff60ddc074806502d603d413940598c12013c04280050a9a03ec00f81230732001c1de8607028200841f883e5008e0af406e404f809a00142a68141010a008404083f30a9e04aa026c07b00fa02ba002c609000a181c025c06d012a023c074807b044e538c08c40058c0e01b416b801f2b3a28a41c093fd02220014032804704ea0f8c06e403386ee0eb4094959d025900c614d8108800b00cc002817f018a05da002c0310066007c1c680810ab20ddc285850f018a010c04288d3137a5de40eb931901b6099c17e800480670ddc01996210a1e234a019c559006214640bf804300821caa018c54f0a3d007e00f80c30251007e053812902ea043c02f804d01fe15f443c87b7013a007c04b8c071ae628fc52194e118be00cc0f9804b173201dc11f8191032e4b9c04081db029e0ddc1c3803119e2347c177829b04060512025c51b025100ce04b93f100f6353200fc0a7021e05d402680ff0afa21ec3d18129013a00cc05a8033003e029c0878175009a03fc2be887510d202c44618461013a21ec3d1887726e221e43db8063014e0164a3080a50252146c2868013009e03dc02584032a2254bc7bb808101c60ddc05582fb2d3602ca019c09d014e043c0ba804d01fe15f443d87a310ea21a409494e1017a00cc21c851b01a2181c5ff8c5b02de3522068c60701d6544c5c8403382ea013407f80a7021e15f404e94e110ea21247428607006605d46a4816718b500ce0538175009a03fc04e8607021e15f443a88491d0a02f4a70887726e204a437189250a3635245158bff145e316c0808b9108aa052c2018032817b029c30380de816b0344075851b2a22013a026c05f014e043c0ba804d01b202f402185d30aea21d443d88690f46181c05a801f012e089c03d80e5023212340f8948881b3013402f80d90c0e025a06cc0a70252036428d822081b3) (ReplayFast.packedGroup 6 0x5e9d3806704664d8c39c801d0466143c00b93df11ce07140d58025003619da00ec04105d5003e28d800b80620104001800b001e0e4c00e802d01862d2402780ce801f002c001800f019e030c4de80550279003e018800b05460104001800f274e007c4de93c9073200bc5c383e50119003e00580310546000c0078067000204cc009860503ce1eec090400f803e26f49e48399007e00bcc178b86801700c40208003000a013406180210016009c0f48517001d002e00280010a2e002a000c03100060002005c03100820134010800501860a8c001801f02aa0e041cc800b0152181c011400b8186202c032800b005d00c606a800380c2000a014c2b5005100060008080805f01c4040402d8626016200ac015010100ae189817c803b0c4c3a7401b856a0e1200bd4150101004612a808080170a6c0084009a17200ac85c920d24ce269493082970b7e572a001cb7700120074005801b001200141d9804d0042005c20d841900060b5c05383a9062601bc04d81d88037006c00b80090016106c20c802d0766145c1d4804d0c0e0b5c0088459008e3f7412e80c6805b001400440178012005c00ec0c30009005e004800b000600141d98517009a0084007c607003a0b5c0234009801e156c001800b001e002406782ab0836106415180170a2e029c3758e6527d606fc0e685590086109c459935d07d234a200bc00b0012000c189800f06a2033c155841b0832153c28f93eb0ab2150ca2a80430d8a109c649806a801f000c18980090016005c061800f07760aac16b854d0186155c01696630086582c30b82810bb5003e0018313001600241d3817d002e0aac01683130a9a155c0cc81470086003c4fa402d818615342ab80431436047200bc00b00060ddc06780170766145c1d4802d00261d5c18983f302ca2fac60b9645169100b600482a300060c4c0058017075205f41d98517019e0aac01089a7141229544e68053049e1dfc2bd9800802f004c0018017005a017c010402d80260c4c302830a802f000c005800905560c4c1d3817d0a320ddc151800d819e004c287800d029204ac05c802c8013002c0048002801b0c4c18583f30d6603e460b8c15044e2c72005c0030062002c006824b00de04342bf80ad01e500360068559008623f2006c57f11f9002e001800d00620ddc0058507003e156cace80cf07de008428b8050801700bc01880030a2e00cc00b972d0016010a019c55b019e0fbc00f40318006003401780c3003e00cc0268031004100ce00f802f01860034001831306ee27c40678021049e145cb25980100a500c63038112805f000c18983bf001b0ddc28d804880130c4c35280090019007600e83f3019500b652a80b1139a1dfc504400d80365cb4274803b05020ce487740098cde0b2c166810280072ddc0068009039a02041d780050812000c016801b005e5cc4b96804500760fd44668816805b2ddc0068081021603ba004c08116ee00341d78005075a000c16b802d001204bc4f0400993c215fc01e8009025900b61d7800500260b5c008866307420eb4001837704b64b7401a80390bce00cc02e81b90fbe0b549bc944111aa04fa00bc01b2339003600680370102000c07389e0801b020400180372e5a012c07d8377001a0e940618045019e181c0188017024e02241598367016e1ae43dc400d8102000c01b972d009603ec1bb8005077a015c08f854d0a3e0a4c0c0800d0aae1504016892080af0bec14d8189020d00de00d804b0102000c1bb80370016015c1d280c325ba468c00980cf1142010c4908635236d00de00d825b003e000c1bb81b700b60e9406192dd2346004cb48881f0fc200da02dc005006604c41c54057826e012e04083b106ee012628c8018806f006c00f83770516013412782b12c96228402840338036004c02f828a805b006c2709088804f0e3400f401b804e03bc00d40298ee606ca013c02700370204289801b02b1009e01b82d7004e012401483b1000a22840194029804e012401b82d700360944030938d062619143ec889d0052007c1bb82e911425434009822d00965a44ace825b103e2e9c1a98cfc8053006c128804d03420ef437680c30dc6007c1898377006e006c450850d0052156402181830b1e1b3a014c1952b3a5b4c821802900590126013831306b60e94024804b850e006c6f94037804e03ec33780370102006c0258335050e0c1a025c01b04a25cb201bc02700c20c4c07d866f003609449c686450fb22274017972d1fde011401d81050c0a163a013c25101a9008e07083e5004d006e02b8b770096008c128801b006e020419d814d02c2057a01ec57f008500de0b0804b01f6008c128831311ae01a45bb805703523ca43ed8085003600f40c2802304a202ec04980371409015e025801f010a0e34040851b0029012e04281a7009609ec142801b06764784042804b062601ec11d805729ce4f4a02bc08505ae0db2025c08501020eb4034804b050a06a2025c0852fee0126002950c80472ddc011401581f6001400a402380d20a1402d8056801301b4008804729e6181c07d8663013a03149cf887526f20024011986d0581008e008825d00c60482004c009054601ca004c003010209440368047273e21d4406937910f21f8400886630bea17f4a2794f30912012c303837705160b14a2082c100ea))) (q (ReplayFast.packedGroup 3 0x3c00580188027000428c800f000a033c0188041000600040f780130c0a035a007c51b000300c402080030016001c15182ab055a013400780c30002033c00a806703d2058c014975a802b0104003801f02aa0fbc004400f8082001c026805f0025000601880410006002c003804d05460aac15680c30002033c00f8155001e005485c9267241a0a5c3f58831081a498200ac04d07e2153c127400f80620104001800b000e0134000801f007e08b406180cf00261d5c118882326a24e7a005c0310082000c00581ef001e005400280272f0e02341ca8248802b5fdc013400f80620104001800b05460aac008800f002a) (q (ReplayFast.packedGroup 1 0x2c00081ef001e001400880072f0e4e9c03d802b0019001e0028041000e007c0aa800907da04aa008c0310082000c00082a30556004400b80130a9a) (ReplayFast.packedGroup 0 0x30062010415682ab0546)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38318 : (runProg 6 (evenMask 217) (s38318,get4 s38318 0) p38318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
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
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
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
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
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
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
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
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h52 h84 h86 h88 h94 h100 h106 h108 h110
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38318 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3560,(R Z6772 u40 40),(R u1 Z4 1)⟩,⟨(R u79 Z746 79),Z4462,(R Z7381 u40 40),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5139,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u52 (R u20 Z2663 20) 52),(R Z5990 u98 98),(R u52 (R u20 Z2663 20) 52),(R u52 (R u20 Z2663 20) 52)⟩⟩,⟨⟨Z172,Z3764,Z6901,Z172⟩,⟨(R u52 (R u20 Z980 20) 52),Z4604,(R (R Z7667 u40 40) u105 105),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1919,Z5497,Z1919,Z1919⟩,⟨Z2859,(R Z6138 u74 74),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z4000,(R (R Z7057 u74 74) u94 94),(R u79 Z341 79)⟩,⟨Z1267,Z4827,Z1267,Z1267⟩,⟨(R Z2212 u44 44),(R Z5615 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),Z6316,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4172,Z7218,(R u79 Z557 79)⟩,⟨(R u20 Z1399 20),Z4989,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u110 (R u108 Z2492 108) 110),(R Z5753 u100 100),(R u110 (R u108 Z2492 108) 110),(R u110 (R u108 Z2492 108) 110)⟩,⟨Z3319,(R Z6599 u122 122),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,(R Z6811 u40 40),(R u65 Z29 65)⟩,⟨(R u15 Z764 15),Z4502,(R (R Z7446 u40 40) u98 98),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5162,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6030 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3827,Z6930,(R u1 Z213 1)⟩,⟨Z1075,Z4684,(R (R Z7716 u40 40) u94 94),Z1075⟩,⟨(R u110 Z1964 110),Z5529,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u49 Z2927 49),Z6182,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z389 88),Z4042,(R (R Z7100 u40 40) u74 74),(R u88 Z389 88)⟩,⟨Z1295,(R Z4860 u100 100),Z1295,Z1295⟩,⟨Z2295,Z5659,Z2295,Z2295⟩,⟨(R Z3201 u46 46),Z6418,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z608,(R Z4332 u100 100),(R (R Z7247 u94 94) u122 122),Z608⟩,⟨Z1421,Z5011,Z1421,Z1421⟩,⟨(R u113 Z2526 113),(R Z5783 u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,(R Z6668 u105 105),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,(R (R Z6838 u94 94) u122 122),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4534,(R (R Z7581 u40 40) u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1786,Z5429,Z1786,Z1786⟩,⟨(R Z2779 u22 22),Z6067,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z265,Z3866,(R Z6975 u40 40),Z265⟩,⟨(R Z1151 u24 24),Z4726,(R (R Z7768 u98 98) u122 122),(R Z1151 u24 24)⟩,⟨Z2025,(R Z5548 u100 100),Z2025,Z2025⟩,⟨Z3018,(R Z6212 u105 105),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z420 1),Z4086,(R (R (R Z7127 u74 74) u94 94) u122 122),(R u1 Z420 1)⟩,⟨(R (R Z1336 u94 94) u122 122),Z4907,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u110 (R u106 Z2380 106) 110),Z5705,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3254 127),(R (R Z6506 u40 40) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4370,(R Z7297 u98 98),(R u79 Z656 79)⟩,⟨Z1447,Z5055,Z1447,Z1447⟩,⟨(R u52 (R u49 Z2543 49) 52),Z5815,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3454,Z6723,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R Z6867 u40 40),(R u65 Z128 65)⟩,⟨Z934,(R Z4560 u100 100),(R (R Z7633 u94 94) u98 98),Z934⟩,⟨Z1871,Z5460,Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z6106 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z295,Z3914,(R Z7009 u40 40),Z295⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4759,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2079 u100 100),Z5586,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3068,(R Z6256 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R Z484 u42 42),Z4134,(R (R Z7172 u74 74) u122 122),(R Z484 u42 42)⟩,⟨Z1375,Z4963,Z1375,Z1375⟩,⟨Z2401,Z5724,Z2401,Z2401⟩,⟨(R u63 Z3271 63),(R (R Z6544 u40 40) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z695 u46 46),Z4414,(R Z7342 u122 122),(R Z695 u46 46)⟩,⟨Z1501,Z5112,Z1501,Z1501⟩,⟨(R u49 Z2607 49),Z5956,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3510,Z6751,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,Z6781,(R u1 Z12 1)⟩,⟨(R u79 Z750 79),Z4470,(R Z7413 u98 98),(R u79 Z750 79)⟩,⟨Z1606,Z5144,Z1606,Z1606⟩,⟨(R u52 (R u20 Z2667 20) 52),Z5998,(R u52 (R u20 Z2667 20) 52),(R u52 (R u20 Z2667 20) 52)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3771,Z6909,(R (R Z190 u84 84) u100 100)⟩,⟨(R u52 (R u20 Z990 20) 52),Z4612,(R (R Z7688 u94 94) u98 98),(R u52 (R u20 Z990 20) 52)⟩,⟨Z1924,Z5506,Z1924,Z1924⟩,⟨(R u88 Z2889 88),(R (R Z6146 u74 74) u105 105),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z349,(R Z4010 u100 100),(R (R Z7067 u74 74) u122 122),Z349⟩,⟨Z1282,Z4836,Z1282,Z1282⟩,⟨(R Z2241 u105 105),Z5624,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u127 Z3164 127),Z6342,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z568,Z4180,(R Z7228 u98 98),Z568⟩,⟨(R u20 Z1403 20),Z4993,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u108 Z2498 108),(R Z5758 u100 100),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3325,Z6622,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R Z6818 u94 94),Z35⟩,⟨(R u15 Z768 15),Z4510,Z7453,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5188,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,Z6036,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z3832,(R Z6939 u40 40),(R u65 Z227 65)⟩,⟨(R u86 Z1108 86),Z4696,(R Z7733 u98 98),(R u86 Z1108 86)⟩,⟨Z1989,Z5533,Z1989,Z1989⟩,⟨(R u113 Z2956 113),(R Z6192 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z394,Z4050,(R (R Z7107 u74 74) u94 94),Z394⟩,⟨Z1299,(R Z4865 u100 100),Z1299,Z1299⟩,⟨(R Z2319 u46 46),(R Z5663 u100 100),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3234 63),(R Z6454 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z612 u74 74),Z4346,(R Z7255 u98 98),(R Z612 u74 74)⟩,⟨Z1427,(R Z5018 u100 100),Z1427,Z1427⟩,⟨(R u113 Z2530 113),(R Z5787 u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R Z6710 u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,(R (R Z6842 u98 98) u105 105),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4540,(R Z7588 u98 98),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1808,(R Z5433 u100 100),Z1808,Z1808⟩,⟨(R u86 Z2789 86),(R Z6074 u40 40),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R Z271 u22 22),Z3875,(R Z6984 u94 94),(R Z271 u22 22)⟩,⟨(R u88 Z1158 88),Z4733,(R Z7801 u40 40),(R u88 Z1158 88)⟩,⟨Z2058,Z5556,Z2058,Z2058⟩,⟨(R u63 Z3030 63),(R Z6231 u122 122),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4100,(R (R (R Z7131 u74 74) u98 98) u105 105),(R u65 Z446 65)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z4911 u100 100),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R u110 Z2384 110),(R Z5709 u100 100),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3258 127),(R Z6525 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4378,(R Z7306 u122 122),(R u79 Z660 79)⟩,⟨Z1465,Z5091,Z1465,Z1465⟩,⟨(R u49 Z2547 49),Z5860,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R Z6731 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R Z6883 u122 122),Z141⟩,⟨Z961,(R Z4574 u100 100),(R (R Z7642 u94 94) u122 122),Z961⟩,⟨Z1887,(R Z5464 u100 100),Z1887,Z1887⟩,⟨(R u63 Z2826 63),(R Z6118 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3954,(R (R Z7021 u40 40) u122 122),(R u15 Z308 15)⟩,⟨Z1235,Z4799,Z1235,Z1235⟩,⟨Z2095,(R Z5598 u100 100),Z2095,Z2095⟩,⟨(R Z3094 u44 44),(R Z6270 u105 105),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),Z4142,(R Z7177 u94 94),(R u15 Z517 15)⟩,⟨Z1382,Z4968,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5731,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),(R Z6562 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4426,(R Z7351 u94 94),(R u15 Z726 15)⟩,⟨Z1507,Z5116,Z1507,Z1507⟩,⟨(R u113 Z2634 113),Z5962,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3522,Z6755,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,Z6785,(R u65 Z21 65)⟩,⟨(R u79 Z754 79),Z4478,Z7426,(R u79 Z754 79)⟩,⟨(R Z1628 u24 24),(R Z5148 u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2706 49),(R Z6007 u105 105),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3810,Z6919,Z194⟩,⟨Z1038,Z4634,(R (R Z7695 u94 94) u98 98),Z1038⟩,⟨Z1943,Z5510,Z1943,Z1943⟩,⟨(R u88 Z2905 88),(R Z6163 u74 74),(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨(R Z374 u24 24),Z4018,(R (R Z7075 u40 40) u74 74),(R Z374 u24 24)⟩,⟨Z1287,(R Z4849 u100 100),Z1287,Z1287⟩,⟨(R u108 Z2274 108),Z5647,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3177,(R Z6348 u122 122),Z3177,Z3177⟩⟩,⟨⟨(R Z587 u44 44),Z4314,(R Z7232 u105 105),(R Z587 u44 44)⟩,⟨Z1407,(R Z5002 u100 100),Z1407,Z1407⟩,⟨(R u49 Z2514 49),(R Z5764 u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3341,(R (R Z6631 u40 40) u105 105),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R Z6822 u40 40),(R u1 Z39 1)⟩,⟨(R u79 Z789 79),(R Z4516 u100 100),(R Z7472 u40 40),(R u79 Z789 79)⟩,⟨(R Z1734 u42 42),Z5192,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2764,Z6050,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z238 65),Z3848,(R Z6964 u40 40),(R u65 Z238 65)⟩,⟨(R u86 Z1121 86),Z4710,(R (R Z7740 u98 98) u122 122),(R u86 Z1121 86)⟩,⟨(R Z2002 u40 40),Z5538,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2976,Z6200,Z2976,Z2976⟩⟩,⟨⟨(R u88 Z398 88),Z4068,(R (R Z7111 u40 40) u74 74),(R u88 Z398 88)⟩,⟨Z1303,Z4872,Z1303,Z1303⟩,⟨(R u110 Z2331 110),(R Z5670 u100 100),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 Z3245 63),(R (R Z6494 u94 94) u98 98),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4354,(R Z7265 u40 40),(R u15 Z630 15)⟩,⟨Z1436,Z5025,Z1436,Z1436⟩,⟨(R u113 Z2534 113),Z5795,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,Z6714,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3686,(R Z6849 u40 40),(R u1 Z103 1)⟩,⟨Z864,Z4544,(R Z7595 u98 98),Z864⟩,⟨(R Z1814 u100 100),Z5442,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u86 Z2795 86),Z6094,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u86 Z281 86),Z3881,(R Z6992 u98 98),(R u86 Z281 86)⟩,⟨Z1168,(R Z4741 u100 100),Z1168,Z1168⟩,⟨Z2065,Z5573,Z2065,Z2065⟩,⟨(R u127 Z3049 127),Z6242,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z462,Z4110,(R (R Z7139 u74 74) u105 105),Z462⟩,⟨Z1357,Z4919,Z1357,Z1357⟩,⟨(R u110 Z2388 110),(R Z5714 u100 100),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u127 Z3263 127),(R (R Z6530 u94 94) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z677,Z4388,(R Z7325 u40 40),Z677⟩,⟨Z1491,Z5100,Z1491,Z1491⟩,⟨(R u49 Z2551 49),Z5872,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,(R (R Z6737 u74 74) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z150,Z3741,(R Z6888 u74 74),Z150⟩,⟨(R Z966 u84 84),(R Z4578 u100 100),(R (R Z7646 u98 98) u105 105),(R Z966 u84 84)⟩,⟨Z1896,(R Z5470 u100 100),Z1896,Z1896⟩,⟨(R u127 Z2840 127),(R (R Z6127 u74 74) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3974,(R Z7040 u74 74),(R u15 Z317 15)⟩,⟨Z1254,Z4812,Z1254,Z1254⟩,⟨(R Z2104 u42 42),Z5603,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3124,(R Z6290 u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z530 15),(R Z4150 u100 100),Z7186,(R u15 Z530 15)⟩,⟨Z1390,Z4976,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5744,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3296 127),(R (R Z6567 u98 98) u122 122),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4440,(R (R Z7355 u40 40) u98 98),(R u15 Z732 15)⟩,⟨Z1516,Z5127,Z1516,Z1516⟩,⟨(R u52 Z2652 52),Z5970,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3538,(R Z6763 u122 122),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R Z6807 u94 94),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z4494,(R (R Z7437 u40 40) u94 94),(R u15 Z760 15)⟩,⟨(R u88 Z1649 88),(R Z5154 u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2731 113),(R Z6025 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3817,Z6923,(R u1 Z201 1)⟩,⟨(R Z1048 u22 22),Z4646,(R (R Z7704 u94 94) u122 122),(R Z1048 u22 22)⟩,⟨Z1953,Z5521,Z1953,Z1953⟩,⟨(R u49 Z2917 49),Z6170,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4034,(R (R Z7096 u74 74) u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨Z1291,Z4856,Z1291,Z1291⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5653 u100 100),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3192,(R Z6410 u98 98),Z3192,Z3192⟩⟩,⟨⟨(R Z591 u44 44),Z4322,(R Z7239 u94 94),(R Z591 u44 44)⟩,⟨(R u20 Z1411 20),Z5007,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2518 49),(R Z5776 u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3378,(R (R Z6650 u40 40) u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R Z6830 u94 94),(R u1 Z43 1)⟩,⟨(R u79 Z793 79),Z4524,(R Z7568 u98 98),(R u79 Z793 79)⟩,⟨Z1765,(R Z5421 u100 100),Z1765,Z1765⟩,⟨(R Z2775 u22 22),(R Z6060 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z249,Z3860,(R Z6971 u94 94),Z249⟩,⟨Z1142,Z4718,(R (R (R Z7748 u40 40) u98 98) u105 105),Z1142⟩,⟨Z2009,(R Z5542 u100 100),Z2009,Z2009⟩,⟨(R Z2988 u42 42),(R Z6206 u40 40),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z408 1),Z4078,(R (R Z7119 u74 74) u94 94),(R u1 Z408 1)⟩,⟨Z1307,Z4894,Z1307,Z1307⟩,⟨(R u110 Z2376 110),Z5678,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u127 Z3250 127),(R Z6499 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4362,(R (R Z7277 u40 40) u122 122),(R u79 Z645 79)⟩,⟨Z1443,Z5043,Z1443,Z1443⟩,⟨(R u113 Z2538 113),Z5811,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3436,Z6719,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,(R Z6856 u40 40),(R u65 Z117 65)⟩,⟨(R Z914 u84 84),Z4552,(R Z7616 u40 40),(R Z914 u84 84)⟩,⟨Z1822,Z5453,Z1822,Z1822⟩,⟨Z2800,(R Z6099 u122 122),Z2800,Z2800⟩⟩,⟨⟨(R u86 Z289 86),Z3885,(R Z6999 u98 98),(R u86 Z289 86)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4754,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2072,Z5582,Z2072,Z2072⟩,⟨(R u127 Z3057 127),Z6248,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z480,Z4118,(R (R Z7151 u74 74) u122 122),Z480⟩,⟨Z1366,Z4954,Z1366,Z1366⟩,⟨(R u110 (R u106 Z2392 106) 110),Z5720,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u63 Z3267 63),(R Z6536 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z685,Z4406,(R Z7333 u98 98),Z685⟩,⟨(R Z1495 u94 94),(R Z5105 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u52 (R u49 Z2595 49) 52),Z5890,(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,⟨Z3493,(R Z6746 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z159,Z3760,(R Z6893 u74 74),Z159⟩,⟨(R u20 Z973 20),(R Z4586 u100 100),(R Z7653 u40 40),(R u20 Z973 20)⟩,⟨Z1905,Z5478,Z1905,Z1905⟩,⟨(R u127 Z2849 127),(R (R Z6132 u74 74) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3990,(R Z7044 u74 74),(R u79 Z331 79)⟩,⟨Z1260,Z4822,Z1260,Z1260⟩,⟨Z2189,Z5607,Z2189,Z2189⟩,⟨(R u63 Z3137 63),(R Z6306 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4158,(R Z7195 u40 40),(R u79 Z544 79)⟩,⟨Z1395,(R Z4981 u100 100),Z1395,Z1395⟩,⟨(R (R Z2477 u44 44) u46 46),Z5749,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3300 127),(R Z6579 u105 105),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4454,(R Z7370 u40 40),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5135,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u52 (R u20 Z2657 20) 52),(R Z5985 u94 94),(R u52 (R u20 Z2657 20) 52),(R u52 (R u20 Z2657 20) 52)⟩,⟨Z3543,(R Z6768 u94 94),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3561,Z6777,(R u1 Z5 1)⟩,⟨(R u79 Z747 79),Z4464,(R (R Z7382 u40 40) u122 122),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5140,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u52 Z2664 52),(R Z5992 u98 98),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z178,Z3765,Z6905,Z178⟩,⟨(R u20 Z984 20),Z4606,(R Z7671 u40 40),(R u20 Z984 20)⟩,⟨Z1920,Z5503,Z1920,Z1920⟩,⟨(R u52 Z2860 52),(R Z6139 u74 74),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u79 Z343 79),Z4002,(R (R Z7058 u74 74) u98 98),(R u79 Z343 79)⟩,⟨Z1268,(R Z4828 u100 100),Z1268,Z1268⟩,⟨(R Z2214 u44 44),(R Z5616 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3154 127),Z6317,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z562,Z4174,(R Z7220 u40 40),Z562⟩,⟨Z1400,Z4990,Z1400,Z1400⟩,⟨(R u110 (R u108 Z2493 108) 110),(R Z5755 u100 100),(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,⟨Z3320,(R Z6600 u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R Z6812 u105 105),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),Z4504,(R (R Z7447 u98 98) u105 105),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5163,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6031 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,Z6934,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4688,(R (R (R Z7717 u40 40) u94 94) u122 122),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u110 Z1965 110),Z5530,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u49 Z2930 49),Z6186,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u88 Z391 88),Z4044,(R (R Z7101 u74 74) u105 105),(R u88 Z391 88)⟩,⟨Z1296,(R Z4862 u100 100),Z1296,Z1296⟩,⟨Z2312,Z5660,Z2312,Z2312⟩,⟨(R u110 Z3211 110),(R Z6426 u105 105),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u108 Z609 108),Z4334,(R Z7248 u98 98),(R u108 Z609 108)⟩,⟨Z1423,(R Z5012 u100 100),Z1423,Z1423⟩,⟨(R u113 Z2527 113),(R Z5784 u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R (R Z6670 u105 105) u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R Z6839 u98 98),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4535,(R (R Z7582 u94 94) u105 105),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1787,Z5430,Z1787,Z1787⟩,⟨Z2781,Z6068,Z2781,Z2781⟩⟩,⟨⟨(R Z268 u22 22),Z3868,(R Z6976 u105 105),(R Z268 u22 22)⟩,⟨(R Z1153 u24 24),Z4728,(R Z7769 u40 40),(R Z1153 u24 24)⟩,⟨Z2027,(R Z5549 u100 100),Z2027,Z2027⟩,⟨(R u63 Z3023 63),Z6226,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4088,(R (R Z7128 u74 74) u98 98),(R u1 Z421 1)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z4908,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u110 (R u106 Z2381 106) 110),Z5706,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3255 127),(R (R Z6507 u40 40) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4372,Z7299,(R u79 Z657 79)⟩,⟨Z1452,Z5056,Z1452,Z1452⟩,⟨(R u52 (R u49 Z2544 49) 52),Z5816,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3455,(R Z6724 u40 40),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,(R (R Z6868 u40 40) u122 122),(R u65 Z129 65)⟩,⟨Z935,(R Z4568 u100 100),(R Z7634 u94 94),Z935⟩,⟨Z1873,Z5461,Z1873,Z1873⟩,⟨(R u63 Z2815 63),(R Z6108 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z3922,(R Z7015 u122 122),Z300⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4760,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2080,Z5587,Z2080,Z2080⟩,⟨Z3071,Z6260,Z3071,Z3071⟩⟩,⟨⟨(R Z485 u42 42),Z4136,Z7173,(R Z485 u42 42)⟩,⟨Z1376,Z4964,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5728,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z6546 u98 98) u105 105),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u110 Z706 110),Z4416,(R (R Z7343 u94 94) u98 98),(R u110 Z706 110)⟩,⟨Z1503,Z5113,Z1503,Z1503⟩,⟨(R u49 Z2610 49),(R Z5958 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3512,Z6752,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R Z6782 u94 94),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),Z4472,(R Z7422 u122 122),(R u79 Z751 79)⟩,⟨Z1618,Z5145,Z1618,Z1618⟩,⟨(R u52 Z2668 52),Z6000,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3773,(R Z6910 u40 40),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R u20 Z991 20) u24 24),Z4616,(R (R Z7689 u94 94) u98 98),(R (R u20 Z991 20) u24 24)⟩,⟨Z1930,Z5507,Z1930,Z1930⟩,⟨(R u88 Z2895 88),(R (R Z6147 u74 74) u105 105),(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨Z353,(R Z4012 u100 100),(R Z7070 u74 74),Z353⟩,⟨Z1283,Z4838,Z1283,Z1283⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5630,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3165 127),Z6343,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z576,Z4182,Z7229,Z576⟩,⟨Z1404,Z4999,Z1404,Z1404⟩,⟨(R u49 Z2509 49),(R Z5759 u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,Z6623,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R Z6819 u98 98),(R u1 Z36 1)⟩,⟨(R u79 Z785 79),(R Z4513 u100 100),(R Z7461 u40 40),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5189,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,Z6038,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R Z6945 u122 122),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4704,(R (R Z7734 u40 40) u98 98),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z1990,Z5534,Z1990,Z1990⟩,⟨(R (R Z2961 u105 105) u122 122),(R Z6194 u98 98),(R (R Z2961 u105 105) u122 122),(R (R Z2961 u105 105) u122 122)⟩⟩,⟨⟨(R u88 Z395 88),Z4052,(R (R Z7108 u74 74) u98 98),(R u88 Z395 88)⟩,⟨Z1300,(R Z4866 u100 100),Z1300,Z1300⟩,⟨Z2321,(R Z5664 u100 100),Z2321,Z2321⟩,⟨(R u63 Z3237 63),Z6460,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,Z4348,(R (R Z7256 u98 98) u122 122),Z618⟩,⟨Z1430,(R Z5019 u100 100),Z1430,Z1430⟩,⟨(R u113 Z2531 113),(R Z5788 u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3413,(R Z6711 u122 122),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3682,(R Z6846 u98 98),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4541,(R Z7589 u98 98),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1809,Z5434,Z1809,Z1809⟩,⟨Z2790,(R Z6075 u40 40),Z2790,Z2790⟩⟩,⟨⟨(R Z272 u22 22),Z3878,(R (R Z6985 u40 40) u94 94),(R Z272 u22 22)⟩,⟨(R u88 Z1161 88),Z4737,(R (R Z7802 u40 40) u122 122),(R u88 Z1161 88)⟩,⟨Z2059,Z5557,Z2059,Z2059⟩,⟨(R u63 Z3036 63),(R Z6232 u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4104,(R (R Z7135 u74 74) u98 98),(R u65 Z449 65)⟩,⟨Z1341,Z4912,Z1341,Z1341⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z5711 u100 100),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u127 Z3259 127),(R Z6526 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z669,Z4379,(R Z7321 u94 94),Z669⟩,⟨Z1470,(R Z5092 u100 100),Z1470,Z1470⟩,⟨(R u49 Z2548 49),Z5863,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,(R Z6732 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z146,Z3735,(R Z6884 u74 74),Z146⟩,⟨Z962,(R Z4575 u100 100),(R Z7643 u98 98),Z962⟩,⟨Z1892,(R Z5465 u100 100),Z1892,Z1892⟩,⟨Z2829,(R Z6124 u74 74),Z2829,Z2829⟩⟩,⟨⟨(R u15 Z309 15),Z3958,(R (R Z7026 u105 105) u122 122),(R u15 Z309 15)⟩,⟨Z1236,(R Z4803 u100 100),Z1236,Z1236⟩,⟨Z2096,Z5599,Z2096,Z2096⟩,⟨(R u108 Z3107 108),(R Z6272 u105 105),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4144,(R Z7178 u98 98),(R u15 Z518 15)⟩,⟨Z1383,(R Z4969 u100 100),Z1383,Z1383⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5739,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6563 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4428,(R (R Z7352 u94 94) u122 122),(R u15 Z727 15)⟩,⟨Z1510,(R Z5117 u100 100),Z1510,Z1510⟩,⟨(R u113 Z2635 113),Z5963,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,Z6756,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R Z6786 u40 40),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),Z4480,(R Z7427 u40 40),(R u79 Z757 79)⟩,⟨Z1629,(R Z5149 u100 100),Z1629,Z1629⟩,⟨(R u49 Z2707 49),(R Z6008 u105 105),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3813,Z6920,(R u1 Z195 1)⟩,⟨(R Z1044 u22 22),Z4636,(R (R (R Z7696 u94 94) u98 98) u122 122),(R Z1044 u22 22)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5511 u100 100),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R Z2906 u116 116),(R Z6164 u74 74),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R Z375 u40 40),Z4020,(R Z7080 u74 74),(R Z375 u40 40)⟩,⟨Z1288,Z4850,Z1288,Z1288⟩,⟨(R u108 Z2275 108),Z5648,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3182,(R Z6405 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R Z588 u44 44),Z4316,Z7236,(R Z588 u44 44)⟩,⟨(R u20 Z1408 20),Z5003,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2515 49),(R Z5765 u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,(R (R Z6632 u40 40) u105 105),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,Z6827,(R u1 Z40 1)⟩,⟨(R u79 Z790 79),Z4518,(R (R Z7473 u40 40) u122 122),(R u79 Z790 79)⟩,⟨Z1735,Z5418,Z1735,Z1735⟩,⟨Z2765,Z6054,Z2765,Z2765⟩⟩,⟨⟨(R u65 Z239 65),Z3849,(R Z6965 u105 105),(R u65 Z239 65)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4712,(R (R Z7741 u40 40) u98 98),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2004,Z5539,Z2004,Z2004⟩,⟨Z2978,Z6202,Z2978,Z2978⟩⟩,⟨⟨(R u88 Z399 88),Z4072,(R Z7116 u74 74),(R u88 Z399 88)⟩,⟨Z1304,Z4873,Z1304,Z1304⟩,⟨Z2341,(R Z5671 u100 100),Z2341,Z2341⟩,⟨(R u63 Z3247 63),(R (R Z6495 u94 94) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4356,Z7270,(R u15 Z632 15)⟩,⟨Z1439,Z5026,Z1439,Z1439⟩,⟨(R u113 Z2535 113),Z5803,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,Z6715,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R Z6850 u105 105),(R u1 Z104 1)⟩,⟨(R Z889 u22 22),Z4546,(R (R Z7596 u98 98) u122 122),(R Z889 u22 22)⟩,⟨(R Z1815 u100 100),Z5443,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u86 Z2797 86),Z6095,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z284,Z3882,(R Z6993 u98 98),Z284⟩,⟨Z1174,Z4742,Z1174,Z1174⟩,⟨Z2066,Z5575,Z2066,Z2066⟩,⟨(R u127 Z3050 127),Z6243,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z470,Z4112,(R (R Z7144 u74 74) u122 122),Z470⟩,⟨Z1362,Z4920,Z1362,Z1362⟩,⟨(R u110 Z2389 110),(R Z5715 u100 100),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨Z3264,(R (R Z6531 u94 94) u122 122),Z3264,Z3264⟩⟩,⟨⟨Z679,Z4392,Z7330,Z679⟩,⟨Z1492,Z5102,Z1492,Z1492⟩,⟨(R u113 Z2574 113),Z5879,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3467,(R (R Z6738 u74 74) u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3756,(R Z6889 u74 74),(R u20 Z153 20)⟩,⟨(R Z967 u84 84),(R Z4579 u100 100),(R Z7650 u98 98),(R Z967 u84 84)⟩,⟨Z1897,(R Z5471 u100 100),Z1897,Z1897⟩,⟨(R u127 Z2841 127),(R (R Z6128 u74 74) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3976,(R Z7041 u74 74),(R u15 Z318 15)⟩,⟨Z1256,Z4815,Z1256,Z1256⟩,⟨(R Z2105 u42 42),Z5604,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3125 63),(R Z6292 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4152 u100 100),(R Z7187 u122 122),(R u15 Z531 15)⟩,⟨Z1392,Z4977,Z1392,Z1392⟩,⟨Z2454,Z5746,Z2454,Z2454⟩,⟨(R u127 Z3297 127),(R (R Z6568 u98 98) u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4448,(R (R Z7356 u98 98) u105 105),(R u15 Z735 15)⟩,⟨Z1519,(R Z5128 u100 100),Z1519,Z1519⟩,⟨(R u52 Z2653 52),Z5972,(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3539,Z6764,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R Z6808 u98 98),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),Z4496,(R (R Z7443 u94 94) u122 122),(R u15 Z761 15)⟩,⟨(R u88 Z1650 88),(R Z5155 u100 100),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2732 113),(R Z6026 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3820,Z6924,(R u1 Z206 1)⟩,⟨(R u86 Z1051 86),Z4648,(R (R Z7705 u40 40) u94 94),(R u86 Z1051 86)⟩,⟨Z1954,(R Z5522 u100 100),Z1954,Z1954⟩,⟨(R u49 Z2920 49),Z6172,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4036,(R (R Z7097 u74 74) u98 98),(R (R Z379 u24 24) u40 40)⟩,⟨Z1292,Z4857,Z1292,Z1292⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5654,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3195,(R Z6412 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z599,Z4324,(R Z7240 u94 94),Z599⟩,⟨(R u20 Z1412 20),Z5008,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2520 49),(R Z5778 u100 100),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3380,(R (R Z6651 u40 40) u122 122),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,(R Z6831 u94 94),(R u1 Z44 1)⟩,⟨(R u79 Z794 79),Z4530,(R Z7577 u122 122),(R u79 Z794 79)⟩,⟨Z1770,Z5423,Z1770,Z1770⟩,⟨(R Z2776 u22 22),(R Z6062 u98 98),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z256,Z3861,(R Z6972 u98 98),Z256⟩,⟨Z1145,Z4720,(R (R Z7752 u40 40) u98 98),Z1145⟩,⟨Z2010,(R Z5543 u100 100),Z2010,Z2010⟩,⟨(R Z2989 u42 42),(R Z6207 u40 40),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z4080,(R (R Z7120 u74 74) u94 94),(R u1 Z411 1)⟩,⟨Z1308,Z4901,Z1308,Z1308⟩,⟨(R u110 Z2377 110),Z5679,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3251 127),(R Z6500 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4364,Z7294,(R u79 Z646 79)⟩,⟨(R Z1444 u84 84),Z5044,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2540 113),Z5812,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3437,(R Z6720 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3704,Z6861,(R u65 Z118 65)⟩,⟨Z917,(R Z4553 u100 100),(R (R Z7617 u40 40) u122 122),Z917⟩,⟨(R u52 Z1828 52),(R Z5454 u100 100),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2806,(R Z6100 u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u86 Z290 86),Z3886,(R (R Z7000 u98 98) u122 122),(R u86 Z290 86)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4756,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2076,Z5583,Z2076,Z2076⟩,⟨(R u127 Z3061 127),(R Z6250 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4120,(R (R Z7156 u40 40) u74 74),(R Z481 u42 42)⟩,⟨Z1369,Z4955,Z1369,Z1369⟩,⟨(R u110 (R u106 Z2393 106) 110),Z5721,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u63 Z3268 63),(R Z6538 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z688,Z4408,Z7335,Z688⟩,⟨(R Z1496 u94 94),Z5106,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u52 (R u49 Z2596 49) 52),(R Z5910 u94 94),(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,⟨Z3495,(R (R Z6747 u74 74) u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3761,(R (R Z6894 u40 40) u74 74),(R u20 Z160 20)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z4588 u100 100),Z7658,(R u52 (R u20 Z974 20) 52)⟩,⟨Z1907,Z5479,Z1907,Z1907⟩,⟨(R u127 Z2850 127),(R Z6134 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3992,(R (R Z7046 u40 40) u74 74),(R u79 Z334 79)⟩,⟨Z1262,Z4823,Z1262,Z1262⟩,⟨Z2203,(R Z5611 u100 100),Z2203,Z2203⟩,⟨(R u63 Z3140 63),(R Z6308 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4160,Z7215,(R u79 Z550 79)⟩,⟨(R u20 Z1396 20),Z4982,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2478 u40 40) u46 46),Z5750,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3316,(R Z6580 u105 105),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z743 79),Z4456,Z7375,(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5136,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u52 Z2659 52),(R Z5986 u94 94),(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3553,(R Z6769 u98 98),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R Z6778 u122 122),(R u1 Z7 1)⟩,⟨(R u79 Z748 79),Z4466,(R Z7386 u105 105),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5142,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u52 (R u20 Z2665 20) 52),Z5994,(R u52 (R u20 Z2665 20) 52),(R u52 (R u20 Z2665 20) 52)⟩⟩,⟨⟨(R Z188 u84 84),Z3767,(R Z6906 u94 94),(R Z188 u84 84)⟩,⟨(R u52 (R u20 Z985 20) 52),Z4608,(R (R Z7672 u40 40) u122 122),(R u52 (R u20 Z985 20) 52)⟩,⟨Z1922,Z5504,Z1922,Z1922⟩,⟨(R u52 Z2870 52),(R Z6140 u74 74),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u79 Z344 79),Z4006,(R (R Z7061 u40 40) u74 74),(R u79 Z344 79)⟩,⟨Z1273,Z4829,Z1273,Z1273⟩,⟨(R u108 Z2223 108),Z5621,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3162 127),Z6319,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z565,Z4176,(R Z7226 u122 122),Z565⟩,⟨Z1401,Z4991,Z1401,Z1401⟩,⟨(R u110 Z2494 110),(R Z5756 u100 100),(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3323,(R Z6606 u105 105),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,Z6816,(R u65 Z32 65)⟩,⟨(R u15 Z766 15),Z4506,(R Z7451 u98 98),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5164,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6032 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3830,(R Z6936 u98 98),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4690,(R (R Z7721 u94 94) u105 105),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z1973 u98 98),Z5531,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u49 Z2932 49),Z6187,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z392,Z4046,(R Z7105 u74 74),Z392⟩,⟨Z1297,(R Z4863 u100 100),Z1297,Z1297⟩,⟨Z2313,Z5661,Z2313,Z2313⟩,⟨(R u110 Z3217 110),(R Z6446 u122 122),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u108 Z610 108),Z4336,(R Z7249 u98 98),(R u108 Z610 108)⟩,⟨Z1424,(R Z5013 u100 100),Z1424,Z1424⟩,⟨(R u113 Z2528 113),(R Z5785 u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R (R Z6671 u105 105) u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3670,(R Z6840 u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4536,(R Z7586 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1788,Z5431,Z1788,Z1788⟩,⟨(R u86 Z2783 86),Z6070,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z269,Z3873,Z6980,Z269⟩,⟨(R Z1154 u24 24),Z4730,(R Z7780 u40 40),(R Z1154 u24 24)⟩,⟨Z2028,(R Z5550 u100 100),Z2028,Z2028⟩,⟨(R u63 Z3024 63),Z6227,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4092,(R (R Z7129 u74 74) u98 98),(R u1 Z423 1)⟩,⟨(R (R Z1338 u74 74) u122 122),Z4909,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u110 Z2382 110),Z5707,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u127 Z3256 127),(R (R Z6511 u94 94) u105 105),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4374,(R Z7300 u40 40),(R u79 Z658 79)⟩,⟨Z1455,Z5088,Z1455,Z1455⟩,⟨(R u52 (R u49 Z2545 49) 52),Z5837,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3456,Z6729,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R Z6872 u105 105),(R u65 Z130 65)⟩,⟨Z937,(R Z4572 u100 100),(R (R Z7636 u40 40) u94 94),Z937⟩,⟨Z1874,Z5462,Z1874,Z1874⟩,⟨(R u63 Z2821 63),(R Z6110 u74 74),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3931,(R (R Z7016 u40 40) u105 105),(R u15 Z302 15)⟩,⟨(R u88 Z1228 88),Z4764,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2081 u100 100),(R Z5588 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u52 Z3082 52),Z6264,(R u52 Z3082 52),(R u52 Z3082 52)⟩⟩,⟨⟨Z512,Z4138,Z7175,Z512⟩,⟨Z1377,Z4965,Z1377,Z1377⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5729,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z6547 u98 98) u105 105),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u110 Z712 110),Z4418,(R Z7345 u94 94),(R u110 Z712 110)⟩,⟨Z1504,Z5114,Z1504,Z1504⟩,⟨(R u113 Z2632 113),(R Z5959 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R Z6753 u94 94),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R Z6783 u98 98),(R u65 Z19 65)⟩,⟨(R u79 Z752 79),(R Z4474 u100 100),(R Z7423 u94 94),(R u79 Z752 79)⟩,⟨Z1619,Z5146,Z1619,Z1619⟩,⟨Z2700,(R Z6002 u40 40),Z2700,Z2700⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3774,Z6915,(R (R Z192 u84 84) u100 100)⟩,⟨Z1023,Z4618,(R (R (R Z7690 u40 40) u94 94) u98 98),Z1023⟩,⟨Z1931,Z5508,Z1931,Z1931⟩,⟨(R u88 Z2900 88),(R (R Z6148 u74 74) u105 105),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z354,Z4014,(R (R Z7071 u74 74) u94 94),Z354⟩,⟨Z1285,(R Z4839 u100 100),Z1285,Z1285⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5639,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3166 127),Z6344,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z579,Z4184,Z7230,Z579⟩,⟨(R u20 Z1405 20),Z5000,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2510 49),(R Z5760 u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3327,(R Z6626 u122 122),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,Z6820,(R u1 Z37 1)⟩,⟨(R u79 Z786 79),(R Z4514 u100 100),Z7466,(R u79 Z786 79)⟩,⟨Z1724,Z5190,Z1724,Z1724⟩,⟨Z2755,Z6040,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z233 65),Z3845,(R Z6960 u94 94),(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4706,(R (R Z7735 u98 98) u105 105),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R Z1999 u40 40),Z5536,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2966,(R Z6196 u98 98),Z2966,Z2966⟩⟩,⟨⟨(R u88 Z396 88),Z4062,(R Z7109 u74 74),(R u88 Z396 88)⟩,⟨Z1301,(R Z4867 u100 100),Z1301,Z1301⟩,⟨(R u110 Z2329 110),(R Z5668 u100 100),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3238 63),(R Z6467 u40 40),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4350,(R Z7258 u40 40),(R u15 Z621 15)⟩,⟨Z1432,(R Z5020 u100 100),Z1432,Z1432⟩,⟨(R u113 Z2532 113),Z5792,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3415,(R Z6712 u122 122),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,(R (R Z6847 u98 98) u122 122),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4542,(R (R Z7590 u40 40) u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1812 u100 100),Z5439,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u86 Z2792 86),(R Z6078 u105 105),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z273 u22 22),Z3879,(R Z6990 u94 94),(R Z273 u22 22)⟩,⟨(R u88 Z1162 88),Z4738,(R Z7817 u122 122),(R u88 Z1162 88)⟩,⟨Z2060,Z5558,Z2060,Z2060⟩,⟨(R u63 Z3037 63),Z6234,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z455 u74 74) u105 105),Z4106,(R (R (R Z7136 u74 74) u98 98) u122 122),(R (R Z455 u74 74) u105 105)⟩,⟨Z1343,Z4917,Z1343,Z1343⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z5712 u100 100),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3260 127),(R Z6527 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,(R Z4382 u100 100),(R Z7322 u98 98),Z671⟩,⟨Z1471,Z5093,Z1471,Z1471⟩,⟨(R u49 Z2549 49),Z5869,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,(R Z6735 u74 74),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3737,(R Z6885 u74 74),(R u20 Z147 20)⟩,⟨(R Z964 u84 84),(R Z4576 u100 100),(R Z7644 u98 98),(R Z964 u84 84)⟩,⟨Z1893,(R Z5467 u100 100),Z1893,Z1893⟩,⟨(R u127 Z2834 127),(R (R Z6125 u74 74) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3959,(R Z7036 u122 122),(R u15 Z314 15)⟩,⟨Z1242,Z4810,Z1242,Z1242⟩,⟨Z2099,Z5600,Z2099,Z2099⟩,⟨(R u108 Z3116 108),Z6286,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4146,Z7180,(R u15 Z519 15)⟩,⟨Z1388,Z4970,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5740,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3294 127),(R Z6564 u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4432 u100 100),(R Z7353 u98 98),(R u15 Z728 15)⟩,⟨Z1512,Z5125,Z1512,Z1512⟩,⟨(R u113 Z2636 113),Z5964,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3525,(R Z6757 u40 40),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z6791,(R u65 Z23 65)⟩,⟨Z758,Z4484,(R (R Z7434 u94 94) u98 98),Z758⟩,⟨(R Z1630 u24 24),(R Z5151 u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),Z6022,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3814,(R Z6921 u94 94),(R u1 Z199 1)⟩,⟨(R Z1045 u22 22),Z4640,(R (R Z7698 u40 40) u94 94),(R Z1045 u22 22)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5519,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2912,(R (R Z6166 u74 74) u122 122),Z2912,Z2912⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4028,(R (R Z7081 u74 74) u122 122),(R (R Z376 u24 24) u40 40)⟩,⟨Z1289,Z4851,Z1289,Z1289⟩,⟨(R u108 Z2278 108),Z5650,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3188,(R Z6406 u94 94),Z3188,Z3188⟩⟩,⟨⟨(R Z589 u44 44),Z4318,(R Z7237 u122 122),(R Z589 u44 44)⟩,⟨(R u20 Z1409 20),Z5004,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2516 49),(R Z5766 u100 100),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3372,(R Z6645 u40 40),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R Z6828 u122 122),(R u1 Z41 1)⟩,⟨(R u79 Z791 79),Z4520,(R Z7488 u122 122),(R u79 Z791 79)⟩,⟨(R Z1736 u42 42),Z5419,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2767,(R Z6058 u94 94),Z2767,Z2767⟩⟩,⟨⟨Z244,Z3854,Z6969,Z244⟩,⟨Z1129,Z4714,(R Z7746 u98 98),Z1129⟩,⟨Z2006,Z5540,Z2006,Z2006⟩,⟨(R Z2986 u42 42),Z6203,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z401,Z4074,(R (R Z7117 u74 74) u122 122),Z401⟩,⟨Z1305,Z4874,Z1305,Z1305⟩,⟨(R Z2347 u105 105),Z5676,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u127 Z3248 127),(R (R Z6496 u94 94) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4358,(R (R Z7272 u40 40) u105 105),(R u15 Z633 15)⟩,⟨(R Z1441 u84 84),Z5027,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2536 113),Z5805,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3432,Z6716,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,Z6854,(R u65 Z115 65)⟩,⟨(R u86 Z907 86),Z4548,(R Z7604 u122 122),(R u86 Z907 86)⟩,⟨Z1817,(R Z5444 u100 100),Z1817,Z1817⟩,⟨(R u86 Z2798 86),Z6096,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u86 Z285 86),Z3883,(R (R Z6994 u40 40) u98 98),(R u86 Z285 86)⟩,⟨Z1181,Z4747,Z1181,Z1181⟩,⟨Z2070,Z5579,Z2070,Z2070⟩,⟨(R u127 Z3051 127),Z6244,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z471,Z4114,(R (R Z7145 u40 40) u74 74),Z471⟩,⟨Z1363,Z4952,Z1363,Z1363⟩,⟨(R u110 Z2390 110),(R Z5716 u100 100),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u63 Z3265 63),(R (R Z6532 u94 94) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z682,Z4400,(R Z7331 u122 122),Z682⟩,⟨Z1493,Z5103,Z1493,Z1493⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),(R Z5882 u74 74),(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,⟨Z3488,(R Z6739 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3758,(R (R Z6890 u74 74) u94 94),(R u20 Z155 20)⟩,⟨Z969,(R Z4580 u100 100),(R (R Z7651 u98 98) u122 122),Z969⟩,⟨Z1900,(R Z5472 u100 100),Z1900,Z1900⟩,⟨(R u127 Z2846 127),(R (R Z6130 u74 74) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3978,(R (R Z7042 u74 74) u94 94),(R u15 Z320 15)⟩,⟨Z1257,(R Z4816 u100 100),Z1257,Z1257⟩,⟨(R Z2107 u42 42),Z5605,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3127 63),Z6298,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4154,Z7190,(R u79 Z539 79)⟩,⟨Z1393,Z4978,Z1393,Z1393⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z5747,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3298 127),Z6572,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4450,(R Z7360 u98 98),(R u15 Z736 15)⟩,⟨(R Z1526 u22 22),Z5129,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u52 (R u20 Z2654 20) 52),Z5978,(R u52 (R u20 Z2654 20) 52),(R u52 (R u20 Z2654 20) 52)⟩,⟨Z3540,Z6766,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,Z6809,(R u65 Z27 65)⟩,⟨(R u15 Z762 15),Z4498,(R Z7444 u98 98),(R u15 Z762 15)⟩,⟨(R Z1655 u94 94),(R Z5156 u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2733 113),(R Z6027 u122 122),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3823,(R Z6925 u40 40),(R u1 Z207 1)⟩,⟨(R u86 Z1057 86),Z4676,(R Z7710 u94 94),(R u86 Z1057 86)⟩,⟨(R u110 Z1958 110),Z5523,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u49 Z2921 49),Z6174,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z382 88),Z4038,(R Z7098 u74 74),(R u88 Z382 88)⟩,⟨Z1293,Z4858,Z1293,Z1293⟩,⟨(R u108 Z2287 108),Z5655,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3198 u46 46),Z6414,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u108 Z600 108),Z4326,(R (R Z7241 u40 40) u94 94),(R u108 Z600 108)⟩,⟨Z1413,Z5009,Z1413,Z1413⟩,⟨(R u49 Z2524 49),(R Z5779 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,(R (R Z6652 u40 40) u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R (R Z6832 u40 40) u94 94),(R u1 Z45 1)⟩,⟨Z810,Z4532,(R (R Z7578 u94 94) u98 98),Z810⟩,⟨Z1783,Z5427,Z1783,Z1783⟩,⟨(R Z2777 u22 22),(R Z6063 u98 98),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z258,Z3863,Z6973,Z258⟩,⟨Z1148,Z4722,(R (R (R Z7753 u40 40) u98 98) u122 122),Z1148⟩,⟨Z2013,(R Z5545 u100 100),Z2013,Z2013⟩,⟨(R Z2990 u42 42),(R Z6208 u40 40),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4082 u100 100),(R (R (R Z7121 u40 40) u74 74) u94 94),(R u1 Z414 1)⟩,⟨Z1316,Z4902,Z1316,Z1316⟩,⟨(R u110 Z2378 110),Z5702,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3252 127),(R Z6503 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4366,Z7295,(R u79 Z647 79)⟩,⟨(R Z1445 u84 84),Z5051,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2541,Z5813,Z2541,Z2541⟩,⟨Z3451,(R Z6721 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3706,(R Z6862 u122 122),(R u65 Z126 65)⟩,⟨(R u20 Z922 20),(R Z4554 u100 100),(R Z7621 u105 105),(R u20 Z922 20)⟩,⟨(R u52 Z1834 52),Z5455,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u63 Z2808 63),(R Z6102 u74 74),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u86 Z292 86),Z3898,(R Z7002 u40 40),(R u86 Z292 86)⟩,⟨(R u88 Z1218 88),Z4757,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2077 u100 100),Z5584,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u127 Z3062 127),(R Z6252 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4130,(R (R (R Z7157 u40 40) u74 74) u122 122),(R Z482 u42 42)⟩,⟨Z1370,(R Z4956 u100 100),Z1370,Z1370⟩,⟨(R u110 Z2394 110),Z5722,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u63 Z3269 63),(R Z6540 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z693 u46 46),Z4410,(R Z7336 u40 40),(R Z693 u46 46)⟩,⟨(R Z1497 u94 94),Z5110,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z5918,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3496,Z6748,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3762,(R Z6899 u74 74),(R u20 Z161 20)⟩,⟨(R u20 Z978 20),Z4592,(R Z7660 u40 40),(R u20 Z978 20)⟩,⟨Z1911,Z5480,Z1911,Z1911⟩,⟨(R u127 Z2852 127),(R Z6135 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3994,(R (R Z7052 u74 74) u122 122),(R u79 Z335 79)⟩,⟨Z1264,Z4824,Z1264,Z1264⟩,⟨Z2204,(R Z5613 u100 100),Z2204,Z2204⟩,⟨(R u127 Z3151 127),(R Z6310 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4168,(R Z7216 u94 94),(R u79 Z555 79)⟩,⟨Z1397,Z4987,Z1397,Z1397⟩,⟨(R (R Z2479 u40 40) u44 44),Z5751,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3317,Z6595,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),Z4458,(R Z7376 u122 122),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5137,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u52 (R u20 Z2660 20) 52),(R Z5987 u94 94),(R u52 (R u20 Z2660 20) 52),(R u52 (R u20 Z2660 20) 52)⟩,⟨Z3557,Z6770,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z6780,(R u1 Z8 1)⟩,⟨(R u79 Z749 79),Z4468,(R Z7412 u94 94),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5143,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 (R u20 Z2666 20) 52),Z5996,(R u52 (R u20 Z2666 20) 52),(R u52 (R u20 Z2666 20) 52)⟩⟩,⟨⟨(R Z189 u100 100),Z3769,(R Z6907 u98 98),(R Z189 u100 100)⟩,⟨(R u52 (R u20 Z986 20) 52),Z4610,(R Z7676 u105 105),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1923,Z5505,Z1923,Z1923⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6144 u40 40) u74 74),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z4008,(R Z7066 u74 74),(R u79 Z346 79)⟩,⟨Z1274,Z4835,Z1274,Z1274⟩,⟨(R u108 Z2224 108),Z5623,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3163 127),(R Z6328 u105 105),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z567,Z4178,(R Z7227 u94 94),Z567⟩,⟨(R u20 Z1402 20),(R Z4992 u100 100),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u108 Z2497 108),(R Z5757 u100 100),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3324,(R Z6607 u105 105),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R Z6817 u122 122),(R u65 Z34 65)⟩,⟨(R u15 Z767 15),Z4508,(R (R Z7452 u98 98) u122 122),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5187,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),Z6034,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3831,Z6938,(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4692,(R (R Z7732 u94 94) u122 122),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1977,(R Z5532 u100 100),Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R Z6190 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z393 88),Z4048,(R (R Z7106 u74 74) u122 122),(R u88 Z393 88)⟩,⟨Z1298,(R Z4864 u100 100),Z1298,Z1298⟩,⟨(R Z2318 u46 46),Z5662,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z6450 u94 94),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u108 Z611 108),Z4340,(R (R Z7250 u40 40) u98 98),(R u108 Z611 108)⟩,⟨Z1426,(R Z5017 u100 100),Z1426,Z1426⟩,⟨(R u113 Z2529 113),(R Z5786 u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R (R Z6672 u105 105) u122 122),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3672,(R (R Z6841 u40 40) u98 98),Z88⟩,⟨(R u49 (R u1 Z831 1) 49),Z4538,(R (R Z7587 u94 94) u122 122),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1789,Z5432,Z1789,Z1789⟩,⟨(R u86 Z2788 86),Z6071,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z270 u22 22),Z3874,(R (R Z6982 u94 94) u98 98),(R Z270 u22 22)⟩,⟨(R u88 Z1156 88),Z4732,(R (R Z7781 u40 40) u122 122),(R u88 Z1156 88)⟩,⟨Z2029,Z5555,Z2029,Z2029⟩,⟨(R u63 Z3025 63),(R Z6230 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4098,(R (R (R Z7130 u40 40) u74 74) u98 98),(R u1 Z426 1)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z4910,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R u110 Z2383 110),(R Z5708 u100 100),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3257 127),(R (R Z6512 u94 94) u105 105),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4377,Z7305,(R u79 Z659 79)⟩,⟨Z1464,Z5089,Z1464,Z1464⟩,⟨(R u49 Z2546 49),Z5857,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,(R Z6730 u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3724,(R (R Z6873 u105 105) u122 122),Z139⟩,⟨Z960,(R Z4573 u100 100),(R Z7641 u94 94),Z960⟩,⟨Z1879,Z5463,Z1879,Z1879⟩,⟨(R u63 Z2824 63),(R Z6112 u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3938,(R Z7020 u40 40),(R u15 Z305 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4767,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2082 u100 100),Z5597,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u52 Z3086 52),(R Z6268 u40 40),(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u15 Z513 15),Z4140,Z7176,(R u15 Z513 15)⟩,⟨Z1381,Z4966,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5730,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z6548 u98 98) u105 105),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4422,(R (R Z7346 u40 40) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1506,Z5115,Z1506,Z1506⟩,⟨(R u113 Z2633 113),(R Z5960 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3521,(R Z6754 u98 98),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z6784,(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R Z4476 u100 100),(R Z7424 u98 98),(R u79 Z753 79)⟩,⟨(R Z1627 u24 24),Z5147,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2701 49),(R Z6004 u40 40),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3794,Z6917,(R (R Z193 u84 84) u100 100)⟩,⟨Z1037,Z4620,(R (R (R Z7691 u94 94) u98 98) u105 105),Z1037⟩,⟨Z1934,Z5509,Z1934,Z1934⟩,⟨(R u88 Z2901 88),(R Z6162 u74 74),(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨Z364,Z4016,(R (R Z7072 u74 74) u98 98),Z364⟩,⟨Z1286,Z4840,Z1286,Z1286⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5640,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3175,(R Z6346 u122 122),Z3175,Z3175⟩⟩,⟨⟨Z586,Z4186,(R Z7231 u40 40),Z586⟩,⟨Z1406,Z5001,Z1406,Z1406⟩,⟨(R u49 Z2511 49),(R Z5762 u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3335,(R Z6627 u122 122),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,Z6821,(R u1 Z38 1)⟩,⟨(R u79 Z787 79),(R Z4515 u100 100),(R Z7467 u122 122),(R u79 Z787 79)⟩,⟨(R Z1733 u42 42),Z5191,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2761,Z6042,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R Z6961 u98 98),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4708,(R Z7739 u98 98),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2001 u40 40),Z5537,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2972,Z6198,Z2972,Z2972⟩⟩,⟨⟨Z397,Z4064,(R Z7110 u74 74),Z397⟩,⟨Z1302,Z4868,Z1302,Z1302⟩,⟨(R u110 Z2330 110),(R Z5669 u100 100),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3241 63),Z6486,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4352,(R Z7264 u122 122),(R u15 Z622 15)⟩,⟨Z1433,Z5021,Z1433,Z1433⟩,⟨(R u113 Z2533 113),Z5794,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,(R Z6713 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,Z6848,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4543,(R (R Z7591 u98 98) u105 105),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1813 u100 100),Z5441,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u86 Z2794 86),(R Z6080 u105 105),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u86 Z276 86),Z3880,(R (R Z6991 u94 94) u122 122),(R u86 Z276 86)⟩,⟨Z1167,Z4740,(R (R Z7832 u40 40) u122 122),Z1167⟩,⟨Z2064,Z5564,Z2064,Z2064⟩,⟨(R u127 Z3045 127),Z6236,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z460,Z4108,(R (R Z7138 u40 40) u74 74),Z460⟩,⟨Z1344,Z4918,Z1344,Z1344⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z5713 u100 100),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u127 Z3261 127),(R Z6528 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z676,(R Z4384 u100 100),Z7324,Z676⟩,⟨Z1490,Z5098,Z1490,Z1490⟩,⟨(R u49 Z2550 49),Z5870,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3464,(R Z6736 u74 74),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3739,(R Z6886 u74 74),(R u20 Z149 20)⟩,⟨(R Z965 u84 84),(R Z4577 u100 100),(R (R Z7645 u40 40) u98 98),(R Z965 u84 84)⟩,⟨Z1894,(R Z5469 u100 100),Z1894,Z1894⟩,⟨(R u127 Z2837 127),(R (R Z6126 u74 74) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3966,(R Z7037 u74 74),(R u15 Z315 15)⟩,⟨Z1248,Z4811,Z1248,Z1248⟩,⟨Z2102,Z5602,Z2102,Z2102⟩,⟨(R (R Z3119 u116 116) u122 122),Z6288,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z525 15),Z4148,(R Z7181 u40 40),(R u15 Z525 15)⟩,⟨Z1389,Z4975,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5742,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),(R (R Z6566 u98 98) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4436,(R Z7354 u98 98),(R u15 Z731 15)⟩,⟨Z1513,Z5126,Z1513,Z1513⟩,⟨(R Z2645 u116 116),Z5968,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3536,Z6762,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3603,(R Z6792 u122 122),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z4492,(R Z7436 u94 94),(R u15 Z759 15)⟩,⟨(R Z1631 u24 24),(R Z5153 u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2727 113),Z6024,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3816,(R Z6922 u98 98),(R u1 Z200 1)⟩,⟨(R Z1046 u22 22),Z4644,(R Z7703 u94 94),(R Z1046 u22 22)⟩,⟨(R u110 Z1952 110),Z5520,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u49 Z2914 49),(R (R Z6168 u74 74) u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4032,(R Z7095 u74 74),(R (R Z377 u24 24) u40 40)⟩,⟨Z1290,Z4855,Z1290,Z1290⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5651,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3190,(R Z6407 u94 94),Z3190,Z3190⟩⟩,⟨⟨(R Z590 u44 44),Z4320,(R (R Z7238 u94 94) u98 98),(R Z590 u44 44)⟩,⟨Z1410,Z5006,Z1410,Z1410⟩,⟨(R u49 Z2517 49),(R Z5775 u100 100),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3375,(R Z6647 u40 40),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R (R Z6829 u94 94) u98 98),(R u1 Z42 1)⟩,⟨(R u79 Z792 79),Z4522,(R Z7567 u94 94),(R u79 Z792 79)⟩,⟨(R Z1737 u42 42),Z5420,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2774,(R Z6059 u94 94),Z2774,Z2774⟩⟩,⟨⟨Z247,Z3858,(R Z6970 u122 122),Z247⟩,⟨Z1141,Z4716,(R (R Z7747 u98 98) u122 122),Z1141⟩,⟨Z2007,Z5541,Z2007,Z2007⟩,⟨Z2987,Z6204,Z2987,Z2987⟩⟩,⟨⟨Z406,Z4076,(R (R (R Z7118 u74 74) u94 94) u98 98),Z406⟩,⟨Z1306,Z4891,Z1306,Z1306⟩,⟨(R u110 (R u106 Z2375 106) 110),Z5677,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3249 127),(R Z6498 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4360,(R Z7276 u40 40),(R u15 Z634 15)⟩,⟨(R Z1442 u84 84),Z5032,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2537 113),Z5809,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3434,Z6718,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3701,(R Z6855 u122 122),(R u65 Z116 65)⟩,⟨(R u86 Z908 86),Z4550,(R (R Z7612 u40 40) u105 105),(R u86 Z908 86)⟩,⟨(R u52 Z1821 52),Z5445,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u86 Z2799 86),(R Z6098 u122 122),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u86 Z287 86),Z3884,(R (R Z6995 u98 98) u105 105),(R u86 Z287 86)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4748,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2071,Z5581,Z2071,Z2071⟩,⟨(R u127 Z3056 127),Z6246,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z473,Z4116,(R Z7150 u74 74),Z473⟩,⟨Z1364,Z4953,Z1364,Z1364⟩,⟨(R u110 (R u106 Z2391 106) 110),Z5719,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u63 Z3266 63),(R Z6534 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z683,Z4404,(R Z7332 u94 94),Z683⟩,⟨(R Z1494 u94 94),Z5104,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2594,Z5886,Z2594,Z2594⟩,⟨Z3491,(R (R Z6741 u40 40) u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3759,(R (R Z6891 u74 74) u98 98),(R u20 Z158 20)⟩,⟨(R u20 Z972 20),(R Z4584 u100 100),Z7652,(R u20 Z972 20)⟩,⟨Z1901,Z5477,Z1901,Z1901⟩,⟨(R u127 Z2847 127),(R (R Z6131 u74 74) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3980,(R (R Z7043 u74 74) u98 98),(R u79 Z328 79)⟩,⟨Z1259,Z4818,Z1259,Z1259⟩,⟨(R Z2108 u42 42),Z5606,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3128 63),Z6302,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4156,(R Z7191 u94 94),(R u79 Z543 79)⟩,⟨Z1394,Z4980,Z1394,Z1394⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z5748,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3299 127),(R Z6576 u40 40),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4452,(R (R Z7361 u98 98) u122 122),(R u15 Z741 15)⟩,⟨Z1553,Z5134,Z1553,Z1553⟩,⟨(R u52 (R u20 Z2656 20) 52),Z5983,(R u52 (R u20 Z2656 20) 52),(R u52 (R u20 Z2656 20) 52)⟩,⟨Z3542,Z6767,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3616,Z6810,(R u65 Z28 65)⟩,⟨(R u15 Z763 15),Z4500,(R Z7445 u98 98),(R u15 Z763 15)⟩,⟨Z1659,Z5161,Z1659,Z1659⟩,⟨(R u113 Z2738 113),(R Z6028 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3826,(R Z6926 u105 105),(R u1 Z211 1)⟩,⟨(R u86 Z1058 86),Z4680,(R (R Z7711 u94 94) u122 122),(R u86 Z1058 86)⟩,⟨(R u110 Z1959 110),Z5528,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u49 Z2926 49),Z6176,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u88 Z385 88),Z4040,(R Z7099 u74 74),(R u88 Z385 88)⟩,⟨Z1294,(R Z4859 u100 100),Z1294,Z1294⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5658,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R Z3200 u46 46),Z6416,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u108 Z601 108),Z4328,(R Z7246 u94 94),(R u108 Z601 108)⟩,⟨(R u20 Z1414 20),Z5010,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2525 113),(R Z5780 u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,(R Z6667 u105 105),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R Z6837 u94 94),(R u65 Z62 65)⟩,⟨Z811,Z4533,(R Z7580 u94 94),Z811⟩,⟨Z1785,Z5428,Z1785,Z1785⟩,⟨(R Z2778 u22 22),(R Z6064 u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z262,Z3864,Z6974,Z262⟩,⟨(R Z1150 u24 24),Z4724,(R (R Z7757 u98 98) u105 105),(R Z1150 u24 24)⟩,⟨Z2024,(R Z5547 u100 100),Z2024,Z2024⟩,⟨(R Z2991 u42 42),(R Z6210 u105 105),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4084 u100 100),(R (R Z7126 u74 74) u94 94),(R u1 Z415 1)⟩,⟨(R (R Z1335 u74 74) u94 94),Z4906,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R u110 (R u106 Z2379 106) 110),Z5704,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u127 Z3253 127),(R Z6504 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4368,(R Z7296 u94 94),(R u79 Z648 79)⟩,⟨(R Z1446 u84 84),Z5054,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u52 (R u49 Z2542 49) 52),Z5814,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3452,Z6722,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R (R Z6863 u40 40) u105 105),(R u65 Z127 65)⟩,⟨(R u20 Z923 20),(R Z4556 u100 100),(R Z7632 u122 122),(R u20 Z923 20)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5459,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u63 Z2811 63),(R Z6104 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u86 Z293 86),Z3902,(R Z7008 u122 122),(R u86 Z293 86)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4758 u100 100),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2078 u100 100),Z5585,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u127 Z3063 127),(R Z6254 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4132,(R (R Z7161 u74 74) u105 105),(R Z483 u42 42)⟩,⟨Z1371,Z4962,Z1371,Z1371⟩,⟨(R u110 Z2398 110),Z5723,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R u63 Z3270 63),(R (R Z6543 u40 40) u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z694 u46 46),Z4412,Z7341,(R Z694 u46 46)⟩,⟨Z1499,Z5111,Z1499,Z1499⟩,⟨(R u52 (R u49 Z2598 49) 52),Z5954,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3508,Z6749,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z163,Z3763,(R (R Z6900 u74 74) u122 122),Z163⟩,⟨(R u52 (R u20 Z979 20) 52),Z4600,Z7665,(R u52 (R u20 Z979 20) 52)⟩,⟨Z1918,Z5484,Z1918,Z1918⟩,⟨Z2855,(R Z6136 u74 74),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),Z3998,(R Z7056 u74 74),(R u79 Z340 79)⟩,⟨Z1265,Z4825,Z1265,Z1265⟩,⟨Z2205,(R Z5614 u100 100),Z2205,Z2205⟩,⟨(R u127 Z3152 127),Z6314,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4170,(R Z7217 u98 98),(R u79 Z556 79)⟩,⟨Z1398,Z4988,Z1398,Z1398⟩,⟨(R u110 (R u108 Z2491 108) 110),Z5752,(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,⟨Z3318,Z6596,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z745 79),Z4460,(R (R Z7377 u40 40) u105 105),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5138 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 Z2661 52),(R Z5988 u94 94),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3559,Z6771,Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38318 ok38318)
