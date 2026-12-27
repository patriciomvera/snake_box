import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s34013 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 134153572876356) (lf 57349)) (node (lf 1319069) (lf 963875884313002048) (lf 1319069) (lf 1319069)) (node (lf 1135011022429847708) (lf 1080969471201902644) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15906676933) (lf 81373255860236) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885787659) (lf 3440975) (lf 8117459208518689669180) (lf 2885787659)) (node (lf 127555698237576) (lf 927820693310439440) (lf 127555698237576) (lf 127555698237576)) (node (lf 1663051) (lf 860268902083624972) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 129752305074196) (lf 16980484269) (lf 16980484269))) (node (node (lf 79724123619464) (lf 13086654499) (lf 79724123619464) (lf 79724123619464)) (node (lf 30240126951443) (lf 8043600157037493141532) (lf 30240126951443) (lf 30240126951443)) (node (lf 16443482323) (lf 1099000916034355242) (lf 16443482323) (lf 16443482323)) (node (lf 2023543) (lf 1098976173398310948) (lf 2023543) (lf 2023543))) (node (node (lf 10537361555) (lf 878307491996762156) (lf 10537361555) (lf 10537361555)) (node (lf 12953526455) (lf 837764092583641132) (lf 12953526455) (lf 12953526455)) (node (lf 1843421) (lf 122609640079442) (lf 1843421) (lf 1843421)) (node (lf 9445872513900345131228) (lf 91265371340838) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1204363) (lf 3309861) (lf 15570108504) (lf 1204363)) (node (lf 1400995) (lf 1135020366734786638) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 7896071254737473241142) (lf 141300197728441) (lf 141300197728441)) (node (lf 9076870068535266164902) (lf 97865930522636) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559941) (lf 3318163) (lf 891820484265033796) (lf 15944059559941)) (node (lf 129205167055019) (lf 8855364976076177129488) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906463885) (lf 1062954524816015372) (lf 15906463885) (lf 15906463885)) (node (lf 8855513644349823500462) (lf 7305793440084505690132) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161436819) (lf 864780748316999696) (lf 14161436819) (lf 14161436819)) (node (lf 33538930286643) (lf 8043744272225569259548) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426915254355) (lf 1564760) (lf 65426915254355) (lf 65426915254355)) (node (lf 17248985321) (lf 1062957271447273508) (lf 17248985321) (lf 17248985321))) (node (node (lf 85837127663781805736280084) (lf 1008913530592428078) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399648923) (lf 9298023798844391161900) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 666607517547266056) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 7305739408983605051434) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9463472261) (lf 3326259) (lf 846774591849726002) (lf 9463472261)) (node (lf 127005338443943) (lf 1135039058432458864) (lf 127005338443943) (lf 127005338443943)) (node (lf 1459221259480481796) (lf 9298167921729048674362) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 7748515293456293724172) (lf 16846266603) (lf 16846266603))) (node (node (lf 11611119757) (lf 3285391) (lf 8707854103567829532742) (lf 11611119757)) (node (lf 59926403915789) (lf 8264898035527627112476) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465358) (lf 1062972117538930708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 828753594659684388) (lf 1990771) (lf 1990771))) (node (node (lf 10537312389) (lf 878301993364799516) (lf 10537312389) (lf 10537312389)) (node (lf 33538661720085) (lf 8855211866882985787432) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 122607492595762) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 129749620555812) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615939732) (lf 123156241842228) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738222026781) (lf 7084387489496965791790) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 9127460872) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 111062620389426) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 7231970454783723536440) (lf 11208351879)) (node (lf 57727112241161) (lf 8855193839290336739344) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973352519) (lf 8265123247394833252438) (lf 5973352519) (lf 5973352519)) (node (lf 13429788193594314407980) (lf 1098959680723779604) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11745222791) (lf 3219847) (lf 11745222791) (lf 11745222791)) (node (lf 25841409253391) (lf 7600842270470639566876) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223377) (lf 134155384815652) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 13288128548) (lf 16309182643) (lf 16309182643))) (node (node (lf 12416458901) (lf 837761900606865448) (lf 12416458901) (lf 12416458901)) (node (lf 101717107859607) (lf 7896071247040891846696) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 1099000917779185732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 120957419880486) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269903) (lf 1008913531129298998) (lf 1269903) (lf 1269903)) (node (lf 68723570810909) (lf 8855419035764380090414) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990819) (lf 8560136001704948105224) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 134152767569976) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155655) (lf 3391773) (lf 129755660517446) (lf 155655)) (node (lf 1319057) (lf 1008911880586788928) (lf 1319057) (lf 1319057)) (node (lf 516151) (lf 1080977167783411764) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 9395535884) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 3162451) (lf 7748542341442337062972) (lf 9597722763)) (node (lf 32438747488267) (lf 1134986279256490000) (lf 32438747488267) (lf 32438747488267)) (node (lf 14698537163) (lf 12818939916) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 801722102901522452) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 113260637044803) (lf 1204243) (lf 1204243)) (node (lf 92487031319406406334308386) (lf 7084387479601361141788) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16443400341) (lf 14966784056) (lf 16443400341) (lf 16443400341)) (node (lf 2023667) (lf 1044936275599491108) (lf 2023667) (lf 2023667))) (node (node (lf 12550627475) (lf 1008900885470511148) (lf 12550627475) (lf 12550627475)) (node (lf 12953526441) (lf 981879282806980652) (lf 12953526441) (lf 12953526441)) (node (lf 15101304989) (lf 1099008066416705644) (lf 15101304989) (lf 15101304989)) (node (lf 9335178535360133824700) (lf 101166478721066) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3424553) (lf 129757136912476) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 1080981569252753494) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620231151776) (lf 9298023804341949300790) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 132506789404841) (lf 9395896332) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 86321394720907) (lf 3473761) (lf 7748542345840383574084) (lf 86321394720907)) (node (lf 8633859947400709554314) (lf 9298122862643030704144) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906611341) (lf 860280997248581652) (lf 15906611341) (lf 15906611341)) (node (lf 13577380161132323242088) (lf 9002902902068126203924) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 29139004465157) (lf 963877532305375248) (lf 29139004465157) (lf 29139004465157)) (node (lf 33538661834789) (lf 8855446047466539712540) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003799) (lf 15570821224) (lf 65426781003799) (lf 65426781003799)) (node (lf 140753999134952) (lf 108857557303332) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 103914386186381) (lf 1135002774548742190) (lf 103914386186381) (lf 103914386186381)) (node (lf 102816351084699) (lf 8855419034664868462636) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287299617) (lf 846751500763168776) (lf 53332287299617) (lf 53332287299617)) (node (lf 2023663) (lf 7305793452179133595690) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 9002857882564526833714) (lf 13221601413)) (node (lf 127005875364007) (lf 7084252365015470014480) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839118407) (lf 8855365002464456196160) (lf 5839118407) (lf 5839118407)) (node (lf 16040943787) (lf 990868890010124300) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 3482023) (lf 115454627168336) (lf 3154255887)) (node (lf 11068532865973856059404) (lf 6715389547731715719196) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071978770998051014) (lf 122606955348004) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986896979) (lf 1098969576328445988) (lf 7986896979) (lf 7986896979))) (node (node (lf 1237127) (lf 927831143905607708) (lf 1237127) (lf 1237127)) (node (lf 93091568025198314593337364) (lf 837761893560385576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 67626072694859) (lf 1098983324385181746) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 1099005860212703268) (lf 16846250203) (lf 16846250203))) (node (node (lf 270363) (lf 138551552344116) (lf 270363) (lf 270363)) (node (lf 68723570860085) (lf 8855274920576303972398) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 129751499767816) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 120958225186866) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 7748515317645549535288) (lf 13356032135)) (node (lf 57728185999369) (lf 7600833256674315042832) (lf 57728185999369) (lf 57728185999369)) (node (lf 5973270537) (lf 8855446081551400173658) (lf 5973270537) (lf 5973270537)) (node (lf 16175177963) (lf 7305676346494193844244) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 11142328850567594819598) (lf 8855220867485170778140) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618214931) (lf 1004410480183771174) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727329300533) (lf 14764703780) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 87970997764232) (lf 963862690173468712) (lf 87970997764232) (lf 87970997764232)) (node (lf 7010591510958326464662) (lf 8855364989270316662824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 122608834773062) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 6936777503711955402790) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564823) (lf 864793393975787578) (lf 1564823) (lf 1564823)) (node (lf 139101174472891) (lf 9298239972726016966702) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258181) (lf 8560172030501967134728) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 115461338054716) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 14093533264) (lf 1138821)) (node (lf 15100813457) (lf 1135012670153392192) (lf 15100813457) (lf 15100813457)) (node (lf 1564855) (lf 1135024762163740724) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 76971182948364) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3342675) (lf 103359999246396) (lf 11476787339)) (node (lf 90068884532267569981440010) (lf 8264961079325340647440) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698504331) (lf 1004411577950584844) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 9002812830075578630164) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 734172510832263184) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 8855274910680699322396) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443285653) (lf 14966882372) (lf 16443285653) (lf 16443285653)) (node (lf 16577880279) (lf 103359999082532) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698373275) (lf 819750800632234030) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 6863008545114027376684) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 666607514057605128) (lf 16980353181) (lf 16980353181)) (node (lf 1007679) (lf 11409162282) (lf 1007679) (lf 1007679)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 134156257230956) (lf 1409359877)) (node (lf 1368103) (lf 1008926176385433690) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 8855446061760190873654) (lf 581699) (lf 581699)) (node (lf 15638241449) (lf 127552744914956) (lf 15638241449) (lf 15638241449))) (node (node (lf 11610988683) (lf 3162467) (lf 9002956971651933814852) (lf 11610988683)) (node (lf 33538124898341) (lf 9298167898639304491024) (lf 33538124898341) (lf 33538124898341)) (node (lf 129757137682572) (lf 1004400583371014164) (lf 129757137682572) (lf 129757137682572)) (node (lf 13577380161132188991568) (lf 1098959680724140052) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10182836931262867980292) (lf 1080953530431176720) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64324987412517) (lf 774711498374479912) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 16376127604) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999036600) (lf 111056580591652) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 103914654638221) (lf 105564055535668) (lf 103914654638221) (lf 103914654638221)) (node (lf 7010609527555859234970) (lf 819750793317351470) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095471648) (lf 91268592222216) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958079) (lf 93464394596394) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2617434119) (lf 3359035) (lf 9002902918560800620594) (lf 2617434119)) (node (lf 8486322021408760414342) (lf 8855139796094808195088) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 963883583311200390) (lf 8855446067257749012544) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9224444023324234301610) (lf 1062926485121859596) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301723143) (lf 3228021) (lf 120952453791824) (lf 5301723143)) (node (lf 130304812884109) (lf 7895981168451274506268) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092016033906830) (lf 105015708942372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 909820588183601188) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642899) (lf 1008895937198424092) (lf 14429642899) (lf 14429642899)) (node (lf 65424633258023) (lf 981877083783725096) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733373595) (lf 990896933999181884) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 8707628905994274553894) (lf 2072701) (lf 2072701))) (node (node (lf 188431) (lf 864791188510081078) (lf 188431) (lf 188431)) (node (lf 35738221977645) (lf 8043645202929371578414) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925351) (lf 801715505831755784) (lf 1925351) (lf 1925351)) (node (lf 17248952545) (lf 103366441533496) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9740061023700435124228) (lf 3342661) (lf 1098979471933440056) (lf 9740061023700435124228)) (node (lf 128105521160359) (lf 6862972500923845558288) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436383241) (lf 12818907144) (lf 5436383241) (lf 5436383241)) (node (lf 139104396091621) (lf 103364025614356) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10035389073414974177288) (lf 3383707) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 131403384938639) (lf 864776894657495068) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698602707) (lf 1099000915765919782) (lf 14698602707) (lf 14698602707)) (node (lf 13724936101522781798452) (lf 828760191729549348) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 101165808386184) (lf 1080956280485314600) (lf 101165808386184) (lf 101165808386184)) (node (lf 9076653868811560468630) (lf 8855446054063609479208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 1004418179181199434) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719085) (lf 7453331373773036159014) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140627507527822) (lf 963877535123947578) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 106115557073053) (lf 1135007169977434164) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315693605) (lf 8117459179931387346952) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 129754989428796) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 15838576720) (lf 1138823)) (node (lf 319523) (lf 981897979403911246) (lf 319523) (lf 319523)) (node (lf 11806492703664705601592) (lf 1135030259721961524) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 93467883945996) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3359067) (lf 1044938474623008828) (lf 13624500363)) (node (lf 102815948431499) (lf 8265006115321614434320) (lf 102815948431499) (lf 102815948431499)) (node (lf 15906463941) (lf 945860934504169484) (lf 15906463941) (lf 15906463941)) (node (lf 16040943791) (lf 846758099712180244) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 89619861766160) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376620322978) (lf 8855301932278463594524) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134154513055892) (lf 1564752) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577650871) (lf 1098981670956531748) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237020685) (lf 927837191689322542) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665770) (lf 8855274919476792344620) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778327) (lf 7231790284410349322248) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 134151828045866) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630618117) (lf 3457327) (lf 828760193340211250) (lf 4630618117)) (node (lf 56628540203047) (lf 1080987066810892384) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630403) (lf 9298023806540972556346) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 7305739392490930634764) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537279629) (lf 3244397) (lf 945864778902536262) (lf 10537279629)) (node (lf 59927477723179) (lf 6715371533333206204444) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523139655) (lf 122605479264276) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507124990184) (lf 9003056024455457079316) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10537312403) (lf 783715955829489692) (lf 10537312403) (lf 10537312403)) (node (lf 64325524332597) (lf 7600833269868454576168) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 882810542271004722) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 129749620490276) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730837) (lf 117658683621428) (lf 121508719730837) (lf 121508719730837)) (node (lf 9224227823600260169882) (lf 1135002771930906670) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 101164197019656) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067553) (lf 1062942977796276266) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 990889780731117618) (lf 9597689991)) (node (lf 22542605918217) (lf 7084306408210998558736) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436399685) (lf 9298140911126400680014) (lf 5436399685) (lf 5436399685)) (node (lf 68727060930661) (lf 891794094777729044) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745239183) (lf 3252619) (lf 11745239183) (lf 11745239183)) (node (lf 1062952877763674252) (lf 9297933718055750565916) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62128917192783) (lf 14965932068) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 11945787428) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659209) (lf 1135014318951071772) (lf 10134659209) (lf 10134659209)) (node (lf 93696104730989123407757334) (lf 7084387486198430908456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 122608700555332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 107763280150566) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319055) (lf 963877534855512118) (lf 1319055) (lf 1319055)) (node (lf 68723839311917) (lf 8265069182209072152622) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990891) (lf 7231970428395444469768) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 12348751928) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11342520453) (lf 3293515) (lf 8560172059089269456956) (lf 11342520453)) (node (lf 127555698237606) (lf 8264925050528321617936) (lf 127555698237606) (lf 127555698237606)) (node (lf 7047159889) (lf 1004411577682149384) (lf 7047159889) (lf 7047159889)) (node (lf 16175177901) (lf 9932767252) (lf 16175177901) (lf 16175177901))) (node (node (lf 79724190736521) (lf 3539327) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664227982) (lf 1008892084880834588) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698569875) (lf 1004410480452206634) (lf 14698569875) (lf 14698569875)) (node (lf 16980549875) (lf 945853783786012708) (lf 16980549875) (lf 16980549875))) (node (node (lf 6107144219) (lf 107213926858796) (lf 6107144219) (lf 6107144219)) (node (lf 35737953558569) (lf 7084333445201925619756) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832853149) (lf 122609640030288) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527069) (lf 8707709970787567370278) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6509830173) (lf 1080966176089964602) (lf 6509830173) (lf 6509830173)) (node (lf 864795044787617948) (lf 927847081589604404) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15906709733) (lf 1044909887320621064) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 13154058308) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 90117) (lf 3293461) (lf 13288210502) (lf 90117)) (node (lf 10805813393) (lf 963877535526600768) (lf 10805813393) (lf 10805813393)) (node (lf 1135012671898615964) (lf 1135012667535654964) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16443547845) (lf 7305577262904345001996) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033271307) (lf 3457359) (lf 8560181066288524214332) (lf 5033271307)) (node (lf 1400875) (lf 981863889644191760) (lf 1400875) (lf 1400875)) (node (lf 50033081278475) (lf 122604942032908) (lf 50033081278475) (lf 50033081278475)) (node (lf 9298240007368016167084) (lf 134150351650836) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87970662170764) (lf 10939293748) (lf 87970662170764) (lf 87970662170764)) (node (lf 32439150206995) (lf 8264961085922410414108) (lf 32439150206995) (lf 32439150206995)) (node (lf 14832787605) (lf 12819251250) (lf 14832787605) (lf 14832787605)) (node (lf 7986798647) (lf 846777889042399268) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361547) (lf 927836092177694764) (lf 10537361547) (lf 10537361547)) (node (lf 12416639145) (lf 864785690750517292) (lf 12416639145) (lf 12416639145)) (node (lf 16980386013) (lf 1062972121699680338) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131196) (lf 990883183661285414) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1335435) (lf 3326245) (lf 15838576728) (lf 1335435)) (node (lf 1466531) (lf 981902379597906006) (lf 1466531) (lf 1466531)) (node (lf 141300197728417) (lf 8043645207327418089526) (lf 141300197728417) (lf 141300197728417)) (node (lf 1908841) (lf 101164465455116) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 3375457) (lf 8117459212916736180292) (lf 24740957921293)) (node (lf 129205167022219) (lf 9298086833846011674640) (lf 129205167022219) (lf 129205167022219)) (node (lf 15906611397) (lf 1062972117002059788) (lf 15906611397) (lf 15906611397)) (node (lf 1974385) (lf 7748515297854340235284) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 878307490117713936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 9298122869240100470812) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587159) (lf 1826904) (lf 48934106587159) (lf 48934106587159)) (node (lf 17248985273) (lf 1098986069003108388) (lf 17248985273) (lf 17248985273))) (node (node (lf 85837127663781805736280076) (lf 1080959575597105187) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001394393267) (lf 8265069181109560524844) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 8117233999950018412552) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 846770193803214890) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 846774592386596914) (lf 10000343173)) (node (lf 100616656707719) (lf 6346382602065745772560) (lf 100616656707719) (lf 100616656707719)) (node (lf 1876165) (lf 9298239979323086733370) (lf 1876165) (lf 1876165)) (node (lf 15906726091) (lf 9002902897670079692812) (lf 15906726091) (lf 15906726091))) (node (node (lf 6346382602072256233604) (lf 3375473) (lf 945866977925791818) (lf 6346382602072256233604)) (node (lf 59927477723149) (lf 9297915703657241051164) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644900102929432590) (lf 1098983322371915796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913395) (lf 846767993437601828) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 837759151358033948) (lf 1237015) (lf 1237015)) (node (lf 64325524299813) (lf 9297933724652820332584) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398278219) (lf 1044940128856637490) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 134148203937828) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615939724) (lf 123158389325876) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311931) (lf 7896044228741662457902) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 9127526408) (lf 942187) (lf 942187)) (node (lf 2105597) (lf 11946033202) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 846777890384609336) (lf 13355835527)) (node (lf 31338833158153) (lf 6420241635954756255760) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047094343) (lf 9298140915524447191126) (lf 7047094343) (lf 7047094343)) (node (lf 13429788191944845590572) (lf 91269397528596) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13892706439) (lf 3375485) (lf 13892706439) (lf 13892706439)) (node (lf 61026049810471) (lf 7895990175650529263644) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965201) (lf 12819152934) (lf 7583965201) (lf 7583965201)) (node (lf 9224480056519836713138) (lf 13556596772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416360585) (lf 864783498371137576) (lf 12416360585) (lf 12416360585)) (node (lf 135802102669479) (lf 8265006128515753967656) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1004413780866187334) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 127554489745446) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564827) (lf 1080963977066709046) (lf 1564827) (lf 1564827)) (node (lf 68723570745373) (lf 9298140893534214635566) (lf 68723570745373) (lf 68723570745373)) (node (lf 8929278100447367282850) (lf 7305793433487435923464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 107764756545596) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3473693) (lf 134153707094086) (lf 155659)) (node (lf 1581217) (lf 1008913531800387648) (lf 1581217) (lf 1581217)) (node (lf 516143) (lf 1135020364117164084) (lf 516143) (lf 516143)) (node (lf 7986798631) (lf 801717702841630732) (lf 7986798631) (lf 7986798631))) (node (node (lf 10403029131) (lf 3227987) (lf 8117477222917199183932) (lf 10403029131)) (node (lf 58827831894059) (lf 7084369458605781860368) (lf 58827831894059) (lf 58827831894059)) (node (lf 15772278987) (lf 14966423564) (lf 15772278987) (lf 15772278987)) (node (lf 7449927727) (lf 7748434233061047418900) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422724115) (lf 123158389325859) (lf 3422724115) (lf 3422724115)) (node (lf 92487031301390908245950482) (lf 7600896313666168111132) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482309) (lf 12819333180) (lf 16443482309) (lf 16443482309)) (node (lf 2023655) (lf 1098979471933243428) (lf 2023655) (lf 2023655))) (node (node (lf 14698111123) (lf 1080958479508570156) (lf 14698111123) (lf 14698111123)) (node (lf 12953526441) (lf 1008900880973856812) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 5460866824533992112136) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872510601273245884) (lf 103365502009386) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 7158066364012550996100) (lf 3506473) (lf 134155183489116) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 1080981571400237142) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119008) (lf 8043708257722201391158) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257833) (lf 115458116829196) (lf 15638257833) (lf 15638257833))) (node (node (lf 95117487743115) (lf 3490145) (lf 107758045757508) (lf 95117487743115)) (node (lf 8633913990596238000266) (lf 8265123208911926280208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129757137682628) (lf 12819005460) (lf 129757137682628) (lf 129757137682628)) (node (lf 13577312605488510992464) (lf 7748542319452104507412) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1243008891726479364) (lf 981874338628845584) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 33538661834773) (lf 9298167905236374257692) (lf 33538661834773) (lf 33538661834773)) (node (lf 103366625961301253300994070) (lf 15571083368) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153056760913526968) (lf 1098987168514752548) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 121508719730843) (lf 100066497314868) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001260109995) (lf 9298140892434703007788) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095537232) (lf 882780298319003656) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2023647) (lf 7748515309948968140842) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221666949) (lf 3506487) (lf 7305793456577180106802) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 7895909104260166680592) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023109831) (lf 8043744292016778559552) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 1062926485121794060) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301739535) (lf 3506545) (lf 990907372917112912) (lf 5301739535)) (node (lf 103915460059277) (lf 6862963500321660567580) (lf 103915460059277) (lf 103915460059277)) (node (lf 999912930287337614) (lf 1564708) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986896947) (lf 11408850980) (lf 7986896947) (lf 7986896947))) (node (node (lf 1499287) (lf 963877533110681628) (lf 1499287) (lf 1499287)) (node (lf 1499191) (lf 864783491727261736) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1099000916571226162) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 1099008059235991588) (lf 16846250171) (lf 16846250171))) (node (node (lf 270351) (lf 837769597188259894) (lf 270351) (lf 270351)) (node (lf 33539064438813) (lf 9297996778346138517550) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990885) (lf 134149546344456) (lf 1990885) (lf 1990885)) (node (lf 2105585) (lf 127555295051826) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 8560172056890246201400) (lf 7305658333200028598407)) (node (lf 10920724715757726105608) (lf 7895981161854204739600) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7047012361) (lf 9298239996915272777818) (lf 7047012361) (lf 7047012361)) (node (lf 16980484331) (lf 7748398204264028389396) (lf 16980484331) (lf 16980484331))) (node (node (lf 44531361882121) (lf 3506557) (lf 44531361882121) (lf 44531361882121)) (node (lf 96218744414351) (lf 9297942725255005323292) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470512453668972421186) (lf 122606687289382) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1675407238955417700) (lf 15570108452) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 101165808402580) (lf 981877088682983464) (lf 101165808402580) (lf 101165808402580)) (node (lf 9076653869361651925158) (lf 9298086847040151207976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 1062972120894373958) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245757) (lf 9002812839971183280166) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1826967) (lf 878307492936286266) (lf 1826967) (lf 1826967)) (node (lf 103916399599773) (lf 837769590141796404) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047258149) (lf 9002893888271801679880) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 12617187388) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 720976) (lf 1204357)) (node (lf 15101075617) (lf 1135014321366990912) (lf 15101075617) (lf 15101075617)) (node (lf 1564847) (lf 1008926169741606964) (lf 1564847) (lf 1564847)) (node (lf 15638257863) (lf 945832893064970252) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3359063) (lf 990895278289190972) (lf 13624270987)) (node (lf 102816082665643) (lf 8855256889685120040976) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772246155) (lf 909832137485139980) (lf 15772246155) (lf 15772246155)) (node (lf 16175194319) (lf 6936804515414115024916) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 756694357259911184) (lf 10403094675) (lf 10403094675)) (node (lf 133602945163411) (lf 9297996768450533867548) (lf 133602945163411) (lf 133602945163411)) (node (lf 134155184259268) (lf 13289119814) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577880247) (lf 990895278289027108) (lf 16577880247) (lf 16577880247))) (node (node (lf 8043618171440365453450) (lf 837765199141748782) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064487979) (lf 7084369473998944649260) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353181) (lf 6272559592575707807752) (lf 16980353181) (lf 16980353181)) (node (lf 974959) (lf 11409227818) (lf 974959) (lf 974959)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 6936804531906789441586) (lf 2483101701)) (node (lf 30239724216359) (lf 1080983768276009050) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 8043645209526441345082) (lf 614467) (lf 614467)) (node (lf 16175145129) (lf 129751768203276) (lf 16175145129) (lf 16175145129))) (node (node (lf 95117487743109) (lf 3309923) (lf 8707854102468317904964) (lf 95117487743109)) (node (lf 24741897609229) (lf 9298239956233342550032) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970471896088716) (lf 860288693830090772) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132507192107241) (lf 990873288056700948) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1243022086335799300) (lf 1134996725959720976) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 64324987412501) (lf 6715389554328785485864) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 16376389748) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753864818872) (lf 115454224498724) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 121506840682637) (lf 105557613084724) (lf 121506840682637) (lf 121506840682637)) (node (lf 9224227824150620029098) (lf 864786790262145070) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471083827036192) (lf 6936723444023752441864) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 9445859000902036996286) (lf 990885382684540970) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4764917767) (lf 3391803) (lf 990889780731052082) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 9297861653864642740240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 9298167925027583557696) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 9932406804) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 3277173) (lf 127550328864848) (lf 5301985295)) (node (lf 103365704237196) (lf 8043555121041219354652) (lf 103365704237196) (lf 103365704237196)) (node (lf 6510223439) (lf 122608700391460) (lf 6510223439) (lf 6510223439)) (node (lf 16846332147) (lf 93463857414180) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159239) (lf 1008913529384468508) (lf 12282159239) (lf 12282159239)) (node (lf 65424633258007) (lf 1008898681950601256) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407855819) (lf 1098983325056270396) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019293) (lf 97867675353126) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 86441664369572614215221262) (lf 878307492667850806) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 35738221977629) (lf 8265006131814288850990) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990887) (lf 7748434226463977652232) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 107764488110136) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9731907719) (lf 3162443) (lf 7305793462074738245692) (lf 9731907719)) (node (lf 128104447402121) (lf 7084333429808762830864) (lf 128104447402121) (lf 128104447402121)) (node (lf 7047159877) (lf 14966390792) (lf 7047159877) (lf 7047159877)) (node (lf 16175177957) (lf 107762072190996) (lf 16175177957) (lf 16175177957))) (node (node (lf 10035389081661512728588) (lf 3408255) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 855780147877691534) (lf 927827290380206108) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 12819185706) (lf 16309215443) (lf 16309215443)) (node (lf 1675407238955302964) (lf 846774590507466788) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 1269787) (lf 1134999476013858856) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 9298167911833444024360) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 122609103208522) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719037) (lf 846767994779959334) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1318945) (lf 981886984287633466) (lf 1318945) (lf 1318945)) (node (lf 139101174472877) (lf 864793387331960884) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852564549) (lf 8560181037701221892104) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 134153036005436) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 16375513168) (lf 1204359)) (node (lf 352291) (lf 1008919577168183374) (lf 352291) (lf 352291)) (node (lf 96718788228421268288241696) (lf 1135039055815114804) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 6936741460621285212172) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 9003002003250161090620) (lf 7453250302387237781643)) (node (lf 129205167038635) (lf 8855301925681393827856) (lf 129205167038635) (lf 129205167038635)) (node (lf 13624713357) (lf 1004418175020449804) (lf 13624713357) (lf 13624713357)) (node (lf 16040911055) (lf 8117414150532183326740) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 107212047810576) (lf 14161207443) (lf 14161207443)) (node (lf 1089971177395601554) (lf 9298023790048298139676) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098999269451923604) (lf 1826896) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577896681) (lf 891820483057057828) (lf 16577896681) (lf 16577896681))) (node (node (lf 51131384569877) (lf 963865988708352046) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 9297996777246626889772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 7453151213295266594824) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 6936777505910978658346) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483200005) (lf 3506479) (lf 7748461271151486107698) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 1080987068958376032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 8043708259921224646714) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 846753701128798220) (lf 7315742763) (lf 7315742763))) (node (node (lf 11611021453) (lf 3260781) (lf 108857557385286) (lf 11611021453)) (node (lf 59926403964941) (lf 6862945485923151052828) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806795) (lf 122605479329812) (lf 61028331806795) (lf 61028331806795)) (node (lf 140753663541484) (lf 765703198936973348) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537312389) (lf 89620667072540) (lf 10537312389) (lf 10537312389)) (node (lf 31339638464533) (lf 7895981175048344272936) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 1004410480989077554) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 134148203872292) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730829) (lf 117660831105076) (lf 121508719730829) (lf 121508719730829)) (node (lf 1548349) (lf 8043600166933097791534) (lf 1548349) (lf 1548349)) (node (lf 140752589668512) (lf 103363220307976) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067521) (lf 101167015591986) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 1098976173398622258) (lf 10134560903)) (node (lf 57727112241189) (lf 7600815242275805528080) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973270597) (lf 8855446074954330406990) (lf 5973270597) (lf 5973270597)) (node (lf 68727060930605) (lf 81369229459476) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892722831) (lf 3309943) (lf 13892722831) (lf 13892722831)) (node (lf 1062952877763674252) (lf 783712100559470620) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412305) (lf 122609640030244) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 12348489764) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416376981) (lf 774711505823563816) (lf 12416376981) (lf 12416376981)) (node (lf 101717107957927) (lf 8043618178033072422952) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 990899676335603775) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 108862791794726) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564833) (lf 981884785264377910) (lf 1564833) (lf 1564833)) (node (lf 68723839311901) (lf 9298086850338686091310) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 7305757404690416893960) (lf 1925315) (lf 1925315)) (node (lf 3260675) (lf 120958627840056) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11342585993) (lf 3342667) (lf 7453376421863937851452) (lf 11342585993)) (node (lf 127554691580040) (lf 8855220860888101011472) (lf 127554691580040) (lf 127554691580040)) (node (lf 5973352457) (lf 122604673957896) (lf 5973352457) (lf 5973352457)) (node (lf 16980484325) (lf 9932832788) (lf 16980484325) (lf 16980484325))) (node (node (lf 88520417976457) (lf 89619861889040) (lf 88520417976457) (lf 88520417976457)) (node (lf 8781505959233624260750) (lf 1080949679992504348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 1004411579963850794) (lf 16309182611) (lf 16309182611)) (node (lf 16980549861) (lf 97862440861732) (lf 16980549861) (lf 16980549861))) (node (node (lf 3959644179) (lf 819749701120606252) (lf 3959644179) (lf 3959644179)) (node (lf 35737953542185) (lf 8264925065921484406828) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353243) (lf 14965997648) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527037) (lf 9002857875967457067046) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4362346513) (lf 1135009371618508858) (lf 4362346513) (lf 4362346513)) (node (lf 1135012671898730668) (lf 963875879145439284) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16443580645) (lf 1062924286098604040) (lf 16443580645) (lf 16443580645)) (node (lf 3490065) (lf 120959433146436) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 13288276038) (lf 155653)) (node (lf 12953329821) (lf 981890282822516800) (lf 12953329821) (lf 12953329821)) (node (lf 532543) (lf 981897974504865844) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 666609716033650700) (lf 1892455) (lf 1892455))) (node (node (lf 2885902347) (lf 3490127) (lf 8707755018878469062716) (lf 2885902347)) (node (lf 32438747504683) (lf 1008885487811067920) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175328513094792527882) (lf 860280996711710732) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 6936777493816350752788) (lf 1957999) (lf 1957999))) (node (node (lf 87970662170760) (lf 102265520676922) (lf 87970662170760) (lf 87970662170760)) (node (lf 63225878454323) (lf 8855256896282189807644) (lf 63225878454323) (lf 63225878454323)) (node (lf 16443400389) (lf 14966734898) (lf 16443400389) (lf 16443400389)) (node (lf 7986667575) (lf 101160438923300) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550643867) (lf 963864889196724268) (lf 12550643867) (lf 12550643867)) (node (lf 12416639145) (lf 927836086473228332) (lf 12416639145) (lf 12416639145)) (node (lf 15101304989) (lf 129757338239064) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345000124) (lf 8707854085975643488294) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597579) (lf 3162407) (lf 16375513176) (lf 1597579)) (node (lf 29140078370853) (lf 1008923975214694486) (lf 29140078370853) (lf 29140078370853)) (node (lf 869299194305118368) (lf 8265006136212335362102) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7584161833) (lf 103363488743436) (lf 7584161833) (lf 7584161833))) (node (node (lf 9887652990688889487364) (lf 3408225) (lf 8560181070686570725444) (lf 9887652990688889487364)) (node (lf 6862972516324592599178) (lf 8043744265628499492880) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832672909) (lf 1098983321835044876) (lf 14832672909) (lf 14832672909)) (node (lf 62129722695761) (lf 7453376399873705295892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 927831143100301328) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 8265123215508996046876) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254343) (lf 14765514844) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443580601) (lf 909835981346619428) (lf 16443580601) (lf 16443580601))) (node (node (lf 86322065875085) (lf 1080959579020197934) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399583387) (lf 8855364991469339918380) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 8707529810309797806088) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 8117414162626811232298) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 8117414167024857743410) (lf 13221568645)) (node (lf 127005875314855) (lf 6420169578360718196752) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613957) (lf 8043708263219759530048) (lf 1613957) (lf 1613957)) (node (lf 15906726059) (lf 945832893065330700) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3408241) (lf 990902974870585418) (lf 1171471)) (node (lf 11068316684945203691532) (lf 6420241642551826022428) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 131405532717255) (lf 1099000914557960212) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 91264834125860) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838921751) (lf 864780749122306076) (lf 5838921751) (lf 5838921751)) (node (lf 64325524299797) (lf 783718697629237288) (lf 64325524299797) (lf 64325524299797)) (node (lf 67626206978123) (lf 1062954527366152242) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 1044956066809085988) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414155484147122316) (lf 131952334995508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 33539064504365) (lf 8043618181331607306286) (lf 33539064504365) (lf 33539064504365)) (node (lf 106994141370981130044981282) (lf 120955406614536) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 115460666966066) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 9002857885863061717048) (lf 11208417415)) (node (lf 57728185999397) (lf 774698304234946576) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436399625) (lf 9298167937122211463254) (lf 5436399625) (lf 5436399625)) (node (lf 13429788193594314358828) (lf 6936723450620822208532) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892968591) (lf 3391869) (lf 13892968591) (lf 13892968591)) (node (lf 11142112669538808283150) (lf 8043564128240474112028) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62128917192721) (lf 14966636582) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 655396) (lf 2007157) (lf 2007157))) (node (node (lf 12416458889) (lf 878307491728326696) (lf 12416458889) (lf 12416458889)) (node (lf 100617327796375) (lf 9298023796645367906344) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 122608834707526) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852565098911132447113276) (lf 129753513033766) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1826971) (lf 1135007172595253302) (lf 1826971) (lf 1826971)) (node (lf 106115557187757) (lf 8855446057362144362542) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315726437) (lf 882780299124572168) (lf 7315726437) (lf 7315726437)) (node (lf 3490055) (lf 108864268189756) (lf 3490055) (lf 3490055))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 13556645962) (lf 77978150488493595035746308)) (node (lf 1843361) (lf 1080969474624847936) (lf 1843361) (lf 1843361)) (node (lf 1581247) (lf 981902372551442484) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 846753699786424332) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3277139) (lf 8707773033276978577468) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 7600878292670588829712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893197963) (lf 860285394758287372) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 801722103438393364) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570207763) (lf 123156241842243) (lf 5570207763) (lf 5570207763)) (node (lf 92487031319405306755432466) (lf 7896044218846057807900) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832672917) (lf 12617244732) (lf 14832672917) (lf 14832672917)) (node (lf 2023639) (lf 891816085010481188) (lf 2023639) (lf 2023639))) (node (node (lf 12550627467) (lf 1135001675037114412) (lf 12550627467) (lf 12550627467)) (node (lf 1581241) (lf 1080958476085526572) (lf 1581241) (lf 1581241)) (node (lf 2072797) (lf 630578717038575624) (lf 2072797) (lf 2072797)) (node (lf 1056891) (lf 107763548586026) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1089541) (lf 3162411) (lf 129757942218856) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 1135024766928781398) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 8265069186607118663734) (lf 1597507) (lf 1597507)) (node (lf 16175145189) (lf 9395961868) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731940491) (lf 3514795) (lf 1044942872669454404) (lf 9731940491)) (node (lf 8633913991695749628042) (lf 9298140877041540218896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120959836651660) (lf 14966489108) (lf 120959836651660) (lf 120959836651660)) (node (lf 13577380161132323242064) (lf 81369766690836) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1243022086335799314) (lf 1008895936393117712) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 64325524299827) (lf 9298239962830412316700) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215151126) (lf 15839256684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753999134904) (lf 111056043720740) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 88521223348365) (lf 102265520603188) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001260109979) (lf 8855446056262632734764) (lf 138001260109979) (lf 138001260109979)) (node (lf 106389051217826615441096736) (lf 891787497707962376) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2023615) (lf 9002902914162754109482) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617319431) (lf 3211577) (lf 7748515314347014651954) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 8043483056850111528976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127007486173319) (lf 8265123235300205346880) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846250155) (lf 1098955282677628940) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723147) (lf 3539313) (lf 1062964968028782672) (lf 5301723147)) (node (lf 130304812884139) (lf 7084324429206577840156) (lf 130304812884139) (lf 130304812884139)) (node (lf 1071978770998050958) (lf 1826852) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255332403) (lf 846770192460890148) (lf 8255332403) (lf 8255332403))) (node (node (lf 1761431) (lf 981874339434151964) (lf 1761431) (lf 1761431)) (node (lf 31339772796967) (lf 927833887449972776) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 891817742196850748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 93469628776486) (lf 16846119099) (lf 16846119099))) (node (node (lf 221207) (lf 878304194132918326) (lf 221207) (lf 221207)) (node (lf 68723570860077) (lf 7600923345159537033262) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876163) (lf 7231925392399170682888) (lf 1876163) (lf 1876163)) (node (lf 2105569) (lf 129754318340146) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1122313) (lf 3260741) (lf 7453376419664914595896) (lf 1122313)) (node (lf 10920940896786378440712) (lf 8264916043329066860560) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5973352517) (lf 9298240000213807661152) (lf 5973352517) (lf 5973352517)) (node (lf 139104127639725) (lf 97866467393556) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10035172900632860393480) (lf 3539325) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 131403384971431) (lf 819740897712701468) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470512451469747699730) (lf 1044957720237375526) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1675407238955417652) (lf 15838576676) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 101165137297544) (lf 1008898686447255592) (lf 101165137297544) (lf 101165137297544)) (node (lf 9076653869361651925142) (lf 8265123222106065813544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846287716380) (lf 1099000917913403462) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139105067180221) (lf 6936804525309719674918) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1564815) (lf 927843788759089210) (lf 1564815) (lf 1564815)) (node (lf 139100906021037) (lf 864791188308672564) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852630117) (lf 891787498379329544) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 120958896275516) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 14764703824) (lf 1335429)) (node (lf 1335331) (lf 963883580894396494) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 1080983764853276724) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 76971719819276) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476885643) (lf 3424599) (lf 1062952873400860732) (lf 11476885643)) (node (lf 96218878664843) (lf 7600923328666862616592) (lf 96218878664843) (lf 96218878664843)) (node (lf 8634058124478159274122) (lf 1004413776973873164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 828743700665794580) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 774708755769425936) (lf 12013707411) (lf 12013707411)) (node (lf 133603213598867) (lf 7600923335263932383260) (lf 133603213598867) (lf 133603213598867)) (node (lf 120960373522580) (lf 14966898758) (lf 120960373522580) (lf 120960373522580)) (node (lf 16577781975) (lf 1044938474622779428) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 864786796906020910) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 8855256905078282829868) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 81372987424776) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 127554758180906) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 7231952437086679138354) (lf 1409392645)) (node (lf 56628003282983) (lf 1135026963804553306) (lf 56628003282983) (lf 56628003282983)) (node (lf 680003) (lf 8265006138411358617658) (lf 680003) (lf 680003)) (node (lf 1080992019110461608) (lf 134149814779916) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731940485) (lf 3342691) (lf 9003074065242245660740) (lf 9731940485)) (node (lf 59926403964965) (lf 6346436651858344083484) (lf 59926403964965) (lf 59926403964965)) (node (lf 129757137633420) (lf 860290892853379092) (lf 129757137633420) (lf 129757137633420)) (node (lf 141303419347177) (lf 1098959680724205588) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10537312403) (lf 756694358065217564) (lf 10537312403) (lf 10537312403)) (node (lf 33538930286629) (lf 6862963506918730334248) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951430) (lf 860288695843356722) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 5906235428) (lf 2056315) (lf 2056315))) (node (node (lf 103914386137229) (lf 107215269134388) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029082) (lf 981880382318608430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668572) (lf 93467615510536) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105473) (lf 1062942977796210730) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4765048839) (lf 3440955) (lf 1098976173398556722) (lf 4765048839)) (node (lf 1384489) (lf 6346436645261274316816) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 9298239982621621616704) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930667) (lf 801722100888141844) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731956875) (lf 3309941) (lf 1044956066809086032) (lf 9731956875)) (node (lf 129754989961386) (lf 8264916049926136627228) (lf 129754989961386) (lf 129754989961386)) (node (lf 7583965263) (lf 122608834625572) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 945849385739436068) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642887) (lf 1080953531236483100) (lf 14429642887) (lf 14429642887)) (node (lf 65424633159703) (lf 1080956277062271016) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 1004411581708681284) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 101166210285606) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319067) (lf 927841589735833654) (lf 1319067) (lf 1319067)) (node (lf 68723839311925) (lf 8855301942174068244526) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892547) (lf 801715506368626696) (lf 1892547) (lf 1892547)) (node (lf 17248821441) (lf 108863999754296) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11342520455) (lf 3244363) (lf 882808886963765308) (lf 11342520455)) (node (lf 128105521160329) (lf 7600842263873569800208) (lf 128105521160329) (lf 128105521160329)) (node (lf 5973254153) (lf 860288693024784392) (lf 5973254153) (lf 5973254153)) (node (lf 16980517101) (lf 108861583835156) (lf 16980517101) (lf 16980517101))) (node (node (lf 10035389081661512728584) (lf 3473791) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1071961176664260774) (lf 963856087936040988) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 860285396771553322) (lf 14430134419) (lf 14430134419)) (node (lf 16980549875) (lf 891810587452260388) (lf 16980549875) (lf 16980549875))) (node (node (lf 1946378259) (lf 783720904101576748) (lf 1946378259) (lf 1946378259)) (node (lf 35737953558581) (lf 783720896652492844) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810651) (lf 1062972121162809418) (lf 1810651) (lf 1810651)) (node (lf 141304224653501) (lf 8117414160427787976742) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214830097) (lf 1008908582051905594) (lf 2214830097) (lf 2214830097)) (node (lf 139101174472861) (lf 1008908577555300404) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852564517) (lf 8707754990291166740488) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 108864805060676) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 129756465823826) (lf 1335431)) (node (lf 417827) (lf 1008919579315667022) (lf 417827) (lf 417827)) (node (lf 11806492703664705601568) (lf 7084387493895012302902) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781927) (lf 765688907835981836) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3490139) (lf 7453376426261984362564) (lf 1155085)) (node (lf 129204227498123) (lf 9298023783451228373008) (lf 129204227498123) (lf 129204227498123)) (node (lf 15906611403) (lf 122604942458892) (lf 15906611403) (lf 15906611403)) (node (lf 16040911023) (lf 8560136008302017871892) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 819744752043212816) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376418857106) (lf 8265069172313467502620) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134155184144532) (lf 14094426194) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577896633) (lf 945863679390810148) (lf 16577896633) (lf 16577896633))) (node (node (lf 51131384569869) (lf 981880387217866798) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550600218) (lf 8265006130714777223212) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 666607517010395144) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 801734197529428010) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630683653) (lf 3522863) (lf 9002839868166017318962) (lf 4630683653)) (node (lf 100617059377319) (lf 1135030262339436640) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 8265069188806141919290) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 8707709956493916209164) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 3309933) (lf 1044943972181082182) (lf 10537246853)) (node (lf 33538124849165) (lf 7084306414808068325404) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523139599) (lf 1044940126843371540) (lf 44535523139599) (lf 44535523139599)) (node (lf 140753663541480) (lf 11140382756) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1286293) (lf 107212853116956) (lf 1286293) (lf 1286293)) (node (lf 64325255864357) (lf 8043555127638289121320) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 1004411580500721714) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 1098993765584617508) (lf 16980599027) (lf 16980599027))) (node (node (lf 6936696433977169445004) (lf 119857706909748) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738222026805) (lf 8264961095818015064110) (lf 35738222026805) (lf 35738222026805)) (node (lf 876645) (lf 107761266884616) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 103366038880306) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 8560280139982768406578) (lf 11208302727)) (node (lf 31338833174537) (lf 7895963147455695224848) (lf 31338833174537) (lf 31338833174537)) (node (lf 7047012421) (lf 9298167932724164952142) (lf 7047012421) (lf 7047012421)) (node (lf 68726792429613) (lf 81369766330388) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 129754989961356) (lf 6862972507520915324956) (lf 129754989961356) (lf 129754989961356)) (node (lf 62127843434513) (lf 14965997604) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 12616957988) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416376969) (lf 92369915904040) (lf 12416376969) (lf 12416376969)) (node (lf 101717107957911) (lf 8264979106917989695528) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 1062972120760156228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 11140726822) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826977) (lf 981891933365026870) (lf 1826977) (lf 1826977)) (node (lf 33538661785629) (lf 9298122879135705120814) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925283) (lf 846751502642413576) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 127555697705016) (lf 3285391) (lf 3285391)))) (node (node (node (lf 756683911430455428) (lf 3359055) (lf 891816085681651772) (lf 756683911430455428)) (node (lf 1044936279962468488) (lf 9297942718657935556624) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7047094281) (lf 122604674023432) (lf 7047094281) (lf 7047094281)) (node (lf 139104127590573) (lf 120956211920916) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 720655664502898824) (lf 92369916026920) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1466419) (lf 1134992876326256668) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 122606955724842) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072821) (lf 990889780730806308) (lf 2072821) (lf 2072821))) (node (node (lf 3959644171) (lf 837764099630121004) (lf 3959644171) (lf 3959644171)) (node (lf 1405154423445291048) (lf 9297942734051098345516) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14832853149) (lf 129757338239056) (lf 14832853149) (lf 14832853149)) (node (lf 139104664395965) (lf 8707745999584586399782) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6509830161) (lf 927847087293972544) (lf 6509830161) (lf 6509830161)) (node (lf 1135012671898730652) (lf 981890277923356724) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638241477) (lf 1098953083654438920) (lf 15638241477) (lf 15638241477)) (node (lf 3522833) (lf 127556503011396) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90119) (lf 3375389) (lf 127556637229126) (lf 90119)) (node (lf 15100813469) (lf 981891934036115520) (lf 15100813469) (lf 15100813469)) (node (lf 516155) (lf 1008919572671742004) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 7748299120674179547148) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033517067) (lf 3539279) (lf 909830484191166524) (lf 5033517067)) (node (lf 58827026571307) (lf 1080943082922737680) (lf 58827026571307) (lf 58827026571307)) (node (lf 12175328519691862294538) (lf 1004396184787566604) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 7305712375291212873748) (lf 7584211023) (lf 7584211023))) (node (node (lf 87970662154376) (lf 105564055560256) (lf 87970662154376) (lf 87970662154376)) (node (lf 63225878470707) (lf 9297978754052024352796) (lf 63225878470707) (lf 63225878470707)) (node (lf 14161584277) (lf 12819300408) (lf 14161584277) (lf 14161584277)) (node (lf 13798700558169410289718) (lf 990893079265738788) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14698127515) (lf 981879287706239020) (lf 14698127515) (lf 14698127515)) (node (lf 1515703) (lf 963864884029063212) (lf 1515703) (lf 1515703)) (node (lf 16980386013) (lf 134155384815704) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513899808129212) (lf 97867943788586) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335443) (lf 3326247) (lf 127558113624156) (lf 1335443)) (node (lf 55528357437477) (lf 1008923977362178134) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231151800) (lf 8855301946572114755638) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175145191) (lf 107761535320076) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887652997285959254020) (lf 3440993) (lf 9002902928456405270596) (lf 9887652997285959254020)) (node (lf 8633913991695816810658) (lf 8265105194513416765456) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15906414733) (lf 122605478903828) (lf 15906414733) (lf 15906414733)) (node (lf 111225898279995991999184976) (lf 891794095985967124) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 29139004465171) (lf 963859940119330832) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864371) (lf 8855419025868775440412) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106488855) (lf 14967079004) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248886969) (lf 108857020432420) (lf 17248886969) (lf 17248886969))) (node (node (lf 103914386186389) (lf 1080959575597277230) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001394393259) (lf 8855401020266358947884) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555800657) (lf 9127100424) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056383) (lf 8707709972986590625834) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 8560136024794692288562) (lf 10000375941)) (node (lf 100617059360903) (lf 702640710196887568) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 8265069192104676802624) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 76971720179724) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973575) (lf 3457393) (lf 9002956974950468698186) (lf 1140973575)) (node (lf 11068532865973856059428) (lf 774704901304713244) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 113813078204559) (lf 122606686879780) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 1062940778772611108) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237139) (lf 878307490923020316) (lf 1237139) (lf 1237139)) (node (lf 64324987297813) (lf 819747494782468136) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398212635) (lf 1062972119552196658) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 1098999263142838308) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117414157133615890572) (lf 138549404860468) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 33539064504349) (lf 8264979110216524578862) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 127552476479496) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 11946098738) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 7305793459875714990136) (lf 13355901063)) (node (lf 57727112224777) (lf 7084324422609508073488) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047159879) (lf 9298239994716249522262) (lf 7047159879) (lf 7047159879)) (node (lf 139104396091627) (lf 93468420816916) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11142328850567594852366) (lf 8264925057125391384604) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 1004400584578973734) (lf 1728595) (lf 1728595)) (node (lf 68727329415221) (lf 720932) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 828750302433935496) (lf 927833893154439208) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 135801968418983) (lf 8265069178910537269288) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 1004418178912763974) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792886373586534460) (lf 134151559610406) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237135) (lf 1135014320695902262) (lf 1237135) (lf 1237135)) (node (lf 106115557187741) (lf 9298167915131978907694) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852597349) (lf 882780299661443080) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 12617121852) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 13556711498) (lf 1106053)) (node (lf 12953329809) (lf 1080971125838446656) (lf 12953329809) (lf 12953329809)) (node (lf 1564859) (lf 1008923970718318644) (lf 1564859) (lf 1564859)) (node (lf 16040927463) (lf 891789696731217932) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3293523) (lf 945859281344397372) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 7896026197850478526480) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15772377291) (lf 860290892316508172) (lf 15772377291) (lf 15772377291)) (node (lf 16175194347) (lf 8560090972305744085012) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570453523) (lf 138549404860483) (lf 5570453523) (lf 5570453523)) (node (lf 102816619585683) (lf 8264979100320919928860) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443482261) (lf 13154902084) (lf 16443482261) (lf 16443482261)) (node (lf 2023607) (lf 103359462211620) (lf 2023607) (lf 2023607))) (node (node (lf 14698111115) (lf 95668450787374) (lf 14698111115) (lf 14698111115)) (node (lf 1515689) (lf 1135001672419278892) (lf 1515689) (lf 1515689)) (node (lf 1810589) (lf 76974940848136) (lf 1810589) (lf 1810589)) (node (lf 1056879) (lf 108863060230186) (lf 1056879) (lf 1056879)))) (node (node (node (lf 872488965) (lf 3309867) (lf 134155988795496) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 1008926174237950042) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 8043744286519220420662) (lf 565315) (lf 565315)) (node (lf 132506789388457) (lf 120955675049996) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10537246859) (lf 3539297) (lf 8117513256112264724548) (lf 10537246859)) (node (lf 1417261) (lf 8855446040869469945872) (lf 1417261) (lf 1417261)) (node (lf 129755929673868) (lf 860285395295158292) (lf 129755929673868) (lf 129755929673868)) (node (lf 13577380161132323209296) (lf 990873288056635412) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1243022085866012676) (lf 1008913528579162128) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 29140480991253) (lf 6420241649148895789096) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215052822) (lf 15839518828) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135256306679992) (lf 945866977925742628) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 103914654638229) (lf 105557411659811) (lf 103914654638229) (lf 103914654638229)) (node (lf 138001260044443) (lf 9298239971626505338924) (lf 138001260044443) (lf 138001260044443)) (node (lf 106390194929471084095537184) (lf 74772696563720) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958111) (lf 909820588586516522) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764803079) (lf 3326265) (lf 7748524321546269409330) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 8264843985735028801552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575865442498) (lf 8855419045659984740416) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15772246187) (lf 9002956940865608237068) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239495) (lf 3178869) (lf 1098993765584617552) (lf 3154239495)) (node (lf 130303739125901) (lf 7600833263271384809500) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071978770998018190) (lf 122607492284452) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 891806189405683748) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159251) (lf 981891931620196380) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 963862685005807656) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 105015977574460) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 6936741474914936373286) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 221199) (lf 864791194952532022) (lf 221199) (lf 221199)) (node (lf 68723570860061) (lf 7896071250339426730030) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 7453286321284087955464) (lf 1876131) (lf 1876131)) (node (lf 2105537) (lf 134152364916786) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2751602697) (lf 3293509) (lf 891813886658396216) (lf 2751602697)) (node (lf 10920940896786378424328) (lf 8855211853688846254096) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7047094341) (lf 105012487553032) (lf 7047094341) (lf 7047094341)) (node (lf 15906726061) (lf 101165002326036) (lf 15906726061) (lf 15906726061))) (node (node (lf 82209907356971112272592904) (lf 3359103) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 131403384971407) (lf 837755296490618908) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512453668770955282) (lf 1062972118746890278) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1675403390463279156) (lf 16375513124) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 101165808402568) (lf 1008913530189774888) (lf 101165808402568) (lf 101165808402568)) (node (lf 9076653869361651826838) (lf 9298140890235679752232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 122609103142986) (lf 15101305051) (lf 15101305051)) (node (lf 139105067049149) (lf 7231970444888118886438) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1826959) (lf 963872585778118714) (lf 1826959) (lf 1826959)) (node (lf 139100906021021) (lf 1080963973643681844) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 891787498916200456) (lf 7315693637) (lf 7315693637)) (node (lf 3260685) (lf 127555966140476) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 15570108496) (lf 1597573)) (node (lf 303139) (lf 963883583041880142) (lf 303139) (lf 303139)) (node (lf 11806208975238779568160) (lf 1080987063388209204) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 91268860657676) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 3473751) (lf 1098981670956695612) (lf 13624369291)) (node (lf 129204361732267) (lf 7896071233846752313360) (lf 129204361732267) (lf 129204361732267)) (node (lf 14832722117) (lf 122604942393356) (lf 14832722117) (lf 14832722117)) (node (lf 16040943823) (lf 846758099175309332) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 783715955024183312) (lf 14161191059) (lf 14161191059)) (node (lf 837769598262853778) (lf 8265006121918684200988) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134155184259220) (lf 13557555274) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577781943) (lf 1062952873400696868) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537050976269) (lf 878307492130979886) (lf 33537050976269) (lf 33537050976269)) (node (lf 67623924949035) (lf 7084387488397454164012) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 6567707497755597504520) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 129753781469226) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483134469) (lf 3408175) (lf 7305739413381651562546) (lf 2483134469)) (node (lf 30239724199943) (lf 1135026965952036954) (lf 30239724199943) (lf 30239724199943)) (node (lf 1614019) (lf 8855301948771138011194) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 7305712370893166362636) (lf 1925227) (lf 1925227))) (node (node (lf 95118293082253) (lf 3178861) (lf 9002920943954426413126) (lf 95118293082253)) (node (lf 33538124898317) (lf 756690502795198492) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 1004411578487455764) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837160) (lf 8560280123490093989908) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1220755) (lf 774708756574732316) (lf 1220755) (lf 1220755)) (node (lf 33538930286613) (lf 7084324435803647606824) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917328870719638) (lf 860290894866645042) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615707) (lf 120952453726244) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572181645) (lf 113260637044788) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150619963546) (lf 1008901980485484590) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709958095008) (lf 97865662087176) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658067569) (lf 9002956957358282653738) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 79187223900077411688054791) (lf 3473723) (lf 9002956961756329164850) (lf 79187223900077411688054791)) (node (lf 31338833174565) (lf 756683905725431824) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466157489704943750) (lf 9298122896727891165262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792478765) (lf 846758097832935444) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731956871) (lf 3342709) (lf 1099008059235991632) (lf 9731956871)) (node (lf 129753983303820) (lf 8855211860285916020764) (lf 129753983303820) (lf 129753983303820)) (node (lf 5436465169) (lf 122609103093796) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 93464394285092) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 1134996726765027356) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 8264961092519480180776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855771) (lf 1004413780731969604) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366077) (lf 103365233573926) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319063) (lf 963870386754863158) (lf 1319063) (lf 1319063)) (node (lf 35738221912093) (lf 9298023799943902789678) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892515) (lf 8707664918298619166728) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 12348686392) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9731907717) (lf 3260747) (lf 8117450201319434911804) (lf 9731907717)) (node (lf 101166412513416) (lf 8043564121643404345360) (lf 101166412513416) (lf 101166412513416)) (node (lf 7046995977) (lf 1004410478170505224) (lf 7046995977) (lf 7046995977)) (node (lf 139104396091565) (lf 111060607123476) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10035389081661512712200) (lf 3506559) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1071961176664260750) (lf 981870486713958428) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309248211) (lf 1004400584847409194) (lf 16309248211) (lf 16309248211)) (node (lf 2007283) (lf 97861903990820) (lf 2007283) (lf 2007283))) (node (node (lf 3959660571) (lf 94568939159596) (lf 3959660571) (lf 3959660571)) (node (lf 31339772813353) (lf 6862972516317008347180) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353243) (lf 1099000918181838922) (lf 16980353243) (lf 16980353243)) (node (lf 141304224522429) (lf 8560136018197622521894) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 4362346525) (lf 1008913531397734458) (lf 4362346525) (lf 4362346525)) (node (lf 139100905906333) (lf 1135009369000722484) (lf 139100905906333) (lf 139100905906333)) (node (lf 6778560549) (lf 74772696924168) (lf 6778560549) (lf 6778560549)) (node (lf 3408145) (lf 13153992772) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 14764703832) (lf 1597575)) (node (lf 1368227) (lf 1080977171206242382) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705568800) (lf 7600923349557583544374) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 765688908372852748) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559947) (lf 3277149) (lf 891820483728162884) (lf 15944059559947)) (node (lf 102816082649227) (lf 8265069165716397735952) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832722061) (lf 990896930777956364) (lf 14832722061) (lf 14832722061)) (node (lf 16040714415) (lf 9002857866071852417044) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 837759150552727568) (lf 14161240211) (lf 14161240211)) (node (lf 8929061901273685835922) (lf 8855364982673246896156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587207) (lf 14966997074) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577798329) (lf 107758045659172) (lf 16577798329) (lf 16577798329))) (node (node (lf 85835946946058649289785356) (lf 1008901984982138926) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399648939) (lf 8855301941074556616748) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 7748299118475156291592) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 6936804527508742930474) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 7231970451485188653106) (lf 4630814725)) (node (lf 96218610196615) (lf 1135030264486920288) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 8855446063959214129210) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 7305793435686459179020) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988677) (lf 3342701) (lf 1062958370959065158) (lf 11610988677)) (node (lf 59927477723173) (lf 8043537106642709839900) (lf 59927477723173) (lf 59927477723173)) (node (lf 43435743043599) (lf 1062954525352886292) (lf 43435743043599) (lf 43435743043599)) (node (lf 140753663525096) (lf 801731996492808228) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1220741) (lf 819744752848519196) (lf 1220741) (lf 1220741)) (node (lf 64325255864341) (lf 8264916056523206393896) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288983) (lf 1004413779524010034) (lf 6510288983) (lf 6510288983)) (node (lf 16980599019) (lf 120952453791780) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117288054694580748428) (lf 119859854393396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738222026797) (lf 8855256906177794457646) (lf 35738222026797) (lf 35738222026797)) (node (lf 942181) (lf 108860778528776) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 107764085456946) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 9003056040948131495986) (lf 13355786375)) (node (lf 57728185999399) (lf 8264898028930557345808) (lf 57728185999399) (lf 57728185999399)) (node (lf 4765294601) (lf 9298239990318203011150) (lf 4765294601) (lf 4765294601)) (node (lf 13429734148749317144620) (lf 1044916484390027284) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13892706443) (lf 3187075) (lf 13892706443) (lf 13892706443)) (node (lf 1433647) (lf 7084333436405832597532) (lf 1433647) (lf 1433647)) (node (lf 7584096337) (lf 129757338239012) (lf 7584096337) (lf 7584096337)) (node (lf 16846315699) (lf 13153894436) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805747849) (lf 819747502097350696) (lf 10805747849) (lf 10805747849)) (node (lf 135802102669491) (lf 7600923341861002149928) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 1098986074036666436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 11140792358) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269911) (lf 1008906383028650038) (lf 1269911) (lf 1269911)) (node (lf 68723570810925) (lf 8265123225404600696878) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990851) (lf 8117414143935113560072) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 129754720993336) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1138699) (lf 3408207) (lf 7748524327043827548220) (lf 1138699)) (node (lf 1044936279962468488) (lf 864770297587728400) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7047159817) (lf 1062972116733624328) (lf 7047159817) (lf 7047159817)) (node (lf 15906676909) (lf 127553281785876) (lf 15906676909) (lf 15906676909))) (node (node (lf 720655664502898824) (lf 94568939282476) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 32439284441139) (lf 7084369465202851627036) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832787653) (lf 1062972119015325738) (lf 14832787653) (lf 14832787653)) (node (lf 2007269) (lf 1044932977064558628) (lf 2007269) (lf 2007269))) (node (node (lf 6107389979) (lf 864785697394393132) (lf 6107389979) (lf 6107389979)) (node (lf 12953526455) (lf 819749693805723692) (lf 12953526455) (lf 12953526455)) (node (lf 139103053766813) (lf 134155384815696) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104127525053) (lf 8707773021182350671910) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6510092321) (lf 927848738507571264) (lf 6510092321) (lf 6510092321)) (node (lf 9298023808194401632412) (lf 1008911876090232884) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16443613413) (lf 666609713080860684) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 129755526299716) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p34013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487e1058428a43b46dc46a521b8cce19c42f142f18f660bc40f8521980d2187c22b521781c2037401552158baa007c127521388221c3c0a5836c9cfb16543e085ae9c5f39f47f681971c5d484620980d92239483e0fb83c102ee0682906c18f01aa07c2905c1f9115e0684407c869101d47ee0ff91faa41308240b352078e860eca2d9c5950b654816348868f0bc5480e208814b06d148063cc87a10f0147fe21e84370a3147f62d090f723e21c5429d51678f8a459c8f785e2a3f716543e085af22ea43c28fcc43b0c9e178a1dac40f076947de0ea81df02cd20c642d8830a3eb47ac8f9c20103be07028f8c05d04a147be30e86190f6547b614983b28617087418551eb8402059a8f4c2c31c11479e3a183b4a2cf1f148b347e991421fa28f2c20902dd478e0a5836ea3c310e43098452a3bf087c30a824ca227032420486890f7a13948bd86af106b444c41a51dd81920ba2365c60b0d960d442e2823b0fc622d21dbc40f076d476e2078743076d47660c281c2a3af193c04c82aa85f3104c17c51d59c32389415c8e32a3a70bd48e8c69d0d32178a8e7c21b01020a3a416c2bb1059454631d821b01024544147910f0fd547363d087970e61472e3db8760a393053429c51c7881e1b4c36b83b8a20f10cc31e91072381471601c91bea38707540ef8168a383086c043828ea37f17bc220482d8bde18ec217821b010200e4147882d088121be450886ea37b07540ef816ea377043401d8347225e46e6892812ea36f228440151b590e2201642d8804a367081c3d287970b1216e28d8c5d10ba61d3a87bc61f21ed46be344840b01920b9a462c8e511ce23128d6c3f523571f24214441d8f7210140ff83d9083946a6344865b0d59469e3dd841aa34b16543de84e50b61468e1078428a2a302048a8510d8bda44328d0d10f1031467e363810b025e0c2c85ac1070ffd3c8e8c387c30f6516ee3ea85ba907f1c7c39387b2820f237c41f4101820e076408045bb8b3a084c2dd40ff8412036c07f4f219e4217d42f890b49e433c842f68f2282e33b7c12c8f5882db05b40eb8170a33b048427e435788120d5a8b8c40522e13e7610d821d1f39466e015910106260db28ccc4050f7a45cc8bd919790ba46564788834a327394c12c8e62a32322948c7c8e710114636105918b829a05ba8c4c7bd0b2a1a1c26186af222621f28c3c73f0e7a178a8c2cee51eba09646e0424f843e093a87bc21f21ed10ae206842aa307073c07951818e8215fc3c3517f82f215328bec6890d5d45ee344823305d113362d180e5099945e63a284f70ab945de2ca81ff22e216c48bac865115722b4455517388120de48b8c1ff083d45be0238111005545b60a5820b06fe05ba8b5c73b02fe0e6a8b4c40f0e96459e34787b2a2cb167c207874d0f65458e37e8784838f1b84090831a838b07140ea81c6a29f17148a78662a2c30ccc0858130a2bf17ac116515d812a175c2ea85d1055a062401547e7903623843f3515b8d2a1aea8acc343057e08ba399c7430f651cbe39987990e5d455e3e28780a2ab22e440e51538eaa198a8a8c02f01d602928a7c8b711be22c28a6c7550de1452e10b8037058208ba8a4c6a5228f18e432f5145841605aa8a1c20102d5069606181a5035a07c28a0c3a503e122e646c88b8a27b06c407d80c2905b44f441647dd8fba234c378513f8e32055c1b6513b811644ea89ec8df10d544ee044913982be05640f851378be600f422051358d6a1acc3d951338dbe1d3418e5131821a04c2897c5f5068e08ba896c71902ae14e2895c1f903a616bc40888f1114544a621a86c5021a13ba893c131224b207c400c8c1100121ce053887311be1faa891c71b0e421eca890c6930d75447e0ec81d705f21ea41b7511d8d2a0be2332c08d018519862ce85ba8b7b19942de8660a237058435fc15b03e11ae635c879b0d7d446631c86628223044c08881f0a22f20fc46f88ce899b1a7c26642f788260bda3c5c5a30d3e13423c4c7890f2e1e2a872c22321c9209e2d184cc8fc71f8c41351158f2a1abc477911391e2230a888c8df10e53b4631d86391da1443e46f882ca21318ec884510d8eae198a885c14d03e1213e3f1884e911b1f74446488b90ea23644455109916e198a883c4850fc220ba43cc87311be22da179c41305e51f863f08878904b237c412510591521fe646487f8a20705440aa802aa203054c0a7802aa1ff05240a3802a8853103421450fd8e82061c2ae50fb819203d287cc6bb0bf21af287bc06904a143d62cf8489099943ce42888f111c543c6202841ca1df045418d50ed9c320b047cb50eb9c123bb415d8ecaa1d3087c17582a4a1cf0b0471a50e5822a1b5c18d50e383ae077c0e150df83b207840e1422b842e08aa81ec21f0ba60c441294f0b9e16437c81e4d919b22438c19083351ded438e82083231e1d437e86f8f1906464122785cf0b06720c8419a8f00a0cb419419c83351ddd43863cf8797030a0ed286fc327067a3bca831cedd06623ef281ed0631e173c2c19683431de13c2e78583292079419676d83431fc1418e7819033066241926ffcff10d4a3fba6c8d0391e0a0ca48314d8d8f3e1e746c5c06100ca07c2018c0311b1600bc0198dfe9b1700c46c880371b1500c601880350076363286ec2c30572386286dc2b9057e3b2a86cc1ff0835) (ReplayFast.packedGroup 6 0x11ac35752cb8faa084c95c52c981924b1e878927701e54b0e3a392c2a58b035c08252c383120c541dc52bd8d124af2960c0d9257f0a4c17b52bda4f64aee92b86aca5730e2421552b7901e23b295ac2c11c394ace0bf873b0739387e70f82c11f714ac637c8780a55f05fc2a652ad83b2079c0b452ab8412040a954c05d049d4a9e34980db2242040c2508826a54b48cc2d85183a306068a951c1c907394a8630a824ea53f49dc878529d840e162c2dc529b8b0e16e28f6c20723d94a660c3855ea52f1a1c260529582f215a4949c7370a994a46244855ea51f1dec28e528da2aa198a936c1f924d94a2e0609289840204f40df5287891a026a927c739229a1a2414288c3232a214492782e6a50b036c941c0b902054a0646586aea4ff1224358c1910e9a157a355c6b10f1e1aaa93ec1f90b6149ee0fb92798f7e43c293bc7fb10c949d62d084f121f949ce06c82f6a4e31f04878526f833239fa936d1a52322068a935c675224149a606c9246a4cf1f048789265a2ea16c2931c0cb09814986065922ca4bf036c90c525d918e1aba92dc0bb0969496634384490985495e43388cca4ab08442dc5253a49216ca928c7551b91493e0e7839ca49b478c03e524b8b62492645588caa48f1a5417b52458d3e0bda921c20d0cc1490634682e8a47f03d491ed1a90d5d48ee0d180f710171fe440552398e6e152a91bc8c50ec548d60f3816ea4671d8c918c8d3114948be8d2922da20a03d2906c2611dd547f605c81bea3db16242dc4831906220528f4c13702d5478e02c805b03e147760068812a3a7082c21551bf83a622c28ddc0f30d5a46a63fe88cca34f1a4c267519f815e00aa8cdc0cb01e9462676f85f31ddd45fe34a82f4a2ef0484370831ca2e71d842f68762a2cf087c8b342f188260bc20d2c0470349458e208919aa25716548955161843e47f28afc41123c51b2e10c86caa2a7104c8e95151843a467a8a6c7b7235144f62f6914ca25f17b48a9511f880a45da883c4d9231143662cf920c91f30aec8a848f7810e441a47ac2bf23d123ce20591dc91e3104c8f648ef880a469a473c2172375239621791be91c3165c8bf48df83b6447a46ec03b225d236e10b915e91b31f048b948c9808244f2456c03d22c122863e191628453085c114441f880a107a173c40b05cd0a3e10d828e8523086c148428d84360a3244ec1fb21f516c62ca85b086b310241ac423b843208ea174c40b05d10b9620582e4890b10cc2424399880e0e62116c217045908be10b822e861b08741864309843a0c22434c40521b1106e202841a8833101420c4417880a105a220c42f088113b621a84ec89d710d4275454d8b2e1532260c59b09811f9643487e490cf21a4433483d90d220f23fec8690ff9074e45681d280af22b402b480d915a2032442c8ad1109216e456889c8ff722b43fd482390b6208a3f9c85b0fe5210642d8840801b228400647f191421fc2447c8a1111d231e46488c6910723244414839919220e2421c8dd1085225646e889491a7239c472489b91ce226a429c8e710a520ce4738832902f23c440b47df91e21f7a44cc8f11131224e478889290fb23c443e485191e22142422c8f11089230646088d2913f230444f487591b221d23f6c8d90fd92136470884c8b8b237c2e247d791be1f5a444c8df11111e5647a8794916b23e43ca48b391e61e52458c8f70f29205e47787948e0f236c38345c59162171240ac8b50b89204e45985c483a720540e948119026074a3f2c81703a51f7e40881d280af1f9402b400d8fbe00323edc7db00191f663ec800c8faf1f5c006480983f216542d888a511ce20240bb81a111ca1ce43b088a311e22144199839aa2b3085c2f691588737101c1cd439d880e0e722a5c5970a9514b62cc852c8a571664295452f8b3214ba261c59b0985121e219848689df10d427745af8b2a16ba2d5c5950b5516b62ca85ac9cfb07fc73e5207881e481a8f8c21f23e147262d091c8a3f308848fc51e7881e479a8d2c1fd234945c63e09170a38318f48e0519d8dc2467289bc42f226d452e2f8914aa267088c899516b880e45aa8bcc59f22f14476209911ca1fb15fc87e42f588260bd217dc41305f513462d184d0854b088415242a984420aa2153c221054d15662cf8558892b10ec24a50ef844643ba265c5a3099513262d184c8899f168c267436b88220daa1b7c41106dd0dc620883708773103c1dc43b3881e0eca1d8c40f0761094610f8250849b087c1264253843e094a155c221055543a604890e8862f088c18b431b84460c6a27ec43d09f9092e10f824a88ab10e422a453d8b4214f229dc5a10a7514e62d0853886d310441b4436d88220db218fc223063d0c661118318863b088c18e42ad84420ab222bc43908ad114e21c8452889f10e422744518872114229ac5a10a6914de2d08536884f10342134425881a109290cc69321e915862cf85608abb167c2ae455b8b3e156a2afc59f0abd16de2ce85b68b6b16742da45b98b3a16e2909c4392431475e1c39212a35b08848eb4205840a46b2896c5a12259071e11181c6a27f104489f522b8d2a1af2914c10500c2093a401c8a1100604ba414c8dd105147f60a691fd02d1212646e8848a22f445c1855221a4421bba913c6950d6d48961048104a44706140de522190de2352214c2050851)) (q (ReplayFast.packedGroup 6 0x50d63df92c783f64b1aa19c221043e0bd2a18c7cb0c661ada36dc6df0db550be39c8762a0e33a5483883471e094de6015921726f150b601d8228a8571f4492a429785ee0be414b82410bc550a6106814d0b721e6429d54278d12138c35754258422508e3e88660a8430764413541f8ca61aea999c0d3266550760a68168a7331e643d486b6912f159439b87b903f24c5c1f09398912702e410181c28f1f032c44b88931106228c261878f2809506e10584248fcf1f9c116541983221d342ae54178f861bf4396539b8f724e6aa0ac7cd0e59504e06a80d70055081e2c287cd040d50460c18181268301dc9a0540f841a1f1c94d5277a4ee107aa06c1770e720e6a9c4c2132711502e3dc85650b61081e10385b8a8131f3433054078f8250126c6c79b1b1a0be29a6c1fd09b64d32a02c1fd09c216caa01c705028a0d62a00c38b27f14c461f1828526214ffe2b581a2a7fb214c45953fb84c63baa9fcc7cf08554fde776826520594fd66dc8fdd04ce3b6a8b7c08d044245ba58fc4df09a62c7a711ce2305823b6a5d5d3f31756159c56c53f38aca15ac56953f19dce408c1608e2ca7df1cdc95250e79dde439c81853ed823e046c0f853eb89e214d29f4c1c323b2060c15553e7881e06140f853e58f2e1d1c3a590f90bc514ae0f08447098e14ac273855aa7c704f40b441418b1e050409c802aa6c30aa434b9360a7c31a7c9efc0e5099d4f761598ccaa50f060c06f9286a7b73b7471282b31f154e3e0a2938ea7b30efc9ebc28525654f569d08f0aa7a70e749e890f0a4e30a141df873b02fe49c41ce93d190a6217a9e7c08d279b191415453cba32e0b9a99cc3ef26714f260ff9270a5ef15ec97b53c7830a479a9e2c1fb235e1efc8ca885d083d4f0e0518e08a6ff1cec9bf533b902e4cea8c1c1f50ff620348c153c1819607d426d9317277f4414079534b8f7a07f49a553bd828a1c140e9884b06ad4eee070824705f14ee609b813f00550c1618283030fb622342774811902203ca9dbc04101854ed62788538a7574eac0c58316a7231a7c9c853b385e6079c1b853ab838e4eac18c53b18c9a0aaa9d7c7370ec54e069c081a0a75b0cc46e553ab8dbe1572899c7a122660db29d4c88311514e9e06083eb23b104e60c08139037d4e9617f916aa7470bfc1cd53a1822a0c5a9cfc1570a754e760a6853aa73716bc9ccd2310ec14e5e09e81c0a54b1ee49525395a42e0be29c9c43d0876156a9c8c0e505f14dfe14291af26fe0e728cfc58f03be05240a392890282467a9c7c70506ad4e3645185b0a70f12440c7855ea3d347a40b7816d027e43fa8f4c07500f243fc8f4802aa67f1a1c3fa87fb10fa232c99f52f989124e1a8ddc7b703ea196c05191ba91034be4440538b831607c29c4c7d50b714e1e3cb879b270b157c0f08826a6ef1e643cd9376a7074adc0d1527f8aea49fa9c0c80d10b14dfe4298836a6fb011c332537b808e030a404c56b10114de614a82f6a6eb07842af47e1847a0bd417987a926e9181e26184c10c0e1f842435377847a0be49bac1e706dd4dce8db882ea6e3187c0348454a6df08cc1bb8f54a6db13c422a524581ca49129b5c00d105d05d60938174a6d321d43ec53678a2212d2986c20726194cc62079330a6cb010c8f1802aa6c7078408253618c9e209a948c74125214d7e33b86baa6bb216c0bc873703a6148c2a5535b829605aa933c1ff24cd4d6606a8102a6af08040e15355913622929a9d0f126a3068c9a7c80d10c94d3606580f2a6971a1c06591baa693406415f8ee4a68f3f9c71482bd1dc94a763e3929ca57f1e8c95f51a38fa6468a987c177261d4d160c0818300554d0e0c481f0a61f0f3c987534180e600aa99fc4c308ce1aba8d5c20f235520463fc8810a67b226c43f533b91861ab299cc18523b54cb634480c9114622a48ca87f9118e46bc99680f28f0f1e643d08786917f1fcc45f5337850a3e2a99ac7110f654cce34684c0a6631d1c1da86db8db61eca997c68d05cd4cb615d86aca657219445585b28fc31f8440953298072029a993c64d05594c963a583b685b31a0416c532389e215743d08538a6431f5c40c822ea63f032434491baa63b0f6c3dd90f0a63707d498b868b879e1a2a98cc0c901e54c5e2b587b90b614c563e4921ea2fb22a446387f911464654064868922fa23cc13080f4a5bf0f6c96f53138f460eda988c177261f1ce41ce530d8fa216e2985c645054d442e2d0910aa6131f448f653078f764c0a982c7d30d794c0e87887632603234c42f52ff827604d401552fd8f8a49aa97dc28507394be644a852ea5ef1d0497ac18725214bce0c39288a4a7494c3564141817a05040df52f189021302974c0a325d14bbe3e3858724a94bb617982f90d320aaa975c82310e14ba6064828501e646bc973d1950fe94b960f38166a5c744041b752e181a6130a96fc1f70ad64b4296ec7d325714b6e3a68560a573082c95c417582ea0682936c1f909ca028c8d2926d1152073c3fc80f2816702cc055802aa5b314fc22492d78e0a051429747038cf21ae2345c73902ee101c2b587b903f2165445188a510a2463c469839d073606840d187630ec245cc040863b0d8e042c32f88b7221e041c2e2828d06161c0c3458816a5ab01ec969c20901f94b462729266a59f052c1b652638d0e498a966c0cb0986) (q (ReplayFast.packedGroup 6 0x34549098ce4aa2304940f581dd02d1543e1f78784a24b4494a84550d8b42168c9098d14a897512c116550b8dfa100aa84c03b025d541e04682a8aa0b35ec2318d68992b12e46024c87990e537c64a550386360ee26bacd750a86360a635cc6b1659540663684d318bd203e40788b4a9ff0e4441654fd88ba3442635cc6b0ace31b267fc2c1056633faa7dd4e519a953e62f5822aa9ef19141554e7d83fe1f0420f91751cf91f6e2198239021e1f6aa75d4eb29eb1e743d58728a9e7151c2a291bea33b16842cf919ca9e3191434154eba9d632b211cc543047153be36b94ed822a0c72a75cd2b29d3144468884731a4520562fb8814991f1b5c647488d8b2607023edc88d0fb5539e3ec8875191921ce4398486a9cb16842d18d488fbb1f74436512f857644baa71c5d909f953861c883fca9bf167c2d194dd8132193c24a54db8dae0c72068c0190185033606680d10fad5366469875ea9af16842cf9118a9ab16842cf85a3089e11442e880190929534e1cf83f8a97b00fca5e54d1825e4874378532f81a64cbaa66c1f928e616c2a65c6750d6d2c862d0859f0aca15ac59053cb81a61a349e55485a4ba107aa3ac7bd09ca4694a39d2490d5d4ff639d93fd2749510e3df8418a4bb4974431535383fe1f0439b856507aa50e4981d3010ec1467608b84fca23310f48ce4d53868e08b26a4c05f08a135163dd87372605350e3668739061934de105838d085534d610f827899eb1f2c39847338f8a1cca661c38306dd32fe08586c7066604bc85a830c997b1f3492a4cb585822372659c5c309dd327e15e8c9e8fdf20043f74caf8e821562652c5d304a1327e1a08197224e08ba64cc2a90ba2093a647c39f0639323604186390909320631d82bb239d22461ad831a900b201444848ada372452a40ac03f045d1de614c818d07610c1e410886f007e17dc2204237999634e4687803f0bee0c1c3bc8815191a320464794cd065e042c1178819104220744118107236e22e4098819b046e327c18685010d9e326240ac815115a0ca41978cb4915b342c2fb803f194920562fb803f195e34dc1a08ca48ef317dc01f8779115a20546528d36995305a413a816a902b17dc01f88151aa63296a3994ca990b1f042d848159956342c08586c70bee00fc40a94ca915b1de42fb803f191a320464794cd194a042c11786c7102b2064410881f020e46dc460830d115a0f3c37843079912332c6878d39060e0b44659851d05a2103c2069474860f0c1c3bc8d2d190a17dc01f9473290a08ba3bcc815195e0d1c6a44307990a32f41838cbf065e3512183c5f7007e11044388823060e32bc65482b50ef10c1e197830719e932f62fb803f28e632f2183c2b5060d32f6207840d045e0abc37e83fa9967103c2069442994317d4363822d0616041c40c4c9383ee4d4a642c2cb28b52056198832f198508e608782388ef317dc01f8ce3045e08ac191825b19661c9465e43078bee00fc671844110e2208c117822b0676096c69a87251a8508e636784ee846f0e4c6498c85021610bc2088413081a066c1e783c1193e4464650877918522f5c1838ce30432103c2098239046e20543eb863700fe0ab2a67c40f081a2e045c183c1158d533615782b1057e3214a348ca0a99708bc15782b128b633caa64d473045d198e31d8662a98f0f0c5c1484190822052a62c65305a9530e098880110da1102402c805025d2fae2078411081a2fac5f683c115d953062a184ee9a7334e466554bf8dde48740984d3985fa52fc2fb85f51a7152fe68794b7195651bca5f8347226e21b446086ef0d8a347232fc63b0cbd52fea5d8d30a97b51cc11554bb881e1044a3154b980420c5a297c52f088e133aa5bc40f08224e82a39d473104152d6160822aa25f18ec89754b38106150c24354a3a2aa197aa42c2b519e5338e67194a3290a344c2318d18a947528c69454b19a1e129c6964c93990a524c64954af814e22fc88c54ada2221212a55c82f0fe2517a8ccc0d3233152a6086812ea94f1d54a3f54a583d2076c0b754a38822338c20991df04e207a40ed94a184e605baa4fc75b28fd52762ec82ac906318f441891c0a937443c1475481881e104420982a729020a92a4cd43b106a23caa4bc86d0d8e23043774d5f8036094a69cc40f0822357ca318d38814b020405254958ba2094aa49c40f0826524632780990559523e31e8484a91b179c1999444a91717d4198822ca913166c06981d2a8b3042c1979458a90f1e9c0f185050a161572a42c4110826520e30f806904a552062e8801904a551fe2f8822f22aa4462a3ed34f034151ee0419470a8f3017c22a5477810e18f424354758efe06ec1ff547390de1102a38c8210fe2029aa37c40f082251b609086e1063d51ae3f680a4a8b7103c209945aa8d3103c209930aa8cf1b1c0859465825e487437754638dae0c62a30c3c117ed517e04080a68fdb1fb440e545d95e22bbc1e18afca8b702341525459825e449446d5453821a514aa28c03b28a1515e3098454a8ab1b3c08784eca8a700ec2fa9451a37208b2a27c22f289b1bbca25c8c1103d51263a89447832a0ff2a22c6c70ddd510e3bd83faa80b4414a0254418f3e1eb4394543f8822104ca1ec05d049550ee34486aca8730f544774407880e1ce440b54378786051438282ff06ea0d5c477884510b9) (ReplayFast.packedGroup 6 0x4a12af2c4f709121562af1c63f0d05578610f822306d5577e3249506a70350341e78177270154c634d9530abbb1e6c3d486f7071e1cb2aedcad707b62ebaaecd5d10bc5575e1f08accabab1bdc39655d389e6055629c853502aa114aae8c43d087214d2ae7c223087a1b842f155cd8a7e2202ae5c88524b157260a5838723c9571e1998efaab8b1cec0bf854aab870cbca64556d8442087cab655c18ac61472adfd1030a7556f627991c8ab77061c0df55b981ce07c2adbc1f9149115ee2bd855eab6b05349da55b389a629a28c8d1910b5956c604882a8ab5f034c440c14511014ade39b81790ec24a6695b81a087331ce41cc488188921c144405229a55248a22bfc57f2531482e2cb920aab5b008400d80e6ab57055c1b853fd828a14b2905c40927f93d2690585b09d73139475c4eff87021caa75cc4d914d1397e75c8e5f1dfe3d2282ad0551e76396c1998ef6a3234644a8e55a980be132a77fc333068e3bfaad3c1d50ab9220644084c2ab4b077c1b852658f82499443455898f7a16ca72fceb91cbd3aa67549588aaff55fc0f847e78fce01c2ad1c4d31e51568601f8440ab3f135462346a78f7a1a9c2d9559d82ae0dbaacdc4df14d9566601f822ca20b2a1c26b8c0881df4414077559789c613545345595871a55daabcc11d2af1375e0fb83db11dd1fb62c79288814b00dc05287ed045536966d2832f1bad4ffe0bc9383275d203e2ca880f27fd564e1a394c890131ee440440e188a60384179559198122a1c26d8c16ab1f298452d958d89b2297aac5c06504a156267958e5906663bd26d6c08b1b59561e2bd8780ab0b06441dc558380d2093a624cc4909a631421b0c06506c156063cd92b8aaff0784abf82f2aaf30e8418e4f1f8aea13c428940d1801e034275fc3331d7d36b60d480c286c30d841284dab9e3e55e46d5845b1b5955e623484751e353ca60ff95789e3f36bc78f845f1e5155eeabd8b38aaff0e9404a92ecaafb0e94155557b88922cea07ec1e701f955e63e0932b10d155de107842aaaeb008406155738b1a1e02ab8d3ed09f9330e11e8cc2aadf017c8f04ba589b62e92ab6c0d905e55586ab08b428d4f22a446386a6973755b41ea83bd173555b65cb83c917411f6e04187daaad707540f080fcaad3046418d5567840606f2ab2c05f08a50c36083830caac72d941f18abcaac30f54598555f8262557600580a6aab70064154555985da0a9a966c4e325991f6e10e87da915b00dc4564831886620c2a33c33f28cd4de6a199378852f474414b53bd8b324ef29f2c7a327c94cfe26a933ea2c7177c8b15557807a1102650c3311941327e01b8c9ea7df15949f7478f89ae1e3aa2cc03b28b152663449498a69713749a553ff83f24ffa8cfc1d7233d4af63df92bca49f0f3492752c983f64b22404c3c9101145461999150a17b183c85e5539823a54e2a97c1fd2a5d548e2b39522a96b00dca5a54b3807652ca88bc333222d1cce2078732996b085c65a5555807211028a4c5e52291522620594889b1b03846c6555383f64c6292cc4d524b14b460fe92d0a2f7102c8bd428d85760a32121c153048555461eb927a9987052c661540d879e503298ec1f726394c5e0fc9316a52315ec94852f5841a462a8e2c57d25e910be21791c491bb085c46e48698f8221a29e7c2cf279d544e06d91a6a1fb167c87e4cedaa2633b2aa7c1d503c2040aaa6d54d2a9e27ec1e08956aa9f0f0c1ed8942aa9b27a450883cf1289552e4c184d31311552611182212a8f0fec2019545830a0ee2a64c5f729910a36040863b0519550e97682a4aa83123406f84caa73f1c649cf553f8c1e18443d953e38af24f8aa9ec08d01120bda9fdc5b12752130a9f1c4f12143061c2ae4def84024f8a6f3c7a90f461b8c9024c5b98b611c423290a098b737bc22c8de6955f077c0eb81be95432a8455784d709c6316a557caa1153e135455750bd8c7e17e42f14aa189c2137c2698aa0a15b185c22950a580c607c2121c24306dd09a613493faa0bf135c6234df989ae30b26f9d0131b8603ac7164ded9bda3a341948e5c9bdb0d041958efa9bd3417c6f48df908d637ca6f4d05f1bda37942318de8a0bf42946fc905f1be542966f68de2a0bf37e423e909e9be737cc8564df988e237e282ad05f065e0d1c82a505f9d620cc47444ea9a0be0cc41978ea8a0bf3a1c1a390509d733ae482f83471d1d3ae6198832f1d7137e623b845f217937ce23e8465214937b66f98df908ba37b26f9c46f08b237caa9dcce304b231c2a9cc1e503c654de36d831caa6b168c06d81f086930bfc1a452cd8d0e032c43288630ff6221446392cd01e954ce1f991aaaa631a5c2f152f98ae2122497c85b903aa07642af87a3104d54be06484e5277e469288fc7c1223d54b606584dd0d0e130aa64c03f299154ae04682aaaa531e6c3d18780aa4f1f0c394538b841243649a0859f271534de3e78d368423084408155258d0e51d2a91c1792a3954860fc81a0aa3f07f426d940aaa3b07e40d14d77915e219c8b84d019aee537c680551b868e0ccc66755058ef6100a909d21308ce484c2239504a9830434a6054558a3e5152a8cc1b5011a0b2c9bd47918a961e443ef551786fe05aaa8ac03b224e08b2a59c33b045932ce2a18cb32965544e67584672425445e08586c7222e5232909c5a10b46)))) (q (q (ReplayFast.packedGroup 6 0x2af45b283cf16b12cb61e18b2cac6f5964b1b56c585da5aba62ac7bd0f723152634cc6918da15a45944b7396e615a456056c38c4a1aaab3ace3105663e52938c1ff24e157a63299674ab7b1c44af4529b841a4a6a970c68d25c155663249558a96b17c4a5a457f8e8215faacec7112b79560e38c959ca9e7187cac153c787de4f1a21ac59729e50c1621a8304a6bb165c9ae4803821a200ab2dd65b2b115b067b182571dd55afe12b957aad0b1accb4256bd84b63d52876c6170bc538f67068e3ca1d743ac76b90ed056638cab5dc25b1ec93ed630785fd0c69392e7a08fb51c960acc79c50dd84da386e41488609c1b43747288e0d056a386a728c2c11ca15ae604a83a9023a064ab5bc05f21593ec60ae81f09f033cd47c08e471f62434c2f5825b01495ad6773902104b63d7ab59d1ad09595ac631286a6898b185c2629564ad5f0174b4c56ad83be1572b55c2b31f455aa6718825b1c2d5a9e70a8feea56b3b9480b825b1eb9385676e825b1ead377670a8ddc9f6b3d047da52578c320932925c7bd24961ab27dcd2572cd53d067a082b525693d0670882bb1da53b5e87582b521d9394615d82c31d99387e08588ac9c2b387c76b82bb1c2937767dc8e5105663d0207ec0fd23c937666ec8ddcad4b082407e8168ad4749e492bd2572cd1523e043948ead43567c5cf51dd80aa4772b4fc22105a9482687f92089b63098c6d8569d894a1e02b4dc5f520615a6630c824ea31346242fa85f720015a5e36386f0ad2b0ad473356919f260ad4811520da41a371cb488da6a41b5a549068ebcad2b099c12c8f62ad27371c1328da6ad23099c12d8db09eef23046d9c6c50de136a67bb8de11b52096c6d94f779eee3c541308ec29eef09641338f76ad1f37246d382b51b69316eb458c5aad1b370c7af82591dcd5a2eb44847b08da36f2b44cdc108ea3fdab3dd67b20255a1e80c82b51f2146460fc9190ad0b183cb41c5f90c695a067ca8fef05623baab3fd67f1b82405c23b8ff6acff59fc237847d1b7959fe6e384711ff959f6af69363020a54d4b0f4f1787823c5a70fc2b51c3d59ee6e184711ff159e687f816ea51b0b0494656778be208b2a3fc03b28fd59d62f78f20ace73f4c7ea845f1b7159be77282c11c513e5e7cb966eaccf3bac7ca82b520593e367c682b51dbd3e3e77082b51f1d436e86d96671ffa116480350db9fee400c22e90169f2f436c7cb82b11dd959c615b90dd1f2d59be7c58ff1056a3b72b2dc7bd28e549ee42893d8a4bb1efc92e927a9e2f05dc6494e3d9c7a3e9c1598f16ab3f596c56b83bf162154860bc85672a41312662484df2b3d59b62f580a4acd71efc20f56698f7e1ab2b33c46308de3fd2924d2490d554cae9959170a4a71ef4929566583fe598e3e085b32cc345d49e4565f8f7e1aa4b2ed25724f1596e1eb83c11731029615980a4abdf481caf791e6acb359641e183db161d596662083c11655595e05d84aeacab1ce40bb9299a5321d8ab29c0bb0421594603c8280abb356f4aec564f83be079c04d90feac9b1ec43d78649055a37dc04881f0ac9707341cd564989a62a02b23c6792c55591611082d2ac872a741f08a7e91670bfc459885328194c3e02a823aa1e743cc9874f03878e0f2458d4e939d2640cc1978f02ac8307fc2d9563f876e53b233ec67d0bc558f6140827900ea094a077c0ef0b6158ee3dc93fa95132a241ea83db148d2a2652983d31511417e2698aa29bf337e4548505da0be2a627a2c1170a253ade75b8f45065e4172b1cc299013537de04a8df68d43175c2ee86a0ac6f2c5c61a83cf18a558d630b8456ac671b5c18d563181b6132ab05c0d700d542ae3d187a909f6582a84cc7a305960ed46fb507989ea14e283acaf715f2159457e4dd9a0ea11cc23f8dd8a0eb41e423a8de09bbb426483a84771bb937de32482ac98b7316c6fb90ab08be42eab17c617089d03f60eb80fcaba3315458c83cf186d56feae895beac5b0ef41e983d5162557b60eb95ecac57088416b55f9817604029a7c1f707a657e49a7819ea6a307dc1e993512bf158a63d187a90bbe1b8c27d802a97732b6c1ed8bb8ac4f0f4c1ea8aeaac2f1ec43d187af0f36585ab12c7b10f5e588e045808903e155fe3d887af05da0bbcabf51418f621ebcb0395b12281296e52f84d314b5588608e83a1062d587e0318452ac3b1924154561b85fe4e3ab0cc09503e1585e8f78252ac2b134c4ff536383aa4d8ab09c43d086e144ab08c1e1077156161108223140a56144f4560f8aea15622c5c58b285557ae0eb95eaa1e743cca17560d82860dc2b05c6f90dc545e60c89178a257159c0bc912aac1315d4a0c56078c920a9a8bcc57522f158163d1879b0f0612a43c253b38442087c11193b2ac03134c22496010b65580e3078634ac034ea497055ff89c256caafec6910d261ea4ade814d2ba214ec90295fb803a114a440c0d309a62202afcc1f707a6106aafbc21f04ed57d60fe84db0b6557ce2e985d90d4157c62c986752a51579eaf88ac707822e028b3c7b10f461ebc3d4920522ce088411195e6abe30f4c1de8aca82a70db41b58153049d57be0c682a8aae71e8c3cd9572abdb079c08241398172163c08081032a9e04e40df8043282557ae0f38102aae719d4ab955e7abce0dc2af4c4f30a7114f60a1853cabcf077c1dc52858406) (ReplayFast.packedGroup 6 0x5f7633f866f0bc54d0e175934329ed5f6e8e885e30c8a0bdaae8c70f282d310e31f864524e52cb6ae88b2d16220f6c6214b2d87822cb25d2ca6f174a2eb25b4cb6909b62dc2becc12122595f5e05882d6afab0544bda50798e1a41e2be9c7a90f361cc2be8c6f50df6178abe7c48b104d5f361f08c38af970aa4152864d07695f262c6851caf8f1c3c1b857c58f965da2bddc6452f755f0e3e286bcaf830b7404682d4af7f1e643d486bcaf7b19dc16a57bba9ee0a9c04882f8af73071c7e156358d2658d2bdbc0db2ea55ed63868538a6ab05e49aa57b3819614fc92c93a92df55ec633a86ba918b07e42b385b0859f1914167952a8d53231435456718296562a8eac3bb2ce2475247ac8f51dda0af471955ab8e3256aabd7cfcf065e3a0aa55d4ab19015eb63e385b8af5718b4a13504984a2477c03082f69d3f0d1c4564e8586620d0c1a38e849d233a44197834120913a4674f83291d215ea63879706a53f07ec1eb80a3253d5e9e1c4941aaf4b05dc1e781a2a7ff15a49ff521f8f9e487a9aac1f90ace5cec9aa854aac0f0a9406f9606a8bb5174b168f0316112fae1a6832117d55c26207840d07f94bc6432888509ba1a1c06592f10196137443288630ff6231c0799709013a194c25857a385fe40ca99ac5a126695e8606c928384064a0ab04c4f12c115e7e36d831eaf3b1f44bcdc6790d75084606c82110fa250ac25486ba8e0f0034383579989ba5a8abcbc0d92ca55196362810d28c9062e0c584f90ab55d0e2fb95548397010cba140f181e2072c07b57958f7605e42b48c92af2716c49aa854c884f1f4c213573f87e65cfabc8c3331ddd5e3e3e99576a493495c8ef86bca34b139492491a4ac330a9404896189eab095c12c8db89b6336c47aa578d8e1e1cc2a39c6890f7a5bec2729472a5d31ef4b7d84e526591b3e0fa92e8821f043c367578b8c5618c42f1578984420b6ab7cc4ad2df212d293dd27b10b90bee11082faaf0f18cc3e583850e61457e387915eaf0b481435b5783859a51a2bc0c7cb0d7556be34695aeaeff0de41198f54acb35964700819b1c4907be0f7859d03ba168c0818aa0a3bb08648ee577d8b42168cbae577b894e1aeabbcc7af0f3a1aeaa25c5f5289636cabbbc7af0f3a1af2bbac6fd2a4d13be36284eeaee700fc01e8e54aee3062c091514587124512bb7c20d02d545d6b7d91752cd55db63868534aed71bfc37b85e2aed3481435e575d8c26113a0c7c18f2eb95d1e0209746aecf08040b45383a7061d82bb2cb2909c6293a212c20f08495d8e98090f0a70b12249c251b9821646e2bb0c1910e9a0ed2bafc61328f15d760c5802aac1f123cb07575b8f361a4cb0182750e59508e1069422a6eb132426587a326e94b6e0c892daaeb315dc65757578ca612babaac7450e92178aba9c693104d5d463e29120ae9f036c267574d81b64aaaba5c6110e22178aba4c2df29050c26363833106115d1e047802aae8b02240478826a9670994a595743822e00aaba0c7d10b690a3e38691c8810b443c042828f02f61f5a367c6cf06155b762c996dcae7f1f24213573d80e64792243c639090d5cee3de85b0ae73139426e8c06a4cb07fc9325607ac0e524441357378dea1beca98573588221c3c3d957338e021ea41ac823105f15cc62999534ae5301a4b94572f841a16dab96c62d0c4e178a6c5cd8b04a55cae2b79388ae53187c2295727a34208bab92c7150a754ec61d393b0ae3b1a5488e971d05e95c8e36d8318ae43116c6df544f8bea513ab8fc01901ba094488e4c598892316236cc6dd0db21ecab8ec0dd05555c6e30a8250ae331b4c36887b2ae2f07d41f180a3034557963a295e4ae2b1d0c1dc571383f60f6487857118f96456a920c0d324815c3e346823311e55c366848d0722694cae3df81ff09be4caaa13c70b0e12178a33ec4e30f7e22748d494268cdb19b433e570b8e1a505a90dc7cb24361c2437a872aae131a1c26e86aca4ef07ec93b523f83f6032c3df868709ba48fab83c38722bd5c163868728a4ef49dc07a5703871e09e2b80c70f19855bfe3e79576adf71ef4b7d56fd8f861e02b7dc1fd09ca16cab60c6f52a4d5af6386853a84bf5af4b60826504be3af2b7cc643092958be227962f2def186c3d956f5a38606fa87ed0fd0e8214243c04183a6e20be434f962e826b04ec09a8413242e07c40c192feade750cc015921700ba0be217dc21f05f55bc600a801d00f9441688284e309aa2a02b77c1fb2d455bb621d843709655bae0fd90f0a59b07ec3df92cd21e1059e0a58166add3239c80856e7a98e1322afdc5d72bf54a7e94f80f6adcb174cb0f56e38b8e174434156e180fa016402f84cead7b3f74b5e8edaa98f1154031882697032e6c5c094c7171d5b7e02f807cadbb0fdc3408788adb707d41f180a327fd592e320868286af218442e884910a2592c1ab56d98b1a1e22b6bc583271137fe6ff8fe6adab1e8c3cb86baada718b43139186ada3052c1b853d3877e0a143df86892da20b9c0e581cf27a55b4641b919510a621741ce81c924f118be9979333110a20ea314c6290c5e461ab67d3cb2791484e9098d2aad9b0834a0452bb8f7e4aec20c56cb8c665b263e586bc826717dc0869450825b04cc002812cad8f184c31a54cd8f7a5332b2cc199033a39c2937d26f1c6143b621c90ec96cb)) (q (ReplayFast.packedGroup 6 0x11761088a130cea50ba108c45d0b5617545058211128e158c2b2981488bb117432985d5141610dc21d85cd124614f425745cd89ca136c50786a713fd16be04e80f28b5708444a3858f08ba194c2ea8a0b0f7203bc4cb96ed013a14f449180c903fa4efc2d8453d842202e44a3445d8baa282c3dc8211128e16bc0778997081614f422e85cd20ee281c2b288e12ffa280c4b2875d11d622ac42d85b10b5607244dac5210a9525962e68211128e10dc21e86e5027a146a470c7b90b2a10dc21e881711c61d74372851288bb117450785d514165854353c43908765fe222ec45d0b9b08442c7894688bb1a8c2ea8a0b0422251c83b8a070aca1a9c22e87510422251c2ea8a0b20ee281c2b282030f7216bc2e685db086e10ec05c84b30d064e9cae589eb136a16ac1e4923288bb10e421d84d908b91a9e07789970d12248c0fe84e52495175610898048b5f10ec21e8739300514f60778997087210ec342868d099227fa108c53d2d9a282c3dc856b0422281c39b95cb02f25ff450181f90b2a03bc4cb840b0b5e44ac45181451132274c2a5870f2e0e14a490a88172f0e1a24507453d81de265c21c843b0192034c491845dac6227fa108d6cd141610e421d843d25b615d42ac93930f46078426889ff13d60f3c2b581950ea210e421d89b507fa202484084b9211503be69b80ef1369083e05d82d281df34dcbff89ff01de282c2699297041e34dc4a3843d0876117496d8a0702f2284c0778a0b0f720f840fc85691e92225c09286e523fd03be07780d90422594c29e42118d2a084229ed297041e34dc20189810876251c50983e12ffe27fc2e685db0872175222ed29701de083c69b894714260f84bff89ff0b9a00942ed843908760ff422e853d13020aac93485d5941e1a0c32d9085211a12e484a453daf2e03ba22ec0ef252e083c69b89eb1426251cbff89ff004a176c21b843b1416202426c8a0f24d20aac33c965686c323847838958841f4a5c077845d2eb246ac1f480250bb654cc15592730f5e036497687c92aee083c20980290baa064c0f892b906c11176c049297128e50c450581f9285e194cbff89ff01de036422e84d32b9619d450786872d62259425492d488bb4a5c4a39431141650bcbff89ff01de05e42b381f90ca6166c21b8439087a134cae585ad114622a445788c7218a19d450786870f7a1a9c9cd845d215e356c8518549097e112440b87e514061c0429e445d8ace10e423b845d00f637c2862c56708764312a18d2ef01dd50be21b843b0b1a12aa9cdca0f12ca4cf631286aea52f5e84077442987ce10a2742ce851d21498606190ea86c70d8c128480b9016548a860c7c923a542ce32d942e9e8f030416e4f079e0e28fa077cd3701dd3c1e2b38a369dfb3d1c77e83271e0d37a67e4902b06623ba26efc43b087a32ba345d31710121a2a470c8e10ad215ac51848e192a615944a740ef81de1a546f44561a52e4cf447040ef9bd2248cbff89ff019610dc21d96cd141607f426d92610ac212cc04e8ddf130203044a390b314261ee42b5943101dd42ceae5843b087a42cc2b398069bbf37a4b668a0b087610dc93089232ffe27fc26d85610966009400b82af0186377c5098437087a1bf43c481b50a3542ce26d81fd301a16b26efd077140e572c04e97ff13fe136c0fe80cb086e10f43dc98010aca1cdc07788a900da1fe485998111bbe4e6c0da86e50a3542ce21b84392182117c859456183fa194c33c86751302284c3dc9801114a234c2b0894720ee281c2b298128ac315ac2b05801a62e502cc005815a0ee281a930d7ff13fe248c6f496cd1416136c0fe856324c2194c33c86751302284c3dc85b1114a234c2b089470afa281cc09d3af07be26d22b0c1fd0f7216c4452918f087610f41f197172db64a940b98a070e6a1582930c58f24c16046161934ca4c337a44919261286301bca188964a4c35b34505892303fa5ffc4ff84db128e4984c0855cb887a14fcae55811a62e603e2c68a12b01b22a43fc934cb01712ac25686790185601e6578a069bd3283cbff89ff124610f4c038de914165eccae5c28f140537a603697ff13fe283c34384dd019610dc21c843d281e284c3db8de90c461abc14788cb2b96280ac03ca0f1246602c3de98071415602e4918a0f2ffe27fc26e80cb300e282c0fe80f50ff222a499f96fab00f5ffc4ff84dd0196601c07a87f510fa4964bfe8a02b0135d64503580783ea60161038946ac271bf4b095759887610f4bac57ff8d3e5ffac01c9eb0e6e4b6c5035801940e41dc4a3478f88924b6429f878eafff10e421d80e509a15ff621e828eaff70a1487057f98d26132283bc1872725377e21b843920ee420422f8ddea1c34d34973932e8f1703943c54429a1c210a2bc2c5c70ba6189cbc2535b870e4d6abfbd0f727215fd62be81beafe708049f357f188562e0ab16c3db28b95186a2e962d28c110ae10587d306fe10aaaddc2012b755fbe2c781be9e030a3c8bb91d69cc339841a18e909cc33c04730832d1ca93c0619583451e011c66a4884b28c37186c38c9478afdb0dfc90157eba1d6256ab1cc18d2c715fa60fc85671e915f9e1e1942ea54b15ac0fc92a4afcb186c3869478afc719341d382acafc3134c60b57df8d265adaadcc209254d3ad631f86410f653a36b1195b89cbb3ad472e83311d19) (q (ReplayFast.packedGroup 6 0x7e496d857713e228b439c940d0f720f3c9c08851024a238c8ff86e50ec1033600b853f0aea28c200bd7fd002e158c21c843b02f2033425f8a27143a5ffc4d0840b243e00940fb85210d4e28ec3df90f102660314265452187b6163451f44bf819a5ff400b85630fae14fc50b84bd07b6033a25ec439087612f4b188928897b4b443538a2a8267165c21c843d10ca21740e981330a4641fa25dd47d2dd510b6202935d09790336bfe80170ac6163406687d7085a28b425cc4d307b61f040fc81791e9216c409288a523fe234c3728790885b1f0420281f902f2165c21c843d0a42161421684b920fe148c2a487df09764e3225cc13309724e32216c585087210f421684bf0a9241fa290c3db07a62722216c1d10f8210140fc81790b2e12ec93340cd82f210b421b8439144e242c51f87370fae10140fb83db0b0a12f4406885b26ba06840d1854b097e00d40868f0d20e603344359742897b219498e44bb8b0a10e421e84b9097612f483f81d30a4222c23ebd21f0049161621c843b087a41ec28f9088802f5ff400b40cf8b1a28b200bc0cf002e0e1c0dc838d004a04941b983bb0ac616144a581f70fae463c42f84168faf10ec21e920f052227c496d8a228b0b00941dd8563087610f42c2938f128207dc20b8865101a483c14889cd25b627722c2c0250776158c4258845101a217443487d70b0a0a444ac87bb08311f5e1dd85630eee4a6c2bb895314620a460fb81790341005e067837323fe1df414891d7002e0e342c2c3bb004a13a45118a3713ba4e3c422885d10d2375c5188585129d005e00b80cf23fe1b943be829123ae0dcc1dd838d004a20b44238a2d0fae4e3a423c56326a61e4447488ed1092219c9c78dd7144e16144a5482d8ac6279c9a9879113c223b42c288671bae25023ebc563108e2114469885d10d21e442c08a3e8f231cdc3dd876089d310ec21e92db0af20ff2148c5df00522382067c0170776177c0148437087610f42c780cf06360c7496d8291129657443878a2d09d24d6c104820d041624a4513802508064b7c5158679095d13a65118a2d0e6e252c0bc8563086e10ec092850f0e5a50543da8a2703f25d5c94c42918bbe00a418e839f072210e4274850f05221e44416890112361f5c71c833b1c05246e21c843b1d4a0cec83649019f420cec734482d886e10e4833833b1d410a4621b843d0a3e0a44416845b1e3920b621b843b087a0cec7038ea31d561f5c73544e98bbe00a418e839f072210dc21d843d09d220b428f90c71c9e3cf47db87d7216120b621b8439087642dc72190a71e563eb43ebc083006e17dc159863d0fae1102274c437087210ec27487910bea0cf48368e391f42419c0419555056618f43ebd49b10d51e4621c8ee089d310dc21d843d0a3e0a4419e8f1d1e5e384c76a85f32aaa21ac888948f09723cca148c437087a116c83440cf802e10e421e8791019e0a4428787d7067a13a23ebc439087a415c28f90508f23005c8eb89d9086e10e469b802506ea40d422d9036819f10e421e80cf05220cec274d0370a3e40ea148c439087a3be428f8ef4819f10e421e8e8b0a3e3a1a00bc017019e5ff44dd40cf8bbe00a4067831b0a7e270c1c3870f282904ce44c85990a3e149c3c840cf819e10e421e845b1dea413c71b90510bee1b149109554819f10dc21c843d209a147c8254057a7a2503200fc0a31925005e2ef80290dca1df42878a1306360c741cf8387139210f421d92db137e1cdc1c897fd137624041dd8563085a10e44bc851f0a4613a46ad80171c1e39647928ecf0072020c416863d29521d943ff816d2f5223ac88787d700da08c402b80cf0521005ebfe89bb0a3e007c00b84391236380c099816d26b60954104807c92374d6c1048201123624f405194c89ab710dc21c843b1c7e3c6c7d4909d1d4200dc159812f26e647024bcc9c9087a10ec96d89bf0e6e0e441dd8563086e356c8548fab1c823c74159897923820f94887935b004a20640f9914b260d356e21c843d08b611b485c4a13886e3efc509845b086e10e48258ef51d0e5dcc2fb9557236a52a2509c43d1f89283eb488ee694173e4c1598e2c83cb07943d94a078bee566245dcf771175280e0c283b0932f265c21c900508b2404a4ffc217006e020c99049eb8bee52f24e9c37b2991265e21b8ff8930358b4a3049659a6e00924a3cd3707f9248e09e851491c30e1c18d475d806617c4a51822a8bb714643be85148bab1c3cbc345cd8a1e12ca2d5c5f70455161e3d087970e5914f6306930e88bb0274108c6531dad00962d58a0b0872117421d963113fe134c077899701a61a34ae585950422284c205843d2eb214f40128a07128e159c0fc85ad114621f43ef84c30286112429b8a02804b5d6401284370b2602e4b7c453d8422284cbac8a0708ba05cc0bc817f128e27ac2c983ef112511761088a13004a10dc00b843b0a7a161c22e80c30d0212aa22ec45d040e282a22ec2111426161c6ef8a070a7a0274077845d141e265c49180c9004a176c0fe85cd2a5e03cc2b387f5128e465406091af0552260414285d48b0f14f404e845d141e248c07789970ac6161ca978a0a8a7b14f450585ab8422503c50945878422161c509453d8a7a16aa2ead33913d516ae49185cd03fa03bc4cb845d141e1a24b7686532b96494a29ec211301d) (ReplayFast.packedGroup 6 0x212451f83db043e05e42b48737145a06842a5833309ce5ea41478991271e266a6bbcd37132a0f6c0fb8177033e0274b224a3b9476356e4c78a3f9a6e265410f83752f52264251dc0c1135234dc4ca8a2713260f0c4d28a3b122e081c4cf92d10ac61594979899c947728ec42f88d31352289c4c987391a6e26541e189a50f7e58ac32992850ec626642b18687257632f426c899e947726a469b8995144e264c1e18869146f081c4cf4a3181825912511c9a50dfa26a43728d37132a088c10f898f07aa288c4cf87cd040e24e40fb88ef10ba217c42888d3145a26740c8856f132616e4a0682ff03ae5f1c4c84a2d8ad21e42511cd37132a26a44c783d50dca07fc5118939144e264c39c88ef10be234c8e58563145715944ce8187251523be69b899507aa088c10f88ef06e60dd49018990944f088c11083eb1405288e69b89951352263c96f89171446264c0c8899d09be225a511c0bb032a34dc1c883fd2c89287604e962a942f02dcb224a1387e60884bde49f7844227c634082d493cf087c7ab420f8442083a4f0c1631b51277619e8efc93b31edc859492384463a4478c41918322248a3b3c7c124ed1d963b3878d0ec9273630a827323e127261da83b10c9a541a4e1c0db020926fe2fb85e91dd526ee12d9458936b0d1c46e803b224d26863d4879b0e511d16808901b1cf2239c77246218e161882263c017071e036c07180df03da168c3e58693098e1d142f086d92e324bfc0f38def132f14644a7c04500f924f63dd9303083123ae4a7893d2e411d1600b8745098e1a4c3e5838f01b6079c35e862711d6122c4cb972c8e8b131c1c780db03ce1d144cbd6f11bdd1d1600b8693098e0e3c06d80e301be07640f092ff283a5b8402097ee898f1a4c3e5838f01b6037c0f681e703b2168c3a2870d051e5af436c84c7132e0054b78941d0a06141cc054997802e1f2c2d181ed0d261ecc35e972d0c821aea4bcd0631fe525be00b87470e965cb23a2c6930f965ec43a2492f92c201bc48f47458d261f2c35e80170e8a1a4c3e5838d03da07842d1883f0e4a189c31688eb091624bc3a3972d23f2088c1d8979b080525964b9806f1265256649d89c10ace26f24a9c331289d253e49e8de308c2379249ec46908f611d484f492f89161a4c3a786dd0d76127424c8512921759647174745802e242c49787490e8a5cb449e494b879e300a4a0ce3b2126066474b493d8d265b22497c4890d261f2c0f685a30f661c2c475492983f207dc0fa8a989217122448d890a9247088c110874d0771246e278828e9217175c475490183ee07d449048eb8d26038c22a84c891d3247449089191266247ca1b8926916715ac3b14881802e079c06f80e302de072c0b5484d8f7e5212425c0170dee1bfc14b484789ca4c7a1c5c38b2e7d21161c5863304f1210e3e59226905b1a34440481b8f9656520d9c7c103651f5e16593b08d4f19e416a45df84e618d200bc017132d16163e586330e5515de06584db245a57d22a4c0a3050a3862290cf551b611456306810d23b912f6426881a887b5984a03443b8f461e1221bc70f06dd0d8627286ac869308040de41b39aee5902077c6892999033e7c48edb056a3f7a014c1fd25d100963469600802f5ff400b8437087a06cc2a4972f12a6144c28a85210dca04944e18a3f07c2033c51d802906c228c4012880d11d61e444b2402582f21f2c14881a1004a07d41c69577125d00a62a480172e5e033c51d8521147e06cc4a989c307c210f421b8515024a144c37285df005210ec96d855913ee0c748eb89e105fe503442a884306920dcc1bb91cd0c6625ba067c549002e5cbc2908a3f138603bc0d98953097a16642ef8029087610f406787b70aee4b6c2ac89f7063a1cd48eb89e10e0a22ca2bbc549002e5cbc2908a3f0f6e033c0d9895313860f8421e84370a261b9407784bd0b320d8451881790e6e472c47588e310b626d440b45498a7e12f2291c56703f21ee495b4521802e584a25ec1b3002e10dc21d843d1296144c28a86e5024a26ec25e8a2703f21bf4516856b0f720f8495b8a2325b627c4a77938123ae0bfc4ec44bd802e5cba21cc6872f3106ce00b8437087a248a00bc581002e5ff429f81b2802f005c2c7858d0aea28fc51889530872027469b9795004906ce4b296cd144e26ec00b85630bbe00a40d984b90636276429083bd07a627c49e3894a89730e1cae841b3944e26ec2b185df005210ec21e8a2d07aa12f450b852113b2475c18e92db144606cc25c894a836706dc0d9935a8a4312f450b837509a64992274c201037a12fe0ef816a802f005c29f85810ac616342c78575147e254c5188437087612bc21c86531a6e00940fb8d4488730eec1ed87d681df101420580ef134106e622492e082671efc35740cf8d0e1a2450e97ff1341005ebfe8016819b0de49324017802e5b345134017802e03342c68d37004a07fc51683bb05fa10dc21e89bb09d2288c06786e5064e0ccc28c9439037221944a5880d2a41033e5118a2d26a6475c1ba89d8819b163c4a580170ac6033401280cf05fa26ec09991d713b104ce3dd83db087610f417f837513e2375c96d886510be288c40688d30e6e0a441998760819b10543eb4017affa005c066858f1295033600b85810b1e14fc4a940178b025ff42b1843b087a005c0668a271446))))) (q (q (q (ReplayFast.packedGroup 6 0x87c110917f143d0ae63e081fd01ca088c15c926727920bec4f681911432159c2b28949278e288217dc56325e10ae6072822107760bec4f682b912fa591416a809d0ca64d2a15cc2211be24d2c15c82bf1da537c611082b7057a3b4a07bc0f7016e039450d89a912da36a451c86870b36088c10f82212ada50cc179892d13321ea43cd87a3018a07849d983b913be27d46f792b9141137be2048223043e08843df81fb1f863e447ae8ddd872a36c61cb834f06a246fa6d4c21f044245fa4d4c0b7043e08848bf89a88d3f5f9c6a2869e947f5c541fc4a3b8e020dc24d4c0b701ca55b44d48a3b133224c426d8a1e9477173c2eb8255043e18d495a49a9816e55b407b80e5043e286c51c892d133246147728f5d00da096c69b923f141126960659276933303dc05b80e5134a266449649a581ee02dc07284e509ba286a4cfcef71e0a0c9472d499d9242247c1e0891093374b44933899989b224924cac56b24cd264e11182212a8926461e1897c931f1894426497592ea24dc1e0897c92eb0efc1eb8942927325fc50883cd13d1245e4c58a0d077e27e217dc22304420ec41d981e10f460bea477c9b1138e0f0c4d6443983f610e234fc92b0322247a20dc3c32dd50396072869f05f503de05b94330442087c17981d90f36198205bcda91a6e265420d899311de02dca07899f2792169c2c6886510b61bf44c840b7883623bc33a80f7016e25d41108e4a91df2694477841b09be28ea477c0b712ea34dc4ca898f12722694aa88863118e264c20d80f711de08844cc891725de267c7258f410a7e1dd43bd86ab1336188cb824999aaa2218c46387bf04424a7c23f90eb0ca61aaa4c9c98f1272106c07b80b712ea264c4cf92ef122e028c4cc89a509c638a24ccc41b01ee02dc4ba82210cea37724c9c98f1272383c6d48d37132a47ecb31856709be1384269899d134a245c92f89989323106c33a87c501ee12c469392010f0254a424087330e6a1d044c992af1339263e20d8e0f1b5234dc4ca898f147e105c432885d11562144103899f131e28fc6d48d37132a2644a0395a31351264611193c71326263c6d4821f0a7e266cbd4927513224e944ce4d5b9c520acc7724a378d0e1364b3449a9922e4a144cc441b91de02dc69b841b133a06441fd441b883626a451b89a91a6e26543dd8da91c1e43c4432885b083603dc6a286531ab6264c0c287ec9ab726a439b841b01ee4abc240858f0961106e05b8d37132a24e46d489a911de0ffc0c8899d0ad2383c20d86531a89106e05b897501ee088487540f79c1e23bc05b8d3701ee106c701819107fd106e05b8015004603dc0618e0f1b5234dc4ca92ef133e1f046d8918f10be356c20d4db1816e005401180f701864bbc4cf8939013a23bc6d48d371bdd03de07b8db1253a267a6d8cd37132a02e448b8da91c1e23bc07b898f147e105c42e885110ca1fec4558223278e264c0d48db1013a087c9a68999252226749d289912b56266cba889a50a7e5bea07bc0b712ea34dc4ca80b9122e23bc0da8db1013a383c6d489a91c061eecb8988650ff6384c4cf934d133203dc6f8921881ef02dc4ba8d37132a1eec48b971310c6231c43287fb0446087c4d2865b09ca3a047768f651f9a03dc355825928b1384e7078da9016e25d469b899526124be44d289990cb610e2707cd37132a07fc0fb899f040e24e2701c9a9133a34dc4ca809d1b5202dc4ba8e030cb6269470797951271383e4ce8d37132a36a405c9309122e267c2b28e0789c2499a701cd37132a1eec04e8da927fe24e46a28a378aca28da6d8c09d11de36a405b8d37132a194c6d889a90f76380c49c83ff03ee06449ff899c9c0734dc4ca8db113521eec2e785dd016e1a0c250809d1b5202e49848917133e5bac43287fb269a266434988271be3031427092c69b6323bc111877b0cea26946f88939036a36c482a898e9be302dc4ba8d37132a19d44d288ef0eea12a404e8da9004600540ca95510186219492a880d133e37bea91899d03220fe26f2d6ab1c75378e197819e91df36a405b89750442377c4778f969bbf08849ed48ef9b5202dc69b89950446173c2ee8221013a23bc4d286830f7e57bc7f38f8b1f7a3b744c983951b6224e44c78a3f065e4d3a6d8c0b9253a245c272899e9b5302dc4ba8d37132a0f444c748ef91de24e498480b9133e245c2708fe691df02dc0118015032a030c2548675285626a44cf856b1fd902de11088ef016e1a9a2a5c22105aa0b4c329809d27fd02de2a589a9131e28fc05b893911de1f1433c83bb1a6e26540fb962b2242027405d8999122e105c43287fb269a28eea07899e8a9702dc3a8854a9457194cb15454b935224e469b898f07fa152c0c8899c816f23bc05b9309133d02de47780b71447030433c9788816f02dc2b183f7145626a205bc8ef14620eec4c78a23122e02dcb234a23947e34dc4ca8207133e138493248ef944623bc51d96dd127135de111909b1e260cc48224a3b91de34dc4ca81f7134a1efc4c783d3147e106c43288ab281e267c51d84df2e7528ee477940f133e288c2b18567133a1a043a096fc9247088c11083ed240d23be5118d37132a26a451d893903ee0f6c4c788ef10ca217440688510a9626740c8899307fa50346bb81250666248a2a5cd37132a07dc477885f11a6219442d880d10c2) (ReplayFast.packedGroup 6 0x23be10780b7044223bc4b989e7046627946ee933713f523be1c7820f016e487c5088223044237bc14289fb03220ec46ee8185146a05cc4f289570b2e07dc4e3837511de219420b4def8446087c1108f4f1f363e7c1a6920313c934d64c889ca93ab218c46388650ff602dc110966913aa554a49fc7350e6e1ce4ac24353877a0d4a477c0b70816088c10f822106ea40cc7b68f9f069e0b840e948ed90ba4654432840b019207ec479881586aa074a354c7bb2dd64c74488454b93ca152c49f88ed10ce4c722a5c93f139628b40c889da85170e6c145839c86a70dd4bd1420f841e0e3c1078d350c46087c13b806d0a960d4c05b807b122a19f4319898a8a97083c90f8223043e0884b2282d5071e09dc69a86a9102a152c03d86331462553425083b307625b343d181e1104e2a847eb4815a43e37746f7454b8d520d4c2a583d506ea27922a5d21f06a61aa44e388ef144e152a354c20f06a60e3c11082d52c8a087c13b84a7013a095405b8223003a175c20d8fd11dba0c8c7ab8fe3069a205440c88250a7a3f9422a8feb2b56279403d87bb08da4b2448e454b87aa0f6c49d4353841e487c4bf8353071e487c50896450a9627a40c88a051be2088416a86531a6a188c31986a89be315a406089449323088c10f89908a97487c111821f0a96273c4c8c3852405152e90f841b05fe26c220dc2231f790d4e90f897f1bde487c4bf8a11144e25141f089b0841f487c2a5820f142225fc4f48353079226c21a9d645243e258c05d841a841f37c410780b706a6152c90f821f131a26447ab82332f5225ea6f8c3530a96487c6f8898d12fa24544c887bb03f65bac6868e129be3487cb22841b0182553220dc01d043e00547ab8edd04b201f46dd43538a9602dc2058223043e08844b9895b12c237c43dd820f12263d5c6868f8b1f7a03240fd841b05c60e54432885d03a6101c0a183530e020dc44af46a9816e283450286890d5126464c8897e9c6f061c2bc92889c5f18d4b534e1390ca217405b840b0446087c1108f571f163ef411982e305c20e544bd840703a6383e380960c9c0727ec2b289f29be325cc1e189609bdf28c4aa64c8184024e5a48bc223043e10649e48373122e25b249ec0c112851aa63db86a88a97152c4b98ddd13ca088c11083b1030a255c05b8233243e284410f8f5707a6271a2a5c22304420ec40c2921f0a9624f44a283d51275278601c945e927b02dc90f822304420ec40c2854b127a37744f0823303220f6c1f0897f140a15a464082d3043e37bc2548f609bdf0e4410f82211d8e3d447c2849f1efe47048878819094a20547be4c81a43e0f6c4bf8221298927864e783db127d24f64b183db1269152e90f80b713c224f4119854b12b527861118221076206141d987351bba06444e7897b13b624fc0fb85691bdd24f610f8ec304463da41108f4f076206141d9873503220e4490f893d0a9632041bb8331065e3db47bd8e650e4a27822a5c22304420ec40c2819112c625ac49a87bb03ee152a6f7d79513aa4c1a640d21f07220644111822107660ec40c2821f1e9e07540b98797016e32044a2894d0f760de420c886510ba216c8ca92411bde23dc9494def8ac615942dc89509903087c76182211e9e0e446408f791bde3dd424e84a31ee23dbc8e091a1102937be1118221076207541d987970322158c2b585690b7228ba640c21f243e0e440c8822304420ecc39a83b1030a3d3c7b48ec3298a24f64bf895b130e24dc1bc856903ee5e5449e8d45006e0cc42fa972719013776111821f04420ecc1d887a12b4936a605c8dde945708847cb48478ca6211a354c6a9275d27c64d4893e93ab194c04e82da9353088c10f97ec933b250c051891e85170a2c36546a784421a9a4ccc0c31bbd245e1bc920313bd23a604e8a2a8987130c474897d07ba250a474c3c5078e24da261c977135a0f2c49d44c186f60ef44b04435829a5af2202c7bd0d0e48f49a642fb855e008c110801524c103de292892681cb0304b1540b7816e03dc072956d133237c426d8da91261039607b89a9016e0394111821f044255b4a19917f05e6244c3d486850f361e8c49880c503c2079c9d983b92572247c3de8221124207fc17d8915077e3e4477282b52d450bee49081ff123e24742ca82fb080a1304499891911d20dd49328565086913060ff840907ee2464488837505fe05dc93293bd0ace249c21ad3b5125510162048223043e08848208fa31bba3dca17dc3bb14622672072c9a9016e088c10f822128660bcc3d487a303c24ecc1dc80e512c2257c4ae82ff1f850ae634190ea81cb02dc15c94330f524ecc3cd80e52572273a072c0b7057203dc20289a905f60e3c110821f05e6079c07282771a6a55bc3c796bd14011016ac0943285f750cc3cd80e513fa4ae44b342b981ee07f40748595135202dc072821f04421f0415c8405086a266c9e482fb28660bcc3d48685018a4ecc6f789d4886b0ae411182211f860e4c7c84405872210541108df11b5225c420283bb0786245c4f88a40880b032c0fe80e5043e0884a1982f30f521a143d181e103ce4ecc4f1840506e609dc69a956f2d7a1e3c51444058f821014434926510ca158c44284c30982111c240853b0abe28a45198705028a10d215cc0b701ee0ae4111821f044250cc8bf82f30f4658444fc4df181ca)) (q (ReplayFast.packedGroup 6 0x95410783bb016e27d45048a1b06f64cbc41b919510a6217448b84170f1a4a8a162d28504061f1410783f50446007410f85d704420b144e789fd2b56115c50084491d9d0b1611193c7041e0eec05b93c910ba217c8ca8833265e0b1c16289ed0ca6027493885931432061c87e97ee8593083c1dd80b7138226c4b6789b6841f02dc11084c105b24cdc1b482d909820b2410780b70816088c10f8593144619d44cc893d0f0e165c0bf8397122a03240fe841d013a130c4c1868d09b64d3440887f502864654428837111e645ac1a7897a89870da497e820e883b083c164859306d219d43c4936703890e5e10783690f8a0b2433a91810b26008c2ee928501721254258436985b213041648397083a285c1b484c30a5625fc4bd85af13124f2442e88511126061c4c393a512ed16be47183968a5713041cb8da90591130e1648593041d0da61cb82c90172130c111821f0592083c2c990e306d1130e1cb82c9142e130c26085cf043e175c717895a883b10741cbc2c9041e08141cb441b82fe4dfa1cbc221106a130420d84c305b202dc2058223043e088448a898b12fe032434481fb0f7e49e47c58f571a1a21741ca83970fbe36c440b8143147625ea261c2d9098202dc110933685b313041118221041e481c05b82d9123e14ac4be85af13f2130c4f48ddf0f7e027427192c88b5f088c110820f240e16ba16cc2c9044608841079207017224e416c897c92730b2405c8ddf09830b2426080b909820b2410785932a9e224a353c0db104d1306260893912ea0efc1de86a712ed266610787c50592288c33a9181130d25d6261893909821a9c4bf83c5136124f61648a232612262249cc2230442083c90384c10b5f16bc4be86751f2d211e70c82b11c1116be16481950446088410792070cee24f416d44c18592083c10284c08987083c10282c889830b24107929d1272083c05b84c1077e0ef44e0891912ee27140ff84e50b5e1a244ea966b06e614fcb8589b88983130449c82230442083c90380b7123e27e44d689f503f61a241e884e512fa2754b3583751a69130649c82230442083c90380b70986247c4fc89ad13ea07ec34483d1098213944be89d52cd5130e49c80b704420efc1de89c1123225dc4e284c3108d24e616482230442083c90389e913620f14518897e8b5f07f405b86890192088427296fb24a622a432987f90b5e0b6a423c1ff2c8a0b5404e884691df07ecb2f48e3a5de083a164c2c9281e083a41ac2d50d02083a2c4d3c9232e0ba2261c7bd13890d8620b837324050b864f4817712890b26164820f0d025a7c164c2c9044608841079207016e087c1b0897d126e26240bb81f90986106c7ab839705c60b8441a897b0b124c544bf483585fe25da261c2230442083c90384c28b13165405b840b0446087c3e093c910ca21740e98e0f102d0d8616482230442083c90380b7050a27d41118221041e481c05b8285098608847cb8223041e481c33a89f909be3f9a164c20f262a0d84164436987060da2164c2230442083c903852b059225fa295c9f7041d10768d5820e86c30abc1118221041e481c261858886a31a243de91af106a0d82164c9751f15083e0118015041e0abc49c841d13320b242b18cbd083a0b241a888ef041e02dc29589430ad627d2407c9450ad628222c4c2211f15107605b820f083a14ae142822112723e2a20ec20f243e0d444f488ef0f760b242b18939055e173c2ee880f0d064c244fa841d1c0621844328187112a1fec449891f1bbe158c05b8223043e027425092c9269a156c2af85a713da13c43d087a3243213244f781e70a560dc40a289ca8593083c1108df1243e0d4447189e9059224e44778fed0b1215f44fa89f303fe3512471c939041e02dc1108dee85930d4449c820f016e0884164933712850b265158351127223bc107921f016e0b244f4828502ee4c4442c885710a2203441c88e32e2e27644908a0d24be4cbc4fe42c9945624e4477820f016e4c7442e885f232a214441993110592267415a85751e25267610780b711de4c7442e885f10a24c4446989e7127223bc3b286e506a235dc4d642c994560d4449c820f055e02dc2e785dd04423e9499789ed19263e9c164868324be2672649c35111de083c15780230442005432d8e0d13f2030c24f97b694570d4449c88ef041e487c05b82211bba324c90f820f11de24e41a88ddd016e088451589e91bdf0a147d289e793ce12a44074ddd816e25144a689430e6e0a149ec817f27a6216442b885112aa216c41c885d0a9a4cbc35484812f6e2522649ca0513e61eec14290f31e2e0b047664a2b82f224e4477820f04421eec0fb8c931ca235121a8cddd044608841d98797076206140c888ef06a2158c92a8a03945615ac5014351844608841d88185041e279c04e835111de1eec0b983b30e6a24e46498def1be3194c7cb4defa60e07fcb6689509bbb083c11182210762061449c82af004600544cc4a2b929a15944a84a038ad228ba1a8c9e706a2203e515820e86a3088c11083b1030a027490f894511de064450285691bba273c0ea817307661e5c39a8939016e102c10f84a90b7241147d28f7514120d4417187b9101d279e49c8ddf041d24e6477820f055e487c111822107b20f8c49c8a03128923be107921f0446088450888ef077e0f5c4fd8a0312ad) (q (ReplayFast.packedGroup 6 0x18cc13d4a1f816e083c1dd87b9143e59949e49267259221942b2809d0ff6221444e8fa1145338dc50c4a1f83fa083c1dd80b713fa287c4f483eb032225fc502940b27de228c45491950ff24cbc15d934c943f0e443a8820f07f6039633c80e492ab5b344988f9b12aa02dc50f868d0b3628e4107840b1f3e29043dc8fa5141a0fc41f3898b13f21ce4142932f107620e445588850f2a57d4a8f92e10e021494519844727d628a27d2ca39143e3e7c52087b9041e0eec05b92672592159404e8e3714653e7e10783bb016e0fd41f783f7141a27e44c593c9050a4f2a7cdc0b712625b3451c8a1f041e0eec7cd8a411f3e28347d1d665279221943fd8885113a3e8623492e09f3f083c05b83f307d2262c4fc80a32ff53e6e10783bb278215ac0519267131628341f289c5101227e243ac17703ea166c05b80c9041e0eec205821501e620443fa87f7232a214443e918f265e4904a0693332f4a067c1448051060615a409487d98fb221d4a3b4de39c12378c7104f8b813a591a361c0b70d1a166c49d81f5138e083c1dd840b08060ff44d882af072206443dd931d137a219442e885f0e6e15a46a2885b110a465440b88d30ec217b494a92e1265e1824361821a9f0b3df413d4f7f84f6256a7bec21f2e065bc27bdd19505764cba7bcc20712593dde1038a089eeb493c48f4f73a49e27d27b8c20f077602dc4908a05083627a27b7cd4302d13cbe2be81871e5d3db62fc868280cf019c8524f6b8ad25b6a7b4c7bd24f93d5605192c69ea31d0427c938700553d3e10180b90b1e3d2675281be9e7b026432782a89e5f080c8fe4f199e320ccc7794f2b81c600aa791c0b92acd3c76a0b97750dfa20fc72595289e37017c4a74f1782f207e4bc9471189ca07f4917453589ba5632004c535273e1c4418d40018002002409748bd911e22f2786c7a90f361caa783c56f0b72075c9da4f058c2a087c2de45df8c2a177a781c6172ded3bf627d86d70245005e00b97c49df3005cbed4ef5802e5f4276bc0172fb919b600b866c9dab005cbc24ecf802e4e52766c0172f55072e00b81ca9d93005cbc54ec7802e5daa761c0172e8d3b0600b97549d7f005cba5418f802e063a75dc0172ed13aae00b96f29d4b005c9a24629802e18a2751c0172da53a8600b921a9d23005ca134135802e04d2745c01725c53a1e00b97369cd7005cb964e69802e59e2732c0172411398600b964e9cb3005ca984e51802e459a09cc0170271393e00b938a9bcf005c6f34e4b802e42f2721c0172681390600b94109c7f005c9bc4e39802e504a14bc017052d38be00b92fe9c27005c9dc4141802e0502707c01722dd383600b91d09c07005c9f24df1802e467a6f7c01726c902ce00b80b29bbf005c8f44ddd802e48126ebc01722a536c600b8f229b53005c8c34d77802e44026a1c01721fd343600b91028057005c01545e3802e178a3b2c3db1bae4c043b245bd802e448c326976a8a971d542de430d861a087c906825f1a1a058c2a54d0d843e483412f81631cc50c366868579016e088c18682331a8600ec12d8fcb22a240ba6a1c2231dd63b6488b8eee861b02dc111821f04423af47b18f531e9a3d9c01d86c7021652344a988cf050a0c32686c1250af2088c6868e5f04b6276ebc88ed88af3087c12f86fd0831152e729825b1cfd1066107821f0e4a48341b986e5016e0e1c69b8163083208cc2a589ab13ca273c10389df26a6276c0c8857907f60304add4419841e0eec111821f04423d347a98ebd1ec6398c085803b0bd60cbc09789b1138e1ffc40087bb020e207c20c8d43045e217c15a94d89ab7083c49183f7128534d601d89528a97273c10783bb07fa0e442a549538d8e254a686c223043e324c764832f1ed5324e111821f068e3afa62ac0b7043e08cc1bb8ec09477064427e4a31ae624782516c9c10aca26f2515c7a30d7907960f181e4944702e450bd54f0fd927de111821f2f8d279e1ed8a2c82671a240994981882a26024ecc3bb1cc127561ed9794933b1d04ac3499983fe45d24bad57f0b1516260468588905b14fc416452b8e1214aa49ed549041d130e2f084c28b5700fc2d549398f825902497d53b1995245e2f594b291c70524b9e48938e125b0241ac7c118a920ce2ba95e48faf02343eb4831802e0b7c05b9216860b08741824787879e59522d7c5e12c51162e32491408b134264aef40258a7e0092295c5d32ba5086e10d883089871c4c8b144c1877a3c0a20ec5211d7a3b6c12e8da6872f08841b4d6871dc90b166ad8f9081db083c1dd80b707ea0fdc16280ed0b164a141b4828512fe26244c1868d01a61624119834f12f50da607692850b16088c9e3820f07ea0eec05b821f13d227d44f6868d01a6162411997a913950d3e10f97a881db083c1fb8223278e0b1416383f5077602dc076897f122a07ec1bd841710ca1fec1a7806f11390d3e10783f70f8a4a744c484db24d6260a076c20f07ee02dc12a83f504464f1c16282c707760a144f4891f03f60dec064841710ca1fec16c809d125e03b216cc221059319d487542c7816e26b41428976858b095400e821f044200541628ecb1e9a096403e8db4858b088c9e3820f07ee0fd41dd80b70b164a1416482c7058a25fcb678982858b083c1fa8223278e162c94282c9058e02dc10f8221044a3aec11982c4858f) (ReplayFast.packedGroup 6 0x4f04920809f0142241405b821500aa003441791c1265d049e0fe8595016e032410783bb0816241c4fe89e90d1a06444918a0514221b0c0bc8567262e1ee449f812727dd072610783bb016e1f0493393c92592158c2b5856710ca027444281c913da27ec4f993330f8a19dc3a0899d090212cc2828558839306444918a348373083c1dd89431ab606441f28957128a280c933419f816e04a4064805301ee2554b66820f077606e40e681fd033e25244a29665279221943fd88851f4203d20cfc1fd041e0eec05b819f0392028c98c87f91152218c98b93c9142227a43a19584833f083c1dd8567033e499c4bf41cd816e032410783bb131227d44a88a09014606440fa8f55263228bc3da87bb0fee05e451e918f0e86068c33a85630dfa1e020dcc12900a603dcb66820f016e06e44c489f512a2028c0c883e903ea4c645178a3d0fee05e4501918f2e2d06e601180f7002a030c094805312aa083c1dd822103fa06e449b894303220fa44a6895704224fba0dcc1fd0fa602dc0dc81c901464c643fa87f70ff221f48c788a9262e07344f689fb13e64ccc3a084810512158c2ac8675133a141425942898e82083c1dd951d02e615ea0e6c20f03220fa451a41c992fa06444c341b983fa165405b80c9041e0eec20581790ace067c4be898311fe0fa4346898d12ee4c5c3dc93ef0e6e049eb1d889711463c5cbf48639102e1ba4093419f83fa083c1dd80b70146202c98c412980a603dcb66820f077602dc2058911124a23ec496891f03f2166c069868d032224ac0bc856702fa24540cf83e91266246498b87b927de1cdcb1d889711463c5cbf4865d0cae205c093c6e71926120c09481270c1247720cfc20f0776499c490417d832224ac2b38179041e0eec1f28923124224cc48c87c124ca225c19f97e880a703dc4aa96cd041e0eec05b840b02fa014c4888925125a07e40bb81cd0b36034c49096652792499c43285630ad6159c44281d3126624ac99992e10a4e1d0424081c880a705f415780f712aa083c1dd80b70816085406481b90b2a07f41708a130cf258ac04e80f30fea1fdc3fc919510fa463c45482d902ee0b2498b95230fbe067c510890f0252049c99992e1265e014c14487d885b3105405b894905b25c3c4f842e181ee0b84a70820e85c306e40fe8595016e03240be839101ee255410783bb0816085433b82e505c2251448389fd136258ac04e80f3102243843fa87f70512465443e918f24824ccc0cf952300a204a409387d885cb02dc10783bb0f82287496441b982fa03dc4aa96cd041e0eec111821f143625440fa82e514120b9c51e867713820c144ef8361043e088c05b81f5060a277cad581b8860b02dc064820f07760dd420b88650ff6287407942e7ad9a25540be8a1b01ee25441728a0902ee02dc346859b041e0eec3548a250f762174476840685cb24345098a3d13823e2c43a42d9928a4b7449a42c9842a271c481931a839b284c48c8809126505f60be80f72d9a083c1dd80b712222494496891503f205dc142862f265e120441d883711562214a44885325c24bec3c687350e7616c42d9892b0ac6149c0e4c55909e2249a0bec0f72d9a02dc0be8a1b1312254414281f501464cbc973931882fb008c07b8015018625540be80b7044225242a4898282fb083c1c883f90802008c00a80c3016e0b640be883b24824b744ad82330afd05f60fe87fb233601bc96e895a81ef2554b66820f016e0b241f883e707ea03dc499898d13f6288451e828503fa4cbc41d87fb23364b744b240f7841e0b241f383f112aa5b3405b83bb01ee05f450d898913ea2704142932f106e214c1cc82ff1352277a0bec20f07ce0fc405b8223043e05f44d6897d039227bcad589cb108a258411982251d79072610783e707e205f44f687b9016e07f4012417d8f7207f405b80c9041e0eec00e85d70e7207244c189b7050a114c21a8a150a7e16cc45388a3115222548ca88510ff20b9c172839d073203cc07a8793039a05fc0be802f009a0c1429641c98e721ee42ca80b70816088c10f868d039220ec458932f050a21ec4c295ab12f65c3c422895a90f71c142bfc9a912f5072605b87b903fa22ac3fd88852bea3e848cd40f7841e0eec05b840b0446087c492892d122a247c48c859b0d1a1ee439c8285265e20ec41b883911562214429879525c20e6497d82ff039224742d995ab01ed0b264aa96cd041e0eec05b82c9124a24b4490859b0d1a1f04b3293c924ce219442e8563110a4ccc97084810a7a24cc2b2892b030e06442ad891f09e203dc203453d841e02dc1f783f70afe247c48a927112550b2610780b70a7a1f8c1648a3d14360fbc1fb89f513120a14317932f090220dc2bf885327b228ba164c0b7041e0eec11087c12592027443d8a2107ee0b244c1487b816e083c1dd8fa28fc7083c1dd80b713fa28441f783f713d225fc142862f265e120441b857f10a64f5c502453d816e088c10f8a1f144a07f43dc853d13fa273cad58025140114f63dc820f077602dc9e492672592219442e8565013a1fec4429195113a28a403680b7043e4ccc970932f248251dc43d87e3230a14f2512c20f077602dc111821f1412286c4ef87bb2b565bac0dcca2510ca22140dc4a1f841e0eec05b8a1f1412286c3dd96eb10ca21743fd9195113a5c3c036896d043e)))) (q (q (ReplayFast.packedGroup 6 0x1ef42ca80b70d12102c111821f08ce1abc88a88cb11861c042929489232a050c0d182e88437120c0fe80c90f7a1a248d790e11076465445587fb1186231407a943b0d5e00bc2f294ae8053003402881fd00a61ef42ca80b7044200a499685b10a8a151c094809d1e82084e22380b70d12102c111821f29321ab499d88cb0e021494a44814303470d541b8853b13ad04a605b80c90f7a4cfc9a6408780a2014c042817d24c600340fe80b70f7a1a24094883b119646bca1d86af0bca021ca3b821310ee4cb444f856d0b61021e05b80c90d1220ec174952d00aa46bc93180870f7a232ca1d86af0bca10cc0d182138cc621e4a3b41a3832a02dc34487bd11961abc2f286230c7620ec17485950816088c0118215002a0abc15d82b50186181c705830d0d9a1b2c458417d841e02dc51089fd07e60fd41f4898312921b3c4f6412983fa02dc064820f0ff603cc0948a2113fa0fcc1fa898301462522094c1fd01921fec07a88ab2df611a4a964051810a014c00687bd041e02dc492893300a224841fa83f307d2244448a891f03f205dc142932f107622ac44294892b12231497081430a4e24ac223892709e214da028c0851266249400680b700a61a2410783bb13364f240ff96a310ca21744318885232a231c999932f026612042f2853d122201442b3891f28ee0a148889108810b014c00687bd0b2a02dc344820f0776102c04289250252266cb3293c903fe5a8c2b2875310ca21744958817110a1c0497084470a4a4fac4934129816e24840948911262e22a4463914d122a05f448c8809123d0216029800d0f7a02dc34480c903fa068c04286ad24a6232c3fd888501ea34dc05b8fa113f90216042865b0ca602dc2b5952f013a0324388806d0d1251d431181fd0f7a4c5c8be821f2c563dfa0e4c80912c1021632d80b70d1203243de81c904264a0405b80c90d1207f4109883b05d246bc32a86590cb61ef42ca821f0c46086c44387fd01ea03cc0368261009a021413d88fc843754b4235952d03fa1ef42338576810b216410783bb016e102c10a802f04c252aca2f87390fd622c4042828a8427195432d81fd11561fec442940b01ea03cc0179263010621ca0e4c20f129227f41f88982834702dc029800d041e0eec0cfd6652792219443187fb118e227423f8132801b02dc0298689041e0eec0cf80c9034607240068a09147a5bbca1a86530cb60274b158988801b07240d180b7033e0324029800d0d12083c1dd8207128a255cb7794350ca6196c04e962b126d07260d1800d00a607240e6c20f016e28f44a883f107ce3dcc4c441c9834602dc029800d05be1a8c3508207016e1a2410789570f6e07241f2893b2e56250c3ea859d081a083c1dd85e10bba25343a787b30e02482c4f841c98d46173c01185dd0442005406182b9126d068e05b819f00a6003410783bb03460fd41f983e912a224dc4a1841b129a15cc9c441a3816e067c0648053001a1a2410783bb0442068c4a489fd07ee5bbca1a845d130506e604e90ea8347067c029800d041e0eec0d192cd1289068e3a88053041e0eec96687e2833f00347bc89108253083c05b83f107ce3dd448a400d816e014c344800d02522494496891f01a6503c49987b7033e02dc10989191352247417f940d10ae500441c917b1225067e0bb80b701a6166c10783bb0446087c480892121e2219442e9489232a101c0a182e90e020d541b8891c8253067c0068129032a1004107419f80a60034094819f034606e4b6b8988837302dc36796d713e9068e05b897f0d9e27a20cfc0b70192083c1dd87bf1eaa4b344c14129841e04a41f9805301ee503c50440f7816e0324344820f077603da094cd37025105d67418e6d0662394a094c00d032a049e1fe820e81ef5bbc4749434801b014c10783bb001a014407b83e5124628449668a2081ef014c0068051041e0eec07b8983131a0fa4966897e81ef014c006805103ea02dc064820f0776028c98c94350fee463c07b8a3d0b76284207bc023032a0054061820f0776088c11083e92e2a05cc6f189b080a3065410783bb016e008c110801512660fb41f480c3122a248410892bc801b003448c800d0ea2065405b80530d1203248dd8977041e0f9436189b6801b014c3a88191032a02dc344820f001a100c02880c9237616ec4c440518f6e083c1dd80b71256245439b85690cb648dc8a6400d80a61edc0c88391016e1a2410783bb08160abc1f28901001a249449589210b36034c0bc87370ad2351487885610cb2219442e885b110a465440b923925c24cbc30480f6801b064410783bb001a15a450292cd1431003605b80c90f6e06441c88689001a282448389fd140a24fc2cd856109061604028952d088e50a42248a0081ef1b2410d405182f202dc064820f0776102c10a887f110e220c8c7889b107a1f943ca8175034648e417480510c160d5405086c90a521c1a006c0b701921edc344820f07760854b7794352dd6195404f80a110ca217440687fb110a46540ba889d235e0ba402691cf105e0034218952d1211014e10783bb2d9a255407b80530252067c09389f512a206441f2892303ea28bc5048a3d13821cdc5128a03260e194c1824127855e02dc064820f077607f40dc81c9024e284c1f289ad13da27ec346856b262e58ec45188a5232a21f48c7933302ea) (ReplayFast.packedGroup 6 0x102c111821f0b2e05fc40b81d304fa1c040a183711355068e3a8820f07fa24ec1c8819111ee4a544de40e5810a00a496e89c52596270427280e4824f0214014800d041e0eec05b812725ba068c1f389c512ee26b4163865b08360d444de92f91381068e96e80290ea2083c4e28977080224ec3db865b03223dac4de41278052049c0d181b90392064451641c9841e1d441fd41b9824e068c01489b1041e0eec70389c083471a8c00684b7041e0eec011801526124be406181a312fe24dc4c381fb0f7643c44ea85690e6e219442f930710b6234c94a91730515068e3e892f926121a4c0d18945140a05e42b49717100e226494a8481104e076433041a3841e1d441ff83bb044608840fd87bb21e2217c46981a3129a06e400f81c902e61cd41dc41c984221d8a0dcc7d10371068e0fd820f07761f440d18d450373158c2da41a384420842093c7510052003410783bb016e088c2e785dd04421a0c09390eb05f60e5c0da819503464be48f691b30f6a264c0dc86890cb609847768fcd1d0223bc08585eb2a2906e610783bb016e283451989f903f649ec87841a3938a13944e04127805225da072c75101ca07f40fd81f50436068c0e440e58052271401480e5024e22ac4e09317281624ec4de81870511049e10783bb10ca49e40148d371361039601489770b9e17743a886830f6e02dc110865b03724c7a042c95d0053039415c808504465bc4a1191d70052049c164806f12da13840e642c9816e244c119891c8573039410f86331f090a2e6468879228d09f640a88b4839307f47bb40ef8e1a1cb2072c0e5010a02dc11191d7123a00a40e4823301de0e3c48941c98052088c0e441cd844604a67e1901b06623b92072c0850446087c69b91d7005203941c797032bee03bc311806d025207261a68fcf067a3b62094c0b7139e19f44f140e5810a34dc014822323ae02dc0e496cd01ca08cc09489e2839302dc064820f0776073411989cf13c607ec0e4868901ee4f147dc9435057625ea0e6c0b70192083c1dd896312e207ec0e4868901ee4f147dc94350576256a014c223043e00a20e4c37b06ea257a093c22300a503be11180879fc23b6c1988fba810b021404386331efa09f2043cd370446007410f801501de15e403e8725010e480c09389ce810f15e4392808681df0034042891312c61b9410783bb01de25cc3e587bb2dd6217c46991210ca61d7c39b873912d606444b040ef841e1dec3b99120810b021410783bb016e088407781c90ef6073414589711226258c3df92c901ee0274bf5428b81de173c2eb86350af1073607781c9041e1dec1f983f505f6256c2bc87251352049c4bd41c981de021410783bb016e088c10f81c90af210643119203024e278c48e89e50d121edc35788cd10ce5bac69b89ce8393083c1dd80b70446173c2ee8971122625cc34481c90d06256c927865b05f62584b77842912c507264b9891312e2072407b89628393083c2dd83f107ca25b40e4893481df1bf40778d37071e080409e816b03be079c0a681cd051303043f641cd803a175c22a800d127a1e8c26740ef8dfa02140e6827d041e0eec05b8d3708063df4311872124860a249338a0d01de2512144ca39125a03dc504427d843e09f20e6c6fd010a158cb978289147a28e449687b7039a34dc4074289841e0a2c4ab828914050a2e107856b0ace28d4144c191128d09f613d872504ed09867b8897e843707f40fa895084270804944813d097d073605b8689019226444ef821f03f60dd442692770c4601b41c7827c8347073451c40f383fa03ca0cfc7bd0d5d05f60648710810b5b34006808502fa1a4cb65417d82fa24c42708a3882fb138c26f892c810b088c10f808501ca15e4392871b06d6049c4f1891d025313944ef4127816e087c9b740e592e2244c272896c810b003410f80150d261f2c35e87252dc2021420e84e11225021e10f852106f63b6a042c00d0d2625b4042808706f62822043c96d0af224b400680152dc201bc3928db8810b25b42bc800d0d26087c00a87251352277cb70852118a9014e6d38051a75a36da014cf531d7a0cc47b3400d80520034270800d00525b3426b8a1a805f15a410783bb13aa23a46a240299a6e00a4498805101ca01444908053126624940148931005e07fc984892c805f245449087bb005e247c0c8899312561e5c3d180850ac61594986892c810b24843dd820f077643c442f88d3283e1a7a028c92100a624cc492820f077602dc488890100a224541ff81910d5224ac42e856913aa3dec6a24051924a0034042858100a1021648889011242014c49980291262008c2ee8679024e064424a892b12321cdc2b48179010a027425840858f76083c1dd822326a24e0c1b986e513b9014e0068925281e0146269892c805f083c1dd80b7050a4f2c8784029801a138c26a8924801b083c1dd80b700a60034028802f033e00a2017c1fd01921ef4344888710fa1ff445188c301ea5bec23f86ae8053014c042805102fa00340fe80b70f7a165434492632a5a021c014802f2496494c2a28547042500be05b80c9005e1c442359524805f02dc10d81fd0ace15142a3802f269a04a43fc88a92b1100be21981fd016e03243de85950d12083c1dd840b034651ccac485770bca228c8be802f009e4654428881729560a2c17441a3888e)) (q (ReplayFast.packedGroup 6 0x2e00f800b0ac616842cf8499024e06440bd91190a2d0646283819108ca11840b18c7c832335fc66c8d7b1af235bc2fa86c50a3e150c0dc84eb1112233c37541278016126400f85a10b3e049c28381911af635e46b7851f0a8630320c8c59f0b4611846b98191192905ce2308c7a824f002c253801f024e118468d41278ac6145ca6b8cbb193a06640e6401f9a2a5df4093400b824e16842d1801f00165d746b6400b803e33340b981270bea068c10b977d196e35ac28387551ace1b1437588cf11a2444444488b90432358c2a18487001613ba10cd4df093633ec8978c90842f16842d1975d1aa9068e00f81270b42168c0d187552eba35aa0d1cccd0bea568443688c1087e007c09385630346144c2d085a329ae5d7469e41a38bea0cc4b4b401f999a05cc0d18219056610c42b18513028a139ca6b86c1042e18346778ce919ce00fc198801e842f17d410b82872b42357469d83310de2233c2e286390c76355ca6f8cf8850f17d410b886b10da171446086f106620a1c31c863b0572537c67b42b382e633340d18431042e158c6788d891ac21834af495a110d6051436082b2843305cc15d821919890aee0b98755198208660b98ccd034610c410b8563028a1b0410c95e90eaa33c46b0860d2b4221ac159c5c50c7218ec68042198ac605cc66681a30a26139c6778d891aba0a1c2fa833104c209640b18c7e8347068c6c284611af9068e10b85f10f3a1e942b187810346361c2308d7e837316742d0859f18c204f459041a38862167c2d18755037233ac65d860d0a0e3604362821918b20644a6f849b19fa068c31d914e843316742d085a318ca315c2698d7a837316742d0859f0372318c63285670b4e2c8c09e8cb8837316742d1853f089231720b9c2b319c2331c66f85ed04321d5416381b902e6335ca6f8cc929aa3354218860d1026453c43782bb226e320c24d8cd282e733840dc821919be0b240b941b98d8a1b1c0dc8cda859316842d186050c1a113c66a417388660b1c67085ed1026171444788cf298244f466d94d702e50b1e31c863b19ae537c66442b3856617c42fa8d88856734cc1a38d2f0eaa1bcc09285630566145ca6b8d04857316842cf8d3f223235c2159c34711aa46dc08595088517042ca2842878b42167c6a391191b0509f637885c322190986ad092eb140d06e6a6b8cce824f33b469981b91a56049c2b185a10b3e3334688825b2b4200fc43888232916341488c8512837334ac2b187a50f3a5ddc0dc84a70f0216742d18d1b1a5e1a943aa9500837334ac09385a10b3e3334645825b29d606641a39515021604340dc8d04846b008427e422794a629342b28a4e843717a4aab4215a9ca35a2108c307140d074e2f992212b4107366c38cdd1a8217d401d810b0d8e52fa0e4c1630e5906e688c8d1e834706e40d194df19fe337c15d8cc8834735d416081a28373328c6418c9b056a150c64341a399ae150c66d41919ae6150c6c0417f803201f20bdc173198a329c1988cb082e7546c6a5832f19c1051628e919d0a25050e00a8c18824f179c2f58ce081ef163437e920081db1f149af40e58e0a4ff2042c6690ce6178a017c66b0cf63a42014c09502ca3ec2011c0df01c6384a00fc5f30eaa1f7447240098012054429b401595f215a4609400d802a088410f85dd0046173c05b8029010a007c4e3800d12ee0d3c4d582331e9a3af416382b5056606447b28e17137a1a0c25480c326123d842b289c0801b34dc1578029003e271c04280b7024e032400685a3041e0eec10f89b103f61eecb75886110ba21248ca802f07fa26b40ca80e5030e03b4bbf823306f245ec6719403138a131c100910b137103b64288029003e271c05b81270446087c4d595ab1372166407680f705c6101c38096d081ef00a400f89c70e72021410783bb04423b2c1ce825704b205ec7c48db50832058c7cc89b51ccd03b610f8223135656ac4dc8599016e032420582211e9a3d4c1ca87df028627da072c9c7135a083c4d880b707761eecb75885d232a07ec064840b0bc217744de874f0b2e05fc3ef814301ca27dc4d540e5816e0324119917b028a338c47989c513721f2c342870d0f6500be0c88a27137a00bc49d401f80520394076801f123103b610783f71275007e04280e500520034107893b07ea03b44d889c50f7e007a072c029001a246407280f703462712072c085016e00a448c8903032a083c1118023042a087c1108015018625dc17d93c3014615243bd82271c32385c7108e35050e08cc11a86c710820c22042c029123203940428029001a083c0118221002a06e44bb89c702e626c41f483f5058e24ec06180a31c3105ce00f87bf138a1a4c31997c2803f10544bb820f0776088c11096eb10ca21744068851039224ec1fc80a303225c544de817303aa548c00f89c10ac65eb20e4c977016e083c1f789ad27b24bdc4de41b9805203944e381b9138a03de10783f3136203dc272940f138106e600681a38f8a19dc890412780522462072c029123200a4006812701ca068c349867922425e74b1587b5013a26c405b820f07764b2427089c0834703940938029001a0abc05b80c9096e083c1dd89c513621a243db81fb24f2219442e886710b646548d788f303460fac06089ad0e7206e44de857d09124be425889c10ca61394b7741b9816e) (q (ReplayFast.packedGroup 6 0x46c70980ad26b1046e28b816b023613f40ef8d430922157a365c5af0c2a183c2eb894f008a082428885050a163d3c31397a90e4a1bf40b581df03ce07a40a38d43069e02b436586cd236258e414c849905ad1b3e367833b06463a22367ce95065e40e2366c4910ab51b2e05685d3063632f42eb96ff1d9e100c48586c30d831b0476e86c99db60cdc72946c3956e2bc45768afb15e62b6c8cc8af88d831ab435fcfd1068239ba356c33506463ef2354c1032a9e048c71c469f8412195eaf5816a80ab3d7c8128ee7200a38b480785f5141610c402a89fe8cab06342eec189005516be4a785fd0c6a1954b42869503de5ea434787a30f52206c3e5956f086a5b3410480450cae55cc396816302ba1a7c49e8f4f1cd6177425280ad0cee16ba2eec4030f4624f4aa781032b6238e487583b702121a84b1b8b9b0bb91a867128ff11fe63b7474f8e708d3f1a3c34a80bb05ba0b5c081962b2c9a0354735839f0b5d195e10485110e4a1bf4763816b127a02ecaf54655929e17f431a87cb0412195432b4677838e145c0b181370cc31cb4384831a8cbb2e2c29f8b868cb73aa423090548cb314fc5fd4657aef6040a32ac81b0f9601140f080d501f21fb435d84a30cea19a433c8403041e38e470980851d8e18be27d85168c1717f430480450b61182634996028c0f296c26b84e116cd181686d96b72cfd17a625097b68bcf076497245e18822052c0f845dd970a2e1c2f38b8d2f6617745328b83071a17822f3cb87089214fc269869516ea56bc9708b7f10fa228c49c97f08bc3112429f84d30bc22e3434a978f16ea2e0c97093a9127117862ee96ff1705177629f87bd09a624e40ff88a71152225446384d30d0a1ea496c802516fe2dd434a8cc3171a4cf459845c5841203640f845c39d0a3c6472b45bd84da386c8b845b1ae9e5b822d1c64f04423a422d0cebf2b7d167e8fc8645095d1676278960e8b370a7c0c6931305ed166627e8831031e07c22cbc5f92d8d15fe106857d829a05aa2bdc06500c207c22bbc1210dc222422b9c33d04ae2d3a2b6c74307d21e122b0c09503e115263878efe8a8f0e3c0b645458bea00eca3340678cf2496a005c00b00cd14f60058f048a6f002c7814029801600a2296c00b1e3914a600585bc8a4f002cb91452580164d0a290c00b1d1914560058eb489df002cbf944eb80165862263c00b2f3d12ce0059536826b002c09a44878016588a241c00b0db1117e005971888bb002cb1744578016362a229c00b249910a600597348837002c89c440b801654fa203c00b0e650ffe00586da87eb002c9f343f38016383a1f3c00b27d90e660058dee872f002c99843958016478a178c00b05e1069600581a486d7002c8f74361801620fa1aac00b1b610d3e00591228613002c89a4307801645a2182c00b22750bee005911a85d3002c35f411180160442173c00b0f6507c600581f084d309a4b494139840604e2172c201155e05aa170c00b0db255c215dce910e59068e005806708a5002e00582bb034616842d1845908da35246b442d98d8a145215dcd230016116c15d8d2b08e6002a0f7c05d04e64a820b9c3db24c9002e0058d271a22128c3d7879d0d76002c6938d1102e612940f741739a2235ec0b982d91af105ce1708d111afe1b140058d27094a325c0d194e51aca147c2868cb9021a00d40b984ec85b3002c27f8d26859313945b341eb8ba6172c31a41dd8a1e05aa0d1cd230592068a0b9c10d02e620120d1c00b1a4e07ac0ee81a305b231da0d1c43f08b6068a171c1792fd10b662868168859311fc234847b1a560aeebbe8d64842b19a435d4173842a002c69381eb03ba05a4286817303d6077410a81690016349c28682bb0347068c695977d18f211d46aa42bb842a0b6465d8c7d0016349c2868d59057635a423b977d1a550aee0058d270a1a05ca10ac2bb02c632b416c82e30b4655bc1648461042a35b41a394fa8593085416442e3842a53d216cc2151b0e0d1c66e42c99afe0d1c66c41a388e6068a10ac2d9059259fc10a82e19a220b66005850b1a4d08561648d2b087e53f42398214824f17fc09342c98e4a0aee15d8d08858f008415542bb85760dcc3ce87ab0e590aee1b981eb03ba05ac005850f1a4d05165fe8bff0aca300a005c14500161e743d58730857344444448cb2856700cc131944a802b00542b5856515ed0a1e15a866284c3184c22b42198bee0cec1304145828a1e7400587ab0e5a002c3d581eb06de34246728ccd04ae086428890e51a22341411ac5f70646098210cc00b03d607740b54145801607ac0ee94a1028905ce11a8c7d08be35620a2c615028a18d410f8173010a5de20a2c5fb028905ce005879d0f565752005c1732a1a002a0b9c21902c605cc2348d2282e705cc63e423588d2116c63b41458ac6172c2fe8144843307ac0ee8169001608c40ee921326b6273210bc6150c6905ce2348172839b08d424a41b9a9c61252005c1b91a561c9400541b9839a06e423c84672a2253946b241b99af611f423181b8839b002ca748cac8373085463e41a3a9fa16842d18d591aaa11fc6a48c768323159455f417ba9de06fa093c6450ef60b34341401f806e513a005c01f0ac6002c28994d71a6633341988d04803f049c0058163003d049e00595c0803f33946668c7304b2462466682611a21) (ReplayFast.packedGroup 6 0x7360b2805909621c9438f811b05ae0b740e683eb2921046ea94811a8aaf152c13a83f500aa128c2c684a50b1e073227ec2d7074a0b720e6c1651a6e0b5c16e81cd07f90fd6ab7854b04ea015402d96bd0b5e01641448019000a04942fe87330f565b341fa850b094613fc25290eb0e0e1ecc3a243f58a9609d43d581652d9a17f42d7805500b20a2400c87332ade016cb5e8005024a011427e84a701860fd42ab86f115421c9c35d87b1072a36b47cb4557aade1c1c3d9872704ea188c0368d370e4a0e1c33b90550b7913f62a582750f565b342fe85af00aa016414480190e6655bc02d96bd00360074002812509fa0b143db44fd8a9609d42fe956f000a049402a8019003a006c2d780590512016cb5e87ab2d9a1f44b4281650c4601b455086750d6a5ea41c687250e3e145c2ab84fd0fda16a469047d18e6643ac3dbc7070f66346439284fd0a2d1eceaff84d717451c1e38387afab6629b23d5c54b04ea124227ec71f0e4e13f431a82150bc613dc36e8495061212c227ec5d30c4e102c27e85530e82592c25847a5868e5eba3cecf8f20111e568a180c28c7317d401d8d5285b3020c31c85ed05b11e36110864f1d8d1cee2fe86350f9608543b145af80ba185413985ae8a97152c7eb455f9c463f7a2a5d56f1faa11847ec451fa2aa152a002c55f00f60012276c7ad0f3e1cb2002d56f0abe095413a873b1dca3f5c8018e790a22141c809901b202217d419e851f0d8a1bbc46788d71112208c276800504591d8e76382ba8ebf5b345504093812e024c20d4753a03e1d54812473b8abe1c26b6686331541157eb6684910abe1c242af8e7b2ade118473a47099542015402e801d0bfa1434288850702c65ea438442158d1e0852399d3cd055258742e897810c69157e02a805d00b655bc73c85110a0e058cb5e8ee520063d7480990112036157c7eb47098f961c2439686691d211c263e5867707e3379c35d4289a23a3ed417c41398d8e453a066c1392ade015402d96bd00ba01cc8098733149629745538aa90ad634dcbd48a97019a2a3a09cd56f00aa016cb5e805d00b2007400c858f02720804277813d02d60dcc3788707051203040c381c507e2404c38487338a7e112454f4709954a2a9c5548a970aca4992224c44920051c1e5358a6914da1c16224853f21751bc615792ed054a0b1425383688dd3592454246cd868e3a5a365c3ff06351b0e7268f3b21ae433c086833b115907e61dd8b2d2c6e2604a2e87bd189236440fc46a189aa134c636469f89aa2c72346c68d09aa5f82346cc0909be301a2decb7f17062dd459885bd1715155e0f1805500b60164ab796bd0a2e155c17045a98cb624a42d4905d03f6293a2abc55703c9196e32b86070cb6417434f8df904661a3234fcbd909ae29e2346c7bb06f2437420f465b89c2134c53a8a8d152a16f61bc82330b79195e32b8c5d09ae2ac232bc4e120bd16660418199006a029c3f7812c8ae717b43aa88bb0a950ebe1d782ac8abf147c2b9452d881e25bc17342b99dce39ec1978fc6826304340cc803505721ffc098449180e601520e6c40f074a0e5202ac1cd00aa3b942308ee6839b0154ab78ee0831f3cc479684611e4901562d786270cae196c02a411b8f86505c4ce878102c61e9c170851680ab01142d786110d96046cab78435129e175c36685d30ba2082402a87c3282e058c0ae85171ea213f4010811f092a063c248840f07f202ec0e644918a5a07c43b680f90961063e36580450b5e1844a0b81630a2e174cab784350bae3d4427e811f02ba046c4a78cbd0c2a5ea436688a10f121e9c25385c512161b0a02ac61102361854bd4956f086a183c2eb85d30ba2082402a855f02c6057439385170cee063c20980d907ce16620c7ccbd0c2a5ea4ab784350bae1b34361818f18022ffc3de81f8831f175c36686152f5232f436183730c4607dc0c78c07176e305c34684d51099063e2eb86cd0c2a5ea465e86c302ba058cab784350ba61744104818f22ba124471c802b09fa07c43d393868923008415480bb1215063e30785d70ba6063c08f84f9076246c44c083611a4235442d38d4e831f38e401584fd015a063c248809a8abf08242af41f997fe2fec5fc8bb303f2009208dc38d0f9e1cb202ac6cd07fa103c02a8e1301aa063420d4055af5232f41fe840325821b0c05d840f077655bc21a82090a2e046c1b9872706c2459439a83a709fa0b840848021018a125416b865300aa31245ff92a5180501560fb869f181e304c60c8055002a10b234fc83510d2219442f888511a622cc6058c1b24b2304232dc0450b5e195c4a785d70d9a183c10484a30b1a13fc28684a50b021a7c0ae838d0cb60ff4207836107461aa232dc38d02ba1854bd4860f0ba6082432d831b0632062420785c506c20eac16d90eb16ea2e0c5c58b7f16622e148cc8b8c8cb7175c3544657808a253c2d785d70d9a1b2c104865b0946163427f850d094a15d435086568dcf10343e9840a8d43057430886150c1e174cbd4838d0e4e1a84173840f06320ff474246a18bae174c10491b10d520c6c1d181090d421b6e1a083431d05046e2c3811a8d9b04f47a7465b8d9a1b2c2d786152ade058c28b97a9038e196c36c41cd8d0226740e684b08db339741a3832f20b51b3636585af0bae174c4a780452ade082421a855f8b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c22848118082114a407c7c30851202e34a82df016e104c3e58e9105cd20161b582508013071c00447ff8e8e178a399c00f0e651ff699a87150bc51b6672e86d92b8e3d0a3fbc5d905551fd696183b90fdf1d2c2f147eb8f8626722a7c54f29b91f963bb82e68fc70fe420187750d965c523efc7170e26178a34ecd4303e11a6616f80b70d3a1a643eecec71341192e32582e68fb31c7439182e68fab5eec17a47d38c8a178a3e8c3a507f11ece1d281f08f5f0b7c05b84130eea19ac33d84830bc51eae3b6877505cd1e960ed81ed02091e5658c83cb186d022e04580c286c718741b1478d8462338c1ff83670a2a178a3adc7c30f051cee0c481f08e67006c7554709a0ba134c54a470783c207640e046f18f421e5c39540d9841e036477c869524d24d8c1cb82ce80cb0234032937a8a4b1a54a9e80411d56104c10782cf0a4a06246bb8119139a0ed43cb86bc8dcf1edc72d43f3aac60f5c1ec8ac2835b0ceca284065811a06940d6806507e51b36100910a8d871ad42fc86450c2a178c1ff91d713991ac618a85e28cb71b3484b460d9d220d522d7c20f0b5d17a60b2815d090d00a604880288bab05942dec15d03e1154e2708bfe854b010402e9507011a17442a982a48b5f380c1db45a98bd255ba2d1c6330f9647342ea836b04a5155e67a872f0bfe3a422a9c20f0056094c0c4830f1391152e75281f08927045401540178ce619a4735801685131d543ad8ff283e71e944ed418f80b256a20a7c0bb0172542a09cd4db0632053c21b411b9b521e0202ac68724b9001602a807b0009033619d833f1ddd001600680550c5618cc06682550136046c1b985af000a55bc2fe8045027210d42a584931bbe07640c790eb05121bc4a6e917923f1063e0c783f503e5124e0068553031e12c42498ec70f6e07ca2a9d0eb01320a26258850b09fe406477287b70511152e1b98125094a5cbc2a5808d1dca404c19d83690cb9152e00680c30a87350c8a144f78bb20c62248c30f054600aa218d12528590b663d987ae851317c41609451021a38aa0fcd66f203107ce80c8ee5202a38a4a5a819905b22082066c1f30cd60334006811b06e617f4748941683e7033424c84a3094e015404d811b000a17f40f986830c8a1c24162854a83e718cc02a41cd83b607b4081405580aa073404d801d02360dcc39d8611282e189cb7141cd892207320c7c4a5092e063a0e6c5fd0136015400c85af00b20a24399956f00b65af408d8005024a01140e683730f2a43ac8018f5d2d7e3b920e6d6cd0bfa026c02a80190b5e016414487332ade016cb5e811b06e6001409280450f2a43ac3d9870681db02c4258809905ad026e04d80cd80f6124204dc09b019a04e4b6a96cd02360dcc2d78005024a188c022806d001a073402a873b2f52006c02d860f0dce3b3c0b580ed03e6196a0e6c709019904e6b668aa10aae1242066c09b055e046c1b985af000a55bc06684a5093603048af81390a0a07340fc82cb1b2210c401d8f371d8a3c3c77b819b069a2bb2218c3731b2210c4a5487ff1002222440f84f71e6e3bdc11c8f2c8863432c8668f332186527c84741f9886200ec19d84f71032208444491b703f2405480882391f8513de19d803b045e17c480c44319e6e3c9c7968f331da63cd477b854328aa222ca3b43f586763b920e6c4a5093603041b9915f02721b5c060849b094a0abc18c86b12e5e3b9419d83f48273049428b9015055e07341659019038e04e2211c7990f521aea09cc7b71f3a108c7628f271e763b4477b860d086217b43aa8138839b1edc3c4901909ee3c3c84381cd212d13de0cd875b15f9108e80d803b0be208bc40e88b908463ecca538fae884717c4143875520290fd680a900d20323b9400a947e87d7051c09140cd8136046c1b985af0bfa011416b82dd2c560fd424b94dd0b46026474580cd073e4eaa066c09b05ae0fd4a6e84972c5616bc0028125008a0334282878d2832183ca4882f91d9e079cbb840cd87ea17f404d82d70b46537408d8373008a02642d7962b1d16524c24b82dd07760abc00281250c4601b428b84f70aaa13e42a991f90056183c20583951d9e108ca4883eb07da01d4b9780cd202603a42d443f581360abc08d85af000a55bc0c784b085b300d48db87f12abd0a568db9508831f142c27f87d1006a1b0cb74818f1e723b147938f3308660b620fcd4a92185026e08d8373000a55bc02284a70946126433c866f0d020fd42de87ab00f601d410987d30a0a5db4092800d0faa07e40b581d503b219dc091829500560b3404d46778dae3b2214ac2af1b2219da0fcc00d03ce052c0a38d431cc258e418b82cd052a07e47f347d3855e16f43e947d5a28a506c1668e608fa7001425384a30932046c3db86768fa3384472688e71c891ede19d833f1e7508a6a3882288f57128cb974677a02a40342cc8e288b7b0fd433c855780f61d7a1fac67900aa5b341fa811b0946126425382af000a152e80a900d1c523b9419d859887eb01cc550411b8a9609d402a807307ea0abc2a580052d9a155c08d867915421c941c387270cee1eaa0e6c75528fd046e1fa80050a9609d402a85af00b20a24ab7805b2d7a155c0e680c102ca5b34157862300da34dc39283870e3e1c9c33b811b0b7a16a62d487aba0363f0c69a8ee48b7b40947738d351f8d) (ReplayFast.packedGroup 6 0x1f2c35e86931672568c2c586048af32e3c3618b8283e704940f944078b52575c5d0424f9d225dd2042d671041215ec2e2824e802f005c12a80850af2189cb38840723c915e600b840704d1146e34a9256880f095404281cd870e22c2042c017125e021431394250412005c4e180d9039a04048c295ed2cfa5894aa581692c16384a0e6c209002e0214b4686270f96040435d967d094e23aa042d20d002f095403980170f8a146c042821f287e24b430a971b10721aea042c0170f8a02143d897b0810b146c04286932fbe0732042c51b0c4e18b469b97a9002e036420380850c1a0d543338422880f146c313862d1a6e005c38f840706aa083c51183f88a37005c3e286bd0d1e1a442bc89a088b33a4443a876905cd044e1d18318802f005c34786910d265f7c08981cd800a072649287e7200a11647fc41138f4634dc49e87dc810b02dc4bd977f12fd005eb6487cb0d76021404e84a7002e1eb43d38ce3046e332c0b182572e19005e3e582090d76021425480ad094e03e403b8921041e005c6a18e4308be120c0f881130a3502163e586bb2d92189c3168209039a57acaa7810301aa0854490820f002e0214766845f0391248669b8920928f394c12d8e62928b3b74a648fe2927f0e8c25945798af23bd2493cfd308b23f52483c4031fa122c63e5821f249249a434a9711188648ac87c8927116123de1838e6a879f0f3c5cb473b831a442a361c3db158d16be3a082e68b530f541e98ad88b1714fc59d814d127d11c66f084671bb511be23c84612105113e0c48e42854b28fc201425d99c60a9412e825718dd0a966718c7504b23342101c231049a03ee671836a81b3113c33a86c3089e03ec2538c5b089e1b0c2c5846f01f603649e782a50f4a4d8c8d186132cfa16bc101890681b31ad42fc92110c2a0362152c58b01f636ec361844f094e3f8c2388fe681f711bc361858b2346083c07d80f9054a16a448080b9015a241c03985dd80821cec01545a98d86113c253858b1fc63f9c2d484591fc916a622785a90d8511be361844f094e59fc361858b2346083c227804110820a94253846f017202b448390db076e017c2ee446f8d86113c15284a70b165a047f3846f1fc50a9636180fb0b16113c15793cf054a4842361c101089e162c423864511d2083c15788f70bf21b0a47bc9450b1623dc9a34945889e162c423864511d2083c1578673128a1b0e35a86b30d86249cbdd49458b16250e7f78fe708f23faa49fd7050a0a5ed249dc8fd15e20f6457e43cb87962bc249cc3bf07ae2bba1d9c3b703121b2c1d946a9abd61aa249ac7cb12675efc39849318636551a134c26927e924b634a96ae92575aa470449279d2214b2492d0031fee116c80949239dca3d7412b8fd68b17206c2c582af1243288c20140858cd23a440428e4305ce1b7c36e8122923f3b7c80083311f7d227e20781f082e305c46de47e788da11847fa458b8cea113e22786b88aa300cc3f3452b892a154425a444f8c4e113cbc086932d6e587c91244c5913e39a2227d513089e5c44157858b2f02577c770836908ca11646d38005121d113e2c5844f1242247c295849b2f0213146e484711ffd14ae2958921889e247c3d99513000a402422c8ffe923f4064227c91f0f964484227452baf6e113eafd8627089e18b43e586bb0d1e14ac876491f856a247c3e582af0b161aecb8895df0f3a36d42328368923f544c3e582af0b16001435d97112bbe1e741b48459121d24765b183d7158104466a1802b022205aa3d9c7b3217e11ec6fa47b388c21eca484c50d0961241e483890916120f3458d47df8822178c3ef83ff02a5162e15795eb21d623cc3e597110d7608242c549199fc611d46dd4915969e2d1c5a28b53105a2d32489cc891a5a0b046654911a3aa38f2487cf8d1ffd243676e8fef04ce36ea484c3bf07b22c4a483c3d707c60f2c61c49059a1e31c423b8d28920739c41a38ff28a4b408c15f8ee6854b1494152490199e60ac466548ff9dca0ac47c848fd87a20f741ef8b1a908f4f6c42382bd056e3b2a47bc8f7057a23ee77584791dcd23de71884791c5923d6810846f1ff123a6157946911d120e633386711b5220e2479c8f51dba38941608ff091df18cc35c48ed8f8a19c475d48e999e64f7464448e7807a394a468c4791ff9230e1b688c30f321ea487c47b78be25a6a373c6e70f6e0cf475846438c86209a467c3ff1cd505560aa81e7104d230e3ef836c917704f420148b58c5a1f2c313871f06aa14b41fd48b3812a55f2458c2ab2e3a1854b8f45718ae2537222bc45704ed22b62f192c31c71227e023816c9137390c71c9224816b02d40568e64912f17cc2fb95e91e95115e30a84569123117c2418518911f0bb413b488b98d615ac2b28b26910b1ea43cd872c9107072c11b83e690ff1d1c3a58ec890f75f6489f48798c265c9243bc40f05ce1ffe18387fe8f6711946fd473b9a861cea34ec0f901f6010472080a90d3913ae3d984ea90eb3a4439445a384f2017413c8cf50f5a168a439c5150d05214e326885290d31c2c129485b906e10a242bd13f26e1214e1d382a6908b123441348418f2e28aa2a4c7cf0a9120fe0058454907b15ec125483b9abe0c6a3f2c76f0fc920e63ef82e6906f1e841d1836c905f104c17a82f700c22012399c0190e65205607b97749027)) (q (ReplayFast.packedGroup 6 0x15d488c4a39894a145a484c909095d15ee00c81930af528d62fe82168de71924326834e8c23221430846ed8752064a2dfc6f30b7e1bb2519c575270928be6e182631dcd28b687b958b2d7928ae2b48aaa945317f4b634a27864e3b62308c9c30bf21a0c31a86110f55289619e8edc9447019c18e4a21a0ca3f4250fc31b038e5f5250ec1150a2d286e72c84c894332fd41e18c18942b4164759832f1e7d27cea0c89f2930f17644c34a1398920f4c34f43c9986a0f24629465ba0820cbc74b44db8cb63c3a26cc4db09b22ac426e8c5c89b313642728aa2942343547c1825b1e6d27664ec85c292ff25fc78a497b83be25ea506c4a50b711fd680b8467200506260c487f494171a947404a09846e06c40d481f0940b0c74af984b289b72acc63684db18bd279673c8345203504664f28e5280cf04640334795ab3e1e54b504a018f5a1e7c39849ff8f424f8a4fec7cd2f1906ae1d081ab07f927ee4e58ec693f317fc28a87690d05227eb1986d7023a046444f831893ef0d1c77340cd819a3b6c73783471fc10cce7378fe106663eea4f8c34113e127d6875839f11e527ce85083fc93e30cbc7de472b8f861caa47ac33b064a3b62468c8d111e927be76d8e6f065e3eea2d7c7c90b5d192e323864a93db191c34d87dc935b0abc4d64993932600f401c8e00819b033472989e9867a3a0a4f2c3451ddd278eac897391502136454243f587ea39e24efc40311e527264e48eea93bb3524a3c869b0d4d276e12d8f6693af1dac4e0495392a63d4a4eac6fd0e5d23464ea88d11fed2756236890388e6405a1f1c9031db90f5e1f183d71805273e49e831c9397193432487d8939339fc1a3902e924f1044387851483e74624493817583e605d24e3c1d909a12716bfb93e0863f0ea4a4e831e8f1749148d6878a931b00fc4c6459f8ba217242cf49c38ba2172431a4927924e53242208eef292e3b624d5c479135527063d087970e5126f6b5d8eec937313cc2f145018a0212d24dbc7a90f461b8c72c49b5967e29542728b409363160428e49ad9e7a43aa2a7c4af0a9e12d234fcb1f0d3e2ca24d5c461200d11663e1845893533d84813825b1dd1261e2e586828a6b261c7fe41d38d8e074a164d58f16d2563c29a82c89337396426749939c4e00d473949919c623bac15e8fee931b00e47044989a77638fa4c3cf5904b63b7a4c2d54f0769260e7f59025068a39ea4bfc97f06820ca4747497fa08e0cbc74e497d9cfe3bac1978fca92f7075c0de488b8b4a222a032d48100c914b63e5852c8923088424842b3867a0aca4b6c5671e2d101626c8404909725b4425488183b2220249cc96d1df104d6100813491fb24e4af3440791fa101a49cc3d112710a1e2f8828692ef50cc767429792da0a5a3a4c96d1bad026e04d8d0682271b7c089459d8e921672305c60b0009166e06e859a8b8b104c2e2456d8f9215b24b8c4dd24c505460a8907892db55b400640fb846203ea25dc1f5097510b62b4842c92d31ea4bad496784025bd24b2d68b2cf514962928fea92c33b7c7ff82c11c4d257e7298e810582380206cc18901b1256e7398edf065e3efa4abcf5904ae3b7a4aac091012a106a2cfc5d90b3d25468008edf068e39ca493d0011f7e3b7c69a8e728dcf1b9c8384925924e3f5a295c52b095d05fe008817e9243248449283d507b62be24a6c36d2bc235da1a4c20f1c5e0d224a5c2d7127a0ab24a4c18d1c8524f616b839f05b9233e3e582230d66233a3efc6b30d6a18543ef492597fe0f8458b49219656314c1e98c1891d75784745482d890614e2358c29907710dae3068ef509d9073614e82d681b3083c35883b680cf04740f8401780ce02ec00b40b7898a462c41680b680cf019c0e6409b99c6095c665406781b20dac033801701361f2c8904067802e0dac16b8067095e5d342ba94dc918700840c69502905b25b44af8967105a25a2458cded1d323c441979042915b372c23a90009137116c6a6488788e63f2a40dc41912d91ac614d86b107691ff64a58bf289831304be6478d9a1a14e22d4c4f10ab5162e04a82ac89a737147b082591dd10dae33c8016849326045b241cdabf2005a06cc703002f03640e68209002e01ec0b3814b2bee489408080d5008e226c08a858b118503660e6801700f608243e58633103609fa00bc4d301b2005c4ad82090f965ea48eb85a906d61a54124915b21f21e32269c01701b20734bc78b3709a62ccc1ba8b308b1719a421192ce89a7036400b858b0c66509459f87cb04120734adc8b390ffa134c21a957b20dd162e0e6858b00f60a0240dd22b0d7a16a4b0b458b81b20734bc78017166e206cab0858a907318cc40dc7c50d7a1ae43488f0d1d421dec10747fda3c255bc96247e78ffa0b9a361cea306c1107e3e58ed4839b0e3c0e6841e8c0b0e1cb8d45a98462338c02e93630af50dae1188ce324524a84420836a883f206c10485a90c0a48441b9801701b250941c3838f167e2ccc5978b370f8207fc59c882d09a62cec21a844725c2221c433841e8c0b1f1495345a9903608241b9801701b21f2ca12838f167e2cc45a18b3703fe50e443288ab0b524a9c55a8b3909a64c5a2d4c7cb06e60e3c06c801716862cdc59883d50b1618b410a862712b6484405c92832b62040403b81631c823c8c45683fa8b17036400b9425167e) (q (ReplayFast.packedGroup 6 0x384a21dc79b08750eb60f883ad14450f263f383c907aa0ef46204539829a14e43cc87e28fcf28645ff47e38f421ea43f347dfa1de0c6c0a381688f0f14640e389d88d9b1e843d487ad0fcd136e4f284da8d5f04f48f5465d9c5e47aa314cb49156e0f045a54611878659922f3c27f00a9173600c94f68347006ca2b400b801607c40d180df005501ae6a1806a8ac3008c2f34557812215822a9c0132ae913aead884ea817b02f40578d428a7b121c9bd452d822a12ca291c62922ad147e2a98a7e898b1c2c52043ab904e286c071845482770eac09d44598f96005c006852d096510e67f98ff10eaa3fb2202ca892c8629221f9c74307f106462b5819086d71dfc947429d90f2178c75f882c85370a6c2f1408f811e0a7432843538032252a164c5f10a3e08aa150c1e72f6909a622a975d00c65f3a130d4c72eb90156b668054834b128cba0413b8c9a1d3a032c067063501568de816d024a0194a5280550276194c69b872f0dca0a841308b3f166e1f040ff81a5168604f455a826907b615ac29195c90f0e2cf4872976116690696107872f0bfe4734be98459101e191487291db034909a655a8b3f166e07fc3e0820f239a194c5a182690ad61e1c2ab8b350c8a0eda150c2a10e5d098602a872f1a6e04ec0b68261054304f4a82426182da04f40b680550e5e34dc03286fd0a220fcc6ec425d827a05b209dc16d027a04ea0d2cb3716662cc41a98b34827701543978d372a1604ec104824d25a6083c0c1c0ad098904ee69b80550e5e542c69b813b001a0154397806503061bf413441839f2e23cc126816d034a023410484c4827701549cc8cf4816f082c73440858a22173202ac24d244a021405b80551a6e5294032816d237a0034150818304ba080409d816f1cc21234734425d801a0a84329862304ba211ca82861084bb2cfc5a08a55156a09a48d2856725222cf20c1c24d094229d44134055816e0214a52824d00ca46f40c18d3725a6003416482a100aa0804366816f0292098480182c52af5015600682a10592194c3118055058a2d0452a8b39166e097455a91a5033a10e2150c5f90c8a53c474887c30e5a27e42058ef483070a8405bc0850c46093403291bd030634dc05b924506d64b4c8758b3f1682295459b8b2f09ca07f4344813328ea232c46685630ff6219caa99279077606749ab8ab486d709349128085016e05b4006840526f629d4ba240b79a6e060c0428623049a019405b92d321d60b2459f8b4114aa2ce459b87bd0d0e032c91f86af220e232c45584692df502de032836b2b92082405680b686d700341b58405840202bc262436b80ca02141648d37013a060c311805506d209765a08a55080a2ce20c1c24d04ba02141b580650cba171c2e485fd14ea14f426784550306556a29ec2c90a7919760b6824d04ba0694042836b00ca19743ef8f3d042e4e423efc16d00ca02141b5825d049a069432e8a750c6a184c268465d85925d740fc957b200514f6b44901280ab2cfc5b88ac116c6247402a8b668a530884294436b810a05b4a52824d00ca46f40a6918d0e1a21e436691e526fa18d42fd872d0f86277c134cb3f166e2d0452a8ab525be2d0a042c16d294a093403291bd002e0dac29e82690542021459f8b3b14aa14fc6f94085802e003435980851a6e189c42382c50cba133c22a883f003608043f1465d802e181a150c4a712c909a60b6853d06d601948de82a104d114f600b800d0f96475c387872d29de1b5c47b42699a6e189c31687cb0d76005c00688850d1e1a4c6ee8ef504d2471c1fd8f9686d71f2c0b6814d2f6a142407742a182da093400b81a52e223cf44844269967e2ccc59d8a550f1e2ce212ec221049a05b496991e5008e02346a141a58442011c046945b1a860692126c1d924690196134825d083a087c30a967102de076403285f92d0a18d43e58085248e28fc49387de810b1914540406582da107430a967102de08048de8d37049a07ac53a86350bf6161c0328a3f23ae203c201963e80cb05b420e8615049a18d42fd85870bfa29d469b91bd04ba0214b38816f04020764032836b0a7a0a8440784028543107430a86350bfa17ec51790f7054236ac456833d2ce514f620e855f14d6294c87b8a5b1b550dae0b6841d049a46f412e8615010a59c40b781d900ca18d42fd858714ea34dc10088f314420a844078a248543107430a8a2f145a1972126c16d083a1854b38816f0402076410f8d37237a1f2c31682a1248e09348eb870f0e5a53bc36b852d12de0edc7288402854346f412e841d0c2a02141508a5d151a0a8420e86152ce205bc100862d0f96097410f8d370a7a161c214836b23bd29760b6841d0c2a59c40b7820103b229a4316821f1a6e29748eb91df0d2a0daa150c16d083a1854b38816f0402076453491bd04ba021451788f305422a3634982d914950a863e5821f0a7a161c077872d08523b348ef82a127aa1972540c7cb0c4e3b34294872c907f184c41f4a75910a17ecb014a6b883a157c52e8a53227e296c9b88daa94d3005c0688065248e4a8252ec8f313ea0fe252dc26305823722529cd8f04c638221b5c3f908060a841b54a25971e2e345c58ac714ca4b7c5c14a21a0ca28845128ff2945f28bc7ec4a4d899e038c9504a4b9dca37041318fd694831c3422a4a3f8c2a412251ec5190a3a) (ReplayFast.packedGroup 6 0x1ec03992c10496071c10480e902064ad482a80db1229047620180bb2e5e26ec074c209002e040c06d81750d190196288850b01d2019405c82e480cb005c301851101d205b403d80ff2d9a08240b5814b028e079c0ef807711c6142c28286fd0dee4734be996330aba04741078425076a350c26080ad041e211403281310d1a0672098cd91116211e44bf4065a1260194346411da39a01dc69b81df08060ff41dc82210532350a07fd6c70c1503a6285851101d22cec07486fd06e6142c28886e5041201cc03b807b01725b347978f49103610645a3897312d60e349a9896281d31bf428585050a22082400b838d0e4a1bdc1c3828f2e5e03fc0ae8073026203a41078471023a03e405d849b015a101c4ee85dd00ca0c64458897f029e119c83e40659aa23a6c0328a6c823b005c228811d1162053c32d8ef70ffa3c3a0a7ca5b08f224844bf411d802e52ecb198065023a036c409814f0fea294a228c45108c6285423c8eb688c7005ca5d806501b6053a228d0931d5e0d0479b414f92161a7a074c13101fe01dc039815d071e142cb978505051e0e1c37b87230e4a0e3437e83730a221b94104801701d2100c1fe814f081e1144231957902260e7ca9a880505ae194c3bc869f18921d944d486a116d51de686a8a111e6e3924b368fb288c701dc10486a9142a3adc10f8479137511461fe9419081e005c22886a90206553c089839f01b6204c40287790d3e49bc23c846320091de607487f51f01114620c8a0312e504c607f807700e605741c7850b2e5e141414783870dee0e3437e83730a22082400b8b47026211c40a2845101f2126c0568ab70bba1a3455d44718a161414a0c93ab167d11465a38209002e1144a5d806501b61a3480a445180ee0824354444f831a113a098c50b0a0a144400b840307fa053c3548103127a036c24c868d026103fe288820902d2052437b83870fbe0e3c282828f0e4a0e3437e8445167a2d341078b391ede03fc22888b108e213043bc840688e311c44bf4b4d8a224ab41c6814f25a52cf69568b47167905160a18abf028a222c29f932a968f10644ae4b3f8a0a1444a43820921b25dc4721447188fe11c259ecb3925a52cee05c89669673082402480ad1edd048e0f381230fcd16ce3dc85b2966b59d47754009a73e0022596c7cb16592aa64808d0a93e30ca4736493b9b2a2aa46e543d787ae24ea481ce7113e23b72365c9030d952cbe8128fc706623b9a216cb89170e2e3c5978ac7085a2e0a597cb831cfa2e2a596d6350d792cae04480e69653159c60a4b2386463efa098ce29201a39e40989014964337f46ea83311b5d2c7e3e58b1d8dee3aea4ddceaf21aa3cdc7c189bb20a52c4e34a9698961319e45204afd88ce3f9257bc12303aa05aa06cc02101b20ab24aac9551c25294e5299090893b12747304a6d9e260cbc8224a31867253b4785493f8d9a576218fc095063d244e3cb893e8313009c0c443df87be2e6a057c0af250d16be20685ae91d323a4489441f8bae107a196c6490659124e11184928fa708843e9498b801a005c4c545dd881e1772441c027110504e636b81388b4718cc2d149999462515a33bc2230ced10b60fb842c927f1e8c49f48ed91da1ae226ec79b28410f765d28eb914da13745d14229806e08a21e2c3dd11fa0f1458443df87a20f141ef8c3892832b3456a8ad71332290a47fc8ff1fcd0ade4a08f6685630adc1588de4879723f45f983cb17050cb617795b0857b0cb476c42b1857a0ac470e42b79c223b4c15b8f0e82a7174c389815291d7383417b4247a776091c3d488ea8d9b1e64366434583fa56da19cc33906892bbe18d80d906310ce619c8e83066e3fca19cc339067e39c21a2cfd11fc20d147374ac180ce0c5a2ccc4db1d2e38ec84385992125294e75690c9021a3cd47238a5321a506760ce9074957f00546084abb8982424a55bc82709961a6c22a4aab9b2a2aa61a38da68dc31b840908a9e954f11e472f40e3899a53cc071413182624042552d00b08ca372a54fc7e71cb2209a547cd951cfe11ac73a49419cc60d1c75e419d833a2502546c023104d2a26633853f18d92a1e01184ce93cb08fc4f24a85847e38fa540d729099a26023edc3311f95013e6e08ee5200640547e1900d1c524044019804f0fb5290652088d104ea29d62fc96c7039129ae1d083fc94d306bc0d3839494c30d7c1d182e694bb1f9c2674a5b89be222a52aca55150e138460b4a5589c6137c54249939dd227ac7fd4903881e0c5a422c02b0fce2112468c8d1120507ce4c981f293ef27dc73d46178c2e51e2481d01312063fda529c5eb193d29263f38ec30995290662d8a3f2cfd204ea9a8812947f0e3c2cb4071806601c23a4c271042d038692287492e52171c0704a2f9bd60cc46e64a2d9dde3d9c12c8dca944b3afc9ce406380c6039a0cec19b033a381250ccf450a3901ae035802a8cb7196c1a083291d110bce41882f293cb0bb471f41c3838647642c549df865627c476c4981a6e244b4a414927877a2aea071c4cb0992038cb4c4749a48a5ca43a496e505e524760f081d9037923deace8ed6919b3b9480b82671b81232e41882f68f5b3ba481382671b8914e68e487ad0a7121e671c92d28ffb0cac72d44c18ffa51744c084c08ffb26043fe945c905b138426f8a608fcf037c79547e381ae)))) (q (q (ReplayFast.packedGroup 6 0x188c3128ab5071e5f4a231c4630f8211be69b8acc88c7009c5218693159e032c34a8ac503fa1a143d4802527f62b44223939c85630ac427080171485115e39b87b9004e487c52183bb03fa1d84918940a858f43ac4fa82c7062d114618b831900421fda02bc057263904ceb2e8132889f0b34a78442d85ae5f0414c83fc884b3f4c4f58eda883340044f58eee80230064008807d804e01f21ffc5f90c190fce0b1967e87cf06d4023808d0596030e01380c287af15bc2788f070b721e84ad343cb806e08aa073c013003601f202cc05901cd0f167e58db704ce3b62091c1e102450ebe225893e86d7045436542e18b261e22158c4df15ad0a26253969c84132b54b328acc83cb1c34a9341d3abb62e7a0cecc0124ca305a082c8fd020a0ac41e541838eb20a24818414fa0521d5c815413b87fe04ec173411d823a39ca081c5ed0bca40ba080c33d042103e62f8928d296903567f28fe308b63faa05cc47312b502d63a1875a812b02540f2864d075d02ce25e88da815b115c14040ab912e3c82054c4a12c0a209a03dcb4b23f62d4a03bc78107e61e22039c37b06ee2e4a033c09507521fdc51140278412019c09e80b30afa02ac03d807700e6009c00b80ad015205ac2a181470bae173c0e982e0816702ac0ae8067027a009c056809d01f202cc10782370d3902ce04e8a08815b285c03340ab820202e4033c0d5013a009c10480b5041e040c039807701f2106403380ab0166384c6a1816b0e4a220c28c406781aa040c05a8073041e019c0a780b5015a040a0a7c103083202d410780d5013a009c0b18725046e053c28c40ad884a02b20a7c15d01f201cc1048e4f0339047673f84771b29040e05a820f01aa0824af692250f4a05a424387e281b7101c06d40d78dfa5b6205dc9191fd502d606a8027002e02d409b80bb00e601ec08180d70165040e05a80d5017601ec0ac80730206009c10496ff002e0fe4207811d01af175c2e7863511a102ee06a80bb02060154104810301aa57dc0c140b582065bfc013814f06d602d2056c0d5041205ac0ef814701ae02b472141d3a8f227742eb8ec2816b040c06a80270412100c1fc840f016a03e41e2910b03a50f160818209097d02d608180d523ee035c05a4103802e009c5208102829f02ec06a410381aa02ec1c680fd8806163420183f92a16053a06dc3d70af1035607e807b00e6040c0138209002e4aac0f380d501b605ac70985d70b9e57ec170c63521b5074ea0b86fd0f86176c3d4899d05c106ae367899e81fb040c07e411fa7ee3f7a07bc0f7282d040e013801703a6290416e838d0206005c01381d31482047c0ae81632c560b5c1e285c507ce0ff4207893d0a0206aa1f3c01714820fb43be8718878b074c00b802714820b5cb15811f02c608240f081e309fa02541fe8e4307ce176a081c027023e058c00b81d314820b5c01385190412040c06d854e83a70e3408f8163004e0f1420c83870e4a1e1c0e988e9299e342a0e9c11f08320e1c0b180270e4a14640e38073078a1e1c10481d3133207220e9c20f004e113c1e58ff31dba3f8c0e98fbc8833009c46843c5823e01ec0ae8163004e082400b83c507f2100c1c387250e3e103c2ed851d0fca071c4ba9603054a173c22743c5823e058c01383c506d70dac20143c5902a100a08fc38d2d4a04dc09f8027023d0ac65cb83c71599047e00b956b10f20884111820f054a290416b4097823e025a0dcc7a10f2e27e2082c3c50795025e04b8555037103fe6a18e1302d5019e0568e1280cb10442f080670561009e0138065002e041403d80ff0e5d0c7e6a495650e2a4722082c209004e57b40b740d78442088c152820e804f009c05c8a17004f009c09f81370412058c0828e39041e088406a80d709264d8c08080bb063d0dfe3db8eed0bca3baa18fc38d05490c56600911f182d0c3688f8658856302543764295927a13dc4a540278412009c9568104829f1d0cb7e413183e2019c18f4027871a009c2c68065002e01ec07f9441004e13fc147813102ba0dcc00b807b01fe13fc2b180650412128c24b8581094a15d4aa789dd05ba54d41048017020623cc062842d0e8a260c509846e8263005c03d80ff004e13fc0ae97b5026103fe2fe80fe8263053c1c6802702ba0194a2081310b1a0a541fe413180f60c34098895c852b13fc0d5c07700e6082408e86a8829f009c03b814f06fe1634111820907fa06ac1878e390bc1053e1c6807b00e60574b1085c50496088c013807700ca0824a2089a103e2204c07c8e390c421634111840307fa24f418a8ed6828b51bc39d946c81d30a5446a40278886019428b8387038e01ec1b9815d071a009c4ec820f2e5e01dc0398209002e03fca2089a113822284074819d028a13d47218e39108a442c346818d012a025c15884c10b3105160e389d9002e05140a7419d81f202b42de811d07ce064a0a7c1c7130a13047f640e9841213e486c8e42804f5cbc032851700ee01cc10480270b8e173c30085fd288226844e096fd08060ff408e80e909ea5af44a4800a823b03e424385dc804f019428b807b002e03fc4e0811d2dfa549c44986810cd61c3474883f9004e28ea08ec065002e01ec07f89c11342145c0e3972f00e6100c1fe80bb2582092c08e80e909e613c427a813112b2390c14c88c282631b64553905481d3) (ReplayFast.packedGroup 6 0x332c1248d31051234e468182891a1e0cc4108829d925e058c04d4289804e0e4c14e8249093634c421f87a70f6207b43cf8289094a52c468c88271a4a1d5426c43938f3e076c506429d8f621e7c14e86bc849309241c98d2918e211fc69043938726058c683439384920dcc5004249804e1c94a528725008e0e4c28c84631a1e348404d840f081a04f437e97090492226a1c9c6050bba516c20890e519c6103c3058d0719e6340c6858393069a24045c846058e4a144430289048c17516c0f1840d036a0a92302cce30462058c13c45dd84aa0abc2888d0f13d6332a274d49505590f7e01e94c287b304b490e9444879b0804274816a877f0f7c1e68c03171e0efc5fb43cd8ea22e041e683d917e5176e03c863489d3009c00680bd09d1173e100813d0b5e05ac2e2c027001a37c22dec091065916be0c287ed0b5e0e3c0138201030a103c40845b981ce0c6a2d9c18507de22322d7c027001a06922ccc027001a0e647344595a1ca19822c8c2fd23ad161601b82c128d652d22bdc6fd0b22145a2bcc79906be1b2a2aad2bf11e1120e04e82dc809f18cc027415583b2079c0b5404f809e0a7435a86b3002e003433481550906010c28c81c88907224473541a5827a37c4bb34155809e055462d404f834a013a0d9c017001a3b34184404f853a1acc35a8017001a19a4231867902aa39ac2418055119e1c9424c97f90946129c28b81b30c0e013a0d9c6b3002e003431385f906c23b044b784630366181409e8161026e15ea0d9c6b3002e00341b0896f2ff2129c8c297bb05b2211c69b81b286a3118423d8dbe853b18cc68c8d21002e0d4414e846d1e36343a1a8cd1908c2344a0aac67902aa348414ecc7108f634620aac5f900aa1c7c39286b50d66005c00683610a2a0d4436e8155093225920aac61304c2055414e427184e228d20cdc19b025908b62fa8033067a098c116454f801a2a1a28cc0272dbd140602e84f9808201f227bc05d00f912061c8944688e31c3c395446f83320092231cf1b0c150f8e0208dad02fe2324229415b836a05840ad853c82330f8c36d811888af1a041fb8f46881354ac204442b8f020f2c39f873d1d91102645981be87971bc43c04377806e51ec1e5432da7620cb41734359a8be22fc33143519cd62702142c28506a109ae14080548413071ca0c93aa8367005c00688b481cb384c956402584122b5c69b8acd01ca009c521802503662ad413586230cfa2b14b80840915910ac6139939084d700940d98ab504122b5c1bb82b11a6e2b343df8027148607ec072872f158e1bf41ba80db15925bacb8088650ff613e2012c20915ae0ddc69b8acd0f7e009c52180e5004a26945674025804e290c69b8acd03f6082456b966b10ca1fec072837709f2104c43088290562009449b8359156a01549c892450e6625541188e6f04da09ac311872f158e542c1a08fd086b3009c52180e51a6e2b341048ad70f7e0ddc93b81d103f659ac43287fb09f221844249701159210ac311884d0f260d64223c231272110ae69b82b10e5e1bf4a8580db1fa10dde0138a4309ca118a158c027148634dc566820915ae07ec07283732cd62184414838f070e0ac455a8ac90c4648fc1368acf046208cc9c88ac485630ddc158924315a90ac61c38ac91a6e009c104838f06ee290c56681fb15ae0dccb3588650ff6218442487bf01ca00941588767223e269427c80c503a22b3c20982f92e6643dc17397750f161d345d543779a6e1f0c3e68ad501b6100c1588fe684130ddc1048ab508560e3c41c442b9a6e2b34b668ad50f820ddc0138a4303f6039456c842b2dd6499c43293f30ff6466c07a8acf018a4862215cd3701b50ddea1184f6841306cc69b8acd01ca009c5218025126e508c56a87c10ece447c4d280c50ac62b3c90c8bab2f861bf433a8ea322ad06ce69b8acd06f62b1a072c46303662b44158853f01c906ce0a6806d004e290c0378ab5158e0e3c2a3870d051e4bd48c69417276a142456a8acd080e2eac2c292d115ad039623782091592009c52181fd03662b642d988af10ce039456b802511b25b2c55a4209836616941bb80db04110dde072842b15ad06ce25c8ac9088e2ad45638377036611ba223c0e515ae4b7456681b306e620e2072c027148607f4ac488af10ce1a8c2d2850115920394566894108130dd456340e5804e290c0fe95891146214445788670a022b244538849004a082c90f83bb01ca0fa45638acb274a2b4c2d7870d15a2586c1bb847081cb009c52181fd2b12228c45788670a022b2420488a7112a2b6422b87010e1a2b4407292d709ce111c28c802710fa290c2a7873715a64b6c240848912e22b3a2a7c7bd0b2a009440b86890d0e2b149ef8ace88af2b643e7838d081a0094173851922ca2b4c5d584570dca161a28cc401243d14063de84b91a6e009c5218acd01b65baa27cd0fb158913de1588ad488e3500455a4025804a0ac42314025804a118eb668ad4804b24dc0138a4303fa118c2b1847115ae1a4c34786950d222b3c56284f715b21ee401287dd15a2567473544f78d221a3c3d1879b1dea5bf433886b310e911c63d484f7282e11c227bc027148607f43428373071a0e3c566898f156911c62318685004e290c0fe8bab126e5f4c44286230c1e596c763853f0b3a2b42231c02714861a142318ad728ea)) (q (ReplayFast.packedGroup 6 0x93e12a920d2d6a011428c89ab2569092604a8255241a097c1248387038d092600f816502c6009c12483a9072a265a124c02701ce0ec20dec09504aa483412f96b502c6272415b825b08e6119c76f8ee10263011428c4095803e06f417796a704aa4834013825f00520d640ae81652f520e344e5829d055a0abc2d7809503c2092436e81311d7a3d8c7a9803b0bd646e411742498dae16e2098c6dd23ce09241198348812b007c12f920d004e00a40de89cb055a16bcbd4871d0e460bbcb53815d02ca00342ea8131012a0cb437d824e865b0d6436e825f071a5ea4b5a8027001a092437f86f721da0d24119832d1ec50d265dc8bb2865b119c7ad41bd8d32007c12a920d04be0e34bd4872305de5a9c013802905f21ccc22f81e10dfa039c3318349063613040de80da85df007c906825f005205740b287230e3a272c177829d12ea0cb417c42ef803e483412f89cb05de17541d2858b0d320be2177c01f241a097c01380291396003417780592fc61f6434d8ec685df007c0f080290e461c741e789cb071a05940b1829305de117c3ec876b0e9e5fd41fe43cf803e009c02082cb1b5a0cb42ea43b1870e0c5a1acd20d04be058c4a38e7e866f12242684331803e17e4390871b0c56145477a887286431a4c9f08a4c81b3083c2f182ad0e8e0362161d59b14dd0a9e1d78ab6853b007c354428b866a0c8419b8e54849309241458bed07b62fc2145c3e107a630a2124caff15da0f545834237a1d640647148ee51f2200de01b85f106b107a623e84791b85078e0138aa083b7392c78641bd85260ec40f0855481f301d403c8654814f08fc17940838866020ca7340a5899e001201cc27508c5007e0538d07003e34c43928d291a4211e468c401f9996007c655803b19c617d41a380391a52096c46d881f1182029468e946f288a340a052cce3199600e4694825b003e32ac1a394528073332c00f8cab068e17d401c86390b7a3474a37828b1a0500e601c825508c624ba00fc0a51a62332c12488e9191252dc68183310d8e007a053c0a706e613b2053c373007207a40ed851102d502962888039807202944748ccb1a1e338c12d89ea814b02743ad409b96120b5a01cc0a50822343c20781db03c6104c6858cf32922345c01c930b28b60a9c6968c890c6e17bc16187610586103c206829d19960ddc07c83db079d00e6209840f2922345c68782af013609246448039010606f40ca80a70fe22084687829d09d506f604d8249037a2c2416e41bd9a16026c6718d07296e2fac681409b81362c24241823681370abc04d8737046d026e209840f2922345c68782371996026c2fb8376814b0294141841103b6078c11b8aa9013a06f4169875c814b10bc14184111a1e103c2068249053a2aa41698d291a16332c6448d2d009e17dc2d580a5010220843f89329032a1e542718d18885f1d94124829d0ca6104414189111a1e332c2178c888ecb194c141841103b6078c16a82371f2e02743b0c1bd0ebb009439bc737195517ce03a8079005510462088237013a32ac3ae8d0f081e1034a3794bb1a3a34c408685f3226e21b4460876107be51246d94761868e332a3aecd0f1a06332c47495c289d716ac66544119a1e07a40ed84130492322401c8ccb11d20a742fb822b10421fc43ae8d2d09d633cc05289e103ea343c208846d1a411046694875d1a5a0924665829d11d2013ca5b8d030776104452084248ebb343c665829d04923224474842f8bee00e4115882110de10ba3adc249046d1046671834d06461044209840d17622fb40998bee82a7087c6ee869502a6146a3acc7e709951d3671980eb20311d16366878c8e775574095427d8eae17b413e4737832e342a356cfd114423b74356833b29de39c2398c0272d9a2952395c0e3154113de02284f68e33006c009807c84c70cec13194508ddb042c36394d08d635f54896831a8b7b208401d8347100507b60f685bc82b709240ad43ad8f4e0eb2182c249060915e63d48578831b063435846e98f4e244a231c02708c50d1612885d3043e171c475824a83ff07fc0138344875739641d546e180822922134c61304d10ece20783b28447088c37043ad8dbe0eb236ec3bb13bd14f6124853c84c3184c13046db870a574236ccef52df91b3e37e96fc8d7b1f3439889fd10d11ad635e804f0d751aa62ab82a88d430e3c397469f85ba036a34ec871197e208c76c8fcd196a3882346d5730d7519f616796b28cc3406c7728ff702023f5a122d03d0bc6091418d44eb8c8a0b34bc184ea8baf3f447f782651db9067e07a91a9033d11360ee869b255a209a225c6a50eb9077634d84c9089a184c30f86a703ba5c0c4a741dd8bae1a6c264861308962904397844b0bae1a6c26488271482187c309844d0cc212b40f381d903b9112e34d84c9089611343098b2c8baf1a6c264844d0c26187c34686610d1a1a6c41380df03b2132435385d70cf91a3634d84c9089a1a9c33184c9071e19f678d84ae8cc701041c7807c81e71384a0280f28baf175c6ef4661808209e403e465b8e0e12a448e4659804e298a326d76d09fe50a2310c2df130118361b080548c17013cb41460586463f3a2eec3470421136637484d709c2301a21cc1c500490e4e4458c68829f053c5a141838ad628aa0a7c4390306053a0dbc1b70f110a263e5872c8493) (q (ReplayFast.packedGroup 6 0x12f6147975e8967392c2fd84b30bc512e6280809487af17fc3b8866b075a178a0edc3d70f321e5c0ed44b38c820bea080c257020112a63e680ee89230efc7e8425b804e003403c807504b5121e04981ca8907126c2ac448184ee0152238c8b922910e6e0bb839a803f007c2f44461803e175222fc01f0b31024e00f809288bb007c5344459803e155a0d9c01f03650f8e00f83e287ff007c1ff4067803e019a09dc01f027502b600f80ac88a7007c4fd4449803e2b0221cc01f14c110ce00f8458885f007c296400b803e002a214c01f107d106e00f85288827007c3794411803e21ca0dcc01f0371103e00f864a881b007c361440b803e1eaa088c01f02210f6600f87e4879f007c40243b7803e1f621d8c01f10790eb600f85368053007c01443a9803e149a1d2c01f0a290e6600f84c6872b007c259437f803e121a1bec01f08bd0d8600f845c86b3007c2294355803e106a1a7c01f08150d2e00f8398865b007c1ca4313803e0d82184c01f06a90bee00f834e85e3007c18442ef803e0bea174c01f05d10b9e00f82e683e3007c0f841ef89ca59920edd3b509e25ab2069c1db0f96448435c97110c665b3406981ef01a65b3435c87cb0d76448431982ef16c618cc5af82f12eba1c145b042f18c5a57f2177c06f1b8107beab781ef086a5ea41778c210892307a177c2ef179e2f4c3c78bcc85df0bc41778b5f0f1e2d8a178cb6105df08cc7ae40d3ad9a005c35c87cb0d761a14890971114e62a6454a80d305de55bc0f784352f522a5cae68a8a85df005c35c86332e221f2c52c96d5149629641c382032309076e00b87cb22425b340b3c70909c2417207dc05f09f1035600f8557055902ce4168a5f09c62dc2016c4b92f52475c1c38027005a0354a7780b30e42059c0b640b381aa475c01680fb243e0efca778e71070e0d2c7e88fef1dba175c35680b281ab035413f4167803e09cc073831d096624b40f540d581f6487c01683bf23ae45dc7808387069628847e88ff31dba3fa42fa86c50dde235c427882306fa08b412a8dbb08c65d7c06a402d81f6487cbd48387004e173c06d816703b600b413f827303de118c510859b276e23cc4a2427f870e1cba016c1db070e1cbc8eb8311070e009c006802d1d920152016c1db02ce03ec90f85cf01b6475c1c3870f06961d2c442827f237a0954121817b14423fc47e88edd005a0df425e967683b7475c18880fb2f520e1c013800d0dfe076c30a82ef0bc63834324932503de46f20edc38703b609aa177c01f0c2a1fbc1a741dbaf5201740b380fb243e173c06d8387004e00348e68fef1fd611cc7f185110a1601140de86550cca0eda0bdc4912649059e8eb83112f520e1c013800d02ce18640ed863f0bfe178a0b3c38702ce473407d921f0b9e036c0bd84290f961a0c30085ff1dba28847f185d7042105ee8eb831101f65ea41c385d10b92190432283b703c224e48de8027001a03e49544167a3ae0c4407d97a9070e009c00686150bf2178c3e99325237a078449c81ee81f734dc187801f1a6e03ec1ac814b2f52475c1c3870f004e00343e1877b0f560cb435981db2d0a0c4c1889701048609cc1fc8a05015e197207dcd37070e1c3c07d85cf282e100a07dc01f02965ea48eb8387004e00341fd83f90f86164c100837f03c2018407d87a30e7a1dac378873f05de12cc76480e702cd03ee00f87c30e1e003421480fb05e21e0436c86970a4205ea1bfc01f0f86288c1d692b086b3052cbd491d7073e43a4aac835929a60fec10083ad101d0d668eb87cf041654e42f0432d870e11c42a4830f8806173c1fd42ef803e216c29640b386fa00ec05942cd870e1c3c3e6972f041a4d6c287872c856f59fcb638c5a853b3bac15f902c84ff007c306427d8f421ffa12fc01f02be0e6212dc01f0402152a127c20d1bbd0926542897682e715ac0b9401380260c3c4a641bd91e6242c21c419b803e102c07d827e812b007c04a819703363bacb33835904aa483412f816502c6009c12785352b265324817897d06821b5cb539579037a204416b41bd803e0d640cb8eeb012a066cb33824f0a6a0954906825f29920d04b53816312fa564c817902d1f2a009c07383e329b653fc495419b832e095490696b503363ff40228519200e118495a419b84aa4834013819b037a26a4124801f05a20f8a124c9bf241a097c1ac81971dd600ec22088710fe602547ca816312562cd493789e0837b007c9068255004e097c21f819b01ce0d640cb8eeb012a058c00684a9166a564ca64902f12fa17fc52086e90dae37743ec419b86b2065c77580952d4e5a041a094c8832f5ad423c92b4812b007c12a920d004e065c124809504b6385204ac2492d6a02542398534812b025414e8249032e0d640de84a7137a1d5c2df88d5236e066c25289a88493065c13e96a7049240b425388d084fb007c906819704aa009c12dc2cb07c509261ac8eeb0076025414e81bd057e456440f881d118222e413e4197803e0d644958035241a097cb5a8095053a00a4124819704b60b34a7b8391049e32fc443853484b7097c1ac8095053a06f41bf825b1dd640b470f8fca84b700d44de838d04b63b6437683d9197e1d44240425b84b60b044a9429d9dde276c8174197849e24ac1ac96a7032e06f404a96b50a6a04b42398801205e3bac4c8881f11b9) (ReplayFast.packedGroup 6 0x25439588cc8a6b07fc4948b168a5b036c48345298a221cba291c05d042e07f4950451d939a05b20d3c1a7035e07c227bc20d2839076e2b781da89df053499143378c1e0cda275caf115b62bec0fd8132837b0b740de439585ce0e8c1ca44a1867a1812130c49b009217f430484570d4e209c130800d0941053e3c4814e897f13244138261094305443f3445da6e209da22bc609099109fe00685fd000a024c245896904fe5d7c2a7444b8fe246dc0cc873a88570e4405789f512c2257c873869d088107f60fe804f2e21107e7f18fef08e63faa0fec7cb2455067e0fe819e87b70f6c4ca440989ee02521ffc02700190fbe31e8267056a112a1ecc11928c6024215ec34305790cde309834f066e46c21bec71b081e0df21e7cfef15fa3faa1d8c5110e590e760ea84be8733009c006893f0c2628921bcc7c70b690dde105814b2a2d073e45188a910a21fe41ce81cf01e90d9e01380b286bf009c006814d231647240b5805f02fe072a17ac13317390bc65d69665173d08de1ec823685c313ac00b800d0a2a107c3e586b70d1e3b1a167c0412dbd0b1628685110f01073605881cc85870a1408c429f838e145a142c3fd127a100a13fc0430b421d1402f81ca81bf037c9f8427da0620ad47cc426993d6254212dc017001a0fec13e9546844f00ec12d4183844e060c55685671561096e31c8821236e20644448347289644a42b4913084a324f41cc4229867627a20f6d0191dca0abc15f81f902b63f9a0f3c55f084903be10685e081bf0abc06f937d141d007600e85fd0c2628a43e5888501de09a43b141c38c52070c55e83c716b1070e1e9892683830d7c1b38276836f1df43b5877b0d9d06ce2458a1a83630e1413b41a5802e00346ee419b9dd20cd47ed40bd817a05aa034c6fd00d106167298e81057e39c20b4d1f523e61c1c12d41578ee61dac17340df8a4a06d49f840af815e239c76f40af807e00ec73940a9827a05a2048c9030dba27c47294069adba164c06f867500d2009c04881ed019a037c057930b0152081c52a8255032a066a06fc027001a02a40f68236815f4ce41f793cf038901a605780690f120fbc0db8027012206141038751032a12c48d689ad036502be0348789035e069c01380a903da54a49008091034a06c40568277050218540e080df015e116424684d102ae11520e0c0a903da0244034878924020694013800d1c5d06c60068e2f01be0d5203fc493129901a603481b100fe02440f680a9004e0034128930b001a1ea40578e2f034b06bc0d3845d048602b2034c43b012206c4985807f03da02a4013800d038206940e080af00d1070626784c90942437a034c00d04f20a04a41937100d2072c89641b181224ce41f793cf0c8a08040e1407f804e02440c281ed01520954103819503624ce41f793cf279a288403f8aa11dca4d1c1148e2883630244985818503da02a412a81950336009c1038aa08337198424c84a7036106160548027001a1f140c295f1299506160278522826b04f40f3409188ae04d42c981ed0152009c0068091046d04d61008593004e00340c2933907de0a7c13f81c11b1a38ba048c0a90122066c3ea82410269066e0f6819a83cf08040df8aaf03c2096c8fb419b8f52505a09ac2850402164c0f680a9004e00343ea82f7047e07840f380dd026a19740e080790eea232c1d487af07d50246100859303da02a4013800d0c8a0b3c04893e9116606fc1aa876d0eea0a040cd888f07fd0a16100859303da02a4013800d02961f8466193770e261c5c22c920104fe19b4a7b427f8e86543a128c02f081508de3e1842a840b0b0c27084e3175905a6557820102d206fc0f0825a840739e47fb85dd1dc907b61c780a883670f7411b41b1858a406c7728e29201a17d41bb41a58cd6184c1ff407386f200b40398b3706ea2cca048c09129ed02a609e80a8832f1d0c21740a98f8606940cb80a90eea1db41a79683032e02a43b686670365065e3e1827f032d06a60ba835b0199065e0cb87a92ee9065e0cb80a907de115c013800d040a081c1d482e1040609443b787410e7e06a404a81b105ea05d45a58b5316922d449388b4483631e8442981ed05f106a60cb80a907de115c0d490eb040210220d4c45701520fbc0cb8175004e081c0d881a92a560ec492289e306d10946103802708ae02a41f78197001a0b8410185930f01080e1d486530eda102c0ba8203012a1f545a98a5716aa2d241428b448407080c30e82510b9a20ba170c6b70816199c3388e90832f065c0ba80a907de45dc2bd419788ae02a41028b83004e29941038b8b07de0034170802d032d0b863e181a58152009c2c9800d0f02275c2c3851d007206920cbc7c307764f2443188c70f822cc4329876d05c22e34272943b146e1aac5ba8b850c46065c3c58069079d0b863e186670ce2202c748820305e20252054c457040a02a408c82e106f32e0c5988379005a2dfa170c0a908ae0b843298027040a081c08c8b8314ca2cc45c5917110c6231c33a8b8d09ca5b0a054c45705c20804054897b108e488c3228459055502a622b82e10232009c00682070b2619d425380bd0cb602a427789e30cfa23fa293c675154106de0da81b68a4316743664515809e24d43e584ed0bfe005c392800d163913b602784eb93425b221bec5fb06fa178a263c20b2839))))) (q (q (q (ReplayFast.packedGroup 6 0x39c231800d03fa041c349868f00b214ac23041078e4a1c7c31686270f960c4c20688770d964c9c87582d704b60efc2e189448157009c3198251005a273404b8107073a05540bf80e708c6003469b82db009e18b431387cb0d960a94aa1841b015610ac0f942a584b601a415242db8c5a189c3e5868f0ec5094602780270c5a189c3e5800d05ae0944324876284a3013c16b862d0c66148cbd48027055e025c07384630c4e1f2c20d825103e5041e02782dd020e009c3198097073a05540bf80e7005a27343e581fd2a865874be583970635041e0138633009e118c3e5891105b65b3489082d9020d025e319804300fa009c0af832d009e05fc23186270f9600341b480970e360df420786930a55025e0138633012e487c0b1804300fa0da402e97a9009e18b43e5800d0b0e0aec44287830c9e244416d83b300e6124204bc0270c66058c021807d02be0cb41b4805d2f525b7c0ac96bd009e18b431387cb001a58843b1848b0c8e025c1be83f086d318cc0278463095d0d36b18800d0eb10b9e24584d0805f1f0c01782e680ef01dc201430b81b6100c06c4129804e04a2183c6f71cb20bea167c6950d2656b2164c019001e23240138dad06590ace4ff95b4853b1eecbb1879084c70f7407180951369066e0cd8fec82ef05dc9d1423b865e3652116d4f324ae133a0cec29d1fdd036601396cd033a001406c80010d722a8210bc4c90eb204544db419d841e067410b822d0886011424d84a51cb2063c11d851709f613cc3f38ab68477126c0c787a90a0e26dc8e481150c2e1b82116c19d042e083c02284a50936063c54684c9108a145c27a81dd28f1085e0ce8045041e144428286030936063c09181dd28f247243d4820f02a221120cec443033907b619c8a548363009c102419d808a067410781b108c604c44f685b08363067424b820f0362024e03a8092836303640de419d808a036410789090962063cb6685630a1601f447982dd03621cbc6ff86b906e6268435382052f4e136c0ce41b1808a08ea06cc1ed036212642538601008a1334337820f03ba0b4c76b959d28f2550406c8758840700fc7308827156e56f472c41ed836219e42518fe72e5e078a0d8c20f0362250c24c8601008a118c00284bf066225a20d8c04f0c02083c58f84ec8247286c26586d50dae048a0d6c4a5123904be1c7813082530e3c073410f9ce23a4c19d83251de504360a6835f0a7500fe01181548067009c01685532c65000608380010066404c01f81291b8100fe000901708fe404a019cee5006600fc80d81071cf21414808810d04aa000480b85eb035a0e3c7eb4001807e406c0838603006639e40d88fd7025e09540f68dc1008a001401382730a0a3b941fa800d1eba4044000810d0dae514472c85f1021e12fa0f6c1ed202200fc80d8505020d07b6036812f03623f5c01983f51dca57dc73c863304aa00fc80d810d04c610c42f882af06624062097c033020e118c0d8816c820f3b9401f901b11a217ec4b280331cf23fdc01e81ed1fae0fd40838801025e52a408590111f86071c0e4861b2ebe14cc1b781f984e6148a0f6c8d1036300fc392901a820f207c50382550a46248a01fc03f12ca00fc468810704aa009c01f8ff71dca00cc73c81c90c260b3cac9860b03f1041e01f8033040503a6157802c807f404c01f80e90072041c094c1310fe9041e0198e791dca0d1c2fa8255070a18e440f85bd11824044a2297b881d300fc77285f5006639e41a3803b0dca3f5c39784630a8a5194139915f020d00fe019816d202600cc73c8ee51b8211fc80b85fd0bea0d1c01f918508d218e4a2890030b7a0424085861320223f0c0e391772b9e15e439381b1060e270a01fc0331cf23b942fa83470076519480885771f86042c0749444806700cc094872f007e404c019847f202d04a6288803311a100fe0b18dc0806700fc8088ee5006640540f68fd7042e08b480d86c50bea04a43778dc111ae010c013827f10463fdc50381c904aa5b7a116c0330a1e405210bc33d0a1e406a0f6c16312ca00cc2869014806707b4392803312ca3f5c0f68033007e3b9410b83231f864394896975f0391085e01380331fee3b94a64821703f24d241b495191fcd085e02781ed0bf600cc7fb8ee5042e08420f6c03f0066158c2894033807e404477290130066013c288901b04fe1b146e081291fae28fc2349002825317d419e944d045900ce0198511203500ce01f90111dca40643aa86e504fe37041598fd700660c2c35180170c66108c0f682c90ae64614094835b022a146c219430b807e404477286e504fe37041598fd7202611a4801838f145109fe2fe804b004e001413f800d047725a425f403f9dca140c80a823b20320d347eb830b0a12406c3aa85bf11aa21bc01f85071fed00fe01f88e486170cf4185434d82c6141c4b2423ba02608ec0b185072d1108ee28385f9004e142411d430b8a12406a10bc255042e248a11dc00d12ca072402f956f12d222042438826821f126480c4107af724042000cfc3069a0c9408582551dca00ec650901b00021414808810f216a52a2000c34d064a042c7fb8a07103220844128107236e0c2c2e0800104750a8641382a10755153e3b887690cf619ac00686f90bc6286c1a7849921b5024e0498e128a97052cab44549804e003401197528a6f) (ReplayFast.packedGroup 6 0x6c03a8249111e029a0d3c1f1034e29ac1b8431dac4e0d2205ac3ed0169035e07e80d685375974355428d8a822dcc0c885671585082e105829b063909961da8264810302049b5828c866304fc24942b1856255ba153c117051d0a8eace83af1cb25f3a101c203007e4d84b0382a3054d0076514801d098a0a22132c3fd075104d6060858f0269076e37e802f8f8600ba055c027027a057c0ac853d0086058c006802d243e439437f85110dfa1bdc06d80ab0662076c1e380590a320f3a0edc0db2c9653c47de8fe31dba14b417d884703b609944f540ab827a487c37e815f004e056429e8163001a02ac049808481a303440c544318002021c52a44239d0e0c220cfc689019213940cf441bad2a394a208cd99065e3732117d155045d100633a8017001a1f1435d868f0d223bd43e2868c805f22143968587005e48021fdc4e103ed0fe61bf83e988b20b5a1dec15707f90dae21c836a877300040ba84d88753130406c4397808a17fc288800d031e077409188f708a9070e1c796cd01c7000407180270ce619a41cb800d0f962c7443a40e3872e009c55080b30386038a1cbc0270bf2013c5508377038712640e188d08497009c29b41c3809e29d203dc1c300f508b609e896680c3092c030822c86ef165c22b4333804e07ca198ce4b2fa50aee3e782ba8623009c52a418d8e4a17ec31983110e361c841d284110cee0cc4013800d1d921b4c199837723a60034319844f0c560ff40c681890be50dde00682d10c66113c315813d0402176c172849d19510d7e52a8000866718cc18887210e360e94013800d1d921b4c39285fb066219dc199844f06be474c1fe435fa37a0ee2199c13d0a8d0cc6390862b0e360e9410787250bf61d8a190d75f08b90c4631986810ef6083c19840cb81961a1c0cf4245848a0ea217ec0012d9a0d9a0fbc1f70ace3212178d5970235091618b824508910a7631994f30641082e2ec83110559007e00f93b683eb0b6400041db9fde3bac4c883292991074e0238187804e19920a6c1eb11c1046eb668d37030e05345d6811b174e2e7c9e4886110922e340e98373005a0e3c5ca8b4128064e3c11882fd012a1c940ba41d3971a2eb40c38b9f279221943fd8861109205340138a6f02362e9c016816d172a01b41ba83331fb239bcb0d85a7173203c42e7846e830f05340e98b9f171a0f441de83d504022e642d98bae829b061c0a681d38776487a0a6c187171a04dc5d6811b174e14fc0a687b50f7200b41c6921f0b2a2ebc5ca8fd907d21bf42508b9905fe3bea0a6cbad004e081409e8025024a0b8c5d48575004e2eb40928205027a00941718ba9030e074c5d786fd0299074e5d6811b174e14fc102856b21a1053608d8ba70a7e2e343e4856d133a05348bb8b2e829b05342894187827a009c5d68b8d173e0f4408d8ba7040a14fc178414d893232ba08dc11b029a04f4012959d0a0e143409b8511239244b418d8b8d0f3216d45d681d31bd105360a6820706be2eb20a6c11b029a061c5cf820b228a0ddc26391611682118c04a4187804a061ca078bad03a60ccc1b9970a83a7046c4c585671752110c29095b4830f046c0c38bad0c9a15fc27b813107120c2a08dc02714de046c5d68207004a07d4a0781db175e2ea40bc8569072e2e7c0e987bb053a12ec372812513610e5e08d85bb17590d7e03481868237061c03481870b1a00941af8187072e2ea40bc870d2392139c1fc97c9024a046c33d878907765484403918f1132217cae293c917320fa45cf411b8e1a061c0138a6f02360e64bba411b93161744335811b0f121ed43e483bb09762e7a1fcc6fd030d0e5e4c595b509e21c546578513091e3bd21afc187131601a40128567175256d42ce8f1f0e2a3bd20c3cbaf06be158c2b58565004a061c5d4435f8b4a009c1cb835f173e074c102926686bf00945d787b90b4a009c0a6835f071245140928b8d283608141f0840105c658245d4435f84161c3421a838d06bd0e5e1cb837306660e345cf4397840204f42be4333804e2e342d2820524ca0f441ea8069175d0c9e1998397067a0c9a077d1bd049a03ba05ec027027a080400680bc87eb173c03483fa87e3139c14743e38c0e136411282d8820f041c02a4187830e13ba1b7d0f701290946128836e87bb00343f381f287a72ddc5be83c316f10f461e983d1004909f613e8eee878f0f7408342bd857a418a0bbc3c702ed073633781cc848f003c12343218c660c82053c00f014d0b3e37e87ea80270084009406783c2019a122c017059d087e10f8244858f0abc16343dd83fa168a1e5c7c307950ece01383e280cf075403342218442114a19fc02709b10c9e193833f1ca90e5e7418fcf064a0cca0c5c18309c60e4a068c00d154212249ba818b0b8e110c25584ad0cfe0e5c3d191c50ab203449b64397891243d4b7381e10b51062e244818b1066396454f8a33088a3b0425584ad017e5b8a041c0c701050df63aa901e8543396422682a081c7038c04a436d88f6371a1b4c3fb00d20fe2196c47110390b6e19d83351ce10a9654884df1525096e2708c5084a3480c38994ec83bf156c2ac81df226507ce550800082ff215c9014087810e12845138eee820f18cc14040e78f4220dc217836c8157100c29688f300e5025e1dd869e80b3009c31980ab071a0e1c027809702fe)) (q (ReplayFast.packedGroup 6 0x85e1ff8d428427009c538420f804e29fa015c3ff005508360138a66840b0ffc2f14203804e29da0f9c027148907c60138a7c83db009c53941dd804e29e20e8c0271545072e0138a9a8373009c52341ab804e29420d1c027149d06460138ab2831f009c53d418b804e2a620a2c027153904ae0138a82822f0ad41178286820b0a345b7819116d900f601e812b100221b410d88e520590036013800d1d225f94173400b801609e207cd75f26e209e2005c05f041e55bc309800b0bf6487c2628721084612f436a85e31cb2104c20783a50ca20b543a583bf0315002ebaf818f02b25ed401380432dbe058cbaf82732b06017c0af941b027a0564309956f041e045c0e5888100160514182845901f23c2c42382d3020a141c4a2418f897a063cbaf8531051212a401381ed0001063e02f802704ea13e41c396cd00b2071c4ec835e83175d7c309956f041e17ec0fc818b0bb21b5429c418b8bf61c9406c820f0bc6396417d874b1dba3f447f18f570d5a095c1084017804e005a0c0ca2d12760d1c8c94169818a07442974151a05a40bc3aa9026829327ac784414383f60a6a00bc515002d050677084671dd5049e15790eb08560aaa088c079041a01d4088410d82be0432087c13d060a4eda083c72502d903b69c881f281a304f42c7816881671454477404f804e153a00bc00d0c02070c00b940f0a4e1264335804f06ee1f0c3158762809f005ca0784450932128c293800d0c02013c50d854f09921d6485584fb1439013e00b940f088a149c24c84cd0d02129c00686010386013c0c78202809f18040068017281e19ac2938499099a013c34081c30bcd013e30f898113724dc200bd6cd002d012e15284e109c630c200bc04b2d9a19bc2228aa10932003430081c3009e0e5c0c781dd002e07c41119479156e085c0aa404f8c02126402740978036054422a404f8cde2a8400681c30ac2209c3cd869b0ec5012e102860109320abc4c3801700965b8caf181c315425b9c41381d90af9012e006804b022a2a7c5504017804e013c00b84992d9a29542a484d8809f02cc0e18097009e1cba059c4a30386025c013972f0861025e69b80b30ef6025c25184a7038619e410984028167025c25184a7038a19d40e184270cf20c2c08340979a6e129c25180d1038a005c013809706be16dc2da80b303aa1e5c13240d181a2049c04b81b91a6e551a068c499004e02cc1cb83708167070c0b64097804e005ca07835e802f009c04b81c3064e02cc00b84a3093206acb9781c315420e5c0b640b3801a070c04b8327002e02cc087877b0946141424c81270c0206e44c3954705424e2455081aa812f14440e18086802f013c0e18097002e14447854017812e141cbdf8841002e003430087030a221b8c6f388ed260a22ea04bc1c3064e129c28581c3012e0c9a059c28b1cde0d041958ef0812f070c048877b0e0634dc172840280d70c6c50f81a2803b01840b085110e5e141c1478027001a2214000875f150e00740b083210e5d018600a806100960e3c013800d0a2202940358a29026e29741b8406b802a070c09780610a2201ac3c4850702c604f41c7838d2e5e009c4e08097090602ca04bc1c30f120b7404b88f3121a053a035c015071a018409e812f0386144403589c12dfa141c4f98163071e5cbc01380b3800202cc0c587ac80d700541c780610a22058c09e804b071a070c097972f004e00343938271145201dc09b83dd01da01aa052cfb51341018600a838f0282475c097972f004e0294000835f03e602cc0ba80610e4a0252052c015071e05048eb812f2e5e009c4e281f2802b0054025804502d90056097972f004e003400a85fd01a202943d4879b0f4622147da83b1060e00142a340a5829215f41ce816d02aa10a405240d1804e0034010801b01fd016e013835e802b00540a0812f004e003439797d30a2205ac0b6805b028e01f442282550ebe435479b905328b23aba00ac14123ae04bcb978027001a275439797d3239a1414288828f02d60e740b68df101a2016c0a3855d108a060c0d58015157e050c5f8878f181505060c08141022a04bcb9785110e5e22140a4c5110096009c006800104fe2a840b78149108906060a08249070e43bc1c78163025e5cbc01381eb03020002124c12f02820e1c87786df0386009c00685d30bb21b6409e82092e5e060c1c981f589c600020d6c78102261e220c0c7ad01650506097814126b60a7c9ad889e82830d241c78154825f09240978387004e00340fa82010b9e0c5c010801b030206b40dd8140835b04bc124838703ea173c10084490a1a06b20fad6cd053204bc0fa8249071e0e1c0e180270586224c18c8497094a24f44fa826300010b0eb668299049204bc286838d0386009c252835f0a160b0a097c249058e142c09787cb038607d435b4349804e0784956804506b104be286802704925b341af82c720aa1d7c24b84c9104e04bc95642c783ea142c4d0429983ea09240e186b883eb09241c783870386009c39387250bfa490c252850d069218247da868f0d2a0ee416381f5052b0a5416b829929710d2612483130692070cb6a4349849200e42fe850d255a0e3c013800d03d628a44cd837084930924286834902da055423184ff00ea125c1478ab686e31d7c000434982da0014124c50b0e5d07c6221893e814f) (q (ReplayFast.packedGroup 6 0x26843808c4b0f1e14fc62285ad114e22a444a87f902d203d2041c62308020c4c627868528e902065fe81c306e61bf43e192010f0254a439487350e860aac3118c33189e05dc0cf80cb10aa2f44622882901e101ee037804f0f8600dc0258069031a03dc1c7838703860dcc14683bb0dfa159c2c692010f0254a40d687290e6a1d0c15586231f920204600807b26aa0fc41864081843a05e42b3923b0142020c60e89d1184e0c0c8d2817d1ed21c440e780c70101020e10e80a10ace0bfc1808c37234a54943de8711010625b2027c7c3006e012c03480f7071e0e1c0e183730dfa31345b18c2500de013c311862513425f0c628404f97fe063414683bb0dfa1f0c0278077173a158c0518225230620ac137404f87760fb461a93a510aa216441487fb04da466c1188233188e4e445e9404b89c2027a01bc069031a03dc1c7838703860dcc14683bb0dfa1f0c3a8841710ba214416784010b1a48043c095290e521cd43a18623006e1cc427084e3009e012c0bb8c3e806f06341dd841710ba214443288ab10c220a401b8143018a4b340998167034205dc5ab8c2d02562ef20d0cb5d178e04ac61e416787763ca429f81f702ce06840bb8c2f18565fdc21a41a196b604ac61d4167977605dc5e240c58776105c43287fb1156218441482fd00de09b444e80f50462031417c8be503ee2f820a1c143062a2ca460b41438776105c43288ab10c220a4966813302860fec5a98c0702562eda0a1cb51180a2ed4095c06f01e3111c1364037831a0eec20b885d10a204ac794853f034200dc0b38afb15ea06e496684352fee2bca01bc41710ba214443287fb10c220a45828ab91602050c03792b301e200dc13741a187762c4458692cd026610d458597f715b9059e20b885d10a24e9417f8b2706ae1e4c426412b95f22c0c59293a5161d03de01780f6813f059c271926b18a101ee0c687350e8204ac2b3817900f647ec4d9820f135e0b645f9806f0b5a46440e788a3114a22a404f80a110a222648c787f9073615340d080f52336042c31e8485018e4da2095c12b087a2ff2146c6fd005e5b620dfc16500c1051e0a38af682af055c0df426b8e4a120212dc36b085d039e3cb80e681a71454069424b827a0f32123c13d0549091600c8246846f1454a7841ff8a2a44820e8c5150d6d06e627581b8838b09541254035806a112a0dfc40b046d04e6392813881cf1e8c0734037856a00da0bdc34902f5068e002872e832f068c3928197040e04f40df817500b5068e0cb8201070e0e3c03081a2837f173c1c38201027a112418b8129255906ce13d8366835723e47cc41a383460dbc86d41a3832e081c1b38000832f163c1c380b3027a065c3838c81038a173c10382010f96000412282e10e4a27648e1833f01f6469a0cbc13d0402065c06081bf0346173c103800b0f96210c16b8df70d6d02e605c897c8347173c09e8d3704020da406081bf00b2470a0cbcd3707e9013e18d84df009d0636147818c8323159c936418d83fe068c1b8418b89c6137c0c541498292064426b8c5e8293138c26a81d0821b070c78540e3867210ec0cb8784812f0524835402fad9a002a00bc58f0a2d002e071802f0a2a261cb71801706b204347b68645066649140e185871a6e17e431a802d2906025c498800b0901043601780e30a2a005c7b68333130e17e40d94017802e038c28a802f2dc6070c19981ab0bfe53c4922825b2fca51e40c6802d2c7a04320c6c0e30a2a00bc0d585ff0666070c0aa818c84b7038c0e1826a8357070c397418d8a2a1a0caf18642802f000400b90da809f13840d5402f8a2a070c199858d005e1bd43b4834b009d0416082899281c7070c12d828d01c6063403c8075110a063428a83330386000418483ab06220454066428d84b6145419981c30e5e234424c839684b714540e1816d003a59fc28a833303860934071818d110a133c33f866f07320c820edc0190042087a0e6cd37061d072ebe08330808b0ed473f403f8da61d2c1024039862e0c6400d8ca4802b096c0e5400588c601d43198045007217f4002812f0c5634dc00a801d007e076c10083b9051a1764173809700560734185428d87320a34baf95dd09a10ee6315848b091a0a34145862f07510b9e102827f05cd0ed65058000852f0bac14b41a383f6068a1d8c03b022d076e1ff81da804f009c88243af804e195a076c02701d904461ff811084170ffc10543ab804e10c2151c3ff05450e5e013839680c7009c03142bb87fe0aea1d4c3ff0be502de1ff80b6805f0ffc01743a5804e0f8a00fc027003d0dde01383dc85e3009c178409387fe024a025c0270095048e1ff812283670ffc0d9403f87fe00fa1b8c0270a69060e0138182821f009c087423787fe08da1afc0271655037e01380de86b30ffc259434b87fe0f5a12fc3ff04bd093e1ff824e82cf009c0b3434987fe19520adc02702b50cae1ff887e81cb0ffc07240ff87fe03fa18dc0272ec90c261ff8844860f0ffc3f342e5804e154a16cc0270a3d0b4e0138606858f0ffc1d542c3804e1012155c3ff08190a961ff854285430ffc3b1429b804e1d7a14cc02705b1022e013808a80470ffc011428f804e24a2146c3ff1d910a2e1ff8ec685130ffc761427f87fe3962132c027276d098e013937a84930ffc709422f87fe0d2a10dc3ff0611) (ReplayFast.packedGroup 6 0xabc47981d31f2d022e09e82af00ee011c1f38263011602241aa802f01be5a3c00e8475121d01de1578169039a05a40b382af02e2031c4b0817100d234dc3e1812f00ed054e3978149800a0522063c16902e2007c0b390e70bda43ac0348751055e2634220886d11821bac363815329a643040b4817121d601a415789f5018e534a0b8c00b0efe0de20b4c02f11e5059e157816711e6211c00585ff281e08da0b3cd37055e1bf418741539db20b047104151870e5ea40a5870f005a05bc9ad805d00860fe403f414d823619642728b7a828700040a681e906da050a0a6c001029a25940a8838f026505461a8900508ca370a0a6c965029300740b64145840204f40b54143800207a4810401980320bc2052c0190149018600c806081db0064076413780320bf208dc0190235005600c801482670064514412b80320ada093c0190361047e00c8392822f0064138410d80320c42085c01903d5040e00c89c28203006441a40f7803257ca07ac01903c503c600c863481d700645ea40e98032063a072c0191791038e00c8be481b7006457440d780322efa069c019134d032e00c89a2816700645f440a183d2000200dc7250a220fca001c0190e5e070c24d84a50002000c05980d30142032c00d81b081430064199940f0141034e00f815108f21d4a00dc0030a0e1cbc24d84a5019602c400180010092034c1a684cb0036058c07240d38032058c54081c50365032e2db84dd0b69000e39784a501a6012428b849b0386032c22680032a52209cb7384f5060d034e39781c3003e054405f875280071cbc0e1801f000223ec22180490936129428b80cb044605d425b810301a618ec08b82870762000c45b94ad1ced034e00c872f0886012424d84a50a2e032c11181750002070c00f80d30b6e0c42069c019099a00040ea81d703b2209c3cd858904fe16d47c98f952b7a1a9454440cb80320a6c00040a180320522035c6a5003d00e647982dd01960f4401283e100d634dc01c80a0819704f408c4071a81e002c0348070803b006400e40719a6e035a01cc0392db101ae71a8e250686382201cc1c3001604343e3858301c500260048027000e254449d847513ed009e00c8175019a09d438c814c8013001c4a889c908e627da003c007001240bc8008473204900260039001019a002413a8dcb08ea4092004c0cd02ea001c004801903d60e1c0354009801228f2003c0cb000a05d40668eef0386009c00080071c6a129401c8385053d00e600c80051b9628a480584692049001e777811902ea372c075800704aa06040d4803907220e7c0d54007a96a161441080070fd201c2065d02f017e4092062c93d018902fe23c800080b71bf400c828d01ee02fc058940f00b60fb41fb82d1019605d409b8161059e064c1bb82e8819716341c387c3035903161ad803880b7503c00c805a8147006419940a1828a2e840518b1a809b0af44bc83291f9d007e00c801f2046013400c80db1fbe034c8188eed0142372406285fb0196095c2ef8f6481973bb400f89eb046a08441578fcd066a032c7f881b50065036e0508dc902c6007a069c0a11b92007c06981631fbd034e0698f6502023bb2069c01f01423724021805d08e601f4139902c819727d4a7740c787021142059c13d008e0abc0ad81871f2d028600c801f0142013600e8ffe803f007c6e4804d1ffe028623a9022809b007c7768027205a372423f9022804f006474080a10e4a40c41a387b70bfa007c6e4802720521d242528f650e9a013412c8550804f006474080a10e4a40c41a387b70bfa007c6e487491eca096431c822728a2208480e810b236e3f3409681991c66012424d80010446009a050c16d003f408c0598eed01423ffc740801f1fbe047c19d82571eca273407494c8803f00640598255002202847ff8eed0bee3a040628725032e270c8189593055e007c09340b39dda02847ff8e81204608647ef80b3018b11cc81640b38e4a177481840a19dda00148168e8100b23f7c48b8821236e0cec01d94a90142407202cc1bf003334dc3e5801903a21a3c34887a900321f2c1458728803302cc06d862d018e016406596cd00020b4c069833f06f6031439280f12d1a00648568350803302ccb66800105a628b4b46833f034a1a3c34a801908f62aaa00cc01900025b340638515121226b424a829905ae45e4a4840f181660e1c28d40c581665b3400082d30d1e1a5406385151db610741d2815306a6031206dc7cb03fd027e1dd809e818f02cc06380fb05c200140e440c783fa508c06d80b305c2031ca79829d00021c942008515075e316c3d98aa506a212941be40dba846000420080b301b60b4c1d780c705c21c9428a968d08f611b40b884a509a6494451640db85c202cc130896481971f2c35a40c78f9624cc3e5862d0c4e085415040c581662c4a050c5050e5d027e14680da810704bc28b4081816210b2037cfd3000201bc6dc407b84aa0014204406f9fb211e40028fdc80bf017c28885050c06055418f82a3156d013e2f2832d0455012e4569024806f503c07b838f070e01a43e180370096013c58b8abd15fe01bc2008b190c4a444c0658adf138a2c52027c7c301ee070c37e899d01ee0e3c027840105f9013e02787c3006e012c034818d01ee0e1c14686fd00de01ec61180810ac61dbc041952703ca)))) (q (q (ReplayFast.packedGroup 6 0xa44f5806880fb1b5c2a581b7005e34dc0a2828480f701dc4f78323067639b2034c07700da01bc19d8e7280cf01dc036806f066a0c8c81f4057805e024c042402d860a0fa2014c25500ce00b402e80291a6e005438c807d008601dc1bd8e6f06823f440668c8f13dd00b6017806700ba00a412a805705ae00b4a1e834503c2076406e8719045e0552033c0291a6e0054010807b00ae248c017806705ae5b3409340678b3e248c25a84af0132019c9c8857101e9019e12a82a9055a252c27e807706f627bc38c825e8053025402b802900d234dc03b82552d8a01741b18163011a065c033408d83860312033c1c305ba05d41de83a7076d00a602e825500d200a40b18d371932023403b82eb08c21f44033809080d3058c0b2837304aa34dc00a802100f6015c036809b023601dc03483d1288621844148095046209b431180a12a16107a050c05d06c6058c0b2806900ee0464a938402812b01dc0b180950e4a009a046c16502c634dc034c07700d24d6c2e7830f07b1015e02b825501f6140404a807b124a058c392802700ed015e12a84b904aa00142808957004234dc4e98014806f0b148e14019ad9a00dc00c8d3703da02940754037803234dc5e940198042006401b806900ad00de00c85a50016023401b80a1016a02a42b2856715d502a600c85a50016023401b80a1016a034c05480d715ca49fcb0480b32f662b8a06bc0190b4a002c0468037014202d406980a925be2f8c93f960901665ecc5ee40d383e215ac0f940b580321694005808d006e028405484df016a07c41ed81f28197002c05080d2816b00dc00c80a90b4a002c04680a1082a0c749684037803202a420a80210cb2009401b92df16f9028637e80b4811b02a400c84df0b4a002c3df841500420234050828d0f861bf401b83bb03e601dc4ce820305c623142b388a324ca2144192916a80af173c050401980ae00845bd80e50031015e1038019ad9a015c046841501ae01dcb1380f101524b345ec84e315ce07ec93c885f11a6219440680cb003204dc93f8bdf0ad2279c14886e5071e0494373405795ce02a407881fb082a035c03b962724f2217442880cb0e7205dc02b85911779032e20a80cb01af503c01b81dc81975b345f340b381522b8496f8bda8153105407480a9006e02ca054c0cb01ae1d440748021059a02a407180db09c20f6a069c0810751032eb6680210ea202a406d80e901c613840b9837500ed02a62e7820701c6028669b80a117ae023406580a915d5032e05981f1078207bc968856717c614fc48d8bdc8143023405480a101d2032c06980db09c21a2a050cd37011a028408280ed15bd041696f8105020e1594572891b0a7e2b8a050c08d03e6137c050410787864b42054c0e501510416272861081cb006409b838f026902a62d28d37003204dc1e98b7d0cb205340839267020a158c012838f017a02a2046d6cd011a2f2c0728076811b5b3400587c3011a04340348adc821b0a341dd96cd178e084c00c8137022e04341c58b76822f00dc10940e581ca084c5e384e51a6e2f0496f83d503de499c56e8565178a0acc29f8bc2821b03940c88bc4820f00845bc41058042046c96f8b788033095400c40ed89ca028200ccd37003203b4078d6cd03b903b60fa80192d9a038a00cc015003203a4270803701660f6c08680da80330064052c4e5000100662d2800b002a04dc26f810d03e60f6c0f8807706f6447c2b382cf0405005e0108104800b03b407880170042045c002826b02660294000972f2812006424b89c681e3005c0108127000103b6002801d0a8d005e00e8005020e007403b811902ce05740a9871f0e4e070c0a4801d002e0e140e380ed147224f2076c149022e0ff40608295040e03b200bc01d0bfa03c4052834f072a0e8c090801707f9059e03b801d02e905760a98727003a01dc0ba81c3070e04bc0d64149871a045c2fe8005029209dc0ae4149822e17f400282770b765cfc39093f9243e03c405181d907ca0cda08bc1170291057608182ba825b0e840964143a8320824a4881de825b09449d0410d827a08042e2819702d50056b668015000104261978dd4802b062c00a40df865e3742067c0f50dcd031e360807681870c9c03b40af867201da050c80900ed023637e899c81170eec14689210b9e0f2203bc0012d9a0432035c6fd079501061d682c706c100f6010806b0235008605082af00ee00bc0a18041059200f4010802b011a283c0458005017e599a045c2af00ee00bc00f814300820284164803d004200ac046890f0bde022c0578a0f083611044359111019e0a24061825504323b2c771847308b6523cb33879d096e4782061c2af07650086010824705c900f6050807702860abc02082c902ba05941bf802b0186016401e87d70376286405082af12ea0eda01ec0770286010415780a1059205740b2837f005604240618195005e007c045841b007a09f406385ed121e00241ef403d855e01dc01780a1028601040ae816506fe030c045801f08360b240158109032a1c9401e8059121d0286045802f01be04b40b6872501420672096c00101be00bc29288f31f2e0234157826504961c9423c819c81bf050c0458119005e23cc7cb808d030a007c1578265032a031c057812d100221b44728edf057e3f8a063c0050005022e09e808b005e) (ReplayFast.packedGroup 6 0x1061588018807b0b7c35e403b85be13a201cc0e1003100de4f28018806b212c00c4033a7220062018c2df2c7900ae16f96168053000c775402380063b7a00fc0031dcd006e0018e528023000c6d3400f80063b6a003cedd0007006c007801f00ee001c0018011010e17ec095401f802259fc00dc00f00360014294401b8052003e011801b000601dc007801100a6099c00f80050055008e007807700821c94001801100460f14133823a801f04dc003c011000e0a04010825513d601dc00280031f7e0c8c7e94007801e001c00d807700060044029802b923e11d45974007800e01dc011c00302ea1c944be400f800e01dc002800f0036007e0018056801f00140038077000625f2003c389000e01dc001800f00360132007c00700ee000c0484007802201dc001800f000e006c00f8a2f08e62c8200fc01b00ee000c23b891e800f003c03b801f007211cc003401f800611dc4ad400f801e006c03b801f00060044028401f88fa0002007c00f038600f4000400f80ee010430185050022188c13d81c3000600c402484a509360b2c06080b1001e090411f802b03120ff43b58773006e0faa007c5050bd6188c0e1802100ee0044007832f008a007c01180331b26368c6cd865f117a08e200fc5050022188c13d846b0085003e010807704aa000c008801f0046365c6e7800f0076013a00fc003003e3e1c7e083ef000100c603b80410c060044311827b03860b5c01882ed05260a5c368850b045a0ef2018c077008200c4197801100ee01042828623006a09ea021c47f13023a9a01ac6230022260454740318a16008412a8011006253e441080030042388473680351f91010600181748073000c00884108067000c0088d9f065e374a011c00300223692007c0030022037c6ce4007800600440848da0800734dc007800700061444014802300720e1c03b83d90b9e00ca01cc00f0a2200a401184a5094e0b5402d83870e461c74110972f041204ec34d80a280471b5c28286b10c06012428884a52e5e0e1c391849b0146044c02081228007003c00180078046003c00380390a2200bc0214039805e01dc010800f000a004408c82dd00722434286814e800f003c0088007036e00bc285822d0509001e00780050e5e070c003804700e204f41424047822a070c00882d7127a273c9d085d906ba058409e806501a9001e03b800f000a0044003893b139211fc4fb4003800a000a021c50b0379008e007800500220e3c140401787fa0804224400f801e005c01187250036010c03b4023801e011c03b401780ee005c0078011005e008c02a82d505262884a77816c8047003c0118077002e004413b823d1442439428e4023802e003c0088281004600bc02a81cb0e5e0914872401780ee005c00780590e4a011e00880bb0686012a021c0111bb20d0408e4017801e004400b807714421b5c2a586ae802f0064007801100ee010c510941b002a00a408a90e500aa00bc07782d50a1e0a3428482830286066c00b8183023e0dec9e24043801e0044140802f04ee185412a807700861b5c2fd883b040a0704121802929de05ec023802103ce0cd402e4043801e288403b4023802201dc16d8db91cde0d0483084771fdd003e011800f0086019cb108115027e20c41774023801e010c03393a1073e4394008824d110a0bda007c043027a010c033800f21de588403182ef02b600bc0388023050a03dc210825a80c7003c02180672c42071c872802f022a0a5417780230a2602241af80630b0201a2007c04300ce588487790e5002201bc05681af001d01be085872e801f010c03390ef0b9617642e981c7274243940178115002209dca41825303b6003c05b824f0a2601a414a8071050901a6007849f069a028a032c35b06ba04542bc801b005e04fc4c482f3106205848b6879b00ca26740d34067870e019c021802f022a004402a813f00d2052c0b782451312237c19882ed2fad01a60088067029610dca798c5a80cf010c09e8011070609dc11e801100861b6c8b68011050218c413b836501ce0704121802f022a100c1fe82850662087c077808f0d2e028a021c04300521c9402cc0112cfd010e0048076805305b4008c01100d2016400d8043004200a428889eb00cd010e02c80690a12010c28794ef283200bc00d8115002201bc0878305027a057c16a96b908bd01be02c8069003643940ac807b0a2200440108077005201bc7f78335012d01ee2fd81f9086d01be311805900d21444017801b002201dc01481e7066a107a034c069000a01dc00880d9068239ec05f8e7e80d301640348725002201dc20f806f068239fa037c01100ee107c1a08e7308e639ea034c01100ee0b6c35f405980b2004403b8163144101764f58fe280b3004408c807680af1f6c81740118022015c288800502c61cba02bc01100b201ec008807700da10fc0378229067606dc2828005239a1b5cabc850b0aba5f4c017815500fa152cbb780bd0936209c07a8045023e3aba008c0570022058c03b817505721c9405c40578022058c010807700520e1c094963304d10046008802100ee00a44f58b2308490046017802100ee00a4034815900ba004418281e7067a015c20c405d822a010c0af824908be01740964085822a057c09e802f1a6e054444281c72c421b2c289822f0eee020407e40698042)) (q (ReplayFast.packedGroup 4 0x61c7800f0002003400b813f002609dc024803906420a9c01b4013800a004a00bc00d000a00042a3801380820722006c02f000259441408019001a057c0ac802d0491003600086a102aa00d2000c0010c5618c4006802f2f820b5402182730026457c06380af0dae2bbc01f8138801b00040028965005e34dc0098155001a0444a0782070101004e03c8075005e057c0ac802d01fd0036000807700f200bc3188d37073a00341f685cf065602041d48217004e0bec77e827f0145003600080770c6209cc8af862b1a6e003409c801a801b055406788850186003410d8016800334dc13c828100ea00bc01e802b051a0b74be082d5013a0004ba4803b000e173c161808b008a032408080f280030a0403b802f04f201d401e802b2f820ea416e96510e1e130c03f801314623c0400080f921b500ae017828100ea09e4b288d37009600c4015870b02ae0134030801d034608042828001010201f4023404d84f25d2486d404b805e0a04b288d3723ae012c0978061003a01ac100828500021a82025d1d702960a0413c8d3713aa436c310814507fa048406540438c6218ac13b804906425d240bf887b008501260028c5a8003180c24d800100be048c07a4047828e0ea200dc8f50035000e00186c8808b000c0a04019814e0062021c2df0415) (q (ReplayFast.packedGroup 3 0x4400340018146000c13980330c46008400b806d0002009c068400180420064344818d00260094000925d033e0012001c0770e5e275400f8007003a000a000c00105e900a60008402804f00041fa40258002027a011c00100e1007e000830e803b0004055401b80020f4200cc0010235005e0008126802700040124011800203f2006c00100e500260008406800b0834000c00900020034002810b020617ec1028613039100360008029003e0114239847f004604c40084009801200340b1801f0022007423a8022801b002403b872f000a28840438023003e021423a8010801301dc00480050e5e05d41c381c70105) (ReplayFast.packedGroup 1 0xd370002008403b800d001e065c00a801b000e008c01440018002503c103800280030e3c000400380ee00a400480068003000412e800b004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34013 : (runProg 6 (evenMask 217) (s34013,get4 s34013 0) p34013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h100 h102 h104 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u124 (R u106 (R u76 Z2284 76) 106) 124)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34013 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R (R Z7530 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4530,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1551 u90 90),(R Z5539 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2573 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3683,Z7701,(R u1 Z200 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4818 u90 90),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨(R u102 Z2799 102),(R (R Z7093 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z3918 u90 90),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1238,Z5122,Z1238,Z1238⟩,⟨(R u106 Z2168 106),Z6348,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3018,(R Z7226 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z645 79),Z4272,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u124 Z1427 124),(R Z5328 u90 90),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6656 u108 108),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3224,(R (R Z7378 u104 104) u108 108),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4646,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1645,Z5602,Z1645,Z1645⟩,⟨Z2645,(R (R Z6946 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨Z258,Z3756,(R Z7736 u108 108),Z258⟩,⟨Z1064,Z4880,Z1064,Z1064⟩,⟨(R u102 Z1960 102),Z6094,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2855,Z7128,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z452 65),Z4006,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1289,Z5178,Z1289,Z1289⟩,⟨Z2192,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2192,Z2192⟩,⟨(R u124 Z3108 124),(R Z7255 u82 82),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z694,Z4356,Z694,Z694⟩,⟨Z1479,Z5372,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6743 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z7425,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3561,(R Z7581 u104 104),(R u65 Z62 65)⟩,⟨Z950,Z4726,Z950,Z950⟩,⟨(R (R Z1737 u38 38) u42 42),Z5704,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2731 113),Z6995,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3823,Z7792,(R u102 Z293 102)⟩,⟨Z1095,Z5069,Z1095,Z1095⟩,⟨Z2001,Z6164,Z2001,Z2001⟩,⟨Z2912,(R Z7176 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u106 Z503 106),Z4140,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1305,Z5205,Z1305,Z1305⟩,⟨Z2295,(R Z6432 u108 108),Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R (R Z7285 u82 82) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z720,(R Z4406 u90 90),Z720,Z720⟩,⟨Z1503,Z5443,Z1503,Z1503⟩,⟨(R u49 Z2515 49),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),(R (R Z7493 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,Z7633,(R u65 Z126 65)⟩,⟨Z980,Z4781,Z980,Z980⟩,⟨(R u36 Z1823 36),Z5853,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2777 u38 38),(R Z7052 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3868,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1141,Z5094,Z1141,Z1141⟩,⟨(R u36 Z2048 36),(R Z6232 u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2958 113),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z603 76),Z4206,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1375,Z5262,Z1375,Z1375⟩,⟨Z2347,Z6568,Z2347,Z2347⟩,⟨Z3200,(R (R Z7316 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z748 79),Z4456,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1519,Z5500,Z1519,Z1519⟩,⟨(R u113 Z2538 113),Z6836,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,(R (R Z7511 u24 24) u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3452,(R (R Z7537 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4538,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5563 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2608 49),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3697,Z7706,(R u65 Z221 65)⟩,⟨Z1037,(R Z4825 u90 90),Z1037,Z1037⟩,⟨(R u102 Z1899 102),(R (R Z6046 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),(R Z7100 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z406,Z3943,Z406,Z406⟩,⟨Z1257,Z5127,Z1257,Z1257⟩,⟨(R u106 Z2172 106),(R (R Z6356 u24 24) u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7235 u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4298,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u76 Z1437 76),(R Z5335 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u102 Z2389 102),Z6712,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3228,(R (R Z7399 u24 24) u88 88),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3510,(R (R Z7562 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z885,Z4682,Z885,Z885⟩,⟨(R Z1656 u88 88),Z5607,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2680,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2680,Z2680⟩⟩,⟨⟨Z275,Z3761,Z7742,Z275⟩,⟨Z1072,Z4893,Z1072,Z1072⟩,⟨(R u102 Z1970 102),Z6110,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2881 u24 24),Z7144,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z476,Z4028,Z476,Z476⟩,⟨Z1293,Z5187,Z1293,Z1293⟩,⟨Z2205,(R (R Z6390 u24 24) u88 88),Z2205,Z2205⟩,⟨(R u124 (R Z3118 u108 108) 124),(R (R Z7260 u82 82) u108 108),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨Z705,Z4366,Z705,Z705⟩,⟨Z1490,Z5409,Z1490,Z1490⟩,⟨Z2472,(R Z6753 u82 82),Z2472,Z2472⟩,⟨(R u127 Z3257 127),Z7444,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,Z7587,(R u65 Z68 65)⟩,⟨Z961,Z4757,Z961,Z961⟩,⟨(R u36 Z1770 36),Z5729,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2739 113),(R Z7018 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3830,(R (R Z7818 u104 104) u108 108),(R u15 Z308 15)⟩,⟨(R Z1100 u24 24),Z5075,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2024 u104 104),(R Z6176 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2926 49),(R Z7187 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4158,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1311,(R Z5223 u90 90),Z1311,Z1311⟩,⟨Z2312,Z6446,Z2312,Z2312⟩,⟨(R u127 Z3164 127),(R Z7291 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4420 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1507,Z5451,Z1507,Z1507⟩,⟨(R u113 Z2526 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,Z7646,(R u65 Z130 65)⟩,⟨Z990,Z4791,Z990,Z990⟩,⟨(R u36 Z1827 36),Z5863,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u102 Z2782 102),Z7073,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z353,Z3876,Z353,Z353⟩,⟨(R Z1154 u24 24),Z5099,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2096,Z6256,Z2096,Z2096⟩,⟨Z2983,(R (R (R Z7211 u24 24) u82 82) u88 88),Z2983,Z2983⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4230,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1388,Z5289,Z1388,Z1388⟩,⟨Z2358,(R Z6584 u108 108),Z2358,Z2358⟩,⟨Z3208,Z7321,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z752 79),Z4470,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1530,Z5507,Z1530,Z1530⟩,⟨(R u49 Z2544 49),Z6845,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,(R (R Z7516 u24 24) u88 88),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),Z4550,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5576 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3706,(R (R Z7713 u104 104) u108 108),(R u65 Z232 65)⟩,⟨Z1049,Z4834,Z1049,Z1049⟩,⟨(R u102 Z1906 102),Z6068,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2837 127),Z7106,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3978,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1274,Z5135,Z1274,Z1274⟩,⟨(R u106 Z2182 106),(R (R Z6364 u24 24) u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3056 127),(R (R Z7243 u82 82) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4318,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1447,Z5340,Z1447,Z1447⟩,⟨(R u106 Z2393 106),(R Z6731 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3240 63),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R (R Z7566 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z917,Z4696,Z917,Z917⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5647,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2688 124),(R (R Z6956 u24 24) u88 88),(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R u102 Z283 102),Z3765,Z7758,(R u102 Z283 102)⟩,⟨Z1081,Z4900,Z1081,Z1081⟩,⟨(R (R u102 Z1974 102) u104 104),Z6120,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2885 u24 24),(R Z7157 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z484 u42 42),Z4038,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1297,(R Z5194 u90 90),Z1297,Z1297⟩,⟨Z2229,(R (R Z6398 u24 24) u88 88),Z2229,Z2229⟩,⟨(R u124 (R Z3122 u108 108) 124),(R (R Z7267 u82 82) u108 108),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨Z711,(R Z4378 u90 90),Z711,Z711⟩,⟨Z1494,(R Z5418 u90 90),Z1494,Z1494⟩,⟨Z2478,(R (R Z6765 u24 24) u88 88),Z2478,Z2478⟩,⟨(R u127 Z3261 127),(R (R Z7469 u104 104) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,Z7604,(R u1 Z102 1)⟩,⟨Z967,Z4765,Z967,Z967⟩,⟨(R Z1813 u100 100),Z5747,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2750,(R Z7029 u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z318 15),Z3845,(R (R Z7823 u104 104) u108 108),(R u15 Z318 15)⟩,⟨Z1122,Z5082,Z1122,Z1122⟩,⟨Z2029,(R Z6186 u82 82),Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R Z7194 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4174,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1356,(R Z5230 u90 90),Z1356,Z1356⟩,⟨Z2330,Z6518,Z2330,Z2330⟩,⟨Z3177,Z7305,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z735 15),Z4427,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1511,Z5459,Z1511,Z1511⟩,⟨(R u113 Z2530 113),(R Z6811 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3298 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3641,(R Z7672 u104 104),(R Z162 u12 12)⟩,⟨Z1005,Z4801,Z1005,Z1005⟩,⟨(R u36 Z1831 36),(R (R Z5974 u24 24) u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2790,(R (R Z7084 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R Z376 u24 24),Z3881,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1174,(R Z5104 u90 90),Z1174,Z1174⟩,⟨(R u106 Z2110 106),Z6292,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2990 u42 42),(R Z7215 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4242,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1393,Z5307,Z1393,Z1393⟩,⟨(R u102 Z2376 102),Z6608,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3214,Z7345,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z757 79),Z4492,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1540,(R Z5520 u90 90),Z1540,Z1540⟩,⟨(R u49 Z2548 49),Z6852,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,(R (R Z7520 u24 24) u88 88),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4630,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1628 u24 24),(R Z5583 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3733,(R Z7724 u108 108),(R u65 Z239 65)⟩,⟨Z1057,Z4855,Z1057,Z1057⟩,⟨(R u102 Z1956 102),Z6078,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2847 127),(R Z7123 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3994 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1283 u90 90),Z5145,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R (R Z6374 u24 24) u88 88) u104 104),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3063 127),(R Z7247 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z689,Z4338,Z689,Z689⟩,⟨Z1469,Z5360,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6738,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3540,(R Z7571 u104 104),(R u1 Z42 1)⟩,⟨Z935,Z4710,Z935,Z935⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5662,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),Z6973,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3813,(R Z7776 u104 104),(R u102 Z288 102)⟩,⟨Z1085,Z5060,Z1085,Z1085⟩,⟨Z1978,(R Z6144 u104 104),Z1978,Z1978⟩,⟨(R (R Z2908 u88 88) u104 104),Z7171,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u106 Z492 106),Z4130,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1301,Z5200,Z1301,Z1301⟩,⟨(R Z2238 u108 108),Z6410,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3128 63),(R (R Z7276 u82 82) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z716,(R Z4398 u90 90),Z716,Z716⟩,⟨Z1499,(R Z5430 u90 90),Z1499,Z1499⟩,⟨(R Z2504 u104 104),(R (R Z6794 u24 24) u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3267 63),(R Z7481 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,(R Z7623 u108 108),(R u65 Z115 65)⟩,⟨Z973,Z4773,Z973,Z973⟩,⟨(R u36 Z1819 36),Z5831,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2764,(R Z7044 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z334 79),Z3854,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1126 u88 88),Z5087,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2038,(R (R Z6208 u82 82) u104 104),Z2038,Z2038⟩,⟨(R u113 Z2952 113),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z593 76),Z4188,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1366,Z5247,Z1366,Z1366⟩,⟨Z2342,(R Z6552 u108 108),Z2342,Z2342⟩,⟨Z3196,(R (R Z7310 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z744 79),Z4448,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1515,Z5484,Z1515,Z1515⟩,⟨(R u113 Z2534 113),Z6829,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3668,Z7694,(R u76 Z181 76)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4809,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u36 Z1835 36),Z5996,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u102 Z2795 102),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z380,Z3886,Z380,Z380⟩,⟨(R Z1180 u88 88),(R Z5111 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2116 106),Z6312,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z2997 106),(R Z7221 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4260 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1399,Z5316,Z1399,Z1399⟩,⟨(R u106 Z2381 106),(R Z6632 u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3220,Z7351,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z762 15),Z4502,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1547 u90 90),(R Z5534 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2568 113),(R Z6866 u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3395,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z4532,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1552 u90 90),(R Z5541 u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2575 113),Z6892,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3684,Z7702,(R u1 Z201 1)⟩,⟨Z1023,(R Z4821 u90 90),Z1023,Z1023⟩,⟨Z1886,(R Z6036 u82 82),Z1886,Z1886⟩,⟨Z2801,(R (R Z7094 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z3919 u90 90),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1241,Z5123,Z1241,Z1241⟩,⟨(R u106 Z2169 106),(R (R Z6350 u24 24) u88 88),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3036 63),(R Z7227 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4282,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u76 Z1428 76),(R Z5329 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u106 Z2386 106),Z6668,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3225,(R Z7379 u104 104),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4676,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1648,Z5603,Z1648,Z1648⟩,⟨Z2647,(R (R Z6947 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z261,Z3758,Z7737,Z261⟩,⟨Z1069,Z4882,Z1069,Z1069⟩,⟨(R u102 Z1967 102),Z6096,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2859,Z7131,Z2859,Z2859⟩⟩,⟨⟨Z455,Z4008,Z455,Z455⟩,⟨Z1290,Z5182,Z1290,Z1290⟩,⟨Z2193,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2193,Z2193⟩,⟨(R u124 Z3110 124),(R Z7256 u82 82),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z695,Z4357,Z695,Z695⟩,⟨Z1480,Z5393,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6744,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7437 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R Z7583 u108 108),(R u65 Z63 65)⟩,⟨Z951,Z4752,Z951,Z951⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5706,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2732 113),Z7008,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z294,Z3826,(R Z7797 u104 104),Z294⟩,⟨Z1096,Z5072,Z1096,Z1096⟩,⟨Z2002,Z6166,Z2002,Z2002⟩,⟨(R u49 Z2914 49),(R Z7177 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,⟨Z1306,Z5207,Z1306,Z1306⟩,⟨Z2300,Z6438,Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R (R Z7286 u82 82) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z721,(R Z4408 u90 90),Z721,Z721⟩,⟨Z1504,Z5448,Z1504,Z1504⟩,⟨(R u49 Z2518 49),(R (R (R Z6801 u24 24) u88 88) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R Z7636 u104 104),(R u65 Z127 65)⟩,⟨Z984,Z4784,Z984,Z984⟩,⟨(R u36 Z1824 36),Z5856,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2778 u38 38),(R (R Z7054 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3873,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1142,Z5096,Z1142,Z1142⟩,⟨(R u36 Z2049 36),(R (R Z6238 u24 24) u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2961,(R (R (R Z7207 u24 24) u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z605 76),Z4210,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1376,Z5264,Z1376,Z1376⟩,⟨Z2348,Z6572,Z2348,Z2348⟩,⟨Z3201,(R (R Z7317 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z749 79),Z4458,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1520,Z5502,Z1520,Z1520⟩,⟨(R u113 Z2540 113),Z6839,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,(R (R Z7512 u24 24) u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3455,(R (R Z7538 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4540,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5565 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2609 49),(R Z6904 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3701,Z7708,(R u65 Z225 65)⟩,⟨Z1038,Z4827,Z1038,Z1038⟩,⟨(R u102 Z1900 102),(R (R Z6048 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2824 63),Z7101,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3958,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1259,Z5130,Z1259,Z1259⟩,⟨(R u106 Z2179 106),(R (R Z6358 u24 24) u88 88),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7237 u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4302,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u124 Z1438 124),(R Z5336 u90 90),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2390,Z6713,Z2390,Z2390⟩,⟨Z3229,(R (R Z7400 u24 24) u88 88),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3514,(R (R Z7563 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z887,Z4684,Z887,Z887⟩,⟨(R Z1657 u88 88),Z5627,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u124 Z2682 124),(R (R Z6953 u24 24) u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨Z276,Z3762,(R (R Z7749 u104 104) u108 108),Z276⟩,⟨Z1074,Z4894,Z1074,Z1074⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z6114 u24 24) u88 88),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z2882 u24 24),Z7146,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4030,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1294,Z5189,Z1294,Z1294⟩,⟨Z2211,(R (R Z6392 u24 24) u88 88),Z2211,Z2211⟩,⟨(R u124 Z3119 124),(R Z7264 u82 82),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨Z707,(R Z4370 u90 90),Z707,Z707⟩,⟨Z1491,Z5411,Z1491,Z1491⟩,⟨Z2475,(R Z6754 u82 82),Z2475,Z2475⟩,⟨(R u127 Z3258 127),Z7447,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,Z7588,(R u65 Z70 65)⟩,⟨Z964,Z4762,Z964,Z964⟩,⟨Z1808,Z5738,Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R Z7020 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3831,(R Z7819 u104 104),(R u15 Z309 15)⟩,⟨Z1110,Z5076,Z1110,Z1110⟩,⟨(R Z2025 u104 104),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2927 49),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4168,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1341,(R Z5224 u90 90),Z1341,Z1341⟩,⟨Z2318,Z6448,Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R Z7292 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4422,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1508,Z5453,Z1508,Z1508⟩,⟨(R u113 Z2527 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7498 u24 24) u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z7649,Z139⟩,⟨(R Z991 u24 24),Z4793,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u36 Z1828 36),Z5867,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u102 Z2787 102),Z7076,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z366,Z3878,Z366,Z366⟩,⟨Z1167,Z5101,Z1167,Z1167⟩,⟨(R Z2104 u42 42),(R Z6276 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z2986 u42 42) u60 60),(R (R (R Z7212 u24 24) u82 82) u88 88),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4234,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1389,Z5291,Z1389,Z1389⟩,⟨Z2364,Z6596,Z2364,Z2364⟩,⟨Z3210,Z7331,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z753 79),Z4472,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1534,(R Z5509 u90 90),Z1534,Z1534⟩,⟨(R u49 Z2545 49),Z6847,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3372,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z794 79),Z4552,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5577 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6911 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R Z7714 u104 104),(R u65 Z233 65)⟩,⟨Z1051,Z4835,Z1051,Z1051⟩,⟨(R u102 Z1907 102),Z6070,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2840 127),Z7107,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3982,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1277,Z5137,Z1277,Z1277⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6366 u24 24) u88 88),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3057 127),(R Z7244 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z669,Z4322,Z669,Z669⟩,⟨Z1452,Z5341,Z1452,Z1452⟩,⟨(R u102 Z2394 102),Z6733,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3241 63),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,Z7567,(R u1 Z38 1)⟩,⟨Z922,Z4698,Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5658,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2691 124),(R (R Z6957 u24 24) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨Z285,Z3773,Z7764,Z285⟩,⟨Z1082,Z4902,Z1082,Z1082⟩,⟨(R u102 Z1975 102),Z6122,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2886,(R Z7163 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4046,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1298,Z5195,Z1298,Z1298⟩,⟨Z2230,(R (R Z6400 u24 24) u88 88),Z2230,Z2230⟩,⟨(R u124 (R Z3123 u108 108) 124),(R (R Z7272 u82 82) u104 104),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨Z712,(R Z4379 u90 90),Z712,Z712⟩,⟨Z1495,(R Z5420 u90 90),Z1495,Z1495⟩,⟨Z2479,Z6768,Z2479,Z2479⟩,⟨(R u127 Z3263 127),(R Z7470 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R Z7614 u104 104),(R u1 Z103 1)⟩,⟨Z969,Z4767,Z969,Z969⟩,⟨(R Z1814 u100 100),Z5749,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2753,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z320 15),Z3847,(R (R Z7824 u104 104) u108 108),(R u15 Z320 15)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5083,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u36 Z2035 36),(R Z6196 u82 82),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2943 113),(R (R Z7195 u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4176,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1357,(R Z5231 u90 90),Z1357,Z1357⟩,⟨Z2338,Z6530,Z2338,Z2338⟩,⟨Z3185,(R (R Z7307 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z741 15),Z4428,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1512,Z5460,Z1512,Z1512⟩,⟨(R u113 Z2531 113),Z6812,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3661,Z7688,(R u76 Z172 76)⟩,⟨Z1006,Z4802,Z1006,Z1006⟩,⟨(R u36 Z1832 36),(R (R Z5976 u24 24) u88 88),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u102 Z2791 102),(R (R Z7085 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z377 u24 24),Z3882,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1176 u88 88),(R Z5107 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2112 106),(R (R Z6294 u24 24) u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z2991 u42 42) u60 60),(R Z7216 u82 82),(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨Z618,Z4250,Z618,Z618⟩,⟨Z1394,Z5309,Z1394,Z1394⟩,⟨Z2377,(R Z6612 u108 108),Z2377,Z2377⟩,⟨Z3216,(R Z7346 u104 104),Z3216,Z3216⟩⟩,⟨⟨Z758,Z4494,Z758,Z758⟩,⟨Z1541,(R Z5521 u90 90),Z1541,Z1541⟩,⟨(R u49 Z2549 49),Z6853,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,(R (R Z7521 u24 24) u88 88),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4634,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1629,(R Z5585 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2634 113),Z6935,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z244,Z3735,Z7729,Z244⟩,⟨Z1058,Z4856,Z1058,Z1058⟩,⟨(R u102 Z1957 102),Z6080,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2849 127),Z7124,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3996 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1285 u90 90),Z5147,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2187 106),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u124 Z3099 124),(R Z7248 u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z690,Z4346,Z690,Z690⟩,⟨Z1470,Z5362,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6740,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),Z7412,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3542,Z7572,(R u1 Z43 1)⟩,⟨Z941,Z4712,Z941,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5682,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6985 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3814,(R (R Z7777 u104 104) u108 108),(R u102 Z289 102)⟩,⟨Z1086,Z5061,Z1086,Z1086⟩,⟨Z1980,(R Z6152 u108 108),Z1980,Z1980⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7173 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4134 u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1302,Z5202,Z1302,Z1302⟩,⟨(R Z2240 u108 108),Z6412,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z7277 u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z717,(R Z4400 u90 90),Z717,Z717⟩,⟨Z1500,Z5438,Z1500,Z1500⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6795 u24 24) u88 88),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3268 63),(R (R Z7489 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R Z7626 u108 108),(R u65 Z116 65)⟩,⟨Z974,Z4776,Z974,Z974⟩,⟨(R u36 Z1820 36),Z5832,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2768,(R (R Z7046 u82 82) u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z335 79),Z3856,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1127 u82 82),(R Z5088 u90 90),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2039,(R Z6212 u82 82),Z2039,Z2039⟩,⟨(R u113 Z2953 113),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z594 76),Z4190,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1369,Z5253,Z1369,Z1369⟩,⟨Z2343,Z6553,Z2343,Z2343⟩,⟨Z3197,(R (R Z7311 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z745 79),Z4450,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1516,Z5487,Z1516,Z1516⟩,⟨(R u113 Z2535 113),Z6830,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3323,(R (R Z7508 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3670,Z7697,(R u76 Z184 76)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4810,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u36 Z1836 36),(R Z6004 u104 104),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u102 Z2796 102),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z390,Z3895,Z390,Z390⟩,⟨Z1181,(R Z5112 u90 90),Z1181,Z1181⟩,⟨(R u106 Z2119 106),Z6316,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u124 Z3002 124),(R (R Z7222 u82 82) u108 108),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u15 Z630 15),Z4262,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1405,Z5323,Z1405,Z1405⟩,⟨(R u102 Z2382 102),(R (R Z6636 u104 104) u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3221,Z7352,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z766 15),Z4510,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1548 u90 90),(R Z5536 u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2569 113),(R Z6876 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3397,(R (R Z7527 u24 24) u88 88),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,(R (R (R Z7534 u24 24) u88 88) u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),Z4534,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5561 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R Z6894 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z211 1),Z3686,Z7703,(R u1 Z211 1)⟩,⟨Z1025,(R Z4822 u90 90),Z1025,Z1025⟩,⟨(R Z1894 u38 38),Z6042,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,Z7096,Z2806,Z2806⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3927,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1242,Z5124,Z1242,Z1242⟩,⟨(R u106 Z2170 106),(R (R Z6352 u24 24) u88 88),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3037 63),(R (R Z7231 u82 82) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4290,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u124 Z1429 124),(R Z5332 u90 90),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u106 Z2387 106),(R Z6684 u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3226,Z7393,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u65 Z30 65)⟩,⟨Z875,Z4678,Z875,Z875⟩,⟨(R Z1653 u88 88),Z5604,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u36 Z2666 36),(R (R Z6948 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R Z270 u38 38),Z3759,Z7738,(R Z270 u38 38)⟩,⟨Z1070,Z4889,Z1070,Z1070⟩,⟨(R u102 Z1968 102),Z6098,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2871,Z7137,Z2871,Z2871⟩⟩,⟨⟨Z459,Z4018,Z459,Z459⟩,⟨Z1291,Z5183,Z1291,Z1291⟩,⟨Z2197,(R (R Z6386 u24 24) u88 88),Z2197,Z2197⟩,⟨(R u124 Z3112 124),(R Z7257 u82 82),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z702,Z4358,Z702,Z702⟩,⟨Z1481,Z5394,Z1481,Z1481⟩,⟨Z2454,Z6746,Z2454,Z2454⟩,⟨(R u127 Z3255 127),Z7440,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,Z7584,(R u65 Z65 65)⟩,⟨Z952,Z4753,Z952,Z952⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5727,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2733 113),(R Z7016 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z300,Z3827,(R Z7799 u104 104),Z300⟩,⟨(R Z1097 u24 24),Z5073,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2015,Z6168,Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R (R Z7181 u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z531 15),Z4146,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1307,(R Z5208 u90 90),Z1307,Z1307⟩,⟨Z2303,Z6442,Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R Z7287 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z722,(R Z4410 u90 90),Z722,Z722⟩,⟨Z1505,Z5449,Z1505,Z1505⟩,⟨(R u49 Z2524 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,Z7642,(R u65 Z128 65)⟩,⟨Z985,(R Z4785 u90 90),Z985,Z985⟩,⟨(R u36 Z1825 36),Z5859,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2779 u38 38),Z7057,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3874,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1150 u24 24),Z5097,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2050,(R (R Z6240 u24 24) u88 88),Z2050,Z2050⟩,⟨Z2965,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z608 76),Z4212,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1381,Z5267,Z1381,Z1381⟩,⟨Z2351,(R Z6576 u104 104),Z2351,Z2351⟩,⟨Z3202,(R (R Z7318 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z750 79),Z4466,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1528,Z5503,Z1528,Z1528⟩,⟨(R u49 Z2542 49),(R Z6841 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3347,(R (R Z7513 u24 24) u88 88),Z3347,Z3347⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u1 Z18 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4542,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5572 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6906 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3703,Z7710,(R u65 Z226 65)⟩,⟨Z1046,Z4830,Z1046,Z1046⟩,⟨(R u102 Z1901 102),Z6050,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2826 63),(R Z7102 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3959,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1260,Z5132,Z1260,Z1260⟩,⟨(R u106 Z2180 106),(R (R Z6359 u24 24) u88 88),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7239 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4310,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u124 (R u76 Z1439 76) 124),(R Z5337 u90 90),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6714 u82 82),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3232 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z35,Z3517,(R (R Z7564 u24 24) u88 88),Z35⟩,⟨Z888,Z4692,Z888,Z888⟩,⟨Z1659,Z5628,Z1659,Z1659⟩,⟨(R u124 Z2684 124),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R u102 Z277 102),Z3763,(R Z7751 u104 104),(R u102 Z277 102)⟩,⟨Z1075,Z4897,Z1075,Z1075⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6116 u24 24) u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2883 u24 24),(R (R Z7153 u104 104) u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4034,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1295,Z5191,Z1295,Z1295⟩,⟨Z2212,(R (R Z6394 u24 24) u88 88),Z2212,Z2212⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R Z7265 u82 82) u104 104),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨Z708,(R Z4374 u90 90),Z708,Z708⟩,⟨Z1492,Z5412,Z1492,Z1492⟩,⟨Z2476,(R Z6755 u82 82),Z2476,Z2476⟩,⟨(R u127 Z3259 127),Z7460,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3582,Z7591,(R u1 Z91 1)⟩,⟨Z965,Z4763,Z965,Z965⟩,⟨Z1810,Z5743,Z1810,Z1810⟩,⟨(R u113 Z2744 113),(R Z7021 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3832,(R Z7821 u104 104),(R u15 Z315 15)⟩,⟨Z1111,Z5077,Z1111,Z1111⟩,⟨(R Z2027 u104 104),(R (R (R Z6180 u24 24) u82 82) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2930 49),(R Z7191 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4170,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1343,(R Z5227 u90 90),Z1343,Z1343⟩,⟨Z2319,Z6498,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4424,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1509,Z5456,Z1509,Z1509⟩,⟨(R u113 Z2528 113),Z6808,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7499 u24 24) u88 88),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z7652,Z141⟩,⟨(R Z995 u24 24),Z4795,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u36 Z1829 36),Z5870,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2788,(R (R Z7082 u24 24) u88 88),Z2788,Z2788⟩⟩,⟨⟨(R Z374 u24 24),Z3879,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1168,(R Z5102 u90 90),Z1168,Z1168⟩,⟨(R Z2107 u42 42),Z6284,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2988 u42 42) u60 60),(R (R (R Z7213 u24 24) u82 82) u88 88),(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4238,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1390,Z5303,Z1390,Z1390⟩,⟨(R (R Z2373 u38 38) u42 42),Z6600,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3212,Z7332,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z754 79),Z4482,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1535,(R Z5510 u90 90),Z1535,Z1535⟩,⟨(R u49 Z2546 49),(R Z6849 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,(R (R Z7518 u24 24) u88 88),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u65 Z22 65)⟩,⟨Z811,Z4626,Z811,Z811⟩,⟨Z1606,(R Z5578 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2624 113),(R (R Z6912 u82 82) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3719,(R Z7716 u104 104),(R u65 Z237 65)⟩,⟨Z1052,Z4851,Z1052,Z1052⟩,⟨Z1923,Z6072,Z1923,Z1923⟩,⟨(R u127 Z2841 127),(R Z7111 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3986,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1280,Z5140,Z1280,Z1280⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z6368 u24 24) u88 88),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3061 127),(R Z7245 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z671,Z4326,Z671,Z671⟩,⟨Z1464,Z5349,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6734 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,Z7568,(R u1 Z40 1)⟩,⟨Z924,Z4706,Z924,Z924⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5659,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2696 u100 100),(R (R Z6958 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u102 Z286 102),Z3774,Z7768,(R u102 Z286 102)⟩,⟨Z1083,Z5057,Z1083,Z1083⟩,⟨(R (R u102 Z1976 102) u104 104),Z6126,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2896,(R Z7166 u108 108),Z2896,Z2896⟩⟩,⟨⟨(R u76 Z486 76),Z4122,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1299,Z5196,Z1299,Z1299⟩,⟨(R Z2236 u108 108),Z6402,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3124,(R (R (R Z7273 u82 82) u104 104) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z714,(R Z4380 u90 90),Z714,Z714⟩,⟨Z1496,(R Z5426 u90 90),Z1496,Z1496⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6779 u24 24) u88 88),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3264,(R Z7472 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R Z7617 u104 104),(R u1 Z104 1)⟩,⟨Z970,Z4768,Z970,Z970⟩,⟨(R Z1815 u100 100),Z5751,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2755,(R Z7040 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z328 79),Z3848,(R Z7827 u104 104),(R u79 Z328 79)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5084,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u36 Z2036 36),(R Z6200 u82 82),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2946 113),(R Z7196 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4178,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1361,(R Z5232 u90 90),Z1361,Z1361⟩,⟨Z2339,Z6536,Z2339,Z2339⟩,⟨Z3194,(R (R Z7308 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z742 79),Z4438,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1513,Z5461,Z1513,Z1513⟩,⟨(R u113 Z2532 113),(R Z6813 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3300 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3665,(R Z7692 u108 108),(R u76 Z175 76)⟩,⟨Z1016,Z4805,Z1016,Z1016⟩,⟨(R u36 Z1833 36),Z5982,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u102 Z2793 102),(R (R Z7086 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z378 u24 24),Z3884,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1177 u88 88),(R Z5109 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2113 106),Z6298,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u124 Z2992 124),(R Z7218 u82 82),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z619 15),Z4254,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1395,(R Z5313 u90 90),Z1395,Z1395⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6624,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3218,Z7349,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z760 15),Z4498,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1542,(R Z5528 u90 90),Z1542,Z1542⟩,⟨(R u49 Z2550 49),Z6854,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,(R (R Z7522 u24 24) u88 88),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R (R Z7555 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4636,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1630 u24 24),Z5587,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2635 113),(R Z6939 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z247,Z3739,Z7733,Z247⟩,⟨Z1059,Z4858,Z1059,Z1059⟩,⟨(R u102 Z1958 102),(R Z6084 u108 108),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2850 127),Z7125,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3998,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1286 u90 90),Z5168,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6378 u24 24) u88 88),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u124 Z3101 124),(R Z7251 u82 82),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z691,Z4350,Z691,Z691⟩,⟨Z1471,Z5369,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6741 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7416 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3543,Z7577,(R u1 Z44 1)⟩,⟨Z948,Z4718,Z948,Z948⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5683,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),Z6990,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3816,(R Z7779 u104 104),(R u102 Z291 102)⟩,⟨Z1093,Z5062,Z1093,Z1093⟩,⟨Z1981,Z6158,Z1981,Z1981⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z7174 u24 24) u82 82) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R Z4136 u90 90),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1303,Z5203,Z1303,Z1303⟩,⟨Z2241,Z6416,Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z7282 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z718,(R Z4402 u90 90),Z718,Z718⟩,⟨Z1501,Z5439,Z1501,Z1501⟩,⟨(R u49 Z2510 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),(R (R Z7490 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,Z7627,(R u65 Z117 65)⟩,⟨Z978,Z4778,Z978,Z978⟩,⟨(R u36 Z1821 36),Z5834,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2771,(R (R Z7048 u82 82) u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5090,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2040,(R (R Z6216 u82 82) u108 108),Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4198 u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1370,Z5254,Z1370,Z1370⟩,⟨Z2344,Z6564,Z2344,Z2344⟩,⟨Z3198,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z746 79),Z4452,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1517,Z5498,Z1517,Z1517⟩,⟨(R u113 Z2536 113),(R Z6834 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,(R (R Z7509 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3680,(R Z7698 u104 104),(R Z190 u100 100)⟩,⟨(R Z1020 u82 82),Z4812,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u36 Z1837 36),(R Z6012 u108 108),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2797,(R (R Z7091 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R Z400 u88 88),Z3907,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1235,(R Z5114 u90 90),Z1235,Z1235⟩,⟨Z2135,(R Z6332 u108 108),Z2135,Z2135⟩,⟨(R u124 (R u106 Z3003 106) 124),(R Z7223 u82 82),(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R u15 Z632 15),Z4266,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1418 u12 12) u60 60),Z5326,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨(R u102 Z2383 102),(R Z6648 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3222,Z7360,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z767 15),Z4522,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1549 u90 90),(R Z5537 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2570 113),(R Z6877 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3399,(R (R Z7528 u24 24) u88 88),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3451,(R (R Z7536 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z788 79),Z4536,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5562 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z6895,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3688,(R Z7705 u104 104),(R u1 Z213 1)⟩,⟨Z1027,(R Z4823 u90 90),Z1027,Z1027⟩,⟨(R Z1896 u38 38),Z6044,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),Z7098,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3931,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1248,Z5126,Z1248,Z1248⟩,⟨(R u106 Z2171 106),(R (R Z6354 u24 24) u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3042 u60 60),(R Z7234 u82 82),(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R u79 Z648 79),Z4294,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z5334 u90 90),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R u102 Z2388 102),(R Z6688 u108 108),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3227,(R (R Z7398 u24 24) u88 88),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R (R Z7561 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z877,Z4680,Z877,Z877⟩,⟨(R Z1654 u88 88),Z5605,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u124 Z2678 124),(R (R Z6949 u24 24) u88 88),(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R Z272 u38 38),Z3760,Z7740,(R Z272 u38 38)⟩,⟨Z1071,Z4890,Z1071,Z1071⟩,⟨(R u102 Z1969 102),(R Z6104 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2880,(R Z7140 u108 108),Z2880,Z2880⟩⟩,⟨⟨Z465,Z4026,Z465,Z465⟩,⟨Z1292,Z5184,Z1292,Z1292⟩,⟨Z2198,(R (R Z6388 u24 24) u88 88),Z2198,Z2198⟩,⟨(R u124 Z3115 124),(R (R Z7258 u82 82) u104 104),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z703,Z4359,Z703,Z703⟩,⟨Z1482,Z5405,Z1482,Z1482⟩,⟨Z2465,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2465,Z2465⟩,⟨(R u127 Z3256 127),Z7442,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,Z7585,(R u65 Z66 65)⟩,⟨Z960,(R Z4754 u90 90),Z960,Z960⟩,⟨Z1765,Z5728,Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R (R Z7017 u104 104) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3829,Z7807,(R u15 Z305 15)⟩,⟨(R Z1098 u24 24),(R Z5074 u90 90),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2016,(R Z6172 u82 82),Z2016,Z2016⟩,⟨(R u49 Z2921 49),(R Z7186 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4148,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1308,(R Z5222 u90 90),Z1308,Z1308⟩,⟨Z2304,Z6444,Z2304,Z2304⟩,⟨(R u127 Z3163 127),(R Z7289 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z723,(R Z4418 u90 90),Z723,Z723⟩,⟨Z1506,Z5450,Z1506,Z1506⟩,⟨(R u113 Z2525 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,Z7643,(R u65 Z129 65)⟩,⟨Z986,Z4788,Z986,Z986⟩,⟨(R u36 Z1826 36),Z5861,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2781,(R (R Z7068 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z349,Z3875,Z349,Z349⟩,⟨(R Z1153 u24 24),Z5098,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,Z6244,Z2083,Z2083⟩,⟨Z2972,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u76 Z612 76),Z4222,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1382,Z5288,Z1382,Z1382⟩,⟨Z2352,Z6580,Z2352,Z2352⟩,⟨Z3203,(R (R Z7319 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z751 79),Z4468,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1529,Z5505,Z1529,Z1529⟩,⟨(R u49 Z2543 49),(R Z6843 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),Z4544,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5573 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6908 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3704,(R Z7712 u104 104),(R u65 Z227 65)⟩,⟨Z1048,Z4832,Z1048,Z1048⟩,⟨(R u102 Z1905 102),Z6058,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2834 127),Z7104,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3971,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1273,Z5134,Z1273,Z1273⟩,⟨(R u106 Z2181 106),(R (R Z6362 u24 24) u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7241 u82 82) u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4314 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u124 (R u76 Z1440 76) 124),(R Z5339 u90 90),(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z6717 u24 24) u88 88),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3234 63),(R (R Z7402 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R (R Z7565 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z889,Z4694,Z889,Z889⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5638,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2686,(R (R Z6955 u24 24) u88 88),Z2686,Z2686⟩⟩,⟨⟨(R u102 Z282 102),Z3764,Z7755,(R u102 Z282 102)⟩,⟨Z1076,Z4898,Z1076,Z1076⟩,⟨(R (R u102 Z1973 102) u104 104),Z6118,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2884 u24 24),(R Z7154 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4036,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1296,Z5193,Z1296,Z1296⟩,⟨Z2214,(R (R Z6396 u24 24) u88 88),Z2214,Z2214⟩,⟨(R u124 (R Z3121 u108 108) 124),(R Z7266 u82 82),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨Z709,(R Z4377 u90 90),Z709,Z709⟩,⟨Z1493,Z5416,Z1493,Z1493⟩,⟨Z2477,(R (R Z6759 u82 82) u108 108),Z2477,Z2477⟩,⟨(R u127 Z3260 127),(R Z7461 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3587,Z7599,(R u1 Z92 1)⟩,⟨Z966,Z4764,Z966,Z966⟩,⟨(R Z1812 u100 100),Z5744,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2745 113),Z7026,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3842,(R Z7822 u104 104),(R u15 Z317 15)⟩,⟨Z1112,Z5080,Z1112,Z1112⟩,⟨(R Z2028 u104 104),(R Z6184 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),(R Z7193 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z550 79),Z4172,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1355,(R Z5229 u90 90),Z1355,Z1355⟩,⟨Z2326,(R Z6506 u104 104),Z2326,Z2326⟩,⟨Z3175,Z7296,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z732 15),Z4426,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1510,Z5458,Z1510,Z1510⟩,⟨(R u113 Z2529 113),Z6810,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7500 u24 24) u88 88),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3639,(R Z7653 u104 104),(R u36 Z160 36)⟩,⟨(R Z996 u24 24),Z4796,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u36 Z1830 36),(R Z5962 u82 82),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u102 Z2789 102),(R (R Z7083 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z375,Z3880,Z375,Z375⟩,⟨Z1171,(R Z5103 u90 90),Z1171,Z1171⟩,⟨(R Z2108 u42 42),Z6288,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2989 u42 42) u60 60),(R (R (R Z7214 u24 24) u82 82) u88 88),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4240,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1392,Z5306,Z1392,Z1392⟩,⟨(R u106 Z2375 106),(R Z6604 u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3213,Z7343,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z755 79),Z4490,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1536,(R Z5518 u90 90),Z1536,Z1536⟩,⟨(R u49 Z2547 49),(R Z6851 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3376,(R (R Z7519 u24 24) u88 88),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4628,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1627 u24 24),(R Z5581 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3721,(R Z7717 u104 104),(R u65 Z238 65)⟩,⟨Z1053,Z4853,Z1053,Z1053⟩,⟨(R u102 Z1955 102),(R Z6076 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2846 127),(R Z7121 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3990,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1282 u90 90),Z5144,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6370 u24 24) u88 88),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3062 127),(R Z7246 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z688,Z4328,Z688,Z688⟩,⟨Z1465,Z5352,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6735,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3538,Z7569,(R u1 Z41 1)⟩,⟨Z934,Z4708,Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5660,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,Z6962,Z2700,Z2700⟩⟩,⟨⟨Z287,Z3810,Z7775,Z287⟩,⟨Z1084,(R Z5059 u90 90),Z1084,Z1084⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨(R Z2907 u88 88),Z7167,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4126,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1300,Z5197,Z1300,Z1300⟩,⟨(R Z2237 u108 108),Z6406,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3127 63),(R (R Z7274 u82 82) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z715,(R Z4390 u90 90),Z715,Z715⟩,⟨Z1497,(R Z5427 u90 90),Z1497,Z1497⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6793 u24 24) u88 88),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3266 63),Z7478,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z113,Z3594,Z7622,Z113⟩,⟨Z972,(R Z4770 u90 90),Z972,Z972⟩,⟨Z1817,Z5827,Z1817,Z1817⟩,⟨Z2762,(R Z7042 u82 82),Z2762,Z2762⟩⟩,⟨⟨(R u79 Z331 79),Z3849,(R Z7832 u104 104),(R u79 Z331 79)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5085,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u36 Z2037 36),(R Z6204 u82 82),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2947 113),(R (R Z7197 u82 82) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4186,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1364,Z5243,Z1364,Z1364⟩,⟨Z2340,Z6540,Z2340,Z2340⟩,⟨Z3195,(R (R Z7309 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z743 79),Z4446,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1514,Z5463,Z1514,Z1514⟩,⟨(R u113 Z2533 113),Z6816,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3666,Z7693,(R u76 Z178 76)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4808,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u36 Z1834 36),Z5992,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2794,(R (R Z7087 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨(R Z379 u24 24),Z3885,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1179 u88 88),(R Z5110 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2115 106),Z6300,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u124 (R u106 Z2994 106) 124),(R (R Z7220 u82 82) u104 104),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4258 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1396,Z5315,Z1396,Z1396⟩,⟨(R u106 Z2380 106),Z6628,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3219,Z7350,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z761 15),Z4500,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1546,(R Z5531 u90 90),Z1546,Z1546⟩,⟨(R u49 Z2551 49),(R (R Z6864 u104 104) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3393,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,(R (R (R Z7557 u24 24) u88 88) u108 108),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4638,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1631 u24 24),Z5600,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2636 113),(R Z6941 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z249,Z3746,(R Z7734 u104 104),Z249⟩,⟨Z1063,Z4879,Z1063,Z1063⟩,⟨(R u102 Z1959 102),Z6086,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2852 127),Z7127,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4002,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1287,Z5169,Z1287,Z1287⟩,⟨Z2191,(R (R Z6380 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u124 Z3106 124),(R (R Z7252 u82 82) u108 108),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z692,Z4354,Z692,Z692⟩,⟨Z1478,Z5370,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6742,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),Z7423,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,Z7578,(R u1 Z45 1)⟩,⟨Z949,Z4720,Z949,Z949⟩,⟨Z1712,Z5702,Z1712,Z1712⟩,⟨(R u113 Z2727 113),Z6992,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3817,(R Z7789 u108 108),(R u102 Z292 102)⟩,⟨Z1094,Z5068,Z1094,Z1094⟩,⟨Z1990,Z6162,Z1990,Z1990⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7175 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4138,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1304,Z5204,Z1304,Z1304⟩,⟨(R u36 Z2247 36),Z6420,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3152 127),(R (R Z7283 u82 82) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z719,(R Z4404 u90 90),Z719,Z719⟩,⟨Z1502,Z5440,Z1502,Z1502⟩,⟨(R u49 Z2511 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,Z7631,(R u65 Z118 65)⟩,⟨Z979,Z4780,Z979,Z979⟩,⟨(R u36 Z1822 36),Z5836,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2776 u38 38),(R Z7050 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3866,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1129,Z5091,Z1129,Z1129⟩,⟨(R u36 Z2047 36),(R Z6228 u82 82),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2956 113),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z602 76),Z4202,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1371,Z5260,Z1371,Z1371⟩,⟨Z2345,Z6566,Z2345,Z2345⟩,⟨Z3199,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z747 79),Z4454,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1518,Z5499,Z1518,Z1518⟩,⟨(R u113 Z2537 113),Z6835,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,(R (R Z7510 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z194,Z3682,Z7699,Z194⟩,⟨(R Z1021 u88 88),(R Z4815 u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u36 Z1838 36),Z6024,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u102 Z2798 102),(R (R Z7092 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z401 u104 104),Z3911,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1236,Z5116,Z1236,Z1236⟩,⟨(R u106 Z2167 106),Z6344,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u124 (R u106 Z3005 106) 124),(R Z7224 u82 82),(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨(R u15 Z634 15),Z4270,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u76 Z1426 76),(R Z5327 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2384,(R Z6652 u104 104),Z2384,Z2384⟩,⟨Z3223,Z7375,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z768 15),Z4524,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1550,(R Z5538 u90 90),Z1550,Z1550⟩,⟨(R u113 Z2572 113),(R Z6884 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3412,(R (R Z7529 u24 24) u88 88),Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34013 ok34013)
