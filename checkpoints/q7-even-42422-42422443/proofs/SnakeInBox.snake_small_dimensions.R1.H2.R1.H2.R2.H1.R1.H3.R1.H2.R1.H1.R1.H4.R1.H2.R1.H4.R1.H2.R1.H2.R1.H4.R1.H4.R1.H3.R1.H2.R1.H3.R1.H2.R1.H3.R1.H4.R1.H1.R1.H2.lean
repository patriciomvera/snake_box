import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s16313 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135043453861691436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93696104730989123407855638) (lf 7453376399873705295892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15369543845) (lf 3408193)) (node (node (lf 1220629) (lf 891794094777597960) (lf 1220629) (lf 1220629)) (node (lf 16980074677) (lf 8560235096289913225252) (lf 16980074677) (lf 16980074677)) (lf 7852679251) (lf 107212584943640)) (node (node (lf 10478164980977407000588) (lf 1044950569250865160) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 51132458688581) (lf 7453367412465659838520) (lf 51132458688581) (lf 51132458688581)) (lf 1153058410315284664) (lf 9150395792063801491480)) (node (node (lf 32438747504683) (lf 1098986069003108364) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510733439179) (lf 8707908148962381332554) (lf 121510733439179) (lf 121510733439179)) (lf 2105537) (lf 864790088797028392))) (node (node (node (lf 872488965) (lf 9298276004821570879540) (lf 872488965) (lf 872488965)) (node (lf 31339772813337) (lf 9003056024455457079316) (lf 31339772813337) (lf 31339772813337)) (lf 7584161895) (lf 3490127)) (node (node (lf 3691192343) (lf 90165859352584) (lf 3691192343) (lf 3691192343)) (node (lf 1564855) (lf 8707691956389057855526) (lf 1564855) (lf 1564855)) (lf 112434676557187077582258228) (lf 810743601377476654)) (node (node (lf 1564823) (lf 828743699054886924) (lf 1564823) (lf 1564823)) (node (lf 102158438020456222141603906) (lf 1044936275599753272) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 68727329366109) (lf 1134990677303197720)) (node (node (lf 1433647) (lf 127550328864780) (lf 1433647) (lf 1433647)) (lf 68725718491165) (lf 3293461) (lf 117653516156968))) (node (node (node (lf 11208417415) (lf 136347495596108) (lf 11208417415) (lf 11208417415)) (node (lf 66524816023577) (lf 7305676355290286866468) (lf 66524816023577) (lf 66524816023577)) (lf 16040943819) (lf 3342691)) (node (node (lf 48932092846101) (lf 1044928579017981960) (lf 48932092846101) (lf 48932092846101)) (node (lf 1613893) (lf 9003056034351061729318) (lf 1613893) (lf 1613893)) (lf 8121147447) (lf 117660831105108)) (node (node (lf 88255274414891845003001860) (lf 1044925280483049484) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 64327135158293) (lf 945863679793578052) (lf 64327135158293) (lf 64327135158293)) (lf 16980549869) (lf 783712100156801052)) (node (node (lf 133602945179827) (lf 738671708655091732) (lf 133602945179827) (lf 133602945179827)) (lf 1990885) (lf 3227941) (lf 1116991671687872556))) (node (node (node (lf 9887797121270128132100) (lf 93461307031560) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1531963) (lf 9002839860469435924516) (lf 1531963) (lf 1531963)) (lf 15906717924) (lf 3252619)) (node (node (lf 10537361555) (lf 945863679390810120) (lf 10537361555) (lf 10537361555)) (node (lf 7047159879) (lf 1062942977796276266) (lf 7047159879) (lf 7047159879)) (lf 66528305946681) (lf 83570400231448)) (node (node (lf 1035927981061849222) (lf 97862440861708) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135254360342726) (lf 990900775847395398) (lf 135254360342726) (lf 135254360342726)) (lf 2023663) (lf 864776895999770652)) (node (node (lf 12148170917) (lf 801722103438393364) (lf 12148170917) (lf 12148170917)) (lf 7047258149) (lf 3359023) (lf 117653516156972)))) (node (node (node (node (lf 1335429) (lf 9150422829054728552500) (lf 1335429) (lf 1335429)) (node (lf 135802102669491) (lf 909808494495481876) (lf 135802102669491) (lf 135802102669491)) (lf 7047274535) (lf 3522881)) (node (node (lf 46732801187861) (lf 990873288056143880) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980025501) (lf 1062939679261392932) (lf 16980025501) (lf 16980025501)) (lf 16443662547) (lf 89620667007004)) (node (node (lf 14832345237) (lf 127550328864776) (lf 14832345237) (lf 14832345237)) (node (lf 51132458688525) (lf 8707746009480191049784) (lf 51132458688525) (lf 51132458688525)) (lf 2056315) (lf 819738702581776408)) (node (node (lf 837765199679471754) (lf 1044943972181000204) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510733373595) (lf 1098993765584666706) (lf 121510733373595) (lf 121510733373595)) (lf 3252619) (lf 98963563118632))) (node (node (node (lf 1409392645) (lf 1116992771199762486) (lf 1409392645) (lf 1409392645)) (node (lf 66524816023607) (lf 6789149506826970382372) (lf 66524816023607) (lf 66524816023607)) (lf 7584161833) (lf 3342675)) (node (node (lf 12282175639) (lf 765703198936973320) (lf 12282175639) (lf 12282175639)) (node (lf 1441222253865320504) (lf 882796792335859750) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 139104933028083) (lf 95668451049518)) (node (node (lf 4362346521) (lf 81369766199308) (lf 4362346521) (lf 4362346521)) (node (lf 102158438020456222074355730) (lf 9003056044246666379320) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 14020102025499227553884) (lf 83570400591896)) (node (node (lf 11745452199) (lf 1062970465587003404) (lf 11745452199) (lf 11745452199)) (lf 138553297944732) (lf 3424537) (lf 5637783592))) (node (node (node (lf 1677795335) (lf 7516880974) (lf 1677795335) (lf 1677795335)) (node (lf 101717107974297) (lf 6789203550022498926628) (lf 101717107974297) (lf 101717107974297)) (lf 15772246187) (lf 3285391)) (node (node (lf 84628054252200188107210772) (lf 891810587452260360) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 13222035588) (lf 828755795830571050) (lf 13222035588) (lf 13222035588)) (lf 16712130775) (lf 1117010368419266646)) (node (node (lf 125355399856260) (lf 828753594659684364) (lf 125355399856260) (lf 125355399856260)) (node (lf 64327672045637) (lf 1044942872669519940) (lf 64327672045637) (lf 64327672045637)) (lf 1056891) (lf 85767007600668)) (node (node (lf 8929061900174174208146) (lf 6789149498030877360148) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1990887) (lf 3162407) (lf 100061195714604))) (node (node (node (lf 3422724115) (lf 111055640559624) (lf 3422724115) (lf 3422724115)) (node (lf 12550824107) (lf 882795692824231972) (lf 12550824107) (lf 12550824107)) (lf 7584211023) (lf 3539321)) (node (node (lf 12550627475) (lf 1098986069003108360) (lf 12550627475) (lf 12550627475)) (node (lf 5973254153) (lf 9003074050948594499626) (lf 5973254153) (lf 5973254153)) (lf 113643491687329514818043960) (lf 83567984345112)) (node (node (lf 57727112241189) (lf 909828284765110284) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973401685) (lf 8707854103567829532742) (lf 5973401685) (lf 5973401685)) (lf 2105473) (lf 1134992876326748188)) (node (node (lf 16443187381) (lf 7748461254658811691028) (lf 16443187381) (lf 16443187381)) (lf 7852564549) (lf 3162419) (lf 7516831788)))) (node (node (node (node (lf 1335431) (lf 98961684267060) (lf 1335431) (lf 1335431)) (node (lf 7010591510958326464662) (lf 8560235087493820203028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15638257863) (lf 3424585)) (node (node (lf 99516339658901) (lf 747687700647411720) (lf 99516339658901) (lf 99516339658901)) (node (lf 138550948823196) (lf 9003056033251550101540) (lf 138550948823196) (lf 138550948823196)) (lf 16846315699) (lf 95668450738216)) (node (node (lf 270351) (lf 1098999263142838280) (lf 270351) (lf 270351)) (node (lf 59928551661581) (lf 8707755016679445807160) (lf 59928551661581) (lf 59928551661581)) (lf 16980599003) (lf 864774696439644184)) (node (node (lf 8633913991695749628042) (lf 111056580591628) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810525) (lf 9003074072938827055186) (lf 1810525) (lf 1810525)) (lf 3318163) (lf 100063074762792))) (node (node (node (lf 4630814725) (lf 981890277923520576) (lf 4630814725) (lf 4630814725)) (node (lf 35737953542185) (lf 7748380198661611896868) (lf 35737953542185) (lf 35737953542185)) (lf 136355080093924) (lf 3539287)) (node (node (lf 12282159239) (lf 91265370996744) (lf 12282159239) (lf 12282159239)) (node (lf 2105537) (lf 8707755006783841157158) (lf 2105537) (lf 2105537)) (lf 136905641205941) (lf 1116988376039227438)) (node (node (lf 417827) (lf 747687700647411724) (lf 417827) (lf 417827)) (node (lf 1089990970752647314) (lf 8560181070686570725444) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16980599029) (lf 1116976278525575192)) (node (node (lf 1581231) (lf 6125057704176870785044) (lf 1581231) (lf 1581231)) (lf 2105565) (lf 3375389) (lf 136347495825448))) (node (node (node (lf 2885804043) (lf 138546787516500) (lf 2885804043) (lf 2885804043)) (node (lf 136901614297241) (lf 8560090981101837107236) (lf 136901614297241) (lf 136901614297241)) (lf 68727060930637) (lf 3457393)) (node (node (lf 101715094462613) (lf 891813885987192840) (lf 101715094462613) (lf 101715094462613)) (node (lf 5839052807) (lf 7305793452179133595690) (lf 5839052807) (lf 5839052807)) (lf 16577781975) (lf 702645109854011416)) (node (node (lf 30239724216359) (lf 828755793682972684) (lf 30239724216359) (lf 30239724216359)) (node (lf 48934106587207) (lf 8707854102468317904964) (lf 48934106587207) (lf 48934106587207)) (lf 1007727) (lf 981870486713892892)) (node (node (lf 64324987412517) (lf 9002758786880050085908) (lf 64324987412517) (lf 64324987412517)) (lf 1925315) (lf 3375401) (lf 105558217064492))) (node (node (node (lf 10403094675) (lf 129749619933192) (lf 10403094675) (lf 10403094675)) (node (lf 16845856923) (lf 7453376408669798318116) (lf 16845856923) (lf 16845856923)) (lf 16040911023) (lf 3391869)) (node (node (lf 8043618171440365453450) (lf 1044943972181000200) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1477237858288320520) (lf 9002893911361545863218) (lf 1477237858288320520) (lf 1477237858288320520)) (lf 136905775554745) (lf 981868287690637336)) (node (node (lf 31338833158153) (lf 1098979471933243404) (lf 31338833158153) (lf 31338833158153)) (node (lf 66526426882073) (lf 8117513259410799607882) (lf 66526426882073) (lf 66526426882073)) (lf 8658034801) (lf 5100634152)) (node (node (lf 12148056213) (lf 9002839851673342902292) (lf 12148056213) (lf 12148056213)) (lf 16443580645) (lf 3424567) (lf 7516880940)))) (node (node (node (node (lf 1335443) (lf 98963563380788) (lf 1335443) (lf 1335443)) (node (lf 9076653868811560468630) (lf 1062930883168370708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16577781959) (lf 3359055)) (node (node (lf 810733705035423890) (lf 882795691481792520) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 516151) (lf 8707628905994274553894) (lf 516151) (lf 516151)) (lf 68727597867093) (lf 10939367468)) (node (node (lf 516111) (lf 738671705165299724) (lf 516111) (lf 516111)) (node (lf 12322848423038629232654) (lf 9002920936257845018680) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 16846119099) (lf 83568521478168)) (node (node (lf 59926403915789) (lf 115454627168268) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725718605853) (lf 1099005860212703320) (lf 68725718605853) (lf 68725718605853)) (lf 3293453) (lf 105560632983592))) (node (node (node (lf 107763146588293) (lf 1116998268758130752) (lf 107763146588293) (lf 107763146588293)) (node (lf 66524279119913) (lf 9002758795676143108132) (lf 66524279119913) (lf 66524279119913)) (lf 7315742763) (lf 3514795)) (node (node (lf 1253401) (lf 828755793682972680) (lf 1253401) (lf 1253401)) (node (lf 1614019) (lf 1044926379995103270) (lf 1614019) (lf 1614019)) (lf 1135041812513980596) (lf 5637767203)) (node (node (lf 1466531) (lf 882795691481792524) (lf 1466531) (lf 1466531)) (node (lf 48933972369429) (lf 909834882774548548) (lf 48933972369429) (lf 48933972369429)) (lf 141304224653533) (lf 85767007567900)) (node (node (lf 92487031301390908245950482) (lf 7231862348601457147924) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 942187) (lf 3490077) (lf 98961147199532))) (node (node (node (lf 13624500363) (lf 1062939679261450276) (lf 13624500363) (lf 13624500363)) (node (lf 864792845495992472) (lf 7453313358275015016484) (lf 864792845495992472) (lf 864792845495992472)) (lf 110016382146554406048989228) (lf 3178869)) (node (node (lf 1269787) (lf 1062950674377408520) (lf 1269787) (lf 1269787)) (node (lf 1035945575395639430) (lf 8560181056392919564330) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2039929) (lf 819738698689347608)) (node (node (lf 100617059360903) (lf 93464394285068) (lf 100617059360903) (lf 100617059360903)) (node (lf 135804116164807) (lf 8707773038774536716358) (lf 135804116164807) (lf 135804116164807)) (lf 2105583) (lf 7084360458003596869660)) (node (node (lf 64325255864341) (lf 9002776801278559600660) (lf 64325255864341) (lf 64325255864341)) (lf 8929278100447367282850) (lf 3326251) (lf 105560632983596))) (node (node (node (lf 14161207443) (lf 765693303332175880) (lf 14161207443) (lf 14161207443)) (node (lf 12953542837) (lf 9002902910864219226148) (lf 12953542837) (lf 12953542837)) (lf 1657386792662171752) (lf 3506557)) (node (node (lf 51129237020685) (lf 1044946171204288520) (lf 51129237020685) (lf 51129237020685)) (node (lf 128657491845314) (lf 1098976173398622258) (lf 128657491845314) (lf 128657491845314)) (lf 136905641238713) (lf 783709903683698712)) (node (node (lf 10920940896786378440740) (lf 107758045659148) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8120901657) (lf 1062960569982320714) (lf 8120901657) (lf 8120901657)) (lf 2105597) (lf 119852807585832)) (node (node (lf 9002839869819446395028) (lf 882786896731209748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15906676933) (lf 3359035) (lf 1117010363385823276))))) (node (node (node (node (node (lf 1106053) (lf 9150395804158429397038) (lf 1106053) (lf 1106053)) (node (lf 93696104730989123407757334) (lf 891794095985967124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 9003074085041038983332) (lf 3440961)) (node (node (lf 29139004497941) (lf 909808493555515400) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953493661) (lf 8707809048879858073636) (lf 12953493661) (lf 12953493661)) (lf 7852679219) (lf 963859940656201752)) (node (node (lf 10478164982626875768844) (lf 1062964968028782600) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 59928551710789) (lf 7748515317645549535288) (lf 59928551710789) (lf 59928551710789)) (lf 1121531563521933496) (lf 7084369463003828371480)) (node (node (lf 90068884478223274941366282) (lf 909835981346619404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 138003542139091) (lf 9003056054142271029322) (lf 138003542139091) (lf 138003542139091)) (lf 3162371) (lf 98961147199528))) (node (node (node (lf 1409359877) (lf 864791189114060854) (lf 1409359877) (lf 1409359877)) (node (lf 66524279136309) (lf 9003074038853966594068) (lf 66524279136309) (lf 66524279136309)) (lf 66527500754985) (lf 3162451)) (node (node (lf 5838675991) (lf 1044925280483049480) (lf 5838675991) (lf 5838675991)) (node (lf 1564847) (lf 7305793449980110340134) (lf 1564847) (lf 1564847)) (lf 112434528969722038816768052) (lf 819750800632234030)) (node (node (lf 12751945878) (lf 882786895388639244) (lf 12751945878) (lf 12751945878)) (node (lf 102157552558725185994768402) (lf 1062950674377670712) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 114852675792889672658419804) (lf 83568521494552)) (node (node (lf 11142328850567594852390) (lf 129749620555788) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 16980353243) (lf 3326229) (lf 7516815400))) (node (node (node (lf 13355901063) (lf 138546787287116) (lf 13355901063) (lf 13355901063)) (node (lf 66524279021593) (lf 765702102512386084) (lf 66524279021593) (lf 66524279021593)) (lf 16040943787) (lf 3178861)) (node (node (lf 48932092846089) (lf 1062942977795899400) (lf 48932092846089) (lf 48932092846089)) (node (lf 5704884293) (lf 9003074048749571244070) (lf 5704884293) (lf 5704884293)) (lf 7986667575) (lf 119859854393428)) (node (node (lf 88255274414894044026257412) (lf 1062939679260966924) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 64327403610181) (lf 8117513256112264724548) (lf 64327403610181) (lf 64327403610181)) (lf 16980549853) (lf 810733698323677212)) (node (node (lf 133603213631667) (lf 8560027921910960783380) (lf 133603213631667) (lf 133603213631667)) (lf 1876163) (lf 3260709) (lf 1135006070465789996))) (node (node (node (lf 81000834017453136196747268) (lf 101158827950088) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11584834533905444192282) (lf 7305793448880598712356) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16913375466) (lf 3375481)) (node (node (lf 10537361547) (lf 107758045659144) (lf 10537361547) (lf 10537361547)) (node (lf 5973270537) (lf 1098971775352111146) (lf 5973270537) (lf 5973270537)) (lf 66527500640313) (lf 1116976278524985368)) (node (node (lf 8486322024707295297670) (lf 1098976173398310924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211594469526) (lf 1044943972181147718) (lf 118211594469526) (lf 118211594469526)) (lf 2023615) (lf 85767142080540)) (node (node (lf 12148170901) (lf 8560090972305744085012) (lf 12148170901) (lf 12148170901)) (lf 7852630117) (lf 3408175) (lf 7516815404)))) (node (node (node (node (lf 1597573) (lf 864790089602433076) (lf 1597573) (lf 1597573)) (node (lf 101717107859607) (lf 8707773011286746021908) (lf 101717107859607) (lf 101717107859607)) (lf 6912794663) (lf 3547567)) (node (node (lf 83417800140907063963435012) (lf 1044916484389896200) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105565599989916) (lf 1098968476817227812) (lf 105565599989916) (lf 105565599989916)) (lf 16577880275) (lf 783715955829489692)) (node (node (lf 120956816408724) (lf 129749620555784) (lf 120956816408724) (lf 120956816408724)) (node (lf 59928551710733) (lf 9002893914660080746552) (lf 59928551710733) (lf 59928551710733)) (lf 8389615707) (lf 9150404799263056248856)) (node (node (lf 1053944579064422562) (lf 1062958370958917644) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1126020867820241098) (lf 8707854110164899299410) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3260675) (lf 1116991671687872552))) (node (node (node (lf 2483134469) (lf 105558754033728) (lf 2483134469) (lf 2483134469)) (node (lf 31339772715033) (lf 7231871364596804927524) (lf 31339772715033) (lf 31339772715033)) (lf 8121032745) (lf 3359063)) (node (node (lf 14429659287) (lf 828753594659684360) (lf 14429659287) (lf 14429659287)) (node (lf 11806492703664705568800) (lf 8560172046994641551398) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 136905641320629) (lf 963865988708352046)) (node (node (lf 303139) (lf 1044916484389896204) (lf 303139) (lf 303139)) (node (lf 1089990970954113218) (lf 9003074058645175894072) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 14020088513050675347548) (lf 1116976278525345816)) (node (node (lf 16040452267) (lf 1062977062656868364) (lf 16040452267) (lf 16040452267)) (lf 778331) (lf 3473689) (lf 117653516222504))) (node (node (node (lf 2751668233) (lf 117655261069396) (lf 2751668233) (lf 2751668233)) (node (lf 136901614297269) (lf 7231925407792333471780) (lf 136901614297269) (lf 136901614297269)) (lf 1941613) (lf 3375473)) (node (node (lf 84628054252196339615170568) (lf 97862440861704) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 125357547602052) (lf 8560118005998136262698) (lf 125357547602052) (lf 125357547602052)) (lf 16712130743) (lf 1135024766928781398)) (node (node (lf 1026919682161262724) (lf 1044926379994693644) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 64327672045589) (lf 1062957271447437380) (lf 64327672045589) (lf 64327672045589)) (lf 1056887) (lf 85767141818396)) (node (node (lf 8929061901273685835922) (lf 7231871355800711905300) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1892547) (lf 3211559) (lf 100063074762796))) (node (node (node (lf 5570207763) (lf 5905678344) (lf 5570207763) (lf 5570207763)) (node (lf 12550824091) (lf 8560172045895129923620) (lf 12550824091) (lf 12550824091)) (lf 7584210991) (lf 3187075)) (node (node (lf 14698111123) (lf 909835981346619400) (lf 14698111123) (lf 14698111123)) (node (lf 7046995977) (lf 828760193877082162) (lf 7046995977) (lf 7046995977)) (lf 113643749955258445145505848) (lf 83568118562840)) (node (node (lf 31338833174537) (lf 101160975794188) (lf 31338833174537) (lf 31338833174537)) (node (lf 48934106603545) (lf 8707908146763358076998) (lf 48934106603545) (lf 48934106603545)) (lf 8658067577) (lf 98959536521256)) (node (node (lf 101716973625493) (lf 828743701202665492) (lf 101716973625493) (lf 101716973625493)) (lf 7852564517) (lf 3309875) (lf 136347495546924)))) (node (node (node (node (lf 1204363) (lf 1116991671688069172) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651925158) (lf 8707809040083765051412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15638257831) (lf 3162443)) (node (node (lf 99516071190661) (lf 765702099425329160) (lf 99516071190661) (lf 99516071190661)) (node (lf 138551351476380) (lf 9003074047650059616292) (lf 138551351476380) (lf 138551351476380)) (lf 16309182643) (lf 10939367464)) (node (node (lf 221207) (lf 1062977062656868360) (lf 221207) (lf 221207)) (node (lf 59929625468941) (lf 9002902921859335503928) (lf 59929625468941) (lf 59929625468941)) (lf 16980598971) (lf 864774696976515096)) (node (node (lf 24741897609229) (lf 990902974870536204) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133398294557) (lf 1044956066809086040) (lf 51133398294557) (lf 51133398294557)) (lf 3326211) (lf 1116992771199516712))) (node (node (node (lf 11074183301) (lf 105560633147456) (lf 11074183301) (lf 11074183301)) (node (lf 35737953542169) (lf 747687704002871332) (lf 35737953542169) (lf 35737953542169)) (lf 16644907238) (lf 3391835)) (node (node (lf 14429642887) (lf 1044926379994693640) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 9002902911963730853926) (lf 565315) (lf 565315)) (lf 139104664461493) (lf 1135002774548742190)) (node (node (lf 1351843) (lf 765702099425329164) (lf 1351843) (lf 1351843)) (node (lf 8929206034056095482002) (lf 8707755023276515573828) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 139105067180253) (lf 1134990677303492632)) (node (node (lf 1573038) (lf 6272631656766815633428) (lf 1573038) (lf 1573038)) (lf 2097372) (lf 3391773) (lf 138546787516456))) (node (node (node (lf 5033517067) (lf 1135026961187209306) (lf 5033517067) (lf 5033517067)) (node (lf 136902151184565) (lf 8707664933691781955620) (lf 136902151184565) (lf 136902151184565)) (lf 68727060930605) (lf 3482023)) (node (node (lf 10268885140) (lf 945857082320945160) (lf 10268885140) (lf 10268885140)) (node (lf 126458200121538) (lf 882798991359115306) (lf 126458200121538) (lf 126458200121538)) (lf 16577781943) (lf 702645110390882328)) (node (node (lf 56628540137479) (lf 882798990016725004) (lf 56628540137479) (lf 56628540137479)) (node (lf 103366625961301253300994070) (lf 8707908145663846449220) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 974959) (lf 85769423519772)) (node (node (lf 64324987412501) (lf 6567806583544469602324) (lf 64324987412501) (lf 64324987412501)) (lf 1925283) (lf 3424553) (lf 105558351282220))) (node (node (node (lf 12013707411) (lf 134148203315208) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109979) (lf 891802892078989348) (lf 138001260109979) (lf 138001260109979)) (lf 131407344877742) (lf 3416479)) (node (node (lf 1286173) (lf 1062958370958917640) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 9002902918560800620594) (lf 1663051) (lf 1663051)) (lf 136905775456441) (lf 83570400264216)) (node (node (lf 57728185999397) (lf 891820483057057804) (lf 57728185999397) (lf 57728185999397)) (node (lf 8120901717) (lf 8707809069770579001418) (lf 8120901717) (lf 8120901717)) (lf 8658034753) (lf 5234851880)) (node (node (lf 16443154597) (lf 7305793440084505690132) (lf 16443154597) (lf 16443154597)) (lf 15638241477) (lf 3473719) (lf 136347495596076)))) (node (node (node (node (lf 1597587) (lf 1116991671688134708) (lf 1597587) (lf 1597587)) (node (lf 1515577) (lf 1098959680724205588) (lf 1515577) (lf 1515577)) (lf 16577781927) (lf 3408207)) (node (node (lf 810733704834072708) (lf 891802890870751240) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516143) (lf 7231952430489609371686) (lf 516143) (lf 516143)) (lf 68727597867061) (lf 10939433004)) (node (node (lf 86441664369572614215221262) (lf 747678904554258444) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339945998) (lf 945857082723811384) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 9298289549712696230074) (lf 963853888912982040)) (node (node (lf 1351139264859291684) (lf 990907372917112844) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 68725718556749) (lf 1099008059235991640) (lf 68725718556749) (lf 68725718556749)) (lf 3326221) (lf 1116998268757737512))) (node (node (node (lf 2617319431) (lf 1135012667536048192) (lf 2617319431) (lf 2617319431)) (node (lf 66524279119897) (lf 6567806592340562624548) (lf 66524279119897) (lf 66524279119897)) (lf 7181262891) (lf 3162467)) (node (node (lf 13745439023113) (lf 882798990016725000) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630403) (lf 1062940778773020710) (lf 1630403) (lf 1630403)) (lf 1135043461982748852) (lf 13086916684)) (node (node (lf 1351717) (lf 891802890870751244) (lf 1351717) (lf 1351717)) (node (lf 51132995624981) (lf 8117477227315245695044) (lf 51132995624981) (lf 51132995624981)) (lf 17249050861) (lf 85769423487004)) (node (node (lf 92487031319405306755432466) (lf 7305649324896429572116) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 106994141370981130044981282) (lf 3490079) (lf 98961684070444))) (node (node (node (lf 111062084173963) (lf 81365202731016) (lf 111062084173963) (lf 111062084173963)) (node (lf 1116998273120780468) (lf 828752497295687716) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 110016824868412175078228012) (lf 3277173)) (node (node (lf 3959660571) (lf 1098979471933243400) (lf 3959660571) (lf 3959660571)) (node (lf 5973270597) (lf 8707755008982864412714) (lf 5973270597) (lf 5973270597)) (lf 66528440393833) (lf 864774695634141208)) (node (node (lf 819750800901554310) (lf 1044928579017981964) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118211661586583) (lf 945864779305205830) (lf 118211661586583) (lf 118211661586583)) (lf 2056439) (lf 810733700471226396)) (node (node (lf 64324987297813) (lf 6789203541226405904404) (lf 64324987297813) (lf 64324987297813)) (lf 1876069) (lf 3391789) (lf 1116998268757737516))) (node (node (node (lf 12013756563) (lf 801722100888010760) (lf 12013756563) (lf 12013756563)) (node (lf 12953542813) (lf 8560199067492894195748) (lf 12953542813) (lf 12953542813)) (lf 1657395039200723052) (lf 3383707)) (node (node (lf 10477894764999764770828) (lf 1062960569982205960) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 119860392116362) (lf 9003056040948131495986) (lf 119860392116362) (lf 119860392116362)) (lf 141303956185273) (lf 7084360455804573614104)) (node (node (lf 10920940896786378440712) (lf 990899676335603724) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1794139) (lf 1098989367538155594) (lf 1794139) (lf 1794139)) (lf 17249050817) (lf 7516553256)) (node (node (lf 1499191) (lf 8560172037099036901396) (lf 1499191) (lf 1499191)) (lf 15906676901) (lf 3391803) (lf 119854284357676))))) (node (node (node (node (node (lf 1138821) (lf 1116988373153251374) (lf 1138821) (lf 1138821)) (node (lf 101717107957927) (lf 8560181044298291658772) (lf 101717107957927) (lf 101717107957927)) (lf 7449944167) (lf 3473729)) (node (node (lf 46731190542357) (lf 945837291111350280) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980123829) (lf 9002956954059747770404) (lf 16980123829) (lf 16980123829)) (lf 7718199347) (lf 963877532842246168)) (node (node (lf 10537361557) (lf 1098993765584617480) (lf 10537361557) (lf 10537361557)) (node (lf 42336231399437) (lf 882806687940509752) (lf 42336231399437) (lf 42336231399437)) (lf 1153058410315186360) (lf 819738700165857304)) (node (node (lf 90068884532266470469812234) (lf 945864778902454284) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121510733439131) (lf 1044950569250914386) (lf 121510733439131) (lf 121510733439131)) (lf 3187075) (lf 98961281417256))) (node (node (node (lf 2483101701) (lf 9150449851752004452406) (lf 2483101701) (lf 2483101701)) (node (lf 35737953558569) (lf 6272640672762163413028) (lf 35737953558569) (lf 35737953558569)) (lf 8121098345) (lf 3277139)) (node (node (lf 10268893331) (lf 1062939679260966920) (lf 10268893331) (lf 10268893331)) (node (lf 1581121) (lf 7453367402570055188518) (lf 1581121) (lf 1581121)) (lf 112434676543674628493180980) (lf 837765199141748782)) (node (node (lf 2214830105) (lf 891794094777597964) (lf 2214830105) (lf 2214830105)) (node (lf 102158438002440724053245970) (lf 1098979471933505592) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 14020102025499227619436) (lf 963853888913047576)) (node (node (lf 11142328850567594852366) (lf 134148203937804) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 14832853149) (lf 3375385) (lf 136347495530536))) (node (node (node (lf 13356032135) (lf 136347495825484) (lf 13356032135) (lf 13356032135)) (node (lf 94300641436780481642561560) (lf 8560054952304818077732) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 16846250187) (lf 3244397)) (node (node (lf 84626873552489231146975240) (lf 1098971775351734280) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 97926681115943859833552900) (lf 801734198066298922) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16712130803) (lf 136352529055828)) (node (node (lf 98967120789636) (lf 1098968476816801804) (lf 98967120789636) (lf 98967120789636)) (node (lf 48933972254741) (lf 8707809066472044118084) (lf 48933972254741) (lf 48933972254741)) (lf 16980484317) (lf 819740897712635932)) (node (node (lf 6863008549520194945170) (lf 8707601874500905631764) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1876131) (lf 3309861) (lf 864791188308672556))) (node (node (node (lf 3154239495) (lf 107756703023112) (lf 3154239495) (lf 3154239495)) (node (lf 11585104751532957909018) (lf 7453367401470543560740) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16913375460) (lf 3424633)) (node (node (lf 12550643867) (lf 1044942872669356040) (lf 12550643867) (lf 12550643867)) (node (lf 7047012361) (lf 8707908131370195288106) (lf 7047012361) (lf 7047012361)) (lf 113643749955258445950943320) (lf 819738698689380376)) (node (node (lf 31338833174565) (lf 882806686598234124) (lf 31338833174565) (lf 31338833174565)) (node (lf 135254360342678) (lf 1062958370959065158) (lf 135254360342678) (lf 135254360342678)) (lf 1958079) (lf 85769423781916)) (node (node (lf 12416622757) (lf 9002812830075578630164) (lf 12416622757) (lf 12416622757)) (lf 7315693637) (lf 3457327) (lf 136347495530540)))) (node (node (node (node (lf 1138823) (lf 864790090139303988) (lf 1138823) (lf 1138823)) (node (lf 135802102669479) (lf 9002920916466635718676) (lf 135802102669479) (lf 135802102669479)) (lf 16040927463) (lf 3178821)) (node (node (lf 83418980840614172431630340) (lf 1062930883167813640) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138551351525556) (lf 8560280132286187012132) (lf 138551351525556) (lf 138551351525556)) (lf 16577880243) (lf 963877533110681628)) (node (node (lf 270363) (lf 134148203937800) (lf 270363) (lf 270363)) (node (lf 59929625468997) (lf 891813887195267128) (lf 59929625468997) (lf 59929625468997)) (lf 8389615675) (lf 837753098675372056)) (node (node (lf 1053937981793255562) (lf 1098987168514752524) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1126020867820175514) (lf 8707908153360427843666) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3285391) (lf 864791188308672552))) (node (node (node (lf 2483200005) (lf 105558754050112) (lf 2483200005) (lf 2483200005)) (node (lf 66524279136297) (lf 7305658340891777351716) (lf 66524279136297) (lf 66524279136297)) (lf 136355080093924) (lf 3424599)) (node (node (lf 12282159251) (lf 882796790993436680) (lf 12282159251) (lf 12282159251)) (node (lf 1441222253865320480) (lf 9002893904764476096550) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 139104933028069) (lf 981880387217866798)) (node (node (lf 319523) (lf 1062930883167813644) (lf 319523) (lf 319523)) (node (lf 981902380672499858) (lf 7453376426261984362564) (lf 981902380672499858) (lf 981902380672499858)) (lf 14020102025498824900700) (lf 1134990677303263256)) (node (node (lf 16040452263) (lf 1099005860212703244) (lf 16040452263) (lf 16040452263)) (lf 778327) (lf 3490073) (lf 7516880936))) (node (node (node (lf 2885787659) (lf 1117010363385823316) (lf 2885787659) (lf 2885787659)) (node (lf 106115288719513) (lf 7305712384087305895972) (lf 106115288719513) (lf 106115288719513)) (lf 62129722712109) (lf 3408241)) (node (node (lf 84628054252200188107210760) (lf 1098976173398310920) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1630279) (lf 8707691958588081111082) (lf 1630279) (lf 1630279)) (lf 16577880279) (lf 702645107706527768)) (node (node (lf 1026919682161262724) (lf 1062940778772611084) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 64327135043605) (lf 1098986069003272260) (lf 64327135043605) (lf 64327135043605)) (lf 1056879) (lf 85767544471580)) (node (node (lf 1482805) (lf 7748380189865518874644) (lf 1482805) (lf 1482805)) (lf 1892515) (lf 3309863) (lf 1116992771199516716))) (node (node (node (lf 5570453523) (lf 120952453169160) (lf 5570453523) (lf 5570453523)) (node (lf 12550758555) (lf 8707745998485074772004) (lf 12550758555) (lf 12550758555)) (lf 7449731119) (lf 3219847)) (node (node (lf 14698111115) (lf 945864778902454280) (lf 14698111115) (lf 14698111115)) (node (lf 7047159817) (lf 7305793456577180106802) (lf 7047159817) (lf 7047159817)) (lf 113643749955257345633878072) (lf 83568521216024)) (node (node (lf 57728185999399) (lf 1044936275599491084) (lf 57728185999399) (lf 57728185999399)) (node (lf 8120901719) (lf 9003056051943247773766) (lf 8120901719) (lf 8120901719)) (lf 8658067569) (lf 100059182366760)) (node (node (lf 134702591025317) (lf 8560117993903508357140) (lf 134702591025317) (lf 134702591025317)) (lf 6778560549) (lf 3326259) (lf 117653516222508)))) (node (node (node (node (lf 1335435) (lf 1135006070465986612) (lf 1335435) (lf 1335435)) (node (lf 9076653869361651925142) (lf 9002956945263654748180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040911047) (lf 3391821)) (node (node (lf 6641530511650192507012) (lf 801730896981164040) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 532543) (lf 6789167522324991524902) (lf 532543) (lf 532543)) (lf 2007157) (lf 10939662376)) (node (node (lf 221199) (lf 1099005860212703240) (lf 221199) (lf 221199)) (node (lf 12249124504285601153092) (lf 909828285704781880) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16846315707) (lf 9150449835259330035736)) (node (node (lf 59926403964965) (lf 1044946171204288524) (lf 59926403964965) (lf 59926403964965)) (node (lf 68725718605901) (lf 1062970465587003480) (lf 68725718605901) (lf 68725718605901)) (lf 3350935) (lf 105558217064488))) (node (node (node (lf 13221666949) (lf 1116998268757901376) (lf 13221666949) (lf 13221666949)) (node (lf 66524816023605) (lf 8560036937906308562980) (lf 66524816023605) (lf 66524816023605)) (lf 16644907236) (lf 3490139)) (node (node (lf 14429905047) (lf 1062940778772611080) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 9002920926362240368678) (lf 614467) (lf 614467)) (lf 1135043461982863588) (lf 98961684070435)) (node (node (lf 1368227) (lf 801730896981164044) (lf 1368227) (lf 1368227)) (node (lf 48933972369477) (lf 9002902928456405270596) (lf 48933972369477) (lf 48933972369477)) (lf 16980599021) (lf 85764860084252)) (node (node (lf 1466419) (lf 6567779561946705330196) (lf 1466419) (lf 1466419)) (lf 942181) (lf 3440925) (lf 95663149137964))) (node (node (node (lf 11476885643) (lf 1135043453861691504) (lf 11476885643) (lf 11476885643)) (node (lf 136901614280857) (lf 7231952429390097743908) (lf 136901614280857) (lf 136901614280857)) (lf 62129722466349) (lf 3506545)) (node (node (lf 12349284502) (lf 101160975794184) (lf 12349284502) (lf 12349284502)) (node (lf 117661100425350) (lf 8560172049193664806954) (lf 117661100425350) (lf 117661100425350)) (lf 16577650871) (lf 83565836828696)) (node (node (lf 88859811084653856798556166) (lf 891806189405683724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 103367511432038939215151126) (lf 9003056050843736145988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105595) (lf 1116978477548273692)) (node (node (lf 31339638464533) (lf 6789167512429386874900) (lf 31339638464533) (lf 31339638464533)) (lf 1990851) (lf 3162411) (lf 105558753935404))) (node (node (node (lf 14161191059) (lf 738671705165299720) (lf 14161191059) (lf 14161191059)) (node (lf 138001260044443) (lf 8560181053094384680996) (lf 138001260044443) (lf 138001260044443)) (lf 13577380161132323242088) (lf 3441021)) (node (node (lf 15944730714125) (lf 1098987168514752520) (lf 15944730714125) (lf 15944730714125)) (node (lf 50033081294923) (lf 9002920932959310135346) (lf 50033081294923) (lf 50033081294923)) (lf 141303956283625) (lf 1116976278525018136)) (node (node (lf 57727112224777) (lf 909834881834975244) (lf 57727112224777) (lf 57727112224777)) (node (lf 5973385241) (lf 990902974870650954) (lf 5973385241) (lf 5973385241)) (lf 8657969217) (lf 5637505064)) (node (node (lf 16443154581) (lf 7453367392674450538516) (lf 16443154581) (lf 16443154581)) (lf 15638241445) (lf 3506487) (lf 138546787287084)))) (node (node (node (node (lf 7158066364012550996100) (lf 9150566944242804670516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737953558581) (lf 8560280123490093989908) (lf 35737953558581) (lf 35737953558581)) (lf 15503777959) (lf 3440975)) (node (node (lf 810733705035423876) (lf 909817289648668680) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1581247) (lf 828753596807315494) (lf 1581247) (lf 1581247)) (lf 68727329169461) (lf 117660831105068)) (node (node (lf 1269911) (lf 765693303332175884) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339913230) (lf 9002956965054864048184) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 2072701) (lf 83570400526360)) (node (node (lf 1351139264859291660) (lf 1098993765584617484) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 51132995575837) (lf 8707908158857985982556) (lf 51132995575837) (lf 51132995575837)) (lf 3178773) (lf 5235114024))) (node (node (node (lf 4764803079) (lf 5637783628) (lf 4764803079) (lf 4764803079)) (node (lf 35737953443865) (lf 6789167521225479897124) (lf 35737953443865) (lf 35737953443865)) (lf 16040960235) (lf 3260771)) (node (node (lf 31337759285257) (lf 891806189405683720) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663171) (lf 1098969576328855590) (lf 1663171) (lf 1663171)) (lf 2023543) (lf 117660831105100)) (node (node (lf 29140078370853) (lf 909817289648668684) (lf 29140078370853) (lf 29140078370853)) (node (lf 64327135158341) (lf 8560199085085080240196) (lf 64327135158341) (lf 64327135158341)) (lf 17249050845) (lf 1116978477548240924)) (node (node (lf 102816619602099) (lf 7453223277486374420500) (lf 102816619602099) (lf 102816619602099)) (lf 1892581) (lf 3178789) (lf 963869282075574316))) (node (node (node (lf 42333143932939) (lf 90162369495048) (lf 42333143932939) (lf 42333143932939)) (node (lf 1116998273120780440) (lf 8560118002699601379364) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 138554371817700) (lf 3309941)) (node (node (lf 6107144219) (lf 891820483057057800) (lf 6107144219) (lf 6107144219)) (node (lf 7047012421) (lf 9002902914162754109482) (lf 7047012421) (lf 7047012421)) (lf 66528306077785) (lf 83567984312344)) (node (node (lf 1035927981531652258) (lf 1098971775351734284) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 135804116164759) (lf 8560235114981610897478) (lf 135804116164759) (lf 135804116164759)) (lf 2056431) (lf 9150395794262824747036)) (node (node (lf 12416622771) (lf 7231925398996240449556) (lf 12416622771) (lf 12416622771)) (lf 7852597349) (lf 3457325) (lf 5235114028))) (node (node (node (lf 14161240211) (lf 828743699054886920) (lf 14161240211) (lf 14161240211)) (node (lf 16980123835) (lf 8707773020082839044132) (lf 16980123835) (lf 16980123835)) (lf 1657395039200723048) (lf 783715955561054232)) (node (node (lf 10478164982626875818004) (lf 1098989367538040840) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 128656485138570) (lf 9003074055346641010738) (lf 128656485138570) (lf 128656485138570)) (lf 1153058410315284712) (lf 810731500911099928)) (node (node (lf 10920940896786378424328) (lf 1044942872669356044) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 51133398278219) (lf 8560280153176907939914) (lf 51133398278219) (lf 51133398278219)) (lf 2105593) (lf 136347495268392)) (node (node (lf 31339772796967) (lf 8707745989688981749780) (lf 31339772796967) (lf 31339772796967)) (lf 16443547845) (lf 3473723) (lf 136347495825452))))) (node (node (node (node (node (lf 1204357) (lf 9150404814656219037748) (lf 1204357) (lf 1204357)) (node (lf 101717107957911) (lf 9002902902068126203924) (lf 101717107957911) (lf 101717107957911)) (lf 7047274567) (lf 3506497)) (node (node (lf 46732801155093) (lf 81369766199304) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980123805) (lf 1044925280483475492) (lf 16980123805) (lf 16980123805)) (lf 16846332147) (lf 1116999920173121560)) (node (node (lf 14832345243) (lf 120952453791752) (lf 14832345243) (lf 14832345243)) (node (lf 59929625469003) (lf 8560172056890246201400) (lf 59929625469003) (lf 59929625469003)) (lf 1153058410180968632) (lf 819738700702728216)) (node (node (lf 102816082649227) (lf 108857557303308) (lf 102816082649227) (lf 102816082649227)) (node (lf 138003542139083) (lf 1062964968028831826) (lf 138003542139083) (lf 138003542139083)) (lf 3195139) (lf 98961684070440))) (node (node (node (lf 4630585349) (lf 100063075008566) (lf 4630585349) (lf 4630585349)) (node (lf 35737953558553) (lf 6567788577942053109796) (lf 35737953558553) (lf 35737953558553)) (lf 66528037642281) (lf 3293523)) (node (node (lf 10268893319) (lf 1098968476816801800) (lf 10268893319) (lf 10268893319)) (node (lf 1441187619047669792) (lf 7748515307749944885286) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 112434676557187076642734132) (lf 95668450983982)) (node (node (lf 4362346525) (lf 909808493555515404) (lf 4362346525) (lf 4362346525)) (node (lf 102158438020455122562727954) (lf 8707908139066776682552) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 14020102025499227619420) (lf 981868287690965016)) (node (node (lf 11142328850567594819598) (lf 1044956066809085964) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 16980353181) (lf 3408153) (lf 138546787221544))) (node (node (node (lf 108862792450183) (lf 1135043453861691468) (lf 108862792450183) (lf 108862792450183)) (node (lf 106115288719541) (lf 9002776810074652622884) (lf 106115288719541) (lf 106115288719541)) (lf 16846250155) (lf 3342701)) (node (node (lf 84628054144109948558278664) (lf 882803388063301640) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 15302435010) (lf 7231952432688632627242) (lf 15302435010) (lf 15302435010)) (lf 16712130791) (lf 117660831318102)) (node (node (lf 125356406513826) (lf 765703198936973324) (lf 125356406513826) (lf 125356406513826)) (node (lf 64327403610133) (lf 9002956971651933814852) (lf 64327403610133) (lf 64327403610133)) (lf 9445872513900345131228) (lf 864776894657429532)) (node (node (lf 8929043885775664726162) (lf 9002749779680795328532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1925351) (lf 3326245) (lf 100060658843692))) (node (node (node (lf 5301985295) (lf 108856348868616) (lf 5301985295) (lf 5301985295)) (node (lf 11585104751532957843482) (lf 7748515306650433257508) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1957999) (lf 3449251)) (node (node (lf 14698127515) (lf 1062957271447273480) (lf 14698127515) (lf 14698127515)) (node (lf 7047159877) (lf 9003056036550084984874) (lf 7047159877) (lf 7047159877)) (lf 113643749955258445950812216) (lf 864774695634173976)) (node (node (lf 22542605918217) (lf 891813885987192844) (lf 22542605918217) (lf 22542605918217)) (node (lf 135254360244374) (lf 1098987168514900038) (lf 135254360244374) (lf 135254360244374)) (lf 1153058960071049406) (lf 1116978477548830748)) (node (node (lf 12416622741) (lf 7231952420594004721684) (lf 12416622741) (lf 12416622741)) (lf 7315693605) (lf 3506479) (lf 5637783596)))) (node (node (node (node (lf 1204359) (lf 9150449850652492824628) (lf 1204359) (lf 1204359)) (node (lf 135802102669463) (lf 945837291514511380) (lf 135802102669463) (lf 135802102669463)) (lf 16577798375) (lf 3293509)) (node (node (lf 83418980840616371454885892) (lf 1098959680723648520) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138551351525532) (lf 8707908128071660404772) (lf 138551351525532) (lf 138551351525532)) (lf 16846315731) (lf 10939105320)) (node (node (lf 270359) (lf 1062970465587003400) (lf 270359) (lf 270359)) (node (lf 51132458639373) (lf 8560181064089500958776) (lf 51132458639373) (lf 51132458639373)) (lf 8255135803) (lf 837753099212242968)) (node (node (lf 1053944578863022218) (lf 945866977925742604) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1126020317460381850) (lf 9003056058540317540434) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293443) (lf 100060658843688))) (node (node (node (lf 4630683653) (lf 963875879145603136) (lf 4630683653) (lf 4630683653)) (node (lf 66524279136281) (lf 7453232293481722200100) (lf 66524279136281) (lf 66524279136281)) (lf 15638249700) (lf 3473751)) (node (node (lf 14429642899) (lf 945847186716147720) (lf 14429642899) (lf 14429642899)) (node (lf 1581241) (lf 8560181054193896308774) (lf 1581241) (lf 1581241)) (lf 139104933028021) (lf 95668451278894)) (node (node (lf 352291) (lf 1098959680723648524) (lf 352291) (lf 352291)) (node (lf 1089988771729391762) (lf 891820484265033796) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 139105067245789) (lf 9150548914451132366872)) (node (node (lf 1071961176664260774) (lf 1099008059235991564) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 778319) (lf 3522841) (lf 136347495596072))) (node (node (node (lf 5033271307) (lf 136347495825492) (lf 5033271307) (lf 5033271307)) (node (lf 136902151184567) (lf 801730899531415588) (lf 136902151184567) (lf 136902151184567)) (lf 68726792478765) (lf 3441009)) (node (node (lf 84628054252200188107194376) (lf 882806686598234120) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 5839118407) (lf 9002839863767970807850) (lf 5839118407) (lf 5839118407)) (lf 16577880247) (lf 7084252369413516525592)) (node (node (lf 1368103) (lf 1098969576328445964) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 8560280149878373056580) (lf 1761367) (lf 1761367)) (lf 1007735) (lf 963856087935975452)) (node (node (lf 29140480991253) (lf 747678907909849108) (lf 29140480991253) (lf 29140480991253)) (lf 1990891) (lf 3326247) (lf 102260219002924))) (node (node (node (lf 10134659219) (lf 127550328242184) (lf 10134659219) (lf 10134659219)) (node (lf 16845856939) (lf 9002893903664964468772) (lf 16845856939) (lf 16845856939)) (lf 16040943791) (lf 3375485)) (node (node (lf 14698373275) (lf 108857557303304) (lf 14698373275) (lf 14698373275)) (node (lf 1477229060987322376) (lf 8560172053591711318066) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 136905775554793) (lf 963853888912719896)) (node (node (lf 57727112241161) (lf 1062950674377408524) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973401625) (lf 945866978328461386) (lf 5973401625) (lf 5973401625)) (lf 8658067521) (lf 105557411594280)) (node (node (lf 134702591025301) (lf 8707691946493453205524) (lf 134702591025301) (lf 134702591025301)) (lf 15906709733) (lf 3408183) (lf 119852807913516)))) (node (node (node (node (lf 1597579) (lf 981883680853753908) (lf 1597579) (lf 1597579)) (node (lf 9076653869361651826838) (lf 1044916484390453268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040911015) (lf 3490125)) (node (node (lf 702645114753925252) (lf 828752495148040200) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 516155) (lf 8560054953404329705510) (lf 516155) (lf 516155)) (lf 68727597867123) (lf 95668450738220)) (node (node (lf 188431) (lf 1099008059235991560) (lf 188431) (lf 188431)) (node (lf 12249124504285601103884) (lf 8707773031077955321912) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16846250171) (lf 83568118824984)) (node (node (lf 59926403964941) (lf 1062960569982205964) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398229021) (lf 1062977062656868440) (lf 51133398229021) (lf 51133398229021)) (lf 3244301) (lf 105558753935400))) (node (node (node (lf 13221798021) (lf 1135012667535818816) (lf 13221798021) (lf 13221798021)) (node (lf 31339638497305) (lf 8707610890496253411364) (lf 31339638497305) (lf 31339638497305)) (lf 7315742795) (lf 3318163)) (node (node (lf 7896026202252887867526) (lf 1098969576328445960) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 680003) (lf 9002956955159259398182) (lf 680003) (lf 680003)) (lf 1135043461982863540) (lf 98966985932852)) (node (node (lf 1400995) (lf 828752495148040204) (lf 1400995) (lf 1400995)) (node (lf 64327403610195) (lf 7748542345840383574084) (lf 64327403610195) (lf 64327403610195)) (lf 16980599005) (lf 810733698323644444)) (node (node (lf 32439284441139) (lf 6789140490831622602772) (lf 32439284441139) (lf 32439284441139)) (lf 942183) (lf 3473693) (lf 95665028186156))) (node (node (node (lf 13624369291) (lf 1062939679261188132) (lf 13624369291) (lf 13624369291)) (node (lf 136902151184537) (lf 7305739405685070168100) (lf 136902151184537) (lf 136902151184537)) (lf 68726792233005) (lf 3539313)) (node (node (lf 12349284500) (lf 1044936275599491080) (lf 12349284500) (lf 12349284500)) (node (lf 126457193447558) (lf 8707746001783609655338) (lf 126457193447558) (lf 126457193447558)) (lf 9150697582724241866934) (lf 810731499300388888)) (node (node (lf 88859811120682653817520134) (lf 945849385739436044) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 103367511432038939215052822) (lf 9003074065242245660740) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2105591) (lf 1134992876326191132)) (node (node (lf 64325255864357) (lf 765693306419363860) (lf 64325255864357) (lf 64325255864357)) (lf 1990819) (lf 3309867) (lf 981890277923356716))) (node (node (node (lf 12013723795) (lf 747678904554258440) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 8707755005684329529380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 13577380161132323242088) (lf 3473789)) (node (node (lf 18143888187405) (lf 111056580591624) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291233316286277107722) (lf 945853784188928050) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 141303956283577) (lf 1134990677302935576)) (node (node (lf 57728185999369) (lf 945863679390810124) (lf 57728185999369) (lf 57728185999369)) (node (lf 66526426865689) (lf 1044946171204403274) (lf 66526426865689) (lf 66526426865689)) (lf 17249050873) (lf 117653515894824)) (node (node (lf 134702322458773) (lf 7748515297854340235284) (lf 134702322458773) (lf 134702322458773)) (lf 16443613413) (lf 3277113) (lf 117655261069356)))) (node (node (node (node (lf 1089541) (lf 1116991671688364084) (lf 1089541) (lf 1089541)) (node (lf 31339772813353) (lf 8707908119275567382548) (lf 31339772813353) (lf 31339772813353)) (lf 1908841) (lf 3457359)) (node (node (lf 1237015) (lf 945846087204503560) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 8560118003799113007142) (lf 1564859) (lf 1564859)) (lf 112434676557187077582389300) (lf 10939662380)) (node (node (lf 1564827) (lf 801722100888010764) (lf 1564827) (lf 1564827)) (node (lf 1728595) (lf 990893079266000952) (lf 1728595) (lf 1728595)) (lf 68727732084845) (lf 1116976278525280280)) (node (node (lf 1351139264859242508) (lf 120952453791756) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 68725718556701) (lf 9003074085033454960744) (lf 68725718556701) (lf 68725718556701)) (lf 3277077) (lf 5637767208))) (node (node (node (lf 2617368583) (lf 7516880972) (lf 2617368583) (lf 2617368583)) (node (lf 66524816023593) (lf 7231889378995314442276) (lf 66524816023593) (lf 66524816023593)) (lf 15906726059) (lf 3309923)) (node (node (lf 48929945329673) (lf 93464394285064) (lf 48929945329673) (lf 48929945329673)) (node (lf 1728707) (lf 8707908129171172032550) (lf 1728707) (lf 1728707)) (lf 8121147479) (lf 13086916686)) (node (node (lf 88255274378863047984037892) (lf 90165859352588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734814781461) (lf 8707773037675025088580) (lf 46734814781461) (lf 46734814781461)) (lf 139104664527069) (lf 1134992876326158364)) (node (node (lf 100617462112403) (lf 7748371182666264117268) (lf 100617462112403) (lf 100617462112403)) (lf 1925349) (lf 3195173) (lf 98963563118636))) (node (node (node (lf 42334217805837) (lf 91262015340552) (lf 42334217805837) (lf 42334217805837)) (node (lf 1116998273120764056) (lf 8707691955289546227748) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 138554371817700) (lf 3342709)) (node (node (lf 6107389979) (lf 909834881834975240) (lf 6107389979) (lf 6107389979)) (node (lf 4765294601) (lf 1044928579018358826) (lf 4765294601) (lf 4765294601)) (lf 66528306077753) (lf 83568521183256)) (node (node (lf 1035923583015338118) (lf 882803388063301644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 135804116066455) (lf 8707809067571555745862) (lf 135804116066455) (lf 135804116066455)) (lf 2056383) (lf 864776895462899740)) (node (node (lf 101716973740181) (lf 7305712375291212873748) (lf 101716973740181) (lf 101716973740181)) (lf 7047258181) (lf 3522861) (lf 5637767212))) (node (node (node (lf 14161436819) (lf 882786895388639240) (lf 14161436819) (lf 14161436819)) (node (lf 12550840477) (lf 945846087607533604) (lf 12550840477) (lf 12550840477)) (lf 1657395039200706664) (lf 89620398899224)) (node (node (lf 10478164982626875817996) (lf 115454627168264) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1053962173196812426) (lf 7305793459875714990136) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 9445854497302812360888) (lf 810731501447970840)) (node (node (lf 1400875) (lf 1062957271447273484) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357895706) (lf 8707854105766852788298) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249018049) (lf 138546786959400)) (node (node (lf 93696104730989123407855654) (lf 9002893894868871446548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16443547813) (lf 3350935) (lf 138546787516460))))))
set_option maxRecDepth 524288 in
private def p16313 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd4a18ec3ad06ad0c661d7831885ef0ebc18e42b5856a0bda193c2b7064d01d615f807480a710ec02945b3857a16ca017c2b3005d190e1f38642813b04cc04e41eb806607aa592c035175506be15181ae828f04cc0a34189826e06220c6c1370319062e09b818a858f0ae416342fb857a0bea17cc2bd05f1077e09c81de84270a8410942178542085a10cc2a104310cae15f832a84ef0a7c13b4161826a05820aec13502b9058e09a8162831f04dc0c741c5827207120e3c139038d0cce15f8332865b0afc196415b826a056a108c2a1042108561508214839704e40e541c9827207220c8c13703210b6615d82d885af0aec16b42d385760b4a16ac2bb05a90bf615e82fc85ff0af417f4331857e0cc24bdc13712f5052e1ff814a95530a845e049cd821202622d4c6670b51041608281228ba7199c2e945f18cce17c2412c9cd104917462c885d0954f168432e49f78836104c27f49cf939e0cdc1a3834313ed273e4e78341067a27e24e7ca0f069a2d02197c2bf065d272e4e58aa9069a273a4e5c3470686272a4e6cb25139a0d345534b2586820cf44e5478d81b603f2076c0ed024510c61f784308e070a8405482108ccb199c33246d98e061e3436d82290db11e36120822f0f191c0e121822d047e1c0a55bc1ad036510062008b24955b27fc5a68339168d1e4e4ce892f06722692197c493065d1c2e3c9870a89a313441b3482593a22adc19f8aac865f01fc19745d98bfe17623c9c825047a089c3c948258f3608ac412470b8e161b8c112871480eb01d419844178836105c2b341b9826206e25e8c339067e238a5e7c2bf00ea0cba5e6c2bf065d26a615d841105ad265e09a841302b9264e1dd81570b2a19024bdc44900b2063a0c2c12f009a06124bac97516920b94597497585d60b7c5b1492192ea030c05f892092eb25ac05e8928903b207c40e8b1510410c064ba830112f60c0c4d4430192ea264c180897e93270c1c4bac99713260c344ba48b99172275405f8ac89797156c2aa850496a30c241828b50979304740694053825e014c0c24bc3823a03525dec06b005a076c1a08bb517732ec404645a18c6e16822d1c5ff0b452c9601b81488a370f1c1e4851a963f022407e4b158ada142c22883950a5211ec33886730c992bae235845308f507de2b782aa829704cc0fb814a90470f9c21c812f009a190c0c18645975a16f227dc5e10b3913ce27984fb0acd184e05f8347011917a602981828bc319ac2f4414b8066052a2eac5d502e205ac51545d59536059c52a45c98b920fac1f38b568b9329b41f18a6e84030a6410045b381ce038c17d45918cf617822c4c6730b65161605580d482bf04d40af450788d605440d344978152093406a42c9853e14642b342c5847a08ac411407387c2050200bc01716420fcc58283f507e20fbc591807312d5005e46a8bbb07f22c8c00b83f91646141c013c2c914b5005e46a8017153a00ec204841f0a0e296c0ba812b0b22140c0138bb9162a2c941ed83c5078204fc2de85850b9218ec0ab8bc303f6120c5de8aeb038e072c140877d092e1dfa00bc8d50a0e296c0ba802707b60b141fc8b23059204fc2e085890c8a165c2de85850c262ee458a8437056a164459280171592014c2ea851d0a422c7c4b5830b05ee018c1bd8bbf81e60ea22eac43708b60c2c4b54017858a0f141df81a9002e0632283c8d508022eea281c5070aae140a013c027004a17545824bb997720f0c1df82fc977323545dc8bbb85d62c125dcc8d512d6008402c8ac9177e04bc009800d0b222c941ed83c3077a10041fc8a5b164605d421c813f0b7a17042c285890c7619145e48b1f17762c6c15b84810776101c5dc4bbb87860f045dd4bc98a420c4c22d4bc78a8a118a5e2c3c3077a0b5a5e1c2b5086e0eea5dec48109062c6c03f8aea869714841a584a48c8704ac01581990285183e33086448bab100452d459187fa0b165de8b0480e7296c0cc844b00562c9409583db078a0f0415982c10622100c2c88bc3176a050c57589eb039a01cc0e4826104d22b240268439030a17542c2860d0c860b1424e845a8b230c4415983db07860f042de85c50b0a1644309860f058a00bc1a4833d13d62c7c58d807506620dec1c08b15009e10dc17b4bc382620f6c1fa83f114b62c940cc81d102852f0626a80b504292efe0cb819316460fec52d4bbd85d623525ddc38106612ee616b8b0c859306644b54017802e0014164402f87d200bc1a682c4976f0d04035808e976b0fac0ed81429767135405a83649763170c2cfc6490b3d13d627784f50acd02761fa81468133027400380988b9f0af4224805905f901c61ec8473090e159a037c07100de048a2cac5950b9d2ebe3358612975b19ac2ea4bab85720b22312c2af04bd051609981448b1b1634312414583e205120f5c13303d60512336c3f50291172e33685ca97530fcc1654ba7826605120a4c13302910b2e15c82ca974b19ac2e444659232079c49b414d82660532231c465077e118a25dc0a7014a007208cc119022a143413385290bf219ec33742ad852a0ab20efc1df00e6071a25bc4bb078212da58bc0a901a92c065d28b1706222c025d2c30b060a2c22477c2dd05d60b9c477413f825604fa5d1c04102452e865d08ba30042009448c4ba3974221d4015885a9743008c014802d10b9) (q (ReplayFast.packedGroup 6 0xc2c030432387820efc1ed83bd00060c8c17282d714f10c8e035801f000e000c15b812b033205d409f8ba90b7a287c0e681cf064600ec01e82d716262bcc5598205038d0c8e2c98ba5003e001c0028003056e0a5c026804f15ea071c0e481fb05ca2b7416c834f064a0c8c1db837b02ae0bfc55a820516312b761348adc95eb00140018af505fe0dec191834f05b20b945794a1f8b8a16840468049177a1e7a270c3c107b60ef400f8007000613845da8a1f1731160e095801f000e07340e781d517d22bec594820503922b04134816700762b9c2c1813e943f01ac1ed801f09022e5c54389a1121204ac0cc81db12560a6419385c50b860dec2d085f7176e12941a580f30a3a0ea45c9492b83b618a42d185c7011a012c0a044e1943e28844e1888b125613841a782d9140a0d4450b44e1942e138416c82e3140927b621c813f0c8a0612270c481063e285c5d98bb90c8616f42e185930bee0c94251806d09c2278c4f68be583ba071a5dcc1cd03a2071c4f14bb5863e2f9416c834f17662f9c5da891317722e7a5f3c9ad10de2ee605f8be6976b01ac5dc80bf122a2ed44514bb980d62f9c5488be91772190a5f4c1cd039e071c57d4be780d6120419286290b4602340e681d303b6071c5284be597ca262453a8b6b16da23c40cc80bf0bd12f96035835105c6244c48a88a310de2ed6240812b03320c945da829897c70ce419b8a2097c30efc1de82d7001a0bf2012c02b004a21922dfc5cb0b7d03fe09380fe97bf01b424283268cd318243344bdd8c120aaa028c573055500fe0968051007e00025edc199027d0ad61be82b4887710ec31c805297b30f1c22e4583809a160a5ebc04d00c12f565da832497a700940e880729783000c5d54b4180d2073c5a04bbd8b7a171414b85a100ba023a5dac6270b89160e2c185c4975300b40ea80bd16812dfe1fe82c68beb13741a384a28b5b17d42d680c896a30fcc1634b47806a2ea22cbc59700c1192e325847c8293062c0c483bf000a05222cbc5970b812d060468bb100e5124614e82a303650d561b88354891b12442464b3b8a1a14a23e0c0670f812c7e05580d2962f15f42804aeb8afa0eca269c4d304310d5605184bf06a927be46c80bf13dd2ab611780a10982080a075c0eb164e13845cf40eb89ba138c595401d92f604dc1c7805501d6063c1e8801c92b3114c296407d8602182c59d831116fd01e603e80790245208e5bc89a3060a2d2a400c45508a22002410c6f708a21bca399c4550e6510d606e8393163d10ce21983bd0869207e01d8156903b111c0c7481b8106049407e48138a1614a2407c0b506cd0c5e0c083169013003c04a40fb8b4e03ea403c3ff028d191e5d38147000a0efc0c640ff855a03fc2dc860681c70384071801c8c570284066461b8c56186a2cdc45b0b36191a401c2f50f8311b418d448d891a159a0d2c46d03490536019814c8f1715840d7475d81b61434133470b8ade0ab429486330c01143e28782f506fd1c06155864901991b6603382f68ce3021406446418ca611ea31fc95903322b8230bc0a9042d16461fc82c68a9b15bc156447f8a160dfa0cec78b103e06742b488130af21604407882108a210a423c86570c1219ac1548129043608943808b17100d0f8e28683e308d6060432585910bf218fc0d243178a1a14a408c866f0b2206920cec317033a0e9c3ae419d8f16207c2148813033a203c33986050c7611e422a87c0833b204c3e0805f0f8209f4404878b103e204c22a842908f219342ed819d030219c223cc47f0a9a11e218bc8130f16207c214882108a215b423f86550c2e193431983170eba19042948551103a19ee1d283b2862f207c410845107421f0402f83170586206a339c1270cd519c60d888028cd715d415643a7874e0eca333c0a904b5198631d847c8cb711a416782f68ca7182432b465180be11540cf45a78b12169a324c5ad0c0d19061cd881a8c7f0454133463d885211a423e46398bb2162a2c3c5830b0d18de03f8493039118d6001800f0135184e4e78aac8047008c30943e38ada2baa1a5c3e30695182e1858b50852b1b6438541f7852a07da2f4c12b17790ebe0cc8822875710ec2f44299805a2ed2039c12b00e5069614d81a4830704bc0c142038532080a0abc12d02ad05560968154834f0a6c0d341ff853207fa0d1c29b034505060958140828704ac0a141bb826206ea155c29505550aa614a82a8854f0a541534325856e0c92190c2b706410ca615b832886470adc191437f87560dfa18dc3af0635182630586088bbf182c2ef45af8c1616ba08dc639023516e631c85b88c2f18e430b46218c7218822ffc6390c6916b631c85ac800317fc00045c78bfe171a2cdc5ff0b3517b62ff85ec8b0718dc2c145998c6e1662313c6370c4d18ee32986508c3f194c30f45e58ca617922eec6530bb918b6333862c8c23199c30846338ce619c2315c6730c65185633986148bf719cc2fd45db8ce6176a311c67b0c55186633d86188bf319ec2fc45f78c92196a2ddc6490bed165e33085968b1f19ac2c742978cd60a5a2c9c66b0c450eee31e83ba8b1f18ec1dd458b8c820eea2c3c63f0775046e2dd811a8003164c00045838b1e00021d6c58b00010d5e2c38000852f160c0004263852e098a132c29704c9099e14b826686ab0eb41aa4353875a) (ReplayFast.packedGroup 6 0x2f545e9406585da2862024c269039100f61e083bf07b60ef401e804905da2702024c04900ba018e17e8a0c80bb05d40cc813f0b8a1664559404982ea066409f85c10c1e16f409582b70902012403182e500b9018e21b830b0b1e108422c405d890205d40cc813f0b8617dc18f8a0105b22ecc50481c709ba07342514049890205d40cc813f0b7a164c17f837b06420d3c16c82e505da280a01ec3db077a00f42de804902ea2f6a024c2e505ae26ea01ec3bf077a0adc2c98049138e26d4240813100da2f7c192837b069e0bfc16c89bd1376013c01e82968093164c1df83db02ea066409f85c50b3201244f28bdf15660dec17f8a0c80930f6c1df804903a22f1417289de809312040cc8175027e170c2fb85c50b32128c26e89e10b262f7c559837b05fe282201fc3c1077e0f6c15b888d10ea223c42d8199090200fc32185bd0b8a170c5d685930b3217dc25284a30a3a148426f888910fa012443d8bdf06f60bfc1d4888301e6013c1858062809307740e4826104d2012443c403f82560f041ed81cd03a2075c43d887d038e0724102826104d221dc43c8409087218e4024400187820efc1ed83bd003e001c002800300d6055c2408001007e229442e805d0c52164c2ec865900ca07340e988950392098413480491125019624085f51141017615b8325064e0d3c1bd82d905fe226c44e8407009e10dc18586b905a2161a01fc48100d60adc09581db007e21c402e8325064e0d3c1bd82d905fe219c4348407086e0df41dd886d0bee167c2528bb70a3a2efa02ec1db025618a42c685930b8e19640398299094a128c211844f077500fe0ed8481007e18a42c985c70cb201cc21584a2807f00fc240806b064a0d3c16c88f306a2242a01fc1db090201ac32185bd0b8a170c2c985a10bee0c9c5db84a50bea0d2c1bd80f30a3a0ea44834001890201ac1e083bf07b60ef40ea8001007e076c0ba81410b7a17142e185930b4216642fb832700462edc252837b01e603e428e82ff07522e545ba8199156500fe240806b077e0f6c1de805d03a600fc2d086270046121202ec3bd05ca0b5c526403f8cba12042fa803f0b3a164c2df403f8cba120425184db09be00fc252851f0bea01ac15b8bb7011a03d405d84850b1a293c2f58131037206ec21582610b9a0174204803b02aa0eec0d084390322290a02ec5d7040617bc2f985fb0bca099c21c8197009a0eec0c183ad080a01940d3403f890201ac15b885910ae294c0e9805d037206ec097865d094a17d4251856b0a1a136c2df86290b462edc04680f701ea03e405d85290cea19e42f8811b023200fc26f8202825f01ac2d080231511017603585eb0b42189c01185be80030f6c1de8357000205dc0b7805d14be172c51b405d82de05dc240806b07820efc1ed83bd08760b9402e81c9030a08140af8a57034206a416c8be1147a0d3c52c812f032e0eac19286270bad10ee1e083bd038e05840c2c1dd145101760b7817705ca0adc02e85d70c4e0c94193834f06f60b6417f843a80bb0984024805d040a057c0d48a3c80030ef41ed8357090201ac1e083bf056e00040e681d9038e07240c28629064a0c9c1a7837b05b20bfc172843b84c2295c53b8a71040a09a41858a2d14821ae420481970875061613081fb0bb216542c5805d040a297c0248269147901761308a37009209a451240498872065c0c24001877a0f6c1ab848100d60adc02e86590cba197c2c985a1064a2edc046834f017a0b64172804914ae0774000405d877a0f6c1ab848100d60adc2fa84a309be16fc31485a3176e0234024800103ba005a000c8110d6a017400045bf890201ac242c325069e0b641728a7286af01ac15b812b03b605d445b432385ca2d920eac48100d60adc191848506ae05d40a085bd0b8a170c2c985a10bee0c9c0118bb7094a0dec079851d073207521abc3570b7e05dc0b789371262172e102816086af1204035862906ae0c922dfc2b70902121403585a30b2a023405e893717ca07ec10289310b17102440f4485839a076c0ec81c70392250c49b81fb040a09a44988933025a10240b7803b0872264a191c32303a6076c49a4323890201ac15b832302de05d44988935128605840af813103f606a40dc89330bc217b421c86590b16108c2514323890201ac191808d0b3a167c2c985c3064a01cc1abc34f05b20b9449d4323890201ac05f89a3127e2584495814117be17142e1837b0b4217dc5db84a5069603cc28e81d58752267a0abc06b07820f6c1de801f000e000c0ea894510e605d40ab8963090a073c0a085bd0b260c941a782d905ca26320abc06b128a05d45d48971135e055c0ee878682af05d40e681c7039207ec1028269129e2574204803b032a055c2df813e83ab01ac1e083db003e001c15b81d51526245c095817517522cac1918afd118a07340e381c903f608141348ac315d2102401d804d02ae172c1ab48c5952604ac48b88b7943e0502191c175003e2d0405f8b9a83ab01ac1e083bf07b6007c00380050646229c0cc81d50c8616f42e285c10b261684307808f01e603e448888b7119a2f7c1bd82ff075223f428e84370616116a45bc8a7116e077446d8173114e06643ba48b790220c2c17e88fc83ab06640e681cf119a07540e488b704c209a40b489ed118907560e681d5038e081446d4ab3809e))) (q (q (ReplayFast.packedGroup 6 0xb7c5b3429985ba0a623c9cb0d16420b745824759964e25b41888b068e5f15d41554725860a27f2205c57308151c06080890a89b7136c1b7837906ea213226dc4db0e560da439746d9882a0b4a35cc3bd0d711b3e5b08b9305ca241a35cc3bf08e51ad622082fc8b4712fc16785a306391a160f985468d070bac435466984820ddc0fb46638886062a30ec1e713990d4e22984551029031e16780a306ea1b6430e85a90c2218b406382ef067e0d4a330c40d085d197e00882d68193049406482aa8cbb1f4c3e882f50fad19663f387df05ea1fba0fbc08502520e7c0fb80c98c06181c2d485b901910856119819c8163085410980b102bd044e04282c306ea27e2064c113019119162b5849909cd18e637683690ddd18c6509833513f917b62f686f506ea1fca2f6c37906e61bb22e2c5ed0b8918be1b2836101660b5a314c2bf05760d82313c6210cb51896054825101a9187e0e98a4e8c37186c1b683690fe5186e3f683730ff117d653a82df14d517b625f86230cc613aa276c42508561dea274c4ed0a9613a22f5c4990a4d16be1b385af06c1037e06f861b0695177e24c849b0dfd167e02f859e8bb3081455545a78b4e03122e6c1bd1551121605a8218884309a414c82e5007d021e21080870e85108604180850f7509a613484850b9a2a4201fc03f084117360e981db14a1172e1bc8375109d16be05783308987028416784c3063a18bc318861f0b5e196c08880cc8b8f27e450182dd142d17161bc80a30b8903ee04180fa8b8b0b3c25f831c890b09a44e142998532121207dc12501f603222dfc3a30719168e08b82f6881325d420445a185d60b94531459f8106033a2cac06f016d1636260822f09d501ee03d81228b170dbc3fc4587960225bc4b2830312d115062a088e68b07244c47c830b10dd150647d830510e103a607780e90661148605a82168a3f26ac43882e51315143e4898b5305be2daa283cb9713420c445a4410f85ea23da086c0790661040e080890b11e60b6c473410182022ccc1718b4a82030b7c1748b64807f04ec01f888f039e2332067c101021a040a065c0cf021e032a089c11301f913ee13c818e89c31e641148790808301040b044dd8dc21e64113879089b70db41b98724894b2c9c46c82eb1611128e0948700890b29e44dd81d3149911665368943060a29f2227c83f08a6210a21fc5df0cad10f60778276887701140af43fd80820ff2211c45308aa1e9a210c03f114d102e155866909d5102648488ef11c5101e47a891505ba23a2202c0ef01ce0a421ffc9b103a6289a1fec20b02c10fee1fd83fd11320b6c44d43fd85c60ba453143fb914229a416f8a7287730ee43b943bb84da063a1dcc2cf0eed0ede3e184510f710eb6167831c87570b941758b32874f137c5cd4087810e1d321c5c2f50ef10df61be8a65061624e21bec311060624f21bdc77b0f46115c3d94357801a06321a7c56d12b10b4620682d082ab0fdc0aa434b80ce200a06fc0df0a1d0a6e14d85068307065c0c1403182de162a012c03100490396146829301ca09da0c1c04d0872060a194c06f01350c9e26a880e864b103420785668643010c16a431f823a042a168c43d07de0f6215bc41505ad0ad62b280b302450a6614c81d1039e281a14cc9df03b62bca134c26915f6076c4f1426983a2073c5104267966a0744576420585d60b7c5574203882e0584053812283db04a406441d58d061a141ec41cb8396075440680830e25075604480850df5072e3678759010e1d820ddc4530ada11ea0dcc581076506962bb84fc8323120c0dc418587fe07b40a3415787fe07cc0a3405d83d2189201ec37d007a0172095c12b053219141d541558a82117a0a6c109013505160198144827f0abc0f38292826309a4145412f83d2151a08dc0670349046607a82aa81ef15d415440f58cc2181205dc3fb011b07c40a6406d8af20e9a032c0690906074c04684fb0375018e03c8bcc80bb013c18482b480a7064c461403f807e07440e98874807f21ec0ed8894807b0ee4193403b80020b1a01bc511071500d621f8460800300dc01a801f000a0ff41fc83f3000200f419c8341121a001400f803d00760c7c1a087928077001400f803d06720d045458005003e00f401d834106722e6a01dc005003e00f419c834100760f6c01f8175003e066409f85c50b322acc5bd4049820e048a01fc2e506820ce45f08b66807701ac1e083bf07b60ef415b8b9f152226b448a81990b06000c02486430b7a164c5d2812b00d6007c00282b7007e2b0401d8297009a013c5738b8305fe0dec02981a102aa0edc205832916da0d3c16c4053800a063201fc003007d01260b38ac1007f057c0d081a9075e2b9a01ec03d17c6285a01ec03d111e0cdc443403d877e0f6c01e803f00c60efc17e8337141100fe01f8a23066e286201fc05d138e0cdc4e0403d925e0cdc494400187820efc1ed83bd003e001c0028003056e0c7c2708001007e00f44968919125e04ac24080490b7a2eb45d2859300ca02ec49384370b1e101c49282d9069e01b448f80f5123a014c5d98261039503d61e0800704d22ecc0e540bb85fe0dec19082e5069e0b64492406582ea065448e818d034206a448d840900760552024c17507820f6c5e9813f00e6247c0ca81cd0092247201ec03d00c901b60ba848100da) (ReplayFast.packedGroup 6 0x8442b88d680eb19ac000868507460a240f280610ff20a140f084010ac221640d9821308de0be414080f103e2102414a85870f3e0dcc3d24061881a008e1fa842e8003008c2cd843300ea008c142846705121fe4000876f0ef61df439a842501e9000601187f9050a19ac49988590ac2044c23284e100020b1c42682eb14ba06545654001851215742ac83c10966100c2a3828117560e8c03080f100021de2089c023050a19ac499805302260b1c48d82ed05d22d4a089c55d0ab20f0425984030a8e2eac1d180610002246c1768b8c80eb008c21988591121008e335851d0ac204bc1c58075095e094c12a8289050207740f38113074621640d98933034211bc238802305f203c4430842f07820fcc2d783fb04920cb631c836f06ea1fb2124c8f70096059c37689cb1579008e26c821b00461702089c66b00ea12bc0f3828904aa094c26c838b025e14740e684670ac2092420f840d085e0f041f983a3056a16bc1fd893302260cac196876f01ea1cd2196c199089a11541f3424980ea12bc2b081a480eb0a14219838b0cd604bc0e68561049221640d9893303420e8c205863f065a0b1c5d583c1000201d42d788150c3629fa196c32d07f518fe454892b109d102e232863f1126213a196c5610eb10926219838b0cd604bc2b0893305120e8c3e9832d04921dcc1638bab0782000403a85af102a1de43b7877b0efa1db439a861b084a102a3bcc4650b820bb41718b5c8ee71f1c3b8877b0efa1dd43bc87730586109417a8b3c8f8f11942e082ed05d22b540ca8a6a865b097414080f1064e17cc26d832d058e2eac2e0800107722d6a1c5c2850cd604bc28e81cd0ac20e2c26c84af04aa07740f387c70fe6103442c8933085e24741e083f3123e0e8c15a88150b5e01fc43bc6ed06de1fb23e3c66b07160a04144812f0ac206cc4998471074603c4430842f07e60f0408085af00a60ee4479438b8cd610cc3f98859036624cc238812f0fa60e8c3e3805311f61dc41c587728f8f10cc09787c7058e2eac1e08001056a20545c682e516bd1f1e2b081010eb321dc36c40f1856e003407845d78fa208943e3459990de05b442f41838dba1e54113878e804323bc01089430306065c2eb859917ae0c443ac816f1535250e54a816f159523be4a4816f12d9032604280c889c31384477861712861154114c76f0efa08a43b649438f4a1e54114878e91df24f422a88ee927b1dbc36a82410ef924d60bb816b157d24ce0d581b2914b24d452f8933114924d649a893302ca22d249ac8d902ce2a82499c17102d628da498ca5f12de064c566463f833218fa497c909116205a445048a992220ebc454492b82ce05d41d7894a9127065c48347f38cd6216446240238046119644987f2804707342328197033228ec4d98023148d11960e6863f08ca251401189348c7f059c31f45c18b82290c0cb893e923f014c495891f138a294c549802380d2120c011492b929a059c4a1491f82ce064c54c491d92162aec0b38a889127065c0cc889292372b844d18193151123164628abf151e059c48948c5918a22940b488b4918b05d4462466b8ab215141d946538ca619aa3d8c653054d13863d8879909c2090430b86e09233012c066486790ce0b74437480f85d60b7c5b646538ca6203a47bc8a110d622fc0c988f680470d1c0118aa70941245e4a081671295244642f816910dd241e4a0816f1261241619a8a84920717a448048fd87d22a4247bc8a1117e243447b812b110d23be36e87a504821e52466ca7b02de28ba462ca3702de2a3a459c23f045a1f1243bc1e7163e21da448c8cd1166228c448816d112d22ce462817302ca22ca462c8c511ad2336466817702d605c451a48cd919a28a40b78a5c919b05d40b38a9e918b05a445540f18aca003c02180f0911f231443f8885067a223a462c8c5069a0cfc48248c591d20d0447048c3867e2a1245bca6b145605bc44c48a9918205a4454489594ce26e41a08a6e91130db41b986c091070fbc217487b91aa296c0b38a9c89c313843d841f183ca07c406b487784ba077424241138f461b843d681130e7521b654e8b2102de2352430c4af03490ad616982b7103e01d41c282b490b306b414281b290af10ac2148844909f213c0b781751449213e5228167152d1fce430819510b918fe0ca89468c1f064c572405390e2014c45245c1832a18fa2cdc5590ac21fca240c9c1017a296a22dc3350686241203fc07f16962d5c19b8b4480ff01fc19a8343172101fe5cd833d170d01d615b881f001e0cc2030c07500fe01821f3c3e7004a116a1f3c59b07ca0f9c22dc84f10b90f9e1f385c30b8217dc307845b032a25744ab8481093d213e49c82df1275166e438898b05be25fa21cc03b12050f9e1f3814080c3150c0fc404d8872065c026859b00c10f961f285c8909b2b1c0ca8a548d0b15742ac8684825f15742ac812e81eb15d407a86728817049c205432d8aca01e603c832c9087109423e481f8ac2105431786d8902b1594086480f8aea11ea30ac6150c99200e16f89888ff315642b084af09fd1fce25785008faf15d423b86530cd503c607881228fa715641d987c387460c02305c2df12f1016e08e805b09750c0622082f880fb0c0403e860b06260c3c59f45f389b61022260c5e50be501fe03f833088171304114840a8f67)) (q (ReplayFast.packedGroup 6 0xc0c188899080370f0c15c83cb057610bc204400b8036002c0a644cf8ab61554280433f94360cfc5c4436381560d8a01bc3a3006d1306106816086c70aec15f8362897f241c0ba8916895b114c59d4037857a0afc01b44a9899218a2058c4cb042627dc0584459968616445c5437d86fa1162242c24b0b9911de29c85330acd0936126870283ff1de40ff443f84761e02218ca1b138207444f0440589120cc21f1c5610ab214121e7c4a9095a0f621d3ca8709be2a2a1afc3a7172d0d3e2bf8858862f0a8c02b812285f72c0c19b8b0a85a30b4450c834314450b461a2834d17350b264218999067a269214bc41909920b62148c11b0e25099601d8baa84c713241b2425189aa12120ffc84f14dd070e24583308383015c17d41b5870e151a0d1c4cb04a1064625f836d0bcd054e113862a825b1784096848300d2163c14b8153032103fe02f80fe83370d7c16c41818ae2180c30286650c761b64275417f899e085c10c81c104bd05e62a7826482371bb40d8811b0df2060438781790e5609f413c872d0dfe12dc2ef82af0e5a05e439587290dbe114c213823916562ca42cd843082f3046c0bc81b10df21bb40c082790e1d05e60d881790e5a1bb408d86f90302224a0bcc6ed0e520abc36f84530ada1bfc09e83e30da617ec28e811b02fe0a440d886f902f21c1c10f8151033614a4409854f0a121c9c2028277036a07fc2f785db0ca21c620cdc46b0cee18ec0dd41798afe06c437c846b0a3a0f8c14886df08a615b42fd8099023605fc0bc86770c7610a423b41798996114c2b686df0dfe04f428e867f0d020d3c2948813092a142439384ff080a0b2404e827703860b444e281d90b19046e0bc811b0e5a17ec0d886f90dda098c2bf824f09961b7c394856d08d6114c18b870f04f21bfc09e81a30336107c2ee84ff0cee12541a742638dda046c39685fb07c61b4c395856b04c609e4387875d0bf219bc59d84530e51098e08d872d0e5615ac37681b10df21bfc39486df08d6114c09e84270345046e0d881790af61b7c37683e3087e0a1412784cb01321bfc09e872904fa046c1e78263013a055c27f43cf8312062c00983ce84c726cc51e87b303b214c4523411b87c61b4c13e870f01b61b7c37686ff027a132c12786f90af6198c26085e3081a02c40da82630bfa179408d87228bc713fc0ab8a44898310a436f443f8e561ca436f84270ae21be423586ed050a1bfc09e81a308aa1c620d1c19b087e11da0bcc7290bc61cb43768707050a1bfc36f821f027a22a42608553085221840a881a30ba205e2454c2850dfe06dc449c27d0e1d13062f1872d0dbe1c1c14286ff043e1304430c1b10df1130623581510982068a2f1c5e30dd917ee1f188610da5178e394845307c61b4c38386df03621be40a8846b0346178c2ed85fb03361d7409e870f04f21bfa430c3a10e310f8e1f1872886af05740ad83c706ad0f8e143872d04f61bb438781b107c61be2086c48b0219130626081fe848f091c2524859849e215e2658504879f0f1c1e781c901612146213817a83db04a40f645958b2a048a427c13b0ef22bc40e789fe87bf0f7c47e484d90ae1e9421287a290870cd41a1899c903b2c1458d833f13d5205622a845710a1200640087fd08ae21523fcc7f9165d10b61e683c5085919b61e883c308b9183e09b860e84230c9c21d84a4837f06fc108438b87162b5c536819312fd18c63188a1916960cfc5c346318c620d1419c8b44806700cc33647f996ce0cf45ad47f389920d823f6c2a308e2159a3e9c41105a5139621284e4896b0f141eb84b48f8f095406b44cd8012006404b440f881e13341ec47c1899213f20d3c067034d1ece15084cb0acd163609e845314bd10761bc858c808b011420e41639746058a3bcc77903b607444ee45f595a22b5417288ba8b431ecc2d085f4883b107416b47b39146226416e889a8f1709bc40e47799372074c525448f9196232416d88c68917123c24585668ee7079404e475988260582316c51304ed16262c48601054d185e26384c507b1139e12a843286ab132c05a84a506ca0864125863684a3094430b41ed814612fc2b982ab0c0616a4316866503da0d541a084e68a97152c15546d98aa611f20d2c4a90349067e09e819e8d0b13241b3465f878e0f3c32f466b877a0f0431785af0cbf0cc400782d68c930b4c36c86418832159a31fcbc9021518e65a687b31219022e1b6808a8c1f04d40d745a38f160862290c5711085069e23687c10a42069a045c4690ae2109423e864f0caa18b42d1402d805a05045d8808a8b4718842d145e7884a13aa2e0c3cd0cbd16fe1b486c48b370ef45ec4547888a0be2290c6210bcd11d62ba864105510dfe208842e86370bd4234856d08a20e5428584750caa17fc310837f022b045418d44e1885211e21f2c44b07c912ce28885be894b1354290443b883a10ea239c23d0fa1113611e823f0e55100e0cc8a3c87cf10341f9842e87170e2c0cc8197147d0e2e4a98195127109260bd85d30c0507c6547860f135504be20684728227184c4e78345066a285207ac0cd0c920a9a078c0f11186271a078c33d069a26fa03ac5c11235018620588c4804315d40948bdd0cad00062b0866b0002100434281e503c20a1403087f9074601d442c81b31266084c0d0846f05f207c414a84a50b0e) (ReplayFast.packedGroup 6 0xf3e24088a0879b15ac2f54095824e162404a43c5840a0b5a1e1c57d0f8100ae321802b0b2d0e661e483c1085d0dc60018808807b2ebc2c9803c86931094214873c856b12c425581a4850f1324280424d88a21ec209ac1350d1d088e1f884b8840b010c09140e381c6042a02cc05908920632100c46908aa194a0fcc56d08a2204a0ecc4150c81002e00583ce83af002c20740e38016038a0dfc00b0c2d016e005805a80e3002c03841b7801612ea0d2c00b07b1006e1ca846908a215b4285801b0cf2148a0d1c10915d5066e1858311154906461e28190826b00240d0817b02660f1409a83cd085e22420c8c3cd085d05ee15781b281eb04a407a411f823e159a0aac571032104f60fa89cc826f10640cd411587da0f7a07ec0a701a902b605681be81f713140d240dd882a0ad2063c46d018d036e1b785c4819f0dbc2614095824e10d2044c151053617440bd408382d628ca030c0ab0d09014e316828a802b10a408c4009810600240304011897e244442e400987a6005417e860f07a60f14230801102660f3409b8009056e0b2c217814d01121a3c34a838b08aa0ba4029408982660df409a8137118a102c34f84290b06059c102406182660f141e98135079a04dc23086990d2610bc030408383661a5c348813d0cfa020c35180cf01121a94099813704560abc08a86a10a62020c351813d0cfa08ac04a82830d160a1435980a101121a9409a81f50d5202141cf89c902ce037204ac2830d1604f433e80cf026629840fa80fd136d020e157813d0cfa04e409a82510d56028c04486a5003204cc09b80090a12084c35884bd06e205543598287050a1a2c04a86a10d2e036c041823b136e03ec0c989d482ab1ac406780890d4a14342b586af02aa05e434b4155827a19f41b880cf0cea1994272413d827204d409e824d0d4504f609e86a1050a1acc0aa82570d2e04cc1e283d3026a1a44357845f08a622920bcc56d08a6149209ec15504ae022409e86a482ab0abc34886b1019e04cc1e98137045a1abc216842714ba2b2c5948155164e065434b4115836e045207ec0850d51033e15780fd0d42033c359849b0d6202243528139026a1424351813d836e1a5c3488115827204cc10f813d1491033e06782870d1503f606782830d15033e06786b301fa0a1435040fd822a19f407e86b101e6006400481cd0476020c04a82af027204cc4ed81d1136d045607e86b1019e1acc04486a5027204cc09a82850d420abc38186a30d2e088c0db8a49027a1a4207ec0cf0d6604e409982850d4203f40ed81d30106076452482570cf903f606786b3050a1a8407980890d4a04e400c8133026a002404d80fd04ae068c35181b7136a075c4ed40fd8d5200240798019092a033c359828501361a8404486a501b604e409983c50cfa045409280fd06920b2c0ff41158b6217e42da85f10d42022435280db01e60064004867d012a07e410d824f0d4602840db81790401033e0798115019e0e6435441f9827204cc09a850903f21a8c3508221036e020c4ed4399892a04e4099849d099a1a8412981f8819f045404486a5092a04e409982570d520e7c24e86a103f21a5c04080cf0b7219e435781fd8ada12b2067c0cf00be1a9a08ac6b109321aa206ec1250b4e1e32044c2790d4209ec34583c30d5a037400c800904fa1acc34b83990a16022433e80951036020c2dc86790d661a841eb813902660f1409b86a90972127408a89c7032a14aa044c27d0d661a8413d868b07ae00641e280090d5212e404d8089093a0abc09c89e5026a274438186a303fa27c21e1c0ef078512a61e283d7096a095425c447f88de06ba23ec47f08fa0cd419c89e688ff005c165881c88fb2c6c4f483451605119629685490a550eb616786190c460bdc2a983ac88bb11a408c445982de05d4519444b835206ca19fc5610ab213f2089c9cf0c26044c19f43d586d205321e8c45913360c2c5b843cb82de28c21e1c139026e146413b41198aea046201bc021006d0d8e214804b11150a660ff829904d10d460a888aa840b176410282e515450bee0888626857f119402942bd85d62b62017c60d005d0aee06e839701fd0ae6094872e819315cc12080c8822b26cc4e981d113b1024611b82430339006e31085ff05ea045423f400b803602440058aeb0572222436442b986da16fa0eac2fb06860cd458e40378aea11f2005c00b006e0da435d4037801600dc22581d4806f002c15c80370cda075201bc0370b360bd41b486be8573002c1e183d10b1e151422e41d585720aec1e581d5057a0c2c1b1835112e50af615c82bb057a0afc29c41d586220c0c0ea43cb8576163c1e5830505b6262a1e5c2b905760afc5a2835116650d8e15c82bb057e261416d897683ab0aec15e82bf13060d444c7400b801602461b184a901221b141bc868081230dd41b184a906e61a1a005c6c100161a3403686cb0d7a0f541e183d105720f2c15f86c70cda1144318807f09d602441ba81d480171af436082c30016017c34e400b85720afc2c6897700160ce4491459b86d21b0a2c7c2bb057a0afc5b9835116b1163615c82bf0af7210c4bb8337130114e659b8351165914c65308acf032625c2294c56f0551149e285856f0a4d0b261648978801707d400545098996084a0a6c823029a2ce4185897889d70f541e184b8829b)))) (q (q (ReplayFast.packedGroup 6 0xdf40b281710336217a10fc0330eb2020a10bc7c9043e1eea0f9c57f03e61402041c08310f505de25282d30642106410b416d82ee05b4253416b90da05ac2a988b0874f0e9c0cc84de82db26840cb8ade82d705b40b589088aa705dc0b58ab88a6f23545dd8b20882b248420a80bd032e275a253cb9702ee242a230c90b10d6065c45f41738aa611840b9853689270784554418b894e16640bb816b12950626249811a82bf06a40d982790316057c0c44357835208441ab43d387760d7c0cc83d289a31344201435783520d5a168c93505a2239a2cec731045a1c222cdc16b05c60ba4551459782ca05c40cc885e8ac70d0c1a289f08a8f1c742298720894f25b4431816f129112860d781b286bf0d7c4f743b5894e0ed4250453782e22422297c8b9032e27ba041c5470105134629b82be890f121c29782228847158c17482db11a1105e59382ed11b10d3e4488bcb0afe0d3c0d8841687e7114c23c415b8422056c21d815d016613420e4c89703920dfe1bf82ed05d229742008b0686ff225c46b840105ce233a0e4c2e905c6295452b83f306fd020e04188a080ef01dc0e4406b88460dea034c06900d62bda2c9c5e50b5501ee03d82d881e303c444a4337866e0d1c4df43398b262e3c19c8a208b270cdc1a38a108b1f29fc4e08341151516365378a69066e299a03dc51b03b101de03b807a88ef11dc23144b188b212c22c5c57d10ad155612f82590afa152626584fc876f0edc2a444b187721df42768b62895b15543c94497892e162c37a449786da0de43774445895a12c4185831113e908c61188444842b085417c44458dfa08f4405443f8b1212e217fc21505fd08c611b82310e21085622084448123024424b843f0482085221fc43f0f35162629781828ae71ecc26245558aaa2c1c16d8b0e8aab0b841738afe876f10ac1db88388a930edc3cc4541878e0fa2254c57d09f911de00084768927090c115882888e71ba4239877087af0f5c2a443c7878e0efc21743d78ae61f1411586e684ef157400082768307156c2aa84fc827304e40c1434986921d9c215873a876f10a4212879a86a70d4c1db41f9872a07e21a6c5750c7903261bb80c8847f08fc49e42c593ae0d345714139858a04e20afc3c7001a057a181c7af0f2e090436f40e9892603a431b423b847620d214cc23504661caa112c48b06c904e638882250e090406080854080570c2c0154133826621a4181887082670c4418288fa80330f5c09c8019026612a45e6811305321ada2c1c045082212941694573847a089437243df824a0f7a22cc92f08b22ae40b38a8680a7014c149456b91661f6c11287cc8ac71754467455394b62c840ba88d483db1dbc3be86d5048207b211fc23f0fb608f437a423f847e090c37341ed8ede1df436a877703da1dd22a4c76f0daa089c3b6454782e20594458441782ba124420b44e983b213aa19dc6e700961dba11cc5b309d100a619d8028812302442a3823104721c522a3c19d048608fc37d4195832a06644ad453d919a227221ec293051e077421e4539961225940cb8ac6879f0eec1e7835e8a6f05dc0b881f10a6325040cb8a448a5b079412d452b95922c8c0cb896a897f0b8c04744b584a201141934497892e1b5a1e7c199079d125e36d82350dc51186543817711410c8e4858323172d100e4988461032e100a230c937032a2542013c027164508662d083ab03320baa0dec0b509aa06f410c40b7899202da133c2e905c6099a0ffc1cf03fe0ba401f43ed814216b455643bb897e12d2046c77301190a7602a83ba811b0fd404680d682c70a7424b8bc302c509de1498277051d0fa61f7846087cb0fa41f683e515251496089811a82c7104c0b1452390d6182c4c345198ac21564280450f882213421b3c56302420d9a285cb0911b20b7c588427783ba09da284c4470a1110f628c843c88bf003422f450984de062a27bc48b1799137e4d084df134913ae10282d889872e8c0ad407d8a6e14442a3807c897714dc25d42eb8986219c175880289d3041c03e44e5867e0f8c15a8258899b15dc3d94427974e051c0018426898b105c0b044c392e625f41728864886308342b341cf8862073c30f8a8a898326344c082df10e50d7e20a888d0182242a075c0eb06bd12fe490885b018221aa25ec48b00c512ee29e8566896b248443144b18e4a282a256c923125a0c0c49344ab88ae1cca16bc1d905ad06de0db89fb11160b7c50241b7836e0bac16e8880836f21fc17289f2830f068400482a3030e09b40db8122893315dc0d0800909e21fb40054445888a159a240c4f109ee159a236c8a1150e0bac534445f802602da224c26d051504de431896505be259a021c043026d0eae28783ab11ce0b7447942bd8bea112415e88bc88930b7416f88c0886b244c17088f2885b26843418978884f0ef40b0441b8836130220ac0c3017a286213ac55b0aaa13fa0c9c4c90c5d03e624681c6811f1054047898b03262b6a047c1950332255201ec275031d00a603580f9005200f42ce808e8057013c01541cf8862076c0e78af8882b24ec53b819714810a8615080a902450eb61d6864a870b15e41d183b286b30d641c18385056d103e59280d2856f159c10282b6880b0e1420243df86ee19c21ecc427048613a21e7c3cf07a70f4c06180bf136d0f4e44b80c110e9) (q (ReplayFast.packedGroup 6 0x3400e8491002e16145e180d7054200cc010857d0a060f8c5e5814b0406009425040218066005c5e182a1003a00842b582288043005c06a8585001a0082019c01717860a8406a80d70b0a1244006801d028a00cc0d884c3064201c644884b10efa0db43bb403381ae05142c08bc30542161400e8bcb040613a444887770eea0da420440178922003400e8017006615f42c58bcb0a0a0f5c2648649095900ce0068017003a00ca037c5ed0a6d00ce2f6823f0a6d005e248800d003a16040dc81b1002e140c5e5850502ae150c264834f0efe19243bd877108a20eaa00bc00d003a005c36a87710efa13b41bc8506802f003400e80170bda05aa013c4ed0efa10a43fe40259122173c0374021864212b200bc01d0876056c24b8408801b2d44219857d003a124420f8017078e066c1d9800d004200942c28bc301ae0a8407e84a700661d64081802700df1ddc3ba83d50ee1009e0b885d6804b0f5c2398583029a0c9c19640218b0e1dc43e887e30fba00841a684690b0a195408c82fb0fc100362be84910b9e0bf417c84a1001a0e1c2b940218ee21f443f186e90fba00841a64017886615f40cd84910372009c06b80c3099e03540538573073216145e78bc3094e02341508017003a009414283fb00de0ee43bb811b0ee901be00e8101042d009621981b1078e007409a8491033606e401380d701862c5c0df83db0afa133c06a80a70ae601bc08483990b0a2f3c5e184a7011a0a8405c8017054a13641d4838f05e60bf4002809b039a0fec01281430b8616ec122810102ca1f9c0d387b480b31dec02c877e804f005c2198399078e15f400e8135092206c40388b17099e131c26484cb037e1924031815d004e0fd4196808307721fe2038c01d086606c40cd83c7037215f409a849109de0fc40ab854309ea03ac0388383070e104c20887f3065a020c284405988a21dc200bc43303360e641e381b9003a04d424881b1002e161406b808d02c61f4c5e780c3162e04c40df401788660e641e3801d026a124409b8b17099206fc031801700b221da09bc01d086606e40cd8491027a055c2a184f501d600e41c1838708fa161c3ef413180b2005c211877482370da43fc41018226087c2cd816508b622b202cc1d5002d009e376877504561f2200ec01d00b215f401380938a060ecc29f8462804f150400ec059003a140c5bf8059003a140c0ab80590afa007428284c9098e0b4c10c401d96a2009c5e182a101aa029c3ac857f0b0a129c06b803300b22bac26c819103360f1c1cc8bcf0212030c58b81bf07b600742808131012614741fd84df0206165c01281990b32154c2608137043a05042e185f7093e0ed4241884312bd007602c802701ae15fc57581090b0a0f1c5e184a700660074049827d0652001408d4093804e035c5e182a101aa029c3ac857f0b0a129c01981490205007602c802701ae15fc575819b0186133c084858507322f3c5e180d5014e129c0198093050a09e41d4801d097d030e0fa848709e9009e5a8849100b215f406181b3034200240cd83c707320ecc09d8b17037e0fd424880590afa2c5c26484cf0c92132c0138139097e112c2e7810108aa05c426e4027892201642be8b170992133c32484cb0766009c201844b053a173c091858708be063c285814905020d744e6811307a61c620a4c41900d504ee1f884f50a8610bc20981af04de146c1d2828e818701640c883c7018602741fa81bf03e5030e1cc83c70372124402c813b162e13242658149018604240b68075857e0e2c174807482db0a74091859508be13ec1b84149962e132c2648403053a048c22f81b1031904ee02c819b092213bc1f8842f082212fc0d882b08237063c25f40eb87320fc427a8223085e09e428d40c380c60f3c2924059815a016406b8b2500b2161406a80a705aa10cc06b8145043103060c3828c80b30164056cbc7076615e42314091978e06e202cc43300b2100405680c1012214ac14a85b1081102460608059027610cc26d837f0122124c14a40c1815a01640a28157080210cc060852b08c2105406186e301d61b7c2168197058a2b4a061c16d08c103062d684db00b210040ab8145015a030c21981b102b608440c58189018216740a4845505a1030e29c8563023614bc1dd40c186be0304061819710f1052638f822d0e0902b602c814502ae1004219849102ee05240d981a9035614dc0b58091052a0c0c0f080ad094a044c109855709ed05de02c813b086605242258176829301640d8814904f2191a0bbc4db094a0a541bf40598866016426882bf080601d406186e309c607c436e84550dc1016621981c9004e0d5c02c844b052a05dc2044059886607241ab81b9074e05340d88058874f05cc01386dd0f4a0f3c09e83a686af05cc0138b2516fe0f3c1d386e2839310cc1ab85ad0896136c2528295082e07240cc85b486af10cc448835709b516b62d683750b7116b62d6811a8b730dcc37145b592da0bb4431435d86ba018a2d8c04502ed16b61bc87ae8b570bb446e45a7830e0a2a1d3c027074e03aa25fc075097e0afa2ccc76f0f321e543cb845500fd165e29181990e0115fe09080d48aa71e4422a878e8a1305343b842b1856214242b345018336128226fc4191149129e20884ea88330fec2cb8199026d066e28c83f10cc104c60f1813082e3) (ReplayFast.packedGroup 6 0x2682034c019084a0de40b886f1072a1bda021c3b10092041c1d28043011d016e0b6842501ee19745bb405588ae115441d87690576214a01dc03900820de4400884708a6211201cc0390075010600c84ab0032151a015c99914fe00ac5b7403f9182228c47c888b0256245201dc435064500e619182ed05c62daa014c51f138a29f40148a82805b053400fc11b017e111200cc491003210cc00f802d0346035a016c01f003210cc312839909ce13e4049802d0c7e2d445e3805480330064006801f005b0344082401981a6029c01f87c7003e18fc58f80d70c4a01b41d2816100f20c8400c84010b220b1c5bf8bab04ca0f6c1e08093005a00ec2108339171a0d4c40c402d803e03cc05c8459039e00b43c34019963e034c190801f0c7e0e9403c803f0afa01b406b82570f8e006402084f102ae085401c805b018205ea020cb1f01a60c8400f80a501ae095c3e3863f0c4a060c19f811301f22f1c07285cf00e2040c20481010cb20c2c227403f803e034c06b82af015218fc5e48b1f00d2073413f81e503d22f1c0d981a1007e0b1c5d583bd077e00142758041031e05cc22c88c50816186a01fc01f0c7e034c06b806905120ec45e381e504fe029c58f83a500f600fa034c0d301ae0abc333402d941e163c034802c811f0f1428d82b680c7205446240618272030c2c6401f8922007a01fc4090432186a00fc00d003e2d4401f405782662a1a01fc2af003e103c05582c70782018c08e83bd09d60ff42c88b2504ca2dfc200821b017200fc12a805700c2004446281990289018600f840116fe2c9420780ab058e0f04031811d077a13ac01f82550152135c1df8bab000a0bf40d9859104ca0b0404581a902b606ac3c58567076215e404d83d080af009c0cd814a807f0b1c1df8bab000a0bf420783bd07fa02a408e83c10b222c945bf80b90126096c0c1838f00ae01840088459118a00fc0cc8115026d018621087810f061cdc3c281490f11015e0c8816308b1014e0a0816b0d9d013613b84a0807f00fc134817502de0ffc048401f80a610cc27380eb07320f1c31284f9013a024c2a0805501a218d419481231352007c02b806107f6069c224813f011e147402680fd03721eea026c1030a46053431c804d0f7207445624055813a2c7c5e481ff094e018c08181130f76206422a881080a70abc02980d10246051c02a41b986d21ef20b0c57d02c2106c26283bd079210fc2544139827216320cdc02703720dcc3ea87f10e9a066c3f341b98fb61ff43aa87eb0337049c22e405581a2079c09181b304b611240cd405380aa034c5e480390152014c58f80d306420154204861b015a08620dbc5790765051e31282550c6a06cc1458293089209c42bb84c508fe128424c833e80cb0ba417388a280a71f1c149805301f6024a02ac1eb01a602a45e48b1f017214b43e38807174e051c213833f000a007c1de83bf07821284275818f0126018c1308113081206dc02a8065091e0bb41748aee826700ac5bb40fd87f6099c07e411b8266046a045c7a50f461e84045879c83531eac3d787ad01161ea20cdc293051615e4138819a834f0f942e4419b84d606342d14197921e2da41728b9c832b1ae4330405780ae0bf20c8c4210ed505ce0b9815b81720b1c1e080630302056a0c6c1ad086105ce17585a1057a0ebc1d540fd891e0fec07e817303a20b6c31c408f857e0e2c16f808e83171dfc228877a83130e240e0418791320bb4535415982b225f44d5830d134d05660ac8b53061e2e720acc31306222d3a023c15909a6011a0c0c165057e0b9404740538366169c029404785a6011a0b9c173113505de279843282e305c44d341739192074447a4171951a2e740158b7c82d70c4c1848b7882b705ac1dc815a82db10940c0416b89da1df20b2c1f102ca14c20b4c42b100105960ca81f082c700ec0ad82e3122a222c48188a280770b84176803b11d905763f087e50fc6022c3ee415b96da2d7450285e914e9052e5c28b99142e17a45434149824e080208dc8e711be0c2c43240f9823603e20a2ca810796227a0a1c039063e011c0714141934221ac0ba893e80570664015408d8afa023209dc469075904b60e9812c80fb14d403e41398686241209bc75b0f762064408880d102e15d415d413591b6233c19e88d2826300ec480889f02d222ba08ac337012102ee05d811514de0f74535411b853e0712080c10105da0ba459e410191d623e416e88de81fb23a40e888c681d7095c21940d58656044a03bc207041201dc08f812280b7016c06940c394fe0cf45454077824609cc03b40bd83020ae205dc11507d60f845aa409b81360e7c1ce87a681371cfc1cd87388127077c0e380a501a502464538a9102de28e202ac407101e2cd41728b54807b015401e408d89921412041c72b052208d437f4071885a01c443782e710c901c617482ed12f901be14b850480670dd41b9871e804b1b3411387448043143c0d281d70449007646d887d0682234a00bc48b0655003600680170afa150404940178866003400e84910b22005c2c28bc301ae035415080bb08c615e41d983210a66080c0384017801a024400e823f086601ba006c017001a00845bf85028043005c006801d164a035c010877d0daa0de42768b21121202f450b4021802e2c9406b8401001a00742f68172802f))) (q (q (ReplayFast.packedGroup 6 0x118c0218577178e0eca021c4630922010c000803b00320fe41f783bd04ba00641c28579021a2ecc16985f280870034157801900860fdc1f7800d04be09640c1833f099a0a4a021c463007600641fb83ef051214ec00680430a92097a021c01904b100ee157800c80731ecc05b402186c20d9c01b85668037006c2f6857d065a0ecc0108565007e00e4342826306b2037401d83a8807f2dfc5a883c2807313242be83b30aca157408e82b706c202bc01c83a9066200ee1cc80fa80730e141c084630063040c08d82e305d22cb4185897280430cb42f6857d0766132401081210ace00dc0188360806f0e0c08640318166048408e857d06b60f144d4806f006e0ef41e4803080430cb42f6801b0afa0ecc24886850b82098c1ac8021075100de1318193024210442c481d880431324335835b0cbe1244264856700421622018c3c303d212e200ec4910acd006e2f6857d065a01b4575867b072200741ba80310abe15742be867b00da132400d851b021a18ba00dc4c90afa19ec33587e70fde01b43fa869b0a2a145c2d781a508220f0c24a801b0fe100c61ba87ef0fea15f426487e70062159c151829f0f6a037c3e740318cb21f9c3f784670fe20c6c1738030803b17b42be867b15d601b419684c90dda1bdc161801d0de20e4437582f50922159c23380310de5007637682c30bda15f433d86f100da1bdc575832d09921bac33581b505ea0b1c00e88de805704f4318401d85da0c6c379400b801600643664015847a0aaa005c0150e921d3401b800b01722dfc16182850e6a021c04c804b10fd00563a987570ada00e43a080150e9e028c3a6836b0e96019c39a84290275002e005875500761cd2005c7530afa00543a7800b008600ac00e82750f661d1401f80cf0e95007601580430afa1d3401c80150e6a011c058832f003a08dc3a181e316a2223a00ec01d168e04d2023c7350e821d144cb822b06a1010e01580150e9e1d341b580390e82010c10d8753022204a43a38253049e1cd404387450196164c14d4043802a1d3c3a680390e82031c3a5403f8e8a08ac39a403b8ea610a400a874f048615c406d874a807306c401bc747025200543a787530e6a08f415c86030b520096051836f123100563a980370eaa1d2c00a8735085206c402587350e82019c012874504560222012c24f0421005601b87550e921d4c3a580b90e8e04a400a87410072086c01285b1064d00e62ba82ab0076181c3ab8621070a00e200ac7470e9611a400582a3007e009400a403f8afa0c9c25a80450b62123403b81bd06a900ee234824c80730d2c3a84037806e0de43a9842508d61d0401c81b10e8d00e612080bc806f1d4c29084250c9e16a42e9866500761d4c2b88425083a1d141bc87350096090c428817d07b2032c0a7803880171d4c0058755084a119c00c86cd006e00ee3a381290482046201bc03700161d5423385210c9e1994212857100321b3420e874506f2174c2d487350096090c0be885102aa032c0a7874f0073076c1238742806f002c3aa84670a42193c33280190d9a0de401d400b80321b343a6837500162d443a482c311c600ae0258734801715642b084fd0d9a002c01b84410e9a021c04c83750e922dfc015400b8d9a002c01bc03707c5002e00585590ac213f42b2855d03b21b343a6808701320dd45bf85c6801700fc36686890e9a010c00582b50eae021c04c803907361d2201cc75300722872021c6cd0ea615642b084ff006e021c04c83630e6900de10d875308ce094c39a8747085200da01fc6cd0ab2158434484fd056a021c04c874d06ea2dfc2e380dd0912207a00ac747002a1cd201dc3d90e6900e62148734806311442b6847b0c2a0c52017c2310f2a1b741198782805724a4504830513f100a617482db11e1005e0358058802300440bd828303ca0a2413f801904ba077400b8049008602d410584db08b20c8c03581ec802f07ec1448283039a006418f810b01c2039c2d980170472014c013802b02be0a74128817f09a60efc02382d906660b2c017806b0052065a017c169118900a65d0806b00f210e40188ba50b7a01cc014402b8b4601140c04017821616cc07380e1063e06840048019109a005c0af825102fe134c02382d902ba022c19988c50082012c07181310285005e0b2803f0ee2012c3744011803200e4142825d050200040f28017017607740e68579174200ec0af897b04a201340158011118a06641be88b7012214f442682b3086e013c52889c3146a04b4017402b8116086403e8648802f006401c828504ba0a0400081dd03ca07342bc803b02be25ec12881b70746099426d801700562e1a029c09b02e1013600c8027092e015a01dc57902f6006412e81af041a12ec1d94039855e0a3c00c825d02f607740f281cd043601340af81ab04da09bc2e782510246083c19085670ad20ec41c6803908b200ec0294039811600e41bd880100aa01a402d404d80320abc12e817b03ba0794049804d023a168a049c2af087a0a3c00c825d02f6082c1068045035a048c06c81c104e2047c2b483b1096a02740298165069221341db809301fd014e00c849700a6057204ec08b0302062c01c409b81360c241898b808137265418389aa81270d241d0842b08522152047c84106f21c6203dc54f0c8901e645a8abf05ca2ac202bcb9700ae) (ReplayFast.packedGroup 6 0xf2000c0010fee0064379803b0fb21dec11e8091059e1fa2000c00100321bca000c03b0fb21fc4000806d0ffe15bc09482ad0c0618042d486650c66002c01c87fd0afa19ec3fd8527092a127401287bf0436092c3e5877b0142012c2518347018900e612083cd06ee01ea005c00100da1ffc1cd87e28003002c00087ff00761f6401c87cb044e01bc3f8403980721ff4000803b051e1214149403980021ffc005803b0fb219a43f84001807200043df84af07861dec3f88385078e1f8c17c87e90ff60dd4025810e80031fc43fe80390f7e002c14287d901920e4c3fd8579007e00e43df85110002007201fc00b09aa13243e587fd014208bc01f87d900a2180c2d483df0fe100fe26a87cb09921ff400581250fe21dec0428377008605440d887b68073002c3f880390f96088401d87d9012a0e143fd40398076073405a84d50fe215e400587d9051608cc2898095003a1fec07784b301121ad2019c1e7002100be11e805a805b00fc2364015805e1c8438e86e908c6114c36e8429002a00cc2198b96802b1c7436e8429005e1c8437484530e3200e400a839f00821c4403c87d70aa200b2020c02f0e421c6401c8015073e1ba438e845300821934319846503fa127438682790df9010638e86dd085200bc1f9872080731c7436e8429005e1c84374871900721c4414186fd093a010432683f2808300bc390871d0c6605e4286827b0e1900e601787210dd21c7422984630e2e11a401c81bb0ca62d4432a81110c420bdc1668102807300bc390871d08a611a40dd865308ea1954088821b0c42196c046871a805f00bc388871d00da005433986050c761c5c1a686dc805f0a1436e803b005e1c7438885750552181431d834d0e2d00c61b28361016626a200ac7650e7200ec3af857500321b4400a80590c0900b6229870a8047008c5e888e1068a23fa011c87f110e0cd4442401b80620532009c55d0ab215840ca81a108660e641f3802d00260024575867b01ba042402640138aba15640ca802d07ce10cc2068883034200ec55b802308ce107c00c801b0082002c01c8aeb0a32086c08c87d10ede0cec08d86b50602001400983810012025c024404187ce10344418069004601d200dc19507ce10344418069004601d401d80190fc61f64379877b009608f408d86b5062e027c00d80f4807f01940c340338066023a016c3f1011610ba014c4a1036602c412e40258afa0a1a010c40900420b9c014402180420b8c17088e4804316ac598401f81260b52004c04f001201ac00c86df02521eb43cf82010f510026035804f054a00240d98019003e08f43948025005a181431d8020805b1534339872d00da1b4a012c019047a1ca4226857d024e1b4c036872d00821c64270864d0c6607e433d8726803f006400f80250252049c01086d30cae01b430485290e59009639786050c760d34214805f107900861a68722803f00643948129054e180c2d4801f004a212a00fc0190e5204a415386030b52012c152801f00c6172c57583270afa132434287f3007e20fc0298021013e11c423780c509ca0fa4040802c80c71ca409482a70c0616a4025807d064e209a00fc0190e5204a415386070c42180c2d4804b054a026402280190e52012c2e58aeb0afa132401f883f001a028c12c882703ca02dc05080c50102007c08e80b3013a26a42c48062803f021c0c4801e814702d41288bb3049603a404340998c2216a416680190e5204a442480cd022e0bbc18c883f060a21aa048c129014600941b785a50b52188c301854b063901ae02787750fe215d400c86ed002a181431d834d0fcd017e22a8478809f00ec03580910faa017c41a8019009e20cc406806d096e20dc24d845308c6006412f8b2a80bf0064419880d05221d84149882b08aa017c1c28831072e167c2db85dd033e1e5a048c0190faa02e43b0809903960a4c14585130aee20cc415845500be20b404884c9003a0ecc1c287c30a8a20c417a8a0a812320b44178091059e249205cc8330afa01b44158837105a11a458a867b106101ae05d80b9007603043ea857d106602f441b8453105a01ac41784c9017e0eca035c06b106502f6419882b08aa20cc41680bd105e01ae03582cf1066006414884790c9e1844178804b0f2d02f6257857d09920f0c1d98b510179030600c829115d60dbc41784c9017f00fc05ec82b00320a443ea80b70f2e003402581e50236173c15f40bb8076136400c8291106610941bc801905221e5c0258433121102e641a81b11009014e2488052816f124423b40118922004201bc491006d02c6248818c815f12440bb40ab892215ca054c49105ad029e24884c4814b1244240409d89220ada04dc4910789024e248820481231244324408b89220c92044c49101d9021e24881228107124425e407d8252054a03cc12700321c4203bc03b03650046219801080a3049c028405387020c040294073808200644104069888601a200ac1290029010e11783ec806b010c01a406f86ea07da01bc037076501ae214879680d306ac09740678032097a01cc125024e1b9a003c5610ab6155c00180070071016e02581290aea10a4124801480b318ec1a6876280ab13e4219405385fe004c0e1404f8106013c14c823a809f0674120880c809b16bc06a4049911e03c40b38824808f15ec1644043801a)) (q (ReplayFast.packedGroup 4 0x17401d800100720042000c001034200ec00c800d15d6000c0058009000a003c006857d010600dc0528006800b02b40028029003201c40168005033200aa002c07f008e0664030400396fe2d440c1800d0afa003c01d8019175600140018024800300ec00c8001001a002e0c281e50ee61552000c00d001e00ec00084a10b9e00d400c800b0866009c12f85ed039a015a005c1a10012003c01d80010942002c00c857d15d6001c0418013000a044a009c0190c39001e007801d078500162be8b51058e2eac27e83bf000a001c0c7826d010d0006005800d0002004c5758b250021004e006800b00022d441d88b25002215240c18bc1014d000600680ad003200ec000814f002a01140078013002e02bc0da801a802f01140104013815a2bac219802702b1002e0568b7f001e00ec01784a10052068400c800d00662bac05285890026002c043801f06b602d412c81ef0012008c31880310096005a019c01900b900be5bf80450025005600a87d1005e1dc2009c0290041003e2ac855d08e200cc00980a90136003c1d98405103d004e019801316fe0082008c03b003202b40084033802600ec00c800d0aaa0cfc05680328023004412f403983ce019a018c01900e60052014c055001900762be84c9006200dc00e4025894202ac014400b888e) (ReplayFast.packedGroup 0 0x1dc00680190002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16313 : (runProg 6 (evenMask 217) (s16313,get4 s16313 0) p16313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h72 h84 h86 h88 h94 h100 h102 h104 h106 h108 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u88 (R u72 Z389 72) 88) 104)
  have u70 := (R u104 (R u88 (R u72 Z395 72) 88) 104)
  have u68 := (R u104 (R u88 (R u72 Z398 72) 88) 104)
  have u80 := (R u104 (R u88 (R u72 Z399 72) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u72 Z2065 72) 104) 112)
  have u120 := (R u112 (R u104 (R u72 Z2076 72) 104) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s16313 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5417 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1364,Z7137,Z1364,Z1364⟩,(R u113 Z2577 113),Z3615⟩,⟨⟨Z459,(R Z6739 u68 68),Z459,Z459⟩,⟨(R u94 Z1533 94),Z7280,(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u49 Z2920 49),(R Z4096 u106 106)⟩,⟨⟨(R Z696 u30 30),(R Z6871 u68 68),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1929,Z7644,Z1929,Z1929⟩,(R Z3120 u108 108),Z4977⟩,⟨⟨Z1025,(R Z7000 u70 70),Z1025,Z1025⟩,⟨Z2326,Z7815,Z2326,Z2326⟩,(R u127 (R u112 Z3300 112) 127),(R Z5224 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5586,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1397,Z7171,Z1397,Z1397⟩,(R u36 Z2653 36),Z3686⟩,⟨⟨(R u15 Z518 15),(R (R Z6759 u68 68) u108 108),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7341,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2988,Z4314⟩,⟨⟨(R u79 Z752 79),(R Z6889 u70 70),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2104,(R Z7679 u108 108),Z2104,Z2104⟩,Z3194,(R Z5028 u102 102)⟩,⟨⟨Z1129,(R (R Z7028 u70 70) u108 108),Z1129,Z1129⟩,Z2368,Z3418,(R (R Z5279 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5800 u102 102) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1413,Z7193,Z1413,Z1413⟩,(R u113 Z2738 113),Z3774⟩,⟨⟨Z581,(R Z6790 u68 68),Z581,Z581⟩,⟨Z1712,Z7396,Z1712,Z1712⟩,(R u63 Z3025 63),(R Z4652 u106 106)⟩,⟨⟨Z888,(R Z6914 u70 70),Z888,Z888⟩,⟨Z2146,(R Z7754 u108 108),Z2146,Z2146⟩,(R u94 Z3221 94),(R Z5073 u86 86)⟩,⟨⟨Z1265,(R Z7048 u108 108),Z1265,Z1265⟩,(R u113 Z2527 113),Z3491,(R Z5338 u86 86)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z6716 u68 68) u70 70),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1447,Z7237,Z1447,Z1447⟩,(R (R (R Z2802 u86 86) u102 102) u120 120),Z3854⟩,⟨⟨(R u79 Z645 79),(R Z6842 u68 68),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1826 36),(R Z7481 u108 108),(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z3087,(R (R Z4934 u84 84) u120 120)⟩,⟨⟨(R Z967 u84 84),(R (R Z6966 u70 70) u108 108),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7787 u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u127 Z3257 127),(R Z5141 u106 106)⟩,⟨⟨(R u94 Z1319 94),(R Z7102 u108 108),(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R u49 Z2545 49),Z3536,(R (R Z5384 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5530,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1371,(R Z7147 u108 108),Z1371,Z1371⟩,(R u49 Z2598 49),Z3619⟩,⟨⟨Z478,(R Z6744 u68 68),Z478,Z478⟩,⟨(R u94 Z1545 94),(R Z7285 u108 108),(R u94 Z1545 94),(R u94 Z1545 94)⟩,(R u113 Z2946 113),(R Z4126 u86 86)⟩,⟨⟨(R u94 Z716 94),(R (R Z6875 u68 68) u108 108),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1933,Z7650,Z1933,Z1933⟩,Z3124,(R Z4988 u120 120)⟩,⟨⟨(R Z1070 u86 86),(R Z7006 u70 70),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2330,(R Z7836 u108 108),Z2330,Z2330⟩,Z3322,(R (R Z5232 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5636 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1401,Z7176,Z1401,Z1401⟩,(R u36 Z2666 36),Z3706⟩,⟨⟨(R u79 Z544 79),(R Z6764 u68 68),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z7357 u108 108),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,Z2992,(R Z4342 u106 106)⟩,⟨⟨(R u15 Z764 15),(R (R Z6896 u70 70) u108 108),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2109,Z7686,Z2109,Z2109⟩,(R Z3201 u30 30),(R (R Z5039 u106 106) u120 120)⟩,⟨⟨(R u88 Z1156 88),(R Z7032 u70 70),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R (R Z2399 u102 102) u106 106),Z3434,(R (R (R Z5285 u84 84) u103 103) u106 106)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R (R Z5820 u103 103) u106 106) u120 120),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1423,Z7215,Z1423,Z1423⟩,(R u113 Z2745 113),Z3823⟩,⟨⟨Z588,(R Z6809 u68 68),Z588,Z588⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z7429 u108 108),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,(R u127 Z3050 127),Z4688⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z6920 u70 70),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2153,(R Z7760 u108 108),Z2153,Z2153⟩,(R u63 Z3232 63),(R (R Z5079 u86 86) u102 102)⟩,⟨⟨Z1286,Z7056,Z1286,Z1286⟩,(R u113 Z2531 113),Z3498,(R (R Z5345 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z6723 u68 68) u70 70),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1478 94),(R Z7252 u108 108),(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u63 Z2814 63),Z3864⟩,⟨⟨(R u79 Z656 79),(R Z6847 u68 68),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1833 36),Z7488,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z3095,(R (R Z4943 u86 86) u102 102)⟩,⟨⟨Z974,(R Z6974 u70 70),Z974,Z974⟩,⟨(R u36 Z2244 36),Z7792,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3264,(R Z5191 u120 120)⟩,⟨⟨(R u94 Z1327 94),Z7112,(R u94 Z1327 94),(R u94 Z1327 94)⟩,(R u49 Z2549 49),Z3553,(R (R (R Z5394 u86 86) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5552 u102 102) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1388,Z7160,Z1388,Z1388⟩,(R u113 Z2623 113),Z3654⟩,⟨⟨Z497,(R Z6748 u68 68),Z497,Z497⟩,⟨(R u94 (R Z1551 u86 86) 94),Z7291,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,(R u113 Z2956 113),(R Z4194 u84 84)⟩,⟨⟨(R u15 Z728 15),(R Z6880 u68 68),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1943,Z7658,Z1943,Z1943⟩,(R u127 Z3153 127),(R Z5003 u102 102)⟩,⟨⟨Z1075,(R (R Z7011 u70 70) u108 108),Z1075,Z1075⟩,⟨Z2348,Z7842,Z2348,Z2348⟩,Z3326,(R (R Z5244 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5733 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1405,Z7182,Z1405,Z1405⟩,(R (R Z2697 u84 84) u100 100),Z3724⟩,⟨⟨(R u79 Z555 79),(R (R Z6774 u68 68) u108 108),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z7368,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,Z3006,Z4362⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6901 u70 70),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2134 u106 106),Z7738,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u94 Z3210 94),(R Z5054 u120 120)⟩,⟨⟨(R u88 (R u72 Z1216 72) 88),Z7037,(R u88 (R u72 Z1216 72) 88),(R u88 (R u72 Z1216 72) 88)⟩,(R u112 (R u104 Z2494 104) 112),Z3451,(R (R Z5310 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5851 u106 106) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1430,Z7224,Z1430,Z1430⟩,Z2767,Z3829⟩,⟨⟨Z594,(R Z6820 u68 68),Z594,Z594⟩,⟨(R u36 Z1774 36),Z7444,(R u36 Z1774 36),(R u36 Z1774 36)⟩,(R u127 Z3061 127),(R Z4912 u102 102)⟩,⟨⟨Z922,(R Z6934 u70 70),Z922,Z922⟩,⟨Z2191,Z7764,Z2191,Z2191⟩,(R u63 Z3238 63),(R Z5083 u86 86)⟩,⟨⟨Z1297,Z7067,Z1297,Z1297⟩,(R u113 Z2535 113),Z3508,(R (R Z5364 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z6729 u68 68) u70 70),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1483 94),Z7257,(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u127 Z2850 127),Z3874⟩,⟨⟨Z669,(R Z6853 u68 68),Z669,Z669⟩,⟨(R (R u36 Z1843 36) u40 40),Z7596,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,Z3101,(R Z4947 u86 86)⟩,⟨⟨Z984,(R Z6981 u70 70),Z984,Z984⟩,⟨Z2252,Z7804,Z2252,Z2252⟩,(R u63 Z3269 63),(R (R (R Z5199 u84 84) u86 86) u102 102)⟩,⟨⟨(R u94 Z1331 94),Z7117,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R u113 Z2569 113),Z3575,(R (R (R Z5400 u86 86) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5569 u106 106) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1393,(R Z7165 u108 108),Z1393,Z1393⟩,(R u113 Z2634 113),Z3680⟩,⟨⟨(R Z508 u106 106),(R Z6754 u68 68),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7305,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2977,(R (R Z4278 u86 86) u102 102)⟩,⟨⟨(R u15 Z738 15),(R Z6884 u70 70),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1999 u40 40),Z7666,(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u127 Z3166 127),(R (R Z5022 u102 102) u106 106)⟩,⟨⟨Z1095,(R (R Z7022 u70 70) u108 108),Z1095,Z1095⟩,⟨Z2358,(R Z7847 u108 108),Z2358,Z2358⟩,Z3378,(R (R Z5265 u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R Z5750 u120 120),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1409,Z7187,Z1409,Z1409⟩,(R u49 Z2707 49),Z3763⟩,⟨⟨Z565,(R Z6781 u68 68),Z565,Z565⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7389 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z3016 u106 106),(R (R Z4593 u102 102) u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6907 u70 70),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2140,(R Z7743 u108 108),Z2140,Z2140⟩,Z3217,(R (R Z5064 u84 84) u102 102)⟩,⟨⟨Z1259,Z7043,Z1259,Z1259⟩,(R u49 Z2518 49),Z3456,(R (R Z5331 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6227,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1441 u84 84),Z7230,(R Z1441 u84 84),(R Z1441 u84 84)⟩,Z2776,Z3842⟩,⟨⟨Z618,(R Z6827 u68 68),Z618,Z618⟩,⟨(R Z1817 u103 103),Z7458,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3071,(R Z4924 u84 84)⟩,⟨⟨Z960,(R (R Z6941 u70 70) u108 108),Z960,Z960⟩,⟨Z2229,Z7774,Z2229,Z2229⟩,(R u127 Z3250 127),Z5104⟩,⟨⟨Z1304,Z7081,Z1304,Z1304⟩,(R u113 Z2540 113),Z3525,(R (R Z5370 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z6733 u68 68),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1527 94),Z7264,(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R (R Z2882 u24 24) u40 40),Z3878⟩,⟨⟨Z689,(R Z6860 u68 68),Z689,Z689⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z7626 u108 108),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,Z3112,(R Z4959 u106 106)⟩,⟨⟨(R Z992 u24 24),(R (R Z6996 u70 70) u108 108),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u36 Z2262 36),(R Z7810 u108 108),(R u36 Z2262 36),(R u36 Z2262 36)⟩,(R u127 (R u112 Z3293 112) 127),(R (R Z5203 u84 84) u86 86)⟩,⟨⟨Z1338,(R Z7132 u108 108),Z1338,Z1338⟩,(R u113 Z2573 113),Z3589,(R Z5406 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5429,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1366,(R Z7140 u108 108),Z1366,Z1366⟩,Z2593,Z3616⟩,⟨⟨Z471,(R Z6740 u68 68),Z471,Z471⟩,⟨(R u94 Z1538 94),Z7281,(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u49 Z2921 49),Z4098⟩,⟨⟨(R Z697 u30 30),(R Z6872 u68 68),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1930,Z7646,Z1930,Z1930⟩,(R Z3121 u108 108),Z4980⟩,⟨⟨Z1046,(R Z7001 u70 70),Z1046,Z1046⟩,⟨Z2327,Z7816,Z2327,Z2327⟩,Z3317,(R (R Z5226 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5599 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1398,Z7172,Z1398,Z1398⟩,Z2656,Z3697⟩,⟨⟨(R u15 Z519 15),(R Z6761 u68 68),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7353,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2989,Z4318⟩,⟨⟨(R (R (R u79 (R Z757 u71 71) 79) u80 80) u111 111),(R Z6891 u70 70),(R (R (R u79 (R Z757 u71 71) 79) u80 80) u111 111),(R (R (R u79 (R Z757 u71 71) 79) u80 80) u111 111)⟩,⟨Z2105,(R Z7680 u108 108),Z2105,Z2105⟩,Z3198,(R (R Z5029 u103 103) u106 106)⟩,⟨⟨(R Z1151 u24 24),(R (R Z7029 u70 70) u108 108),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u112 Z2377 112),Z3420,(R (R (R Z5282 u84 84) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5801 u102 102) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1414,(R Z7197 u108 108),Z1414,Z1414⟩,(R u113 Z2739 113),Z3810⟩,⟨⟨Z585,(R Z6791 u68 68),Z585,Z585⟩,⟨(R u36 Z1723 36),Z7397,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u63 Z3037 63),(R Z4656 u106 106)⟩,⟨⟨Z889,(R Z6915 u70 70),Z889,Z889⟩,⟨Z2150,Z7755,Z2150,Z2150⟩,(R u94 Z3222 94),(R Z5074 u86 86)⟩,⟨⟨Z1274,Z7050,Z1274,Z1274⟩,(R u113 Z2528 113),Z3493,(R Z5339 u86 86)⟩⟩,⟨⟨⟨Z272,(R (R Z6719 u68 68) u70 70),Z272,Z272⟩,⟨(R Z1468 u30 30),Z7248,(R Z1468 u30 30),(R Z1468 u30 30)⟩,(R (R (R Z2803 u86 86) u102 102) u120 120),Z3858⟩,⟨⟨(R u79 Z646 79),(R (R Z6843 u68 68) u108 108),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1827 36),(R Z7482 u108 108),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z3091,(R Z4935 u84 84)⟩,⟨⟨Z969,(R Z6970 u70 70),Z969,Z969⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7788 u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u127 Z3259 127),(R (R Z5157 u102 102) u103 103)⟩,⟨⟨(R u94 Z1320 94),Z7104,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u49 Z2546 49),Z3538,(R (R (R Z5387 u86 86) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5533 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1375,Z7150,Z1375,Z1375⟩,(R u49 Z2610 49),Z3620⟩,⟨⟨Z480,(R Z6745 u68 68),Z480,Z480⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z7286 u108 108),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,(R u113 Z2952 113),Z4130⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R Z6876 u68 68) u108 108),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨Z1934,Z7651,Z1934,Z1934⟩,(R u63 Z3127 63),Z4989⟩,⟨⟨(R Z1071 u86 86),(R Z7007 u70 70),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2342 u111 111),Z7838,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3323,(R Z5233 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5718 u102 102) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1402,Z7178,Z1402,Z1402⟩,(R u36 Z2667 36),Z3716⟩,⟨⟨(R u79 Z545 79),(R Z6767 u68 68),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1629 u30 30),Z7359,(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2995,Z4346⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6898 u70 70),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2130 u106 106),Z7687,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R Z3202 u30 30),(R Z5040 u106 106)⟩,⟨⟨(R u88 Z1159 88),(R Z7034 u70 70),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u63 (R u15 Z2417 15) 63),Z3436,(R (R Z5292 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z5840 u106 106) u120 120),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1424,Z7217,Z1424,Z1424⟩,Z2753,Z3826⟩,⟨⟨Z589,(R (R Z6813 u68 68) u108 108),Z589,Z589⟩,⟨(R (R Z1762 u100 100) u106 106),Z7431,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u127 Z3051 127),Z4692⟩,⟨⟨(R Z914 u84 84),(R Z6929 u70 70),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2155,(R Z7761 u108 108),Z2155,Z2155⟩,(R u63 Z3233 63),(R (R Z5080 u86 86) u103 103)⟩,⟨⟨Z1287,Z7058,Z1287,Z1287⟩,(R u113 Z2532 113),Z3500,(R (R Z5349 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R (R Z6726 u68 68) u70 70) u108 108),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1479 94),Z7254,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u63 Z2815 63),Z3866⟩,⟨⟨(R u79 Z657 79),(R Z6848 u68 68),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1834 36),(R Z7573 u108 108),(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z3096,(R (R Z4944 u86 86) u103 103)⟩,⟨⟨Z978,(R (R Z6977 u70 70) u108 108),Z978,Z978⟩,⟨Z2246,Z7794,Z2246,Z2246⟩,(R u63 Z3265 63),(R (R Z5194 u84 84) u86 86)⟩,⟨⟨Z1328,(R Z7113 u108 108),Z1328,Z1328⟩,(R u49 Z2550 49),Z3560,(R (R Z5395 u86 86) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5557 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1389,Z7161,Z1389,Z1389⟩,(R u113 Z2624 113),Z3661⟩,⟨⟨Z499,(R Z6749 u68 68),Z499,Z499⟩,⟨(R u94 (R Z1552 u86 86) 94),Z7292,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,(R u113 Z2958 113),(R (R Z4218 u84 84) u102 102)⟩,⟨⟨(R u15 Z731 15),(R Z6881 u68 68),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1944,Z7659,Z1944,Z1944⟩,(R u127 Z3154 127),(R Z5005 u106 106)⟩,⟨⟨Z1082,(R Z7012 u70 70),Z1082,Z1082⟩,⟨Z2355,(R Z7843 u108 108),Z2355,Z2355⟩,Z3327,(R Z5245 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5735 u106 106) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1406,(R Z7183 u108 108),Z1406,Z1406⟩,(R (R (R Z2698 u84 84) u100 100) u120 120),Z3735⟩,⟨⟨(R u79 Z556 79),(R Z6776 u68 68),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7369,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3009,Z4366⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6902 u70 70),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2135,Z7739,Z2135,Z2135⟩,Z3211,(R Z5055 u120 120)⟩,⟨⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),Z7038,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),Z3452,(R (R Z5311 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5867 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1433,Z7225,Z1433,Z1433⟩,Z2768,Z3830⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R Z6823 u68 68),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z7448 u108 108),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u127 Z3062 127),(R Z4914 u106 106)⟩,⟨⟨Z937,(R Z6936 u70 70),Z937,Z937⟩,⟨Z2211,Z7766,Z2211,Z2211⟩,(R u63 Z3241 63),(R (R Z5085 u86 86) u120 120)⟩,⟨⟨Z1298,Z7069,Z1298,Z1298⟩,(R u113 Z2536 113),Z3510,(R (R Z5365 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R Z6730 u68 68) u70 70),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1492,(R Z7260 u108 108),Z1492,Z1492⟩,(R (R Z2855 u103 103) u120 120),Z3875⟩,⟨⟨Z671,(R Z6854 u68 68),Z671,Z671⟩,⟨Z1871,Z7604,Z1871,Z1871⟩,Z3106,(R (R Z4949 u86 86) u120 120)⟩,⟨⟨Z985,(R Z6992 u70 70),Z985,Z985⟩,⟨(R u36 Z2256 36),Z7806,(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u63 Z3271 63),(R (R (R Z5200 u84 84) u86 86) u103 103)⟩,⟨⟨(R u94 Z1332 94),Z7128,(R u94 Z1332 94),(R u94 Z1332 94)⟩,(R u113 Z2570 113),Z3577,(R (R Z5401 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5570 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1394,(R Z7166 u108 108),Z1394,Z1394⟩,(R u113 Z2635 113),Z3682⟩,⟨⟨(R Z510 u106 106),(R Z6755 u68 68),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7333,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2978,(R (R Z4286 u86 86) u106 106)⟩,⟨⟨(R u15 Z741 15),(R Z6885 u70 70),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2001 u40 40),(R Z7673 u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3175,(R Z5023 u102 102)⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R Z7023 u70 70),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2365,(R Z7848 u108 108),Z2365,Z2365⟩,Z3380,(R Z5266 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5751 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1410,Z7189,Z1410,Z1410⟩,(R u49 Z2719 49),Z3765⟩,⟨⟨Z567,(R Z6783 u68 68),Z567,Z567⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7390 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3017 u106 106),(R (R Z4596 u102 102) u106 106)⟩,⟨⟨Z864,(R Z6908 u70 70),Z864,Z864⟩,⟨Z2143,Z7744,Z2143,Z2143⟩,(R u94 Z3218 94),(R (R Z5070 u84 84) u120 120)⟩,⟨⟨Z1260,Z7044,Z1260,Z1260⟩,(R u49 Z2524 49),Z3465,(R (R Z5333 u86 86) u106 106)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R (R Z6713 u68 68) u70 70),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R Z1442 u84 84),(R Z7233 u108 108),(R Z1442 u84 84),(R Z1442 u84 84)⟩,Z2778,Z3847⟩,⟨⟨(R u15 Z621 15),(R Z6828 u68 68),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1820 36),Z7459,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z3073,(R Z4926 u84 84)⟩,⟨⟨(R Z964 u84 84),(R Z6943 u70 70),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2230,(R Z7782 u108 108),Z2230,Z2230⟩,(R u127 Z3253 127),(R Z5108 u106 106)⟩,⟨⟨Z1308,Z7095,Z1308,Z1308⟩,Z2541,Z3528,(R Z5371 u86 86)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z6735 u68 68),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1529 94),Z7269,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R (R Z2883 u24 24) u40 40),Z3881⟩,⟨⟨(R Z692 u30 30),(R Z6861 u68 68),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1919 u102 102) u103 103),Z7631,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,Z3115,Z4968⟩,⟨⟨(R Z995 u24 24),(R Z6997 u70 70),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2295,(R Z7811 u108 108),Z2295,Z2295⟩,(R u127 Z3294 127),(R (R (R Z5205 u84 84) u86 86) u120 120)⟩,⟨⟨Z1341,Z7134,Z1341,Z1341⟩,(R u113 Z2574 113),Z3591,(R (R Z5409 u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5492 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1369,Z7142,Z1369,Z1369⟩,(R u49 Z2595 49),Z3617⟩,⟨⟨Z472,(R Z6742 u68 68),Z472,Z472⟩,⟨(R u94 Z1539 94),Z7282,(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u49 Z2932 49),Z4100⟩,⟨⟨(R u94 Z703 94),(R Z6873 u68 68),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1931,(R Z7647 u108 108),Z1931,Z1931⟩,(R Z3122 u108 108),(R Z4982 u102 102)⟩,⟨⟨Z1048,(R Z7003 u70 70),Z1048,Z1048⟩,⟨Z2328,(R Z7834 u108 108),Z2328,Z2328⟩,Z3318,(R (R Z5227 u84 84) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5606,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1399,Z7173,Z1399,Z1399⟩,(R u36 Z2664 36),Z3703⟩,⟨⟨(R u79 Z539 79),(R Z6762 u68 68),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1606,Z7354,Z1606,Z1606⟩,Z2990,Z4322⟩,⟨⟨(R u15 Z759 15),(R Z6892 u70 70),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2107,(R Z7681 u108 108),Z2107,Z2107⟩,(R Z3199 u30 30),(R Z5036 u106 106)⟩,⟨⟨(R Z1153 u24 24),(R (R Z7030 u70 70) u108 108),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u112 Z2378 112),Z3432,(R (R Z5283 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5814 u102 102) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1420,Z7199,Z1420,Z1420⟩,(R u113 Z2743 113),Z3813⟩,⟨⟨Z586,(R Z6792 u68 68),Z586,Z586⟩,⟨Z1737,(R Z7418 u108 108),Z1737,Z1737⟩,(R u127 Z3045 127),(R Z4668 u106 106)⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z6916 u70 70),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2151,Z7757,Z2151,Z2151⟩,(R u94 Z3223 94),(R Z5075 u86 86)⟩,⟨⟨Z1282,Z7051,Z1282,Z1282⟩,(R u113 Z2529 113),Z3495,(R Z5341 u86 86)⟩⟩,⟨⟨⟨(R u15 Z317 15),(R (R Z6721 u68 68) u70 70),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1470 u30 30),Z7249,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R (R Z2805 u86 86) u102 102) u120 120),Z3860⟩,⟨⟨(R u79 Z647 79),(R Z6845 u68 68),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u36 Z1828 36),Z7486,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z3092,(R Z4939 u86 86)⟩,⟨⟨Z972,(R Z6972 u70 70),Z972,Z972⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7789 u108 108),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u127 Z3261 127),(R (R Z5162 u102 102) u120 120)⟩,⟨⟨(R u94 Z1325 94),Z7106,(R u94 Z1325 94),(R u94 Z1325 94)⟩,(R u49 Z2547 49),Z3540,(R (R Z5388 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5535 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1376,Z7151,Z1376,Z1376⟩,(R u113 Z2621 113),Z3632⟩,⟨⟨Z483,(R Z6746 u68 68),Z483,Z483⟩,⟨(R u94 (R Z1548 u86 86) 94),Z7287,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,(R u113 Z2953 113),Z4168⟩,⟨⟨(R u15 Z726 15),(R (R Z6877 u68 68) u108 108),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1941,(R Z7655 u108 108),Z1941,Z1941⟩,(R u63 Z3128 63),(R Z4993 u102 102)⟩,⟨⟨(R Z1072 u86 86),(R Z7008 u70 70),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2345 u111 111),Z7840,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3324,(R Z5236 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5725 u103 103) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1403,Z7179,Z1403,Z1403⟩,(R (R Z2695 u84 84) u120 120),Z3719⟩,⟨⟨(R u79 Z550 79),(R Z6769 u68 68),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z7361,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,Z3002,Z4350⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6899 u70 70),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2131 u106 106),Z7733,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3203 u30 30),(R Z5041 u106 106)⟩,⟨⟨(R u88 Z1162 88),(R Z7035 u70 70),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u63 (R u15 Z2420 15) 63),Z3437,(R (R (R Z5295 u84 84) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5841 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1426,Z7218,Z1426,Z1426⟩,Z2757,Z3827⟩,⟨⟨Z590,(R Z6817 u68 68),Z590,Z590⟩,⟨Z1765,Z7432,Z1765,Z1765⟩,(R u127 Z3056 127),(R Z4905 u86 86)⟩,⟨⟨(R Z915 u86 86),(R Z6930 u70 70),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2156,(R Z7762 u108 108),Z2156,Z2156⟩,(R u63 Z3234 63),(R (R Z5081 u86 86) u106 106)⟩,⟨⟨Z1288,Z7062,Z1288,Z1288⟩,(R u113 Z2533 113),Z3505,(R Z5350 u86 86)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R Z6727 u68 68) u70 70),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1481 94),Z7255,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u63 Z2826 63),Z3868⟩,⟨⟨(R u79 Z659 79),(R Z6850 u68 68),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1838 36),Z7588,(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z3097,(R (R Z4945 u86 86) u106 106)⟩,⟨⟨Z979,(R Z6979 u70 70),Z979,Z979⟩,⟨(R u36 Z2250 36),Z7795,(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u63 Z3266 63),(R (R Z5195 u84 84) u86 86)⟩,⟨⟨Z1329,Z7115,Z1329,Z1329⟩,(R u49 Z2551 49),Z3561,(R (R Z5397 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5558 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1390,Z7162,Z1390,Z1390⟩,(R u113 Z2632 113),Z3672⟩,⟨⟨Z506,(R Z6751 u68 68),Z506,Z506⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7295,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2965,(R (R Z4242 u84 84) u120 120)⟩,⟨⟨(R u15 Z732 15),(R Z6882 u68 68),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1945 u40 40),(R Z7662 u108 108),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u127 Z3163 127),Z5010⟩,⟨⟨Z1083,(R Z7013 u70 70),Z1083,Z1083⟩,⟨Z2356,(R Z7844 u108 108),Z2356,Z2356⟩,Z3328,(R (R Z5259 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5736 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1407,Z7185,Z1407,Z1407⟩,(R (R (R Z2699 u84 84) u100 100) u120 120),Z3739⟩,⟨⟨(R u79 Z557 79),(R Z6777 u68 68),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7376,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z3012 u106 106),(R Z4393 u106 106)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6904 u70 70),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2138,Z7740,Z2138,Z2138⟩,(R u94 Z3212 94),(R (R Z5057 u84 84) u86 86)⟩,⟨⟨Z1235,Z7040,Z1235,Z1235⟩,(R u49 Z2511 49),Z3454,(R (R Z5320 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5872 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1436,Z7228,Z1436,Z1436⟩,Z2769,Z3831⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R (R Z6824 u68 68) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R (R Z1813 u100 100) u103 103),Z7450,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u127 Z3063 127),(R (R Z4921 u84 84) u86 86)⟩,⟨⟨Z940,(R Z6937 u70 70),Z940,Z940⟩,⟨Z2212,Z7767,Z2212,Z2212⟩,(R u127 Z3248 127),(R Z5086 u86 86)⟩,⟨⟨Z1302,Z7070,Z1302,Z1302⟩,(R u113 Z2537 113),Z3517,(R (R Z5366 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z6731 u68 68),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1493,Z7262,Z1493,Z1493⟩,(R Z2880 u40 40),Z3876⟩,⟨⟨Z676,(R Z6855 u68 68),Z676,Z676⟩,⟨Z1873,Z7611,Z1873,Z1873⟩,Z3108,(R Z4950 u86 86)⟩,⟨⟨Z986,(R Z6993 u70 70),Z986,Z986⟩,⟨(R u36 Z2257 36),(R Z7808 u108 108),(R u36 Z2257 36),(R u36 Z2257 36)⟩,(R u63 Z3273 63),(R (R (R Z5201 u84 84) u86 86) u106 106)⟩,⟨⟨(R u94 Z1333 94),Z7129,(R u94 Z1333 94),(R u94 Z1333 94)⟩,(R u113 Z2571 113),Z3578,(R (R Z5402 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5579,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1395,Z7167,Z1395,Z1395⟩,(R u113 Z2636 113),Z3683⟩,⟨⟨(R Z511 u106 106),(R Z6756 u68 68),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7338 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2984,(R Z4292 u86 86)⟩,⟨⟨(R u79 Z747 79),(R Z6886 u70 70),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2002 u40 40),Z7677,(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3177,(R (R Z5026 u102 102) u120 120)⟩,⟨⟨(R (R Z1100 u24 24) u30 30),(R Z7026 u70 70),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2366,Z7849,Z2366,Z2366⟩,Z3412,(R (R (R Z5277 u84 84) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5789 u102 102) u103 103) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1411,Z7190,Z1411,Z1411⟩,(R u113 Z2727 113),Z3771⟩,⟨⟨Z579,(R Z6784 u68 68),Z579,Z579⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7391 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3018,(R Z4600 u102 102)⟩,⟨⟨Z875,(R Z6909 u70 70),Z875,Z875⟩,⟨Z2144,Z7745,Z2144,Z2144⟩,(R u94 Z3219 94),(R Z5071 u84 84)⟩,⟨⟨Z1262,Z7045,Z1262,Z1262⟩,(R u113 Z2525 113),Z3488,(R Z5334 u86 86)⟩⟩,⟨⟨⟨Z256,(R (R Z6714 u68 68) u70 70),Z256,Z256⟩,⟨(R Z1445 u84 84),Z7235,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R (R Z2800 u102 102) u120 120),Z3848⟩,⟨⟨(R u15 Z622 15),(R Z6839 u68 68),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1821 36),Z7460,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z3085,(R (R Z4928 u84 84) u102 102)⟩,⟨⟨(R Z965 u84 84),(R Z6945 u70 70),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2231,Z7784,Z2231,Z2231⟩,(R u127 Z3254 127),Z5113⟩,⟨⟨(R u94 Z1315 94),Z7097,(R u94 Z1315 94),(R u94 Z1315 94)⟩,(R u49 Z2543 49),Z3531,(R (R (R Z5382 u86 86) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z6736 u68 68),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1530 94),Z7270,(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R (R Z2884 u24 24) u40 40),Z4062⟩,⟨⟨(R Z694 u30 30),(R Z6862 u68 68),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1920 u102 102) u103 103),Z7632,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R Z3118 u108 108),(R Z4970 u102 102)⟩,⟨⟨(R Z996 u24 24),(R Z6998 u70 70),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2300,Z7812,Z2300,Z2300⟩,(R u127 (R u112 Z3296 112) 127),(R (R Z5206 u84 84) u86 86)⟩,⟨⟨Z1343,Z7135,Z1343,Z1343⟩,(R u113 Z2575 113),Z3594,(R (R Z5415 u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1370,Z7144,Z1370,Z1370⟩,(R u49 Z2597 49),Z3618⟩,⟨⟨Z475,(R (R Z6743 u68 68) u108 108),Z475,Z475⟩,⟨(R u94 Z1542 94),(R Z7284 u108 108),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u113 Z2943 113),Z4116⟩,⟨⟨(R u94 Z707 94),(R (R Z6874 u68 68) u108 108),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1932,Z7649,Z1932,Z1932⟩,(R Z3123 u108 108),(R Z4984 u106 106)⟩,⟨⟨Z1063,(R (R Z7004 u70 70) u108 108),Z1063,Z1063⟩,⟨Z2329,(R Z7835 u108 108),Z2329,Z2329⟩,Z3319,(R (R Z5228 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5635 u106 106) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1400,Z7175,Z1400,Z1400⟩,Z2665,Z3704⟩,⟨⟨(R u79 Z543 79),(R Z6763 u68 68),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z7356,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,Z2991,(R Z4334 u102 102)⟩,⟨⟨(R u15 Z761 15),(R Z6893 u70 70),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2108,Z7685,Z2108,Z2108⟩,(R Z3200 u30 30),(R Z5037 u106 106)⟩,⟨⟨(R Z1154 u24 24),(R Z7031 u70 70),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u112 Z2390 112),Z3433,(R (R Z5284 u84 84) u102 102)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R Z5816 u102 102),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1421,Z7201,Z1421,Z1421⟩,(R u113 Z2744 113),Z3817⟩,⟨⟨Z587,(R Z6808 u68 68),Z587,Z587⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z7424,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,(R u127 Z3049 127),(R Z4684 u120 120)⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z6917 u70 70),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2152,Z7758,Z2152,Z2152⟩,Z3224,(R Z5077 u86 86)⟩,⟨⟨Z1285,Z7052,Z1285,Z1285⟩,(R u113 Z2530 113),Z3496,(R (R Z5343 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z6722 u68 68) u70 70),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1471 u30 30),Z7251,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2806,Z3861⟩,⟨⟨(R u79 Z648 79),(R Z6846 u68 68),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1832 36),Z7487,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z3094,(R Z4941 u86 86)⟩,⟨⟨Z973,(R Z6973 u70 70),Z973,Z973⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7790 u108 108),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u127 (R Z3263 u111 111) 127),(R Z5190 u120 120)⟩,⟨⟨(R u94 Z1326 94),Z7108,(R u94 Z1326 94),(R u94 Z1326 94)⟩,(R u49 Z2548 49),Z3542,(R (R (R Z5390 u86 86) u103 103) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5540,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1377,(R Z7158 u108 108),Z1377,Z1377⟩,(R u113 Z2622 113),Z3639⟩,⟨⟨Z484,(R Z6747 u68 68),Z484,Z484⟩,⟨(R u94 (R Z1550 u86 86) 94),Z7290,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,(R u113 Z2955 113),(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R u15 Z727 15),(R Z6879 u68 68),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1942,Z7657,Z1942,Z1942⟩,(R u63 Z3140 63),(R Z4995 u106 106)⟩,⟨⟨(R Z1074 u86 86),(R Z7010 u70 70),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2347 u111 111),Z7841,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3325,(R (R Z5238 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5732 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1404,Z7180,Z1404,Z1404⟩,(R (R (R Z2696 u84 84) u100 100) u120 120),Z3721⟩,⟨⟨(R u79 Z551 79),(R Z6773 u68 68),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z7367,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,Z3004,(R Z4358 u120 120)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6900 u70 70),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2133 u106 106),(R Z7736 u108 108),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3209,Z5045⟩,⟨⟨(R Z1181 u71 71),(R Z7036 u70 70),(R Z1181 u71 71),(R Z1181 u71 71)⟩,(R u63 (R u15 Z2421 15) 63),Z3439,(R (R Z5296 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5850 u106 106) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1427,(R Z7222 u108 108),Z1427,Z1427⟩,Z2762,Z3828⟩,⟨⟨Z591,(R Z6819 u68 68),Z591,Z591⟩,⟨(R u36 Z1770 36),Z7433,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u127 Z3057 127),Z4910⟩,⟨⟨Z917,(R Z6931 u70 70),Z917,Z917⟩,⟨Z2189,Z7763,Z2189,Z2189⟩,(R u63 Z3237 63),(R Z5082 u86 86)⟩,⟨⟨Z1296,(R Z7063 u108 108),Z1296,Z1296⟩,(R u113 Z2534 113),Z3506,(R (R Z5356 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z6728 u68 68) u70 70),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1482 94),Z7256,(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u127 Z2847 127),Z3873⟩,⟨⟨(R u79 Z660 79),(R (R Z6851 u68 68) u108 108),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u36 Z1840 36) u40 40),Z7594,(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,Z3099,(R Z4946 u86 86)⟩,⟨⟨Z980,(R Z6980 u70 70),Z980,Z980⟩,⟨(R u36 Z2251 36),(R Z7803 u108 108),(R u36 Z2251 36),(R u36 Z2251 36)⟩,(R u63 Z3268 63),(R (R Z5197 u84 84) u86 86)⟩,⟨⟨Z1330,Z7116,Z1330,Z1330⟩,(R u113 Z2568 113),Z3574,(R (R Z5398 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5567 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1392,(R Z7164 u108 108),Z1392,Z1392⟩,(R u113 Z2633 113),Z3677⟩,⟨⟨(R Z507 u106 106),(R Z6752 u68 68),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7304,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2966,(R Z4254 u86 86)⟩,⟨⟨(R u15 Z735 15),(R Z6883 u68 68),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1950 u40 40),Z7665,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u127 Z3165 127),(R (R Z5021 u102 102) u103 103)⟩,⟨⟨Z1086,(R Z7014 u70 70),Z1086,Z1086⟩,⟨Z2357,(R Z7846 u108 108),Z2357,Z2357⟩,Z3375,(R (R Z5261 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5737 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1408,Z7186,Z1408,Z1408⟩,(R u49 Z2706 49),Z3756⟩,⟨⟨Z562,(R Z6778 u68 68),Z562,Z562⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7387,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z3014 u106 106),(R Z4394 u106 106)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6905 u70 70),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2139,Z7742,Z2139,Z2139⟩,(R u94 Z3213 94),(R Z5059 u84 84)⟩,⟨⟨Z1236,Z7041,Z1236,Z1236⟩,(R u49 Z2515 49),Z3455,(R (R Z5324 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6225,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1439,Z7229,Z1439,Z1439⟩,Z2773,Z3832⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R Z6826 u68 68),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7451,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z3068,(R Z4923 u84 84)⟩,⟨⟨Z941,(R Z6940 u70 70),Z941,Z941⟩,⟨Z2214,Z7768,Z2214,Z2214⟩,(R u127 Z3249 127),(R Z5087 u86 86)⟩,⟨⟨Z1303,(R Z7077 u108 108),Z1303,Z1303⟩,(R u113 Z2538 113),Z3524,(R Z5368 u86 86)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z6732 u68 68),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,Z7263,Z1499,Z1499⟩,(R Z2881 u24 24),Z3877⟩,⟨⟨Z682,(R (R Z6858 u68 68) u108 108),Z682,Z682⟩,⟨Z1896,(R Z7618 u108 108),Z1896,Z1896⟩,Z3110,(R Z4951 u86 86)⟩,⟨⟨Z990,(R Z6995 u70 70),Z990,Z990⟩,⟨Z2258,(R Z7809 u108 108),Z2258,Z2258⟩,(R u127 Z3291 127),(R (R Z5202 u84 84) u86 86)⟩,⟨⟨Z1334,Z7131,Z1334,Z1334⟩,(R u113 Z2572 113),Z3585,(R (R Z5405 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5584 u120 120),Z35,Z35⟩,⟨Z1396,Z7170,Z1396,Z1396⟩,Z2647,Z3684⟩,⟨⟨Z512,(R Z6758 u68 68),Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7340,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2987,(R (R Z4302 u86 86) u120 120)⟩,⟨⟨(R u79 Z749 79),(R Z6888 u70 70),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2083,(R Z7678 u108 108),Z2083,Z2083⟩,Z3182,(R Z5027 u102 102)⟩,⟨⟨(R (R Z1102 u24 24) u30 30),(R (R Z7027 u70 70) u108 108),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2367,Z7852,Z2367,Z2367⟩,Z3417,(R (R (R Z5278 u84 84) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5799 u102 102) u106 106) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1412,Z7192,Z1412,Z1412⟩,(R u113 Z2733 113),Z3773⟩,⟨⟨Z580,(R (R Z6788 u68 68) u108 108),Z580,Z580⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7395,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z3024 63),(R (R Z4624 u103 103) u106 106)⟩,⟨⟨Z887,(R (R Z6912 u70 70) u108 108),Z887,Z887⟩,⟨Z2145,Z7746,Z2145,Z2145⟩,Z3220,(R Z5072 u84 84)⟩,⟨⟨Z1264,Z7047,Z1264,Z1264⟩,(R u113 Z2526 113),Z3489,(R (R Z5337 u86 86) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z6715 u68 68) u70 70),Z267,Z267⟩,⟨(R Z1446 u84 84),Z7236,(R Z1446 u84 84),(R Z1446 u84 84)⟩,(R (R Z2801 u86 86) u120 120),Z3849⟩,⟨⟨(R u15 Z634 15),(R Z6840 u68 68),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1822 36),(R Z7480 u108 108),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z3086,(R (R Z4930 u84 84) u106 106)⟩,⟨⟨(R Z966 u84 84),(R Z6961 u70 70),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2235,Z7785,Z2235,Z2235⟩,(R u127 Z3256 127),(R Z5139 u102 102)⟩,⟨⟨Z1317,Z7098,Z1317,Z1317⟩,(R u49 Z2544 49),Z3534,(R (R (R Z5383 u86 86) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z452 65),(R Z6738 u68 68),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1532 94),(R Z7278 u108 108),(R u94 Z1532 94),(R u94 Z1532 94)⟩,(R (R Z2885 u24 24) u40 40),(R Z4094 u106 106)⟩,⟨⟨(R Z695 u30 30),(R (R Z6869 u68 68) u108 108),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1922 u102 102),Z7643,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3119,(R Z4972 u106 106)⟩,⟨⟨Z1023,(R Z6999 u70 70),Z1023,Z1023⟩,⟨Z2319,Z7813,Z2319,Z2319⟩,(R u127 Z3297 127),(R (R Z5207 u84 84) u86 86)⟩,⟨⟨Z1363,Z7136,Z1363,Z1363⟩,(R u113 Z2576 113),Z3613,(R (R Z5416 u86 86) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16313 ok16313)
