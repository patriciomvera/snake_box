import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s32464 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 846758100785922068) (lf 57349)) (node (lf 270351) (lf 981902379597906006) (lf 270351) (lf 270351)) (node (lf 46734412128261) (lf 9150593972437638709312) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129722712141) (lf 1062947375842844722) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5033287691) (lf 3490139) (lf 91266444984358) (lf 5033287691)) (node (lf 11745419399) (lf 131951596797976) (lf 11745419399) (lf 11745419399)) (node (lf 16175079569) (lf 122606552645640) (lf 16175079569) (lf 16175079569)) (node (lf 2072805) (lf 1004418179181199434) (lf 2072805) (lf 2072805))) (node (node (lf 1187981) (lf 878301992559493136) (lf 945859282820808764) (lf 1187981)) (node (lf 12685041829) (lf 1008892084881031196) (lf 12685041829) (lf 12685041829)) (node (lf 121510733373595) (lf 990868890211549196) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050861) (lf 101159633616904) (lf 17249050861) (lf 17249050861))) (node (node (lf 10330428900450345598984) (lf 15033720928) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 67624059232299) (lf 131955220676686) (lf 67624059232299) (lf 67624059232299)) (node (lf 942181) (lf 945846088077295652) (lf 942181) (lf 942181)) (node (lf 3383707) (lf 828739301813977100) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204359) (lf 3277117) (lf 1062930883168501780) (lf 1204359)) (node (lf 1826971) (lf 8264825971336519286800) (lf 1826971) (lf 1826971)) (node (lf 58829040082955) (lf 1135030259721961548) (lf 58829040082955) (lf 58829040082955)) (node (lf 7584211023) (lf 1062954527768805432) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944059559947) (lf 3342691) (lf 1062942977796407338) (lf 15944059559947)) (node (lf 10994736874783047434250) (lf 8265006119719660945432) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410953375891) (lf 12818366472) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 120953259155548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013756563) (lf 89620398833688) (lf 1062970465587003460) (lf 12013756563)) (node (lf 30239992635415) (lf 11677630510) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605909) (lf 801722103908155412) (lf 68725718605909) (lf 68725718605909)) (node (lf 909407) (lf 120952453627912) (lf 909407) (lf 909407))) (node (node (lf 6107389979) (lf 981891932828155950) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 131956428636256) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 105014501081126) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 909804095509413900) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 8117396144929766834212) (lf 4630618117)) (node (lf 6510092321) (lf 123154966773776) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173196812426) (lf 1135030259721961556) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 70926084186217) (lf 111057050353732) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 85771571798148) (lf 3457393) (lf 8117414170323392626744) (lf 85771571798148)) (node (lf 11142328850567594819598) (lf 8855446045267516456984) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 47834326425623) (lf 129749620613128) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615707) (lf 909804095508938760) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268876933) (lf 107212853379100) (lf 1062970465587101788) (lf 10268876933)) (node (lf 1515577) (lf 136351656640566) (lf 1515577) (lf 1515577)) (node (lf 105180088500219139439820828) (lf 1004413777510744084) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 9445859000902036996286) (lf 6124985642184786214924) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537319477261) (lf 963872585778118714) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472861) (lf 864791189114060854) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 1004406082405629994) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 6936714443421567451156) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 990882084149575716) (lf 11208351879)) (node (lf 1400995) (lf 85772107743256) (lf 1400995) (lf 1400995)) (node (lf 43435743043599) (lf 105014769737770) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255332435) (lf 111063492804678) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222791) (lf 3539325) (lf 945857083797553208) (lf 11745222791)) (node (lf 16174817425) (lf 7084333436405832597532) (lf 16174817425) (lf 16174817425)) (node (lf 2039961) (lf 828739303625916428) (lf 2039961) (lf 2039961)) (node (lf 2072701) (lf 990882084149297160) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 13087801408) (lf 14429642899) (lf 14429642899)) (node (lf 16711622839) (lf 119859653066816) (lf 16711622839) (lf 16711622839)) (node (lf 1843423) (lf 860285396368900132) (lf 1843423) (lf 1843423)) (node (lf 17249018097) (lf 7453223273088327909388) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506840682645) (lf 113255335444515) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705601568) (lf 8265069188806141919290) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742795) (lf 860290894866645042) (lf 7315742795) (lf 7315742795)) (node (lf 3211559) (lf 765693307493105684) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548869) (lf 3309875) (lf 990873288056537108) (lf 548869)) (node (lf 778267) (lf 1008926176385433690) (lf 778267) (lf 778267)) (node (lf 97926681115943859833552900) (lf 1008919572671742028) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13429788193594314408036) (lf 101161445654584) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 80396297311661228071944203) (lf 3318163) (lf 990883183661203494) (lf 80396297311661228071944203)) (node (lf 8486322024707295297670) (lf 7084333434206809341976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63227757764691) (lf 97862910623752) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147479) (lf 111057654505546) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 107212048072720) (lf 1062952873401057340) (lf 1812111379)) (node (lf 1466533) (lf 981870486714220572) (lf 1466533) (lf 1466533)) (node (lf 138003407855771) (lf 122604942589964) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980484285) (lf 990893079265738760) (lf 16980484285) (lf 16980484285))) (node (node (lf 10805780629) (lf 16107724912) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 14630469716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 1004423674189283364) (lf 942187) (lf 942187)) (node (lf 3260681) (lf 828739304229896204) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3375425) (lf 6789167521225479897124) (lf 1335435)) (node (lf 1564815) (lf 7084252365015470014480) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385855918146) (lf 1008919572671791182) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194347) (lf 105015977492540) (lf 16175194347) (lf 16175194347))) (node (node (lf 42333143932933) (lf 3309929) (lf 846774593460338738) (lf 42333143932933)) (node (lf 837765199679471754) (lf 1008889885857775640) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1089990970752647314) (lf 111057050353672) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1693423836756623464) (lf 1062972122370768988) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 1220629) (lf 963859940656201752) (lf 115455700910150) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 131953073193006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605853) (lf 828743701672427540) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 120952453644296) (lf 2105583) (lf 2105583))) (node (node (lf 12550643867) (lf 837769597188259894) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656265465914) (lf 138554572243056) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990819) (lf 122606687141926) (lf 1990819) (lf 1990819)) (node (lf 3227925) (lf 1062926485121712140) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 846766894597242916) (lf 10000375941)) (node (lf 15100813469) (lf 7084369458605781860368) (lf 15100813469) (lf 15100813469)) (node (lf 42336231399437) (lf 8855446081551400173658) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200723048) (lf 122609640030276) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3154255887) (lf 3252619) (lf 909828284765208632) (lf 3154255887)) (node (lf 11745419407) (lf 100066027552796) (lf 11745419407) (lf 11745419407)) (node (lf 16577650899) (lf 1004384090159480844) (lf 16577650899) (lf 16577650899)) (node (lf 8255266875) (lf 738671705165299720) (lf 8255266875) (lf 8255266875))) (node (node (lf 1677910035) (lf 1116999920441557020) (lf 1677910035) (lf 1677910035)) (node (lf 66524816023577) (lf 113262180548666) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766813) (lf 990873288258060308) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067553) (lf 6936642381429482881036) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569869) (lf 105564055633984) (lf 51131384569869) (lf 51131384569869)) (node (lf 532543) (lf 1008906378532192310) (lf 532543) (lf 532543)) (node (lf 7449927719) (lf 105014769532970) (lf 7449927719) (lf 7449927719)) (node (lf 3408159) (lf 8117306064141126238228) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13745036271621) (lf 3277139) (lf 8707773020082839044132) (lf 13745036271621)) (node (lf 160535408844834) (lf 8264843990133075312664) (lf 160535408844834) (lf 160535408844834)) (node (lf 13893197967) (lf 120959097626716) (lf 13893197967) (lf 13893197967)) (node (lf 2056435) (lf 115455096930374) (lf 2056435) (lf 2056435))) (node (node (lf 1187857) (lf 3441023) (lf 1062950674377801784) (lf 1187857)) (node (lf 63225878470707) (lf 819740899725983772) (lf 63225878470707) (lf 63225878470707)) (node (lf 51133398278171) (lf 76972189843468) (lf 51133398278171) (lf 51133398278171)) (node (lf 68726792364093) (lf 91264028819464) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7896026202252887867526) (lf 1597516) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711688377) (lf 138551351017536) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 860290893927120932) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 6789149493632830849036) (lf 3162371) (lf 3162371))) (node (node (lf 103914386137229) (lf 1008919572671741987) (lf 103914386137229) (lf 103914386137229)) (node (lf 17248559293) (lf 1135009369000935482) (lf 17248559293) (lf 17248559293)) (node (lf 16040960235) (lf 122607492431922) (lf 16040960235) (lf 16040960235)) (node (lf 3326247) (lf 8707664924895688933396) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3506487) (lf 1062930883168223252) (lf 155659)) (node (lf 1319067) (lf 1117015865977405536) (lf 1319067) (lf 1319067)) (node (lf 12027736550504854511682) (lf 123151745450060) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091621) (lf 909832140437930040) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624254603) (lf 3473761) (lf 1062940778773151782) (lf 13624254603)) (node (lf 1515685) (lf 819738700165857304) (lf 1515685) (lf 1515685)) (node (lf 63227757748243) (lf 122607894986760) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130791) (lf 1062972121162809418) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570256915) (lf 1080971122617221136) (lf 129749620408388) (lf 5570256915)) (node (lf 1515669) (lf 9298140883638609985564) (lf 1515669) (lf 1515669)) (node (lf 9224371956933029609626) (lf 860277698713649172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 103358791122952) (lf 1056891) (lf 1056891))) (node (node (lf 1269787) (lf 16912769148) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 16912449620) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 1062954526426628132) (lf 1925349) (lf 1925349)) (node (lf 3522827) (lf 7748479264659274694668) (lf 3522827) (lf 3522827)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 801730898189238308) (lf 7158066364012550996100)) (node (lf 2214830097) (lf 100065222246416) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 9298122896727891165262) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 990896933999181884) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797112474035109892) (lf 3195245) (lf 990889780730953778) (lf 9887797112474035109892)) (node (lf 8633913991695749628042) (lf 7896134288639582126104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734814781461) (lf 122609640030216) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130745) (lf 129757338239080) (lf 16712130745) (lf 16712130745))) (node (node (lf 83418980732527781374738436) (lf 10469269532) (lf 8117513259410799607882) (lf 83418980732527781374738436)) (node (lf 135801968418983) (lf 105565330604086) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057741) (lf 105013293121556) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056431) (lf 111057654333448) (lf 2056431) (lf 2056431))) (node (node (lf 12550627467) (lf 107214598209590) (lf 12550627467) (lf 12550627467)) (node (lf 12953559227) (lf 8855274920576303972398) (lf 12953559227) (lf 12953559227)) (node (lf 7047258181) (lf 1004418176765280294) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 8707773006888699510796) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3244363) (lf 8707709969688055742500) (lf 1105927)) (node (lf 15101075617) (lf 8265006115321614434320) (lf 15101075617) (lf 15101075617)) (node (lf 59929625468997) (lf 9298240000213807661152) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974511) (lf 6979878975) (lf 1974511) (lf 1974511))) (node (node (lf 3154239495) (lf 3506553) (lf 1062950674377506872) (lf 3154239495)) (node (lf 8781505959233624260750) (lf 113260167282716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843415) (lf 860278797688422412) (lf 1843415) (lf 1843415)) (node (lf 16980599003) (lf 909808493555515400) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691175955) (lf 12215148598) (lf 3691175955) (lf 3691175955)) (node (lf 12953526455) (lf 123157785346106) (lf 12953526455) (lf 12953526455)) (node (lf 1135030266232520860) (lf 122605479460884) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034753) (lf 666609717644263436) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663780156267462668) (lf 5637767203) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 963870381587464246) (lf 1581247) (lf 1581247)) (node (lf 135255904018598) (lf 990896932791222314) (lf 135255904018598) (lf 135255904018598)) (node (lf 3522847) (lf 6936723450620822208532) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1188963496369373188) (lf 3408215) (lf 801731997700866086) (lf 1188963496369373188)) (node (lf 1351813) (lf 102264782405656) (lf 1351813) (lf 1351813)) (node (lf 1974479) (lf 105012755791880) (lf 1974479) (lf 1974479)) (node (lf 16577880243) (lf 122610311200838) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224988445433233416) (lf 1335363) (lf 990895278289092668) (lf 1224988445433233416)) (node (lf 11289920815357025861650) (lf 7600923335263932383260) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104575551798932480008470554) (lf 122604942311436) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14020088513050138345532) (lf 990885382684229640) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 31337759301641) (lf 1335380) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526425) (lf 14630469708) (lf 12953526425) (lf 12953526425)) (node (lf 12987084341976450695200) (lf 122606552907812) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227907) (lf 747674510937079820) (lf 3227907) (lf 3227907))) (node (node (lf 6936696433977169445004) (lf 117660831105108) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 1116998268757835840) (lf 1597507) (lf 1597507)) (node (lf 16040943819) (lf 909824987639660594) (lf 16040943819) (lf 16040943819)) (node (lf 3260715) (lf 7453313349478921994260) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 945837292588253204) (lf 1204357)) (node (lf 1826977) (lf 5756068777307456864272) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 1008926169741606988) (lf 1663051) (lf 1663051)) (node (lf 138554573168874) (lf 990893079467360312) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13624369291) (lf 3162467) (lf 7453313361573549899818) (lf 13624369291)) (node (lf 58827831894059) (lf 8264979098121896673304) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438002440724053245970) (lf 4563918856) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 1062964973599031378) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 10201096216) (lf 1062960569982206020) (lf 12013707411)) (node (lf 846777896962130068) (lf 102266258800686) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 53332555817037) (lf 860280997248581652) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007727) (lf 103361072824328) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 107214061273134) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 123159932829786) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 860285396503117862) (lf 1925351) (lf 1925351)) (node (lf 3293453) (lf 909804095509397516) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 828752495953510436) (lf 2483101701)) (node (lf 4362346521) (lf 113259361976336) (lf 4362346521) (lf 4362346521)) (node (lf 129207314768011) (lf 1008923970718318676) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040714415) (lf 12818366532) (lf 16040714415) (lf 16040714415))) (node (node (lf 702640716170477700) (lf 3285391) (lf 8707773027779420438578) (lf 702640716170477700)) (node (lf 61026049810447) (lf 1008889885857841176) (lf 61026049810447) (lf 61026049810447)) (node (lf 1531274456545771540) (lf 12818645000) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 2039993) (lf 828739301008310280) (lf 2039993) (lf 2039993))) (node (node (lf 10182981046451145187332) (lf 878297595318222876) (lf 8707854105766852788298) (lf 10182981046451145187332)) (node (lf 9076653869361651925158) (lf 117659958689846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51132995575837) (lf 81370236370964) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023647) (lf 120953259130888) (lf 2023647) (lf 2023647))) (node (node (lf 15944730714125) (lf 1008913531129298998) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091067) (lf 8265069182209072152622) (lf 16980091067) (lf 16980091067)) (node (lf 6778560549) (lf 1062972118746890278) (lf 6778560549) (lf 6778560549)) (node (lf 3277083) (lf 8707854071681992327180) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4764803079) (lf 3457357) (lf 990882084149559332) (lf 4764803079)) (node (lf 352291) (lf 7896134284241535614992) (lf 352291) (lf 352291)) (node (lf 12249052438445024641036) (lf 105013293342740) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2105585) (lf 129749620391999) (lf 2105585) (lf 2105585))) (node (node (lf 9731956871) (lf 3375485) (lf 8117477220718175928376) (lf 9731956871)) (node (lf 16174669969) (lf 123155772080156) (lf 16174669969) (lf 16174669969)) (node (lf 1761433) (lf 860285394758287372) (lf 1761433) (lf 1761433)) (node (lf 16846250203) (lf 828752495148040200) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893319) (lf 12483584058) (lf 10268893319) (lf 10268893319)) (node (lf 12953526455) (lf 12885524544) (lf 12953526455) (lf 12953526455)) (node (lf 794719) (lf 860278799299035172) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 6789140486433576091660) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914386186381) (lf 123156241842252) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 8265123229802647207990) (lf 1581121) (lf 1581121)) (node (lf 1621361843598311524) (lf 1062954526829281322) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3260709) (lf 747678908983590932) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1812045835) (lf 3359067) (lf 846767996390572070) (lf 1812045835)) (node (lf 56628540203047) (lf 10201235480) (lf 56628540203047) (lf 56628540203047)) (node (lf 16174932113) (lf 81370235961352) (lf 16174932113) (lf 16174932113)) (node (lf 2040051) (lf 129755190755398) (lf 2040051) (lf 2040051))) (node (node (lf 9731956877) (lf 10939924496) (lf 1062952873400778812) (lf 9731956877)) (node (lf 12550824083) (lf 9298023790048298139676) (lf 12550824083) (lf 12550824083)) (node (lf 121510733439179) (lf 945860934504169484) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598973) (lf 945853783786012680) (lf 16980598973) (lf 16980598973))) (node (node (lf 31338296188937) (lf 14362894422) (lf 31338296188937) (lf 31338296188937)) (node (lf 33539064487979) (lf 16912449612) (lf 33539064487979) (lf 33539064487979)) (node (lf 2105569) (lf 909832139095752740) (lf 2105569) (lf 2105569)) (node (lf 3318163) (lf 801717704049704972) (lf 3318163) (lf 3318163))) (node (node (lf 8117414155484147122316) (lf 123156241842260) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 9298086860234290741312) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 1004423675128807474) (lf 15772246187) (lf 15772246187)) (node (lf 3440943) (lf 846758098370002964) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 8707709960891962720276) (lf 90117)) (node (lf 778273) (lf 1008923977362178134) (lf 778273) (lf 778273)) (node (lf 11953868503918561476612) (lf 9298276011418640646208) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129722662989) (lf 1062972119552196658) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 2885902347) (lf 3539291) (lf 1062940778772856870) (lf 2885902347)) (node (lf 15503581351) (lf 136349643374616) (lf 15503581351) (lf 15503581351)) (node (lf 131956429406352) (lf 105014500835336) (lf 131956429406352) (lf 131956429406352)) (node (lf 138555110080740) (lf 990902975072010314) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 1319057) (lf 837759150552727568) (lf 8707809062073997606972) (lf 1319057)) (node (lf 12685041813) (lf 1134992876326453276) (lf 12685041813) (lf 12685041813)) (node (lf 138003542139035) (lf 1004423672578670604) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249050845) (lf 101159767834632) (lf 17249050845) (lf 17249050845))) (node (node (lf 10330428900450345582600) (lf 15033172035) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 32439015923739) (lf 136353267253326) (lf 32439015923739) (lf 32439015923739)) (node (lf 827459) (lf 1004418176631062564) (lf 827459) (lf 827459)) (node (lf 3178761) (lf 828739301948194828) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3309885) (lf 6936723459416915230756) (lf 1335431)) (node (lf 1237135) (lf 9150269686876188377104) (lf 1237135) (lf 1237135)) (node (lf 58829979639883) (lf 1135039055815114828) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 1062950674377728056) (lf 7584210991) (lf 7584210991))) (node (node (lf 42332338626571) (lf 3178857) (lf 6936804531906789441586) (lf 42332338626571)) (node (lf 10994736881380117200906) (lf 9298023787849274884120) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089990970954113218) (lf 6375915528) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 122610311299164) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 107212584878104) (lf 129749620686916) (lf 14161240211)) (node (lf 65424633258023) (lf 117659421818926) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 1004400583371014164) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138689183988937637950) (lf 6979878920) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85232590957988797898440714) (lf 1008913530592428078) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860061) (lf 136354475212896) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 91265841004582) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 945832893065248780) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 828752498369429540) (lf 2483200005)) (node (lf 10805813401) (lf 131951059927056) (lf 10805813401) (lf 10805813401)) (node (lf 8634058124478159274122) (lf 8265123247394833252438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 122609103093828) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 3482023) (lf 846777891995222072) (lf 1171471)) (node (lf 11745452199) (lf 9150593950447406153752) (lf 11745452199) (lf 11745452199)) (node (lf 12617996332616565440534) (lf 129757338238984) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615675) (lf 990868890009567240) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312389) (lf 963877533110681628) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558553) (lf 138550679928886) (lf 35737953558553) (lf 35737953558553)) (node (lf 105181121531399715324264476) (lf 945860935041040404) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2105473) (lf 6272559594774731063308) (lf 2105473) (lf 2105473))) (node (node (lf 33537050976269) (lf 963877535123947578) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 864791189650931766) (lf 16980091037) (lf 16980091037)) (node (lf 7986815079) (lf 105014769516586) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 738671707312914452) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 1062939679261245476) (lf 11208417415)) (node (lf 1466531) (lf 6862891440528599253016) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 14965833791) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255332403) (lf 111057050353734) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706439) (lf 3359103) (lf 8707809059874974351416) (lf 13892706439)) (node (lf 131954281660560) (lf 7600842270470639566876) (lf 131954281660560) (lf 131954281660560)) (node (lf 136354475983000) (lf 1004403881369075724) (lf 136354475983000) (lf 136354475983000)) (node (lf 68727732019293) (lf 90166933094408) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12282159239) (lf 622627) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297241) (lf 123158187999296) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827035) (lf 1004400584444756004) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 8117306059743079727116) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914654638221) (lf 113262784577614) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806492703664705568800) (lf 981886979388637242) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 97861098790962) (lf 7315742763) (lf 7315742763)) (node (lf 3227943) (lf 801722102096216084) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 90119) (lf 3326259) (lf 81370840334356) (lf 90119)) (node (lf 188431) (lf 1080983770423492698) (lf 188431) (lf 188431)) (node (lf 56630687948871) (lf 1135020364117164108) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429734148749317144652) (lf 122607895085112) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9597722763) (lf 3375457) (lf 1062940778772873254) (lf 9597722763)) (node (lf 1368229) (lf 8264925054926368129048) (lf 1368229) (lf 1368229)) (node (lf 47834460741651) (lf 122607492284424) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121147447) (lf 122609103339594) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 963877532305375248) (lf 111055641034820) (lf 3422724115)) (node (lf 1466517) (lf 1008892084881096732) (lf 1466517) (lf 1466517)) (node (lf 9224371956933029675210) (lf 1062954524816015372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980353213) (lf 101162049536008) (lf 16980353213) (lf 16980353213))) (node (node (lf 12416393365) (lf 16644333688) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 15033172052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876611) (lf 105014367158308) (lf 876611) (lf 876611)) (node (lf 3293449) (lf 8707691942095406694412) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3408193) (lf 765702101170208804) (lf 1597579)) (node (lf 8191210140627507527822) (lf 702640712344371216) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99739700883462732043010058) (lf 1080977167783460942) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 909832140706365500) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 3342697) (lf 97861233049650) (lf 9887580933094851559428)) (node (lf 1053944579064422562) (lf 1116976278525280280) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929206034056095482002) (lf 122609103093768) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1693423836756623416) (lf 129749620686911) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 46730922074131) (lf 963877532842246168) (lf 1062964968028782662) (lf 46730922074131)) (node (lf 93696104730989123407855638) (lf 136351119769646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767885) (lf 860290892853379092) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105567) (lf 129749620408328) (lf 2105567) (lf 2105567))) (node (node (lf 14698127515) (lf 878304194132918326) (lf 14698127515) (lf 14698127515)) (node (lf 11658900736126696767516) (lf 138555109113976) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8929278100447367282850) (lf 909832139229970470) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 7748542315054057996300) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 7748479277853414228004) (lf 11074117765)) (node (lf 10805780625) (lf 819734302119346192) (lf 10805780625) (lf 10805780625)) (node (lf 59929625469003) (lf 9150593986731289870426) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200706664) (lf 120959097602116) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301739535) (lf 3375481) (lf 945857082321043512) (lf 5301739535)) (node (lf 16040452263) (lf 102265050841116) (lf 16040452263) (lf 16040452263)) (node (lf 14430134423) (lf 860277698176778252) (lf 14430134423) (lf 14430134423)) (node (lf 8255135803) (lf 828743699054886920) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677910023) (lf 1135014318951071772) (lf 1677910023) (lf 1677910023)) (node (lf 1405158271937331224) (lf 12482936890) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 139103322218653) (lf 1004423673115541524) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067521) (lf 666609715228344332) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127537679366701088780) (lf 107215269232704) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516155) (lf 1116992771199696950) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 909832139498405930) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 738671709728833556) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9739988966106397196292) (lf 3391829) (lf 8117513238520078680100) (lf 9739988966106397196292)) (node (lf 1315106069256880132) (lf 9297861658262689251352) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16040714383) (lf 14966128703) (lf 16040714383) (lf 16040714383)) (node (lf 1990867) (lf 122609640030278) (lf 1990867) (lf 1990867))) (node (node (lf 9346855575561) (lf 3473791) (lf 103358791188540) (lf 9346855575561)) (node (lf 63225878437907) (lf 8264961085922410414108) (lf 63225878437907) (lf 63225878437907)) (node (lf 50033349713947) (lf 122604942295052) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227553884) (lf 1062940778772611080) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1253401) (lf 13825761358) (lf 1253401) (lf 1253401)) (node (lf 1515673) (lf 13825065036) (lf 1515673) (lf 1515673)) (node (lf 1585337444088922204) (lf 1004406082002976804) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3187075) (lf 6936723446222775697420) (lf 3187075) (lf 3187075))) (node (node (lf 121506572181645) (lf 1008919579315667022) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526433) (lf 927847081589702720) (lf 12953526433) (lf 12953526433)) (node (lf 16846266603) (lf 105015306403890) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 6936804515414115024916) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 8117477200926966628372) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 1135030264486920288) (lf 1319063) (lf 1319063)) (node (lf 12027664488512300269574) (lf 138546787287116) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1135039063399416036) (lf 909828286174543928) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476787339) (lf 3490145) (lf 801734196724121642) (lf 11476787339)) (node (lf 12349391012) (lf 819738700702728216) (lf 12349391012) (lf 12349391012)) (node (lf 63228026183699) (lf 103358321360904) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130775) (lf 1004423677276291154) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 1135014318145765392) (lf 945866977925742660) (lf 5570453523)) (node (lf 1548453) (lf 9150593952646429409308) (lf 1548453) (lf 1548453)) (node (lf 9224371956382669815962) (lf 738671709124853780) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 909830483788398600) (lf 1056879) (lf 1056879))) (node (node (lf 1946378259) (lf 16912449603) (lf 1946378259) (lf 1946378259)) (node (lf 7010609527555859234970) (lf 123159664394326) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 1062939679261450276) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 8117414146134136815628) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3522881) (lf 8117369123332002562084) (lf 1089541)) (node (lf 4362346525) (lf 102264245534736) (lf 4362346525) (lf 4362346525)) (node (lf 129207314800843) (lf 8265123242996786741326) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 105015977771068) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720907) (lf 3244397) (lf 97863514751026) (lf 86321394720907)) (node (lf 1433647) (lf 8265069170114444247064) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 120959097602056) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130745) (lf 666609712007053320) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182981046451145187346) (lf 10940022812) (lf 945866979402203210) (lf 10182981046451145187346)) (node (lf 135801968418967) (lf 12214435894) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555702301) (lf 81370236354580) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056415) (lf 1062960569982205960) (lf 2056415) (lf 2056415))) (node (node (lf 14698111115) (lf 963877534855512118) (lf 14698111115) (lf 14698111115)) (node (lf 106115557187741) (lf 7600923345159537033262) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258149) (lf 990896932522786854) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 8117513225325939146764) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3293515) (lf 90164651655204) (lf 1006706695)) (node (lf 8265006124671490523280) (lf 9150449830861283524624) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 51132458639373) (lf 12818571272) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248952557) (lf 12818645060) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301723143) (lf 3539321) (lf 990893079265853496) (lf 5301723143)) (node (lf 1581231) (lf 10469670940) (lf 1581231) (lf 1581231)) (node (lf 16711950551) (lf 747674510333100044) (lf 16711950551) (lf 16711950551)) (node (lf 16980598971) (lf 990873288056143880) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838659603) (lf 12214362166) (lf 5838659603) (lf 5838659603)) (node (lf 1515703) (lf 131953878499386) (lf 1515703) (lf 1515703)) (node (lf 1135030266232520860) (lf 1062954525352886292) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969249) (lf 8707529812508821061644) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736230924) (lf 13086916684) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 1116992771199762486) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 1004423674591936554) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 747678906567671828) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188963496839159814) (lf 3424599) (lf 6936804525309719674918) (lf 1188963496839159814)) (node (lf 1876133) (lf 105563317338136) (lf 1876133) (lf 1876133)) (node (lf 1695889) (lf 76972189384712) (lf 1695889) (lf 1695889)) (node (lf 16846315731) (lf 12818645062) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784716) (lf 107214597963811) (lf 103361072889916) (lf 1224996691971784716)) (node (lf 12550856883) (lf 864776895999770652) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961242) (lf 909832137485139980) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025498287898684) (lf 828760191729549320) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 18143619751945) (lf 688195) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711688377) (lf 15033172044) (lf 16711688377) (lf 16711688377)) (node (lf 1585337444088922144) (lf 105014366879780) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3252619) (lf 765688907030675468) (lf 3252619) (lf 3252619))) (node (node (lf 8117288054694580748428) (lf 119852807913507) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 1135012667535753280) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 945860937054306354) (lf 16040943787) (lf 16040943787)) (node (lf 3309867) (lf 8117396136133673811988) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 8707809040083765051412) (lf 1335429)) (node (lf 1269911) (lf 83572547584016) (lf 1269911) (lf 1269911)) (node (lf 50033081294923) (lf 1135026961187029068) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554371817700) (lf 105015709335608) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624500363) (lf 3195235) (lf 846770192997908522) (lf 13624500363)) (node (lf 58827831861259) (lf 9150422813661565763608) (lf 58827831861259) (lf 58827831861259)) (node (lf 102158438020455122562727954) (lf 12818350088) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 1062964968028889170) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 13087473688) (lf 115455700910148) (lf 14161191059)) (node (lf 1499191) (lf 105564793733166) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 765693306889125908) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 1062952873400696840) (lf 1007711) (lf 1007711))) (node (node (lf 3959644179) (lf 927848737299611694) (lf 3959644179) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 131956025983066) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1004400584578973734) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 990868890010025996) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 828752496087728164) (lf 4630585349)) (node (lf 6509830169) (lf 9664364560) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173398212802) (lf 1135024762163740756) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8855513644349823500462) (lf 6375915588) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79174300680324) (lf 3375473) (lf 1062947375842918450) (lf 79174300680324)) (node (lf 11142112669538808283150) (lf 1134990677303263256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1531274456545656852) (lf 6980100104) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 17249018041) (lf 846753699786227720) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268876947) (lf 878301993364799516) (lf 1062960569982451786) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 119858981978166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556701) (lf 122605479182356) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 1062970465587003400) (lf 2023615) (lf 2023615))) (node (node (lf 33537051025429) (lf 1080971125167358006) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021021) (lf 9150512897748741242926) (lf 139100906021021) (lf 139100906021021)) (node (lf 1941733) (lf 860285396771553322) (lf 1941733) (lf 1941733)) (node (lf 3375389) (lf 1062926485121990668) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764852231) (lf 3359055) (lf 90166933356580) (lf 4764852231)) (node (lf 417827) (lf 1008885487811330064) (lf 417827) (lf 417827)) (node (lf 12249124504285601153036) (lf 122606552866852) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1990771) (lf 129755190755396) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 3391869) (lf 909828286778523704) (lf 13892722831)) (node (lf 1581201) (lf 131951865233436) (lf 1581201) (lf 1581201)) (node (lf 16711868569) (lf 801717705861644300) (lf 16711868569) (lf 16711868569)) (node (lf 16846250171) (lf 846766893925957640) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282175639) (lf 12482797626) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719513) (lf 113262583201856) (lf 106115288719513) (lf 106115288719513)) (node (lf 778331) (lf 1004393987374891044) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 6936714439023520940044) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572230797) (lf 123158389325900) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806208975238779568160) (lf 9150593966940080570422) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1621361844068098150) (lf 1062942977796333610) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3309861) (lf 8707610881700160389140) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2885787659) (lf 3391835) (lf 8707709970787567370278) (lf 2885787659)) (node (lf 10847144907794593103878) (lf 117657945423896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1974497) (lf 122605478772744) (lf 1974497) (lf 1974497)) (node (lf 2072819) (lf 129749620613190) (lf 2072819) (lf 2072819))) (node (node (lf 1187983) (lf 9664225296) (lf 8117477222917199183932) (lf 1187983)) (node (lf 16308986035) (lf 927827290380402716) (lf 16308986035) (lf 16308986035)) (node (lf 138003542139091) (lf 945832893937762316) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 990889780730806280) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 84626873552489231146975240) (lf 14631067738) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064487963) (lf 117661569302606) (lf 33539064487963) (lf 33539064487963)) (node (lf 1843361) (lf 909817291058266148) (lf 1843361) (lf 1843361)) (node (lf 3326211) (lf 7453286323483111211020) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615890572) (lf 123158389325908) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663171) (lf 1116998268757901376) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 105015306682418) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457327) (lf 846758098504220692) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 81368558632980) (lf 155653)) (node (lf 221207) (lf 1080981571400237142) (lf 221207) (lf 221207)) (node (lf 11953940561512599404548) (lf 113255335444556) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68727060930637) (lf 846777891391242296) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5033385995) (lf 3178845) (lf 909818389160575014) (lf 5033385995)) (node (lf 12282290311) (lf 138548666662936) (lf 12282290311) (lf 12282290311)) (node (lf 1728595) (lf 105014769303560) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1004423676739420234) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 107212048007184) (lf 990895279094595644) (lf 1204243)) (node (lf 1548467) (lf 7896134290838605381660) (lf 1548467) (lf 1548467)) (node (lf 138003407855819) (lf 105012756545548) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224522429) (lf 909828284765110280) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10268893333) (lf 15033983072) (lf 10268893333) (lf 10268893333)) (node (lf 67623924949035) (lf 138552290541646) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 990896932388569124) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 7453313345080875483148) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3326269) (lf 747687702660694052) (lf 1597575)) (node (lf 1564823) (lf 85771570872336) (lf 1564823) (lf 1564823)) (node (lf 50033081278475) (lf 963883575726997582) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960527) (lf 105015977476156) (lf 7449960527) (lf 7449960527))) (node (node (lf 42332338626565) (lf 3211625) (lf 828760192534904882) (lf 42332338626565)) (node (lf 90068884532267569981440010) (lf 83568521478168) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981902380672499858) (lf 14965850120) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528440295481) (lf 1062970471157170268) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161436819) (lf 927848735823216664) (lf 111057654333510) (lf 14161436819)) (node (lf 65424633159703) (lf 119858445107246) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718605901) (lf 828743699524943892) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105595) (lf 129749620391944) (lf 2105595) (lf 2105595))) (node (node (lf 10537361555) (lf 1080971124630487086) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 138553498501216) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925283) (lf 122606687125542) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 990868890010042380) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 8707691955289546227748) (lf 4630683653)) (node (lf 10805813393) (lf 136349106503696) (lf 10805813393) (lf 10805813393)) (node (lf 51132458688581) (lf 8855446079352376918102) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657386792662171752) (lf 115461539381316) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973579) (lf 3506545) (lf 8707709980683172020280) (lf 1140973579)) (node (lf 11745452175) (lf 9298167903037351002136) (lf 11745452175) (lf 11745452175)) (node (lf 12618104422856248672278) (lf 860268902083624972) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255332443) (lf 76972793364488) (lf 8255332443) (lf 8255332443))) (node (node (lf 702645114753925252) (lf 981891931620196380) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524816023607) (lf 105565599039546) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218715) (lf 1004418175557320724) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067577) (lf 6567707499954620760076) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237020685) (lf 1008913531397734458) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898730652) (lf 8265006136212335362102) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274567) (lf 93464864260138) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 738671707447132180) (lf 3522845) (lf 3522845)))) (node (node (node (lf 91269532598407) (lf 3162451) (lf 8117477209723059650596) (lf 91269532598407)) (node (lf 1351717) (lf 7084252369413516525592) (lf 1351717) (lf 1351717)) (node (lf 12322920488879339913230) (lf 12818571332) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7718199347) (lf 122609103093830) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 3383707) (lf 990893080071340088) (lf 13892968591)) (node (lf 1466419) (lf 9297942725255005323292) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 860290892316508172) (lf 1794139) (lf 1794139)) (node (lf 68727732019261) (lf 1062939679260966920) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429642887) (lf 1335372) (lf 14429642887) (lf 14429642887)) (node (lf 1581241) (lf 131954281152576) (lf 1581241) (lf 1581241)) (node (lf 1827031) (lf 860288694903832612) (lf 1827031) (lf 1827031)) (node (lf 17248821441) (lf 738667311682322444) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506840682637) (lf 963883583041880142) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559225) (lf 1008908577555513402) (lf 12953559225) (lf 12953559225)) (node (lf 7181262891) (lf 105015306387506) (lf 7181262891) (lf 7181262891)) (node (lf 3260711) (lf 8117369114535909539860) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 1062930883168206868) (lf 155655)) (node (lf 778255) (lf 1135026965952036954) (lf 778255) (lf 778255)) (node (lf 47834057990151) (lf 117653516222540) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788191944845590604) (lf 101161445670968) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10403029131) (lf 3408225) (lf 909818391173873702) (lf 10403029131)) (node (lf 12416508069) (lf 9297942723055982067736) (lf 12416508069) (lf 12416508069)) (node (lf 63228026216531) (lf 101159298072584) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896951) (lf 1062960575552520266) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570207763) (lf 981891930814890000) (lf 120952453644356) (lf 5570207763)) (node (lf 1548473) (lf 1134992876326518812) (lf 1548473) (lf 1548473)) (node (lf 8191345281055680184474) (lf 1062926485121916940) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104127525053) (lf 1062950674377408520) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12416458905) (lf 16644595832) (lf 12416458905) (lf 12416458905)) (node (lf 103916399583387) (lf 16107044948) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 90166933577764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 846753700323491852) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3440961) (lf 765702103586127908) (lf 1335443)) (node (lf 1318945) (lf 8264843985735028801552) (lf 1318945) (lf 1318945)) (node (lf 99740291179273090748661770) (lf 8043744299713359953998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 909830485197799484) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000833945388945089052676) (lf 3539307) (lf 909824986230325298) (lf 81000833945388945089052676)) (node (lf 1053937981793255562) (lf 1134990677303197720) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132995625029) (lf 115461539381256) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259417144) (lf 129755190755432) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 46731190542357) (lf 1008913529116033048) (lf 1062970465587003462) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 138550143057966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057749) (lf 1004406080929234964) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105535) (lf 945866977925742600) (lf 2105535) (lf 2105535))) (node (node (lf 12550627475) (lf 107214598144054) (lf 12550627475) (lf 12550627475)) (node (lf 1423205656064114716) (lf 7084369475098456277038) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1876069) (lf 1004413778718703654) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 8117477196528920117260) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 8117414159328276348964) (lf 11074183301)) (node (lf 12953329817) (lf 7896026197850478526480) (lf 12953329817) (lf 12953329817)) (node (lf 51132458688525) (lf 9298167939321234718810) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194349) (lf 120952655151172) (lf 16175194349) (lf 16175194349))) (node (node (lf 3154239499) (lf 3424633) (lf 990893079265837112) (lf 3154239499)) (node (lf 96218744414351) (lf 105563585773596) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577650839) (lf 738667311078342668) (lf 16577650839) (lf 16577650839)) (node (lf 16980599027) (lf 846758097832804360) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 11678277678) (lf 3691192343) (lf 3691192343)) (node (lf 1405189058732695606) (lf 117660227125306) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 138553499295962) (lf 105013293416468) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658034801) (lf 666609715362562060) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280084) (lf 105558753960000) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 927841584434233398) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 909820589593149482) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 8707601874500905631764) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9739988966106397196292) (lf 3424597) (lf 8707854084876131860516) (lf 9739988966106397196292)) (node (lf 1315106069256880132) (lf 95667712540696) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998050958) (lf 12818645087) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990835) (lf 120959097602118) (lf 1990835) (lf 1990835))) (node (node (lf 18143082815497) (lf 3506559) (lf 909830483788464188) (lf 18143082815497)) (node (lf 11289668611578869858322) (lf 837755298235498524) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 67626072694811) (lf 105012756267020) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227422780) (lf 828755793682972680) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 13745439023113) (lf 13826023502) (lf 13745439023113) (lf 13745439023113)) (node (lf 2039993) (lf 688204) (lf 2039993) (lf 2039993)) (node (lf 1585320401457348640) (lf 105014366863396) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195139) (lf 747674508521160716) (lf 3195139) (lf 3195139))) (node (node (lf 121508719730837) (lf 1080977173353726030) (lf 121508719730837) (lf 121508719730837)) (node (lf 17248559289) (lf 1008911876090331200) (lf 17248559289) (lf 17248559289)) (node (lf 15906726091) (lf 122607492448306) (lf 15906726091) (lf 15906726091)) (node (lf 3195179) (lf 828743699860488212) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3309881) (lf 909808495569223700) (lf 1106053)) (node (lf 1319055) (lf 1117024662070427760) (lf 1319055) (lf 1319055)) (node (lf 12027736546106338197510) (lf 981902372551442508) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135039063399416036) (lf 1004418177973239864) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624270987) (lf 3514795) (lf 6936804527508742930474) (lf 13624270987)) (node (lf 1400875) (lf 8264961083723387158552) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 105015977410568) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130743) (lf 115461539561554) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 10200834072) (lf 990902974870536260) (lf 10134659219)) (node (lf 1548437) (lf 9298167905236374257692) (lf 1548437) (lf 1548437)) (node (lf 1810525) (lf 1004392886789505044) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 945859281344233480) (lf 1056863) (lf 1056863))) (node (node (lf 1946378251) (lf 16913031292) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150620029098) (lf 131955757547606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 1062972118612672548) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 846753702739410956) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3547567) (lf 8707664933691781955620) (lf 872488965)) (node (lf 6509830173) (lf 105562780467216) (lf 6509830173) (lf 6509830173)) (node (lf 120410416439435) (lf 9150593980134220103758) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 122608163815484) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720901) (lf 3309933) (lf 1062947375842623538) (lf 86321394720901)) (node (lf 25841409253391) (lf 9298086838244058185752) (lf 25841409253391) (lf 25841409253391)) (node (lf 1531274456545771588) (lf 120952655151112) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2105593) (lf 738667307118723080) (lf 2105593) (lf 2105593))) (node (node (lf 10182981044251920580612) (lf 10469531676) (lf 8707809069770579001418) (lf 10182981044251920580612)) (node (lf 135801968320663) (lf 113261912113206) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057693) (lf 122605479165972) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 990907372917112840) (lf 2056383) (lf 2056383))) (node (node (lf 14698373275) (lf 981891933365026870) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472891) (lf 864786791604420654) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693637) (lf 105014501376038) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 945832894541742092) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543577607) (lf 3342667) (lf 909817289648930852) (lf 1543577607)) (node (lf 303139) (lf 1116971880478769168) (lf 303139) (lf 303139)) (node (lf 59928551661581) (lf 105012756471820) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248952557) (lf 6980100164) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 3187075) (lf 1062950674377523256) (lf 5301985295)) (node (lf 1433745) (lf 117658213859356) (lf 1433745) (lf 1433745)) (node (lf 15101255833) (lf 1004393985764278284) (lf 15101255833) (lf 15101255833)) (node (lf 16846315739) (lf 1062930883167813640) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 13087719478) (lf 5838921751) (lf 5838921751)) (node (lf 12416639129) (lf 136351925076026) (lf 12416639129) (lf 12416639129)) (node (lf 138553499295900) (lf 1062930883168428052) (lf 138553499295900) (lf 138553499295900)) (node (lf 8657969217) (lf 6125057699778824273932) (lf 8657969217) (lf 8657969217))) (node (node (lf 86322065875085) (lf 117660831105100) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 1135007169977679926) (lf 1564855) (lf 1564855)) (node (lf 66528037642341) (lf 105014769811498) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195173) (lf 747678906701889556) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188963496839159812) (lf 3473751) (lf 8707691956389057855526) (lf 1188963496839159812)) (node (lf 1368103) (lf 10201169944) (lf 1368103) (lf 1368103)) (node (lf 16175079631) (lf 122604941836296) (lf 16175079631) (lf 16175079631)) (node (lf 16846315699) (lf 6980100166) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971784712) (lf 117660831105059) (lf 1062952873400762428) (lf 1224996691971784712)) (node (lf 12282388627) (lf 8265006121918684200988) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357895706) (lf 909804096918732812) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599021) (lf 846774590507466760) (lf 16980599021) (lf 16980599021))) (node (node (lf 31338296188949) (lf 1597524) (lf 31338296188949) (lf 31338296188949)) (node (lf 136902151184537) (lf 16107044940) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843421) (lf 90166329393188) (lf 1843421) (lf 1843421)) (node (lf 3285391) (lf 765688909446594572) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939732) (lf 119859854393428) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 581699) (lf 927847081992372288) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 990896933328093234) (lf 16846250187) (lf 16846250187)) (node (lf 3359023) (lf 828743702276407316) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3178813) (lf 990873288862040084) (lf 1597573)) (node (lf 1269903) (lf 6715299469142098378768) (lf 1269903) (lf 1269903)) (node (lf 58829174317131) (lf 1080987063388209228) (lf 58829174317131) (lf 58829174317131)) (node (lf 138554573168868) (lf 101162049855544) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 93463186538538) (lf 7453250302387237781643)) (node (lf 10994520702000933650442) (lf 9297996766251510611992) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102158438020456222074355730) (lf 6375899144) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781943) (lf 1062972121699680338) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 878297595049787416) (lf 1062964968028782660) (lf 12013723795)) (node (lf 31339772796967) (lf 11677564974) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 1004396185324437524) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 111055641018376) (lf 974959) (lf 974959))) (node (node (lf 3959644171) (lf 107214061338670) (lf 3959644171) (lf 3959644171)) (node (lf 1548349) (lf 136354072559706) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 860288695038050342) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 76972793823244) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 7453313358275015016484) (lf 1409392645)) (node (lf 4362346513) (lf 117657408552976) (lf 4362346513) (lf 4362346513)) (node (lf 981897982089117834) (lf 1008926169741606996) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 14965850180) (lf 1974385) (lf 1974385))) (node (node (lf 85771571798154) (lf 3408241) (lf 846777889579302968) (lf 85771571798154)) (node (lf 11142328850567594852390) (lf 8265123213309972791320) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1761367) (lf 14966128648) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 76970377445384) (lf 2056315) (lf 2056315))) (node (node (lf 10537312403) (lf 864780749122306076) (lf 990907373722501202) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 123157516910646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718491165) (lf 909832138022010900) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958111) (lf 129749620686856) (lf 1958111) (lf 1958111))) (node (node (lf 33537051025421) (lf 1135014320695902262) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953559197) (lf 9150593962542034059310) (lf 12953559197) (lf 12953559197)) (node (lf 15906676901) (lf 860288695306485802) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 6125057704176870785044) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3408207) (lf 1062939679261229092) (lf 4764917767)) (node (lf 1351843) (lf 8265123208911926280208) (lf 1351843) (lf 1351843)) (node (lf 1695823) (lf 105014367084580) (lf 1695823) (lf 1695823)) (node (lf 7986896979) (lf 129749620613188) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222795) (lf 3416479) (lf 8707773031077955321912) (lf 11745222795)) (node (lf 1974465) (lf 136349911810076) (lf 1974465) (lf 1974465)) (node (lf 2040033) (lf 1004400582834143244) (lf 2040033) (lf 2040033)) (node (lf 16846119099) (lf 90164517175304) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429659287) (lf 13087752250) (lf 14429659287) (lf 14429659287)) (node (lf 136902151184567) (lf 12885590080) (lf 136902151184567) (lf 136902151184567)) (node (lf 778327) (lf 860280998322323492) (lf 778327) (lf 778327)) (node (lf 17249050849) (lf 738667309266403340) (lf 17249050849) (lf 17249050849))) (node (node (lf 121508719730843) (lf 131954482479180) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705601592) (lf 7600923351756606799930) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1621361844068098148) (lf 1062972119015325738) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3326245) (lf 6789167512429386874900) (lf 3326245) (lf 3326245)))) (node (node (node (lf 5033271307) (lf 3440987) (lf 91264163282982) (lf 5033271307)) (node (lf 10847144912192639614982) (lf 119856968712216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1843345) (lf 105014366601224) (lf 1843345) (lf 1843345)) (node (lf 2072825) (lf 129757338239046) (lf 2072825) (lf 2072825))) (node (node (lf 10805715085) (lf 13087408144) (lf 8707773033276978577468) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 85767544733724) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 1004418175020449804) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180221) (lf 1062947375842476040) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10330320810210796666888) (lf 14631329882) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 67624059232307) (lf 119860592590926) (lf 67624059232307) (lf 67624059232307)) (node (lf 843877) (lf 1004413778584485924) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 7748434228663000907788) (lf 3350935) (lf 3350935))) (node (node (lf 270363) (lf 131954482479188) (lf 270363) (lf 270363)) (node (lf 1728707) (lf 1135012667535818816) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 122607492726834) (lf 1941613) (lf 1941613)) (node (lf 3506479) (lf 7453331363877431509012) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 286725) (lf 3277107) (lf 909808493555908628) (lf 286725)) (node (lf 221199) (lf 1135024766928781398) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 963883575726948428) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 110016824881924623630630988) (lf 105015709040696) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5033517067) (lf 3277149) (lf 945847186716409894) (lf 5033517067)) (node (lf 15503646887) (lf 6715398552731947221016) (lf 15503646887) (lf 15503646887)) (node (lf 50033618231379) (lf 105015306240008) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147507) (lf 111063493050442) (lf 8121147507) (lf 8121147507))) (node (node (lf 1543675923) (lf 927848735286345744) (lf 8707854098070271393852) (lf 1543675923)) (node (lf 12013838485) (lf 8265069172313467502620) (lf 12013838485) (lf 12013838485)) (node (lf 120410684874907) (lf 76972794044428) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980484317) (lf 945857082320945160) (lf 16980484317) (lf 16980484317))) (node (node (lf 12416393367) (lf 16107462768) (lf 12416393367) (lf 12416393367)) (node (lf 67623924883483) (lf 14362001492) (lf 67623924883483) (lf 67623924883483)) (node (lf 942183) (lf 990882084351082532) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 8117396131735627300876) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204363) (lf 3350935) (lf 747687702794911780) (lf 1204363)) (node (lf 1826967) (lf 6862891436130552741904) (lf 1826967) (lf 1826967)) (node (lf 58829174300683) (lf 981897974504915022) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449731119) (lf 122608163520572) (lf 7449731119) (lf 7449731119))) (node (node (lf 42333143965709) (lf 3260777) (lf 7453313365971596410930) (lf 42333143965709)) (node (lf 129204361715851) (lf 981868287690899480) (lf 129204361715851) (lf 129204361715851)) (node (lf 1089988771729391762) (lf 111063492804616) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926621024313) (lf 1062970465587028060) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 7748434236364146507923) (lf 107212584943640) (lf 1062960569982206022) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 123156980039726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398229021) (lf 860288693830090772) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105591) (lf 115454224416776) (lf 2105591) (lf 2105591))) (node (node (lf 10537361547) (lf 1135014320159031342) (lf 10537361547) (lf 10537361547)) (node (lf 1423172670715281436) (lf 136355548954736) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1990851) (lf 105014501097510) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 76972793839628) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 846766894463025188) (lf 4630814725)) (node (lf 12953329821) (lf 138548129792016) (lf 12953329821) (lf 12953329821)) (node (lf 59928551710789) (lf 9298167937122211463254) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723052) (lf 115455096930372) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1140973575) (lf 3539313) (lf 101159767932984) (lf 1140973575)) (node (lf 16040452267) (lf 95667980976156) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248573974) (lf 666609717040283660) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255332411) (lf 1062926485121237000) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237015) (lf 1008913529384468508) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 12482871354) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890977949) (lf 990896931314827284) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067569) (lf 6789068428839538032652) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569877) (lf 1116994973108994106) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564735) (lf 9298023804341949300790) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 122606955561002) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 7748371182666264117268) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271623) (lf 3195219) (lf 909817291662245924) (lf 13745036271623)) (node (lf 160531180961796) (lf 7600761203478323494936) (lf 160531180961796) (lf 160531180961796)) (node (lf 16040714443) (lf 122610311200831) (lf 16040714443) (lf 16040714443)) (node (lf 2023667) (lf 115461539381318) (lf 2023667) (lf 2023667))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 8707854095871248138296) (lf 7600842263877932630150)) (node (lf 32439284424723) (lf 7084369465202851627036) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398278219) (lf 105012756250636) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889492541) (lf 828753594659684360) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429905047) (lf 622659) (lf 14429905047) (lf 14429905047)) (node (lf 12953526425) (lf 136352327729216) (lf 12953526425) (lf 12953526425)) (node (lf 1827023) (lf 1004403882979688484) (lf 1827023) (lf 1827023)) (node (lf 9482761497348356702400) (lf 8707601870102859120652) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 121508719763613) (lf 981897981551394894) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953559201) (lf 1116994970223018042) (lf 12953559201) (lf 12953559201)) (node (lf 109412288176133265261412394) (lf 97862910771250) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3309863) (lf 801722104512135188) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548871) (lf 3424567) (lf 990873288056553492) (lf 548871)) (node (lf 86441664369572614215221262) (lf 1080987068958376032) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687883271) (lf 119852807913548) (lf 56630687883271) (lf 56630687883271)) (node (lf 139104396091627) (lf 122607895101496) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476770955) (lf 3440993) (lf 945847188192903206) (lf 11476770955)) (node (lf 1515687) (lf 6863008534118911098904) (lf 1515687) (lf 1515687)) (node (lf 50033618214931) (lf 105015708942344) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 1062960569982378058) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422773267) (lf 1008913528579162128) (lf 6979895364) (lf 3422773267)) (node (lf 1515685) (lf 8265123215508996046876) (lf 1515685) (lf 1515685)) (node (lf 9224371956933029675162) (lf 1062972117002059788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513899808129212) (lf 103358656905224) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 828750302635278484) (lf 16912449571) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 138001394393259) (lf 16643981396) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 122606553202724) (lf 1892581) (lf 1892581)) (node (lf 3457291) (lf 7453331359479384997900) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1597587) (lf 3473729) (lf 6936777502612443775012) (lf 1597587)) (node (lf 2214830105) (lf 95667175669776) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233316286277107722) (lf 8265105228598277226574) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 945860937725395004) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887797105876965343236) (lf 3178861) (lf 945853783786160178) (lf 9887797105876965343236)) (node (lf 1053944578863022218) (lf 927825091759816728) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995624981) (lf 115455096930312) (lf 51132995624981) (lf 51132995624981)) (node (lf 2040055) (lf 129749620686943) (lf 2040055) (lf 2040055))) (node (node (lf 10182728842672787832836) (lf 1080971123154092056) (lf 129749620686918) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 102266795671606) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555767837) (lf 81368424374292) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 990902974870536200) (lf 2056439) (lf 2056439))) (node (node (lf 14698111123) (lf 927848737836482614) (lf 14698111123) (lf 14698111123)) (node (lf 1423205656265465884) (lf 837765193840148526) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7315726437) (lf 945860936248999974) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 909804097522712588) (lf 3326229) (lf 3326229)))) (node (node (node (lf 90169886736517) (lf 3162443) (lf 846766896878944292) (lf 90169886736517)) (node (lf 12953329809) (lf 9150404794865009737744) (lf 12953329809) (lf 12953329809)) (node (lf 59928551710733) (lf 9150666047623862812768) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194349) (lf 122610311200836) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301723147) (lf 3449251) (lf 101162049634360) (lf 5301723147)) (node (lf 131403384971431) (lf 10469605404) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553951382) (lf 1004392886252634124) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 81368424022024) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 13087653934) (lf 5838675991) (lf 5838675991)) (node (lf 1405189058262908952) (lf 119859250413626) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 123160135155868) (lf 81370840555540) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658034785) (lf 7453151215494289850380) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280076) (lf 113262784528460) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 8265069186607118663734) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 945860936517435434) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 6789149498030877360148) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188959098322862084) (lf 3359063) (lf 1062939679261524004) (lf 1188959098322862084)) (node (lf 1315106069256880132) (lf 100065759117336) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1843407) (lf 129755190755423) (lf 1843407) (lf 1843407)) (node (lf 16577880275) (lf 120952655151174) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035172900632860393480) (lf 3539327) (lf 945859281344299068) (lf 10035172900632860393480)) (node (lf 11289920813158002606098) (lf 864776895462899740) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357961290) (lf 76972189859852) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672121417788) (lf 93463052107784) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759301653) (lf 688163) (lf 31337759301653) (lf 31337759301653)) (node (lf 16711622809) (lf 14362001484) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450695200) (lf 90166329376804) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 7748380185467472363532) (lf 3219847) (lf 3219847))) (node (node (lf 121508719730829) (lf 1135020368882270286) (lf 121508719730829) (lf 121508719730829)) (node (lf 9445602264933595545760) (lf 1080969471202000960) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726059) (lf 909832140035276850) (lf 15906726059) (lf 15906726059)) (node (lf 3244331) (lf 828743699994705940) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 8707773011286746021908) (lf 1138821)) (node (lf 1564833) (lf 1135039060579942512) (lf 1564833) (lf 1564833)) (node (lf 12027736550504384708614) (lf 1008923970718318668) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131957302051044) (lf 990896933730746424) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 11476885643) (lf 3539297) (lf 828755794488393770) (lf 11476885643)) (node (lf 32438747488267) (lf 7084387477402337886232) (lf 32438747488267) (lf 32438747488267)) (node (lf 102157552558725185994768402) (lf 122608163454984) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880279) (lf 122609640210514) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 10939990040) (lf 111057654333508) (lf 10403094675)) (node (lf 1351829) (lf 100067235512366) (lf 1351829) (lf 1351829)) (node (lf 53332555817045) (lf 860278798225293332) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007735) (lf 990895278289027080) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 878301994572759086) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 138552827412566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 860280998456541222) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 8707709956493916209164) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 6936804524210208047140) (lf 1409359877)) (node (lf 2214797329) (lf 9664299024) (lf 2214797329) (lf 2214797329)) (node (lf 129206509461643) (lf 981902372551442516) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911023) (lf 1062954528037240892) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 3342701) (lf 8117477217419641045042) (lf 702640716170477700)) (node (lf 61026049810471) (lf 981868287690965016) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544200348022960848916) (lf 122610311200776) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17249018041) (lf 747674506507681800) (lf 17249018041) (lf 17249018041))) (node (node (lf 10182981046450943836164) (lf 13087506460) (lf 990902975675990090) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 12214501430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556749) (lf 105013293137940) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023663) (lf 115455700910088) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 1008906383028650038) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 9298023799943902789678) (lf 12685107357) (lf 12685107357)) (node (lf 7315693605) (lf 1062954526560845862) (lf 7315693605) (lf 7315693605)) (node (lf 3244315) (lf 990868890815528972) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 945846087204765732) (lf 2617319431)) (node (lf 319523) (lf 1134986279256686608) (lf 319523) (lf 319523)) (node (lf 59929625468941) (lf 122605479125012) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974509) (lf 14966128708) (lf 1974509) (lf 1974509))) (node (node (lf 9731956875) (lf 3219847) (lf 7748542339243313807416) (lf 9731956875)) (node (lf 1974447) (lf 119857237147676) (lf 1974447) (lf 1974447)) (node (lf 2040023) (lf 860280996711710732) (lf 2040023) (lf 2040023)) (node (lf 16846315707) (lf 765702099425329160) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893331) (lf 12482723875) (lf 10268893331) (lf 10268893331)) (node (lf 16711622839) (lf 138550948364346) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1062972117538930708) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 6567779557548658819084) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506572230805) (lf 119859854393420) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 8265105215404137693238) (lf 1564847) (lf 1564847)) (node (lf 1621357445551800420) (lf 122606955855914) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227941) (lf 8117315071340380995604) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138699) (lf 3490135) (lf 846767993974652966) (lf 1138699)) (node (lf 30239724199943) (lf 113259898847256) (lf 30239724199943) (lf 30239724199943)) (node (lf 15101190289) (lf 105013292728328) (lf 15101190289) (lf 15101190289)) (node (lf 16309182643) (lf 14966128710) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971768328) (lf 878287698908119056) (lf 103361072906300) (lf 1224996691971768328)) (node (lf 16308953267) (lf 8855301932278463594524) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825607806998102042) (lf 1004413776973873164) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599005) (lf 97861098684424) (lf 16980599005) (lf 16980599005))) (node (node (lf 31337759285257) (lf 14362632278) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 16643981388) (lf 1531963) (lf 1531963)) (node (lf 15101304993) (lf 122606552924196) (lf 15101304993) (lf 15101304993)) (node (lf 3293443) (lf 6936777489418304241676) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939724) (lf 123151745450019) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 614467) (lf 7896134310629814681664) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 990889780932476978) (lf 16846250155) (lf 16846250155)) (node (lf 3408175) (lf 8707691946493453205524) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3244349) (lf 8707854076080038838292) (lf 1138823)) (node (lf 1564827) (lf 7084234350616960499728) (lf 1564827) (lf 1564827)) (node (lf 43435877294091) (lf 1117015860944044108) (lf 43435877294091) (lf 43435877294091)) (node (lf 1957999) (lf 122607895380024) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3309923) (lf 93465468239914) (lf 1155085)) (node (lf 10994736881380318601250) (lf 864774696439644184) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605361377491) (lf 14965833736) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 120959097700444) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 837759151089598488) (lf 120953259130948) (lf 14161207443)) (node (lf 31339772698647) (lf 113261375242286) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398294605) (lf 860285395295158292) (lf 51133398294605) (lf 51133398294605)) (node (lf 974943) (lf 115454224400392) (lf 974943) (lf 974943))) (node (node (lf 6107127819) (lf 963877534318641198) (lf 6107127819) (lf 6107127819)) (node (lf 35738222026781) (lf 138553095848026) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 860290894061338662) (lf 1892515) (lf 1892515)) (node (lf 3440913) (lf 1062926485121695756) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 7748461263454904713252) (lf 2483134469)) (node (lf 6509830161) (lf 119856431841296) (lf 6509830161) (lf 6509830161)) (node (lf 1053955576127045770) (lf 1080987063388209236) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856946281) (lf 111063492804676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85771370446980) (lf 3441009) (lf 7453331383668640809016) (lf 85771370446980)) (node (lf 11142328850567594852366) (lf 9298140881439586730008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426781003847) (lf 129755190755336) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615731) (lf 76970511663112) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537345173) (lf 927848736091652124) (lf 1062964968028962898) (lf 10537345173)) (node (lf 9076653868811560468630) (lf 131953610063926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105181121531399715726983244) (lf 909808494965243924) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1958079) (lf 6051198665889813790732) (lf 1958079) (lf 1958079))) (node (node (lf 33537319477269) (lf 864793393975787578) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980123837) (lf 837769591886659638) (lf 16980123837) (lf 16980123837)) (node (lf 1876133) (lf 860290894329774122) (lf 1876133) (lf 1876133)) (node (lf 3440925) (lf 6789140490831622602772) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 909817289648947236) (lf 4765048839)) (node (lf 1368227) (lf 9150593946049359642640) (lf 1368227) (lf 1368227)) (node (lf 61028197556295) (lf 105014501302310) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986896947) (lf 129757338239044) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706443) (lf 3506557) (lf 8117513249515194957880) (lf 13892706443)) (node (lf 1974417) (lf 138548935098396) (lf 1974417) (lf 1974417)) (node (lf 1843353) (lf 860288693293219852) (lf 1843353) (lf 1843353)) (node (lf 9298289549712696230074) (lf 909817289648668680) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 12886237248) (lf 12282159251) (lf 12282159251)) (node (lf 12416639129) (lf 117660629778496) (lf 12416639129) (lf 12416639129)) (node (lf 778319) (lf 1004396186398179364) (lf 778319) (lf 778319)) (node (lf 17249050817) (lf 738667309400621068) (lf 17249050817) (lf 17249050817))) (node (node (lf 88521223348365) (lf 138551552344140) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 864793388674187322) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 860288695843356722) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 765693305077186580) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2885804043) (lf 3473755) (lf 990883183661187110) (lf 2885804043)) (node (lf 12282355879) (lf 123155503644696) (lf 12282355879) (lf 12282355879)) (node (lf 1974417) (lf 90166329114632) (lf 1974417) (lf 1974417)) (node (lf 2040037) (lf 945866978798223434) (lf 2040037) (lf 2040037))) (node (node (lf 10805715085) (lf 878297594512916496) (lf 8117513251714218213436) (lf 10805715085)) (node (lf 1515699) (lf 981870486714155036) (lf 1515699) (lf 1515699)) (node (lf 138003542139083) (lf 990896930777956364) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067049149) (lf 846777889042399240) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10330428900450345598996) (lf 15033172003) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064422427) (lf 123159127523406) (lf 33539064422427) (lf 33539064422427)) (node (lf 876645) (lf 945860936114782244) (lf 876645) (lf 876645)) (node (lf 3482023) (lf 6936804511016068513804) (lf 3482023) (lf 3482023))) (node (node (lf 270359) (lf 138551552344148) (lf 270359) (lf 270359)) (node (lf 55531042086981) (lf 8855446067257749012544) (lf 55531042086981) (lf 55531042086981)) (node (lf 68727060930667) (lf 1062954527366152242) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522863) (lf 8117414150532183326740) (lf 3522863) (lf 3522863)))))))
set_option maxRecDepth 524288 in
private def p32464 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7343e2c8350f89488e1209210a4430684365848709e5487e125818ea0af1b4c1ca4fc79f8e415c7e184af20b115ce2ac8572a43b18ac31485aaa4370f540ad8336a43315643a7856f0d52485e44788cd919e233290ac559046a14bc2b7521387e6011409a889d080d129e33b84a6a41f483c56e44a7824a129a7c8cf911e9212c47c652118ab21d5c2b791ab07c1483e5b3839f16a90e5e1e98396a41b084410d818ea4170864113818ea41347fc121821b03e9481e08d84a8a40b15942b084e2a407158c2b284a2a403173c2e6874085df096c17751ff8486063a8fec3fd0236129a835c6d3072d3f1e8358fc7095a3f22835c4b3096241aa8d1c75b234547ee3af83eea3f30ff425351f78b8a01642ec91f580e24536454878b91121e2a39cc73b0e7245328c8c3d1049a0efc1f747f5a3221fd28f9c0c905810e661e98398a3e30f4c3698398a3df06a40fb51ed8bf2026c15751eb8b6217628f4c6370c6616aa201c3f308053ec612c807b05453eb67d68fb11f36111c7dc4fb19f5a3ec42228f9ea3cf16c42034fb188963eb67d88fad08a23e628f2d1870f25478e3a386eca3c311342249120a3bf01048ed51dd84b2021c15151db8b6a102241fc889107d1eb644487ac913b21043d7c8270f5d1fbe22884531d8d1b7e2c885930dbd09461e8876504a20fba3d0c75f0e1d1a3611f87530ab2188c1e780c906ee222c44888e511861f1c3fa88e30f4223048ec82c101e603d43238649052a171c02b807b006a178c2d782a30fe61fbc44488c90eee22743f180130b1a09f40a8868d041e1c8c0c886bd0731476631183cf01920afa292c7470d82181429286ef0c8e22f646d88dd1179475e3a583de8ae315643a98570a3ab101430285d6a3a700e413551d18b6e178c12c807b04de0a848c387d2a39f20043d351cd810e0a82400c8d51001472e5b986051749472609284aa86570f3419551c78076101403691c58f0a20e28d4c3c92351470e01d8404a383024421e51bf8aca058401881a5045546f647287f4a37715642b881cb237322343dec8dd0f7946de8c8885a81831b3c36685aa817b02f400b80c0a36b024421f51b38bea10fc21d80290daa16aa8d8c20701e546be36885490e1d46b60488440a35720c4449c895112546a612083e2a34f01240048030a34b0f4c36d91a38c521d020fdc56307a61b743a041f983f208440fd426d8b6609b28d0c5cb00be105a8cfc26b233b01bc46bc7d50f0b235c3c2519b80b205ac0385199820202ea8cbc6d30e81465645987d690df21bc47287b0a31b210c41b426984aa09a2137c255007e09ba8c4c405230b18348bec83b116723244594779907e1de48bbc7db04d545d634f8167067545be3e9826a909f213c46a8836a2cf08d4107856f0f8e2394445502b826e40963ec87ab91721eaa452c4f5041e21ec46e87c8900b213c46a879290071ed444a88d08fd71b442874773811e02da3b5c3fb0ed51dbe2f0844b0c191dae2fc809b087d0eae18982a5861e3faa004c117022a08aa003c0c301d2032c064916f001245d48bb803b007200dc0198007000a000c7e1905d0cae030405d861903d2023c04886e1208e40ac82a85e520b64094185828f206240e41bc916710060a943b787eb0fde22943b58773103a20141d582f105da16041a285d8a04b00ec01c9025232a414a8bbc033007602ec04780c1006e0c5c698900d0b7a195c30c861705220a2c1e185e905a20b8c3af824707dd21a62ec87dfa3121f7a004c0c9019603a400491748fc3159c31c846c80131f8401d8039006e3f0c01980c1017607ac047809120b240ac82a844b230a45dc00447e18fc2465a004c009000645f23f0c317007600dc01980bb011e3f7c3f088688fdb056c1aa818e8fc346343f0876f0fda46128cbc03b006e1fa618b900a8efb1df43f451958012001c00085cb04f610548bdc7e7109722244255175a2f645d2457c8af0fd5464e391864911c6464647288baa31f235442748438ed6210a8c6c0070002171c13d518b9086462646a88a290b3230c42c518791aa1faa8c2c0070006178c150518382ba08aa434c28b1fa51dd63ba8868a303171420a517f8ede22928bcc28b2101201e3ba8806908b1dbc422516f836e03a40199179036e45bc8bd517d8bc210b28bdc03b006a00dc18b8f4aa2f303048ba517790a61fca8bac03b007245ce01a8f5c915f2354457517191ae1f828b7c0330181214e3bc8852a2db1f8446b87eca2d71d34355480390061fb4003800500060bc42c482a4a2d323543ef51678b0e1614003800500060bc41529165900a458e46487eea2c303dc8afc8910c3b230c3d0416182c2059401846198c3a164430c515d82c6057c018515b82b2055c01851598da206ac2874781819203d21f0c3c907c11dfe31187530ab6032411f8571111622443c0877f10f21e8446084f501e6113c32342cd84be0b3415451578426086c0fb5155a2aa433422490d8a2ab113422990c8a2a7069c0d58440a2a3454486e845521914546227844921a1453e22a90eca29b075c0f0822aa297097c012859d0511452610a821d03ed3e4e7c98f9708a6441a7c9c45508a23e4a135c25504d5451e396872503520e5a8a2c06100c608aa79fd145228e00d401c8f3ea28f4514764803f1d65451601b803d00863ad28a1c24107bd) (ReplayFast.packedGroup 6 0x4af6058860d0f3622da34bc6970e814aee20d92b98c4e118a338c6710e814ade31382bea56b1764959d17f0fa9214e42987caa5631b442a2870ea55f032431191a2a4ef0e9493b52ada3c203ca943c23123120e8c94352ab819203ca954c74924a148461d29210a54f1b0c1c552a58bde0aaa8c1c56523054a8e3a583e10dde4a86456882a8f2b45fc3ca529f8f361f32929d2530c8d238631188e0916345fc45848e18eaa238294ec7b30f3d4a6e103926aa5331f744205297a2be15ca94ad1bd0f394a4e111818ea5231b2c20d84f4a51f03542325211846614d4908528d8dba144a945c12d02fd4a263478155098d4a1e36185350e924a1644688ad0dd94a0e0ad833aa4b3188492c5281819249aa93fc049017149ae1f0926501e5238693588c70c8d1f263de87c88f8b1f14470527d834213d293dc2ad073549e68d881cea4ef1d2c1f0527583561442939c62108c549c62db926fa49a49b68ca860c8c9704b40e646458c961c4c322526b846649a63aa83e0a4cf1bbc38c8646a4cb1e8c4185263848249863ab83e124bf20c44498572a4bb1d5c1f0525b91261ff292cc0cb08c5495e04880bea4ab073c8dc9250918f20cc4635253a3ce15ca914c7b5106148860cc86c1090e13ca8f9d25123cf224c46251e190b61e728efc6270581476e3ba883ca3af1b0427951d5a4a21bbc456888ca39b493c8af80f4a38f20fc3e551c38f22222a8ddc7770f9545868b0924ea367083c44d51a381e6191c3d288c6a33f032c07a51898e9214d4928468d87a61a328c0c5af23a9459e2ac9166a2870fcc8c4477f8a321dfa0ffc68903fd23be11a91ba91db0fcc8e348eb8072467a2b7c74f0add23a62b1922891cf156c91048e5889e4782471c45523bd237601d91e691b71b3c8d148d5879e47ca467c3c923ad23261f991da91870fcc8e148c18bca473244ac3f5230109b612a826c91130fec8d942ed84b60bb2133c25504cd0f8e1e483e2857f0f3c15f429f84b20a7a151c25905450a8612c82a088630fdc2184881847a1e02208c3f50821105e1fa8416865b0f34196427d84ae09f213dc25704f50b061e782c085770f3c15d442d87ee10b2194c3cd06510c9e1e68326857b0f3c15e429d84b20a72178c25b05e120d61e4914287bf0f241ef43dd87920f721edc3c907b510161f9840488130fcc204449987f21262209c3f5082510561fa8414892b0fe424a449d87f2127224bc3f9092d13c62ad84f089eb156c27a44638abe118a277c55b09dd1ee641a87b8811320d40444833906a20ca3ffc8350ffd1e9641a87a4841f225410747c3912a1f0a430c89510c1209e44a88808f4722543d147b5912a1ed2009c8270025209641388248fbb209c3ee479b904e1e6a3c6c8270f19202e413880a8eef22243bb479991121e623bdc8c30ef522e646188c090bf230c42f47fb91861fea436c8cf10d921ce4678872915b237446d487b91ba21ea435c8dd10d5215e46e88569033237440c47d191ca1f423c8c8e50f2121e6472887890b7239442d481791ca205a406c8e510191e3e45c878e910f22e4443482191722082409c8b91025068e46481a290a32324428481f9192207a3cbc8c90f2d1f3e46a87ce8ed323543b4486591aa2192391c8eb0e4522864778722913f239c391489b91da1c8a44cc8e90e451f4647187228bcf22b42f3458d913616323e7c8990b191f36450858c8f97227c2c6420f8f9e083a3e3c7cd041d1ee63e8820e8f6f1f2c10747918f8e083a0d1c7b703451e3e3dc81a281131e44044477b8f1e0222009c77b00251dde3bb80128ee31dc4009476d8eda004a3b4c76900250e261e5838887170f2c1c544f78ab613da279c55b09e513162ae84c48987157426144c78aba131a232c55f08c910ae1fb842a885f0fdc217442987ee10a224dc3f9093549462ac856e8ad715642b5456d8ab215b291dc563247548ce1209232a0af0f4c82b47eb8ac61faa8fdc3d123f541ae1e9906aa40f0ff4903519186ce4642927c23f0ae146a63ab91a8a3bb17948ee51c187f647028e4c677239146b61fd91aca49b16dc13751b587f646d28d0c3f5234145662a4915885a30f5c168446d8ace11b2154c26105510ab613082ac85570984155450b8ac6142a221c3fb088510f61fd843c88770fec21d433987aa0ce219ec3d506790cfe1ea833e89470ff4251439b87a60e6a1cac3d307290e4e1e983928513097c14442af84c20aba166c093059912ae1fe84aa894b0ff425244cf8aca133a19bc3d5066d0cee1ea833a85fb098c17e42b184c20ac221fc3fb087d11061fd844089530ff425443ef87a20fba289c5630a25143e2b1850e8a1b158c28645118ac614428a9c3fb22a548d61b19234a4070ff490151ed84c247b28bac3d522e9473e17791cf026d492e0bf9249911e1ece46787b2a48f13f411547c98f92083a922c52d2445490e0228406a48304dc91fc89d080d21de44a8876901f233c407523d80c208aa91dc1b30fd548e613186d30d9a0bf291bc0e101ba00c2203c3f3080d48d61ea869502b60cea919c5590eae15ba918c7570a5e04b490a91b9245948be1cf922e894f0ff4253522f8a5e488a916c233073e48ae0cb81cca45306cc06b822a83ff1d3c2ae9221090e21e443d88e511ba222c438856f03fe1312913c74f0a5e4854912c235112e)) (q (ReplayFast.packedGroup 6 0x369e41f84049b3b011c2dc8779081136663ee826a9a2f1f741344c5fa5ba0732196c32d1b69273603e87db0f3202c2196c32d1a2e27349c18d590b66317c6d78da1008e09ac3e987d5100245fc188830b1b3a3664089866505de0d149b48da69b3f4a641354c5fa70635642d9832d1a2e3684023826b0fb620fc3e98843023615d42028c5f1b5613e490384a50b4212f421d8da708ba320e2e2841098bf0cb468b8447089236dc66881eb0e0e15525fdc4f923590cb61968c8318be0cb49c793831ab2010c4e693a50fa61f6c40087ad025e4dcc9ca830d05fe1ae46cf8d99073e0e9417885810cb62fec3415373a71e317c9c18d5900864e943ed87ad025e06dc340939e9b2f01f40584c5f865a317c641cdb30966368262fc16b27661ae49c18d5926ba1f4c4218c831b6a4dcc2ba84e2865b4e8c6d9832d1b3e1c2c9d5432da7624e3c9d287d310024e0c6ac80430fb61eb409b813527524ebc6db8d970fae22cc4e68c5f07a60f1c1eb839f074a18243aa93b51b3a0bfc6cc82ed0cc6197c0a6832d101e2ebc3118898a76b4e3c9d293831ab2010c3ed87ad026a27341e983d506862efa9d8d38f274a1f4c40093831ab2010c3ed87ad026e04d44e693b11b3e0e7c1788d9905fe4ece6ce817719054ec64e6830d060a36746cc834305dd4ebe9d18db30e0e4eaa9d6c39f074a2fa29d5d38f2706356402193a31b664e943ed87ad026e06dc9cf53a9a70635642dc8da0a74f07bc1e253a3a71e4e0c6ac804319064e943ed87ad026e04d40e3817727454e969c1935d1ab14e8e6cf830d1b3927364e68d9f061a4e529d0c57509f215329cfc5750aa94e662f693658b76186a4e6d3990252085c10f83d1073a273466881f103862b324e6c9cd26ca36629cec36b152d27361e983d1271a36bc5a293831ab236d42d99399008609ac3ed87ad271e27349ce8136939b4e0c6ac8db50b664e64021826b0fb60e8c4e6939d896236829cdc3a316894e6668b831127294e5e4088bad8f6a05fa544c3d507ae0f445d6834715114e569c18292a7270f0c5664bfba7063564021826b0fae22cc0db8bfb1b3e071c6d987071b6e36846cb860d088e12c46d58daf09f215d42a74bfb8e121c2c6db8db31b2e14e430649cd8f5a4e3c9c18d590086095462f83d3078e0f541eb83d1026a04dc1178bfd17be2ed45e189cd0cfa065c0a68bfb268a204410780d1019a1dda9c8c66b0d054e3e086810b1b5e36649c6c3d307aa4e2e092867705f94dfe459860c9b2f178c9bf8d96a71322cc304538780060014151916505e14d961e983d1168a4e149b25383a7060c5c68b5383a7064e146cb82911b3a08941e9821702520c241898d991b3e0de4641818f02ee29c29c2c3d307ae4dda9c1c31319a20a446ce83d3042e087c1ea83d11b3e0c5c68b81f103862b245658acd068a0e84907867d15bd2d065b3834316814a961e983d725494e0603d80b0a6ff0f4c1eb85df0bc20ac404d8daaa6fb0de49bdc5e31f614de63cb87d6a6ef023c1545375826a40941365373897a369c9b8c5c526df016420b536d808604d49b5d02504d54da62e291eaa6cf0f5c1e882e2a6cb0de46cb53638cd6481a9b0c6230c8d49ae1e586c30fa119d63aa823d24d519c633a8670a6bf1b0c377535d8086099a9adc0d525714c5611f80cb262a15ca9acc07126af235c135535580ae00ec03891c508054d4e11d817f0f66223c2b95351836a1b7428752858e924a1206bc0d701b200c2932d26507c54b560cb86c3071106e63ab885b25a903be118888b11221e4430e81b901dd4d3e11f92daa69b053c34484c4a697457401882f506754d263108646a34f023c13091a6a68f472c5d05345868e05349a1c68b06594d060b384cea67f1a243554b39829a053c59c51399f5a239488a84552271047e091811f04554cf63028baaa6772a143028a80a67314c4299852b16190d9e1b3818ea66f06a41db81f0a3c71b0429091e2a66b0f4c0d4822aa66706a41cc5331848e4cbe1b291faa65b09fc168532b811e4c9a994d2f508094c9e2f782aca5870eec961525d84824972992c6cb24f94c8e0d4906aa64308f48ec8755237a20a41f152d784621d1c05392d6a58b1f44962527984621e8c3e19278a313029c8c4531f819646261189189263b457c07952cba59603ca98dc23f252e03d28e1c559029e470c2b9531980ae09f298bc23523114c1698281cca62b118c989c85f11214c46296823b250b4a1492852d9846e4b628eac74923a94c3e1fe83fb0a194c360d481f4a6171ee4431530982b6063a983c7c5039d4c163e1881aa60709d446a53018f661eda97fc7c50dd94bf68bf858c90a7119423185c510a610ba97dc19b07114be6151805725ef1ddc3f952f58bb24bce8bf8838a5e31cd438752ef8f6620b41f14183846a04b40c19214a5db0b5415652eb8356151c0fb52e9836a0e5a973c873111d4ab69568462a5cb04b40e552e390f62232970d26523514b7e1f081cf25bb1f0c41852db819603ca94cd299080d4b6631080cb23454b5e30292aea5ab222c2b951bf816a46fa953c197254d4b4e0d281a700614a9e1d192a6a5a306ac0fb52cf83ea4b3633591fca59718743e352c984ea0cf2963c87b10b94b1645d8646a58706a48f852c1847e15ca0c1d24903051dfe0d086cb0efd4afe393872f0e1d) (ReplayFast.packedGroup 6 0xa6e2dd84b10966399c736866b0535109e1968089008e046413587db107e101420387d310860fcc12a83d507ae17146d985d70c7a109c09484b1096622fc1a0914b00a201641448cb30b1e16643838612a2971d3420a84170c421a2499f88d110ee2184262820b02a6118c20f8776917f1d3431e832d023217f4112821707aa0f5c544828900a2105420b818f0c421a2432388bf117621cc8de84c5269a082c0aa82c1150d2a262c785990c2d109e1968119011236cc2e2804704d61f6c41f84050f161f4c42185fd084e18946598453270631c2213c74d00b24dcc0378415082e05ac11b8621084e33b41a48a8899db053c99f86c9900605fa213d3610fea2352044c11907aa0f446b68d8b1ae60fcc044914b0d922134421878d106e109c68883110c4a35946c28c7d00762374461852b095a4da49b98d7f068e0d2433591fd09a22f12364c1191ada02243648d11008a109c420878d1a2235cc63e937302ee0a3c6b246c9823235b40448d8b22961b243128d848d931b246b985c50bfa0f541e8831119da3594420878d18fa016420a93690bae4dcc03786a70c420d1c1a4817901962f0422991a2a297228c4548843107e109c68886251b0a33b66b983d507ae452c12f85bb0d92101c20284ad088a114c6bf8d79199619ac08d85ed012201242d5803100a233b2364c03b18f918962dd87070d06179e2d0861a884f011420384b1096635fc6c2866b06f716ec14dc7070d0502261b686a31ae6362c2fe8d650cf231f42e283f3007601648fb936902ee228c4548d11108620043c5883f06160c5420a841700de10146b08d69019612f412d91fd1afe199408987cf05e21da4312829b084e1b241bd80a30112179a9c6c4f9094536ce0238db304d54dce02c80709cf3010c0bb93589b671f548bf93688e7720fc203411987a60f5439d8db31cf2046401092998cda0bf274ac03b194f4ab413541199cf20f4c1ea83d70512166c17e8119194e38e46b68d3105fe09a40218e070fb61e2c64d8dab80b205dc0384ca787a60f541eb82890b360bf408c938d1d2a329c6b98e671b5634da74acd911d32354c6d5c04704da12c494c4ca787a60f541eb82890b360bf408c8027020a17042cc938d194e35fc68882ff0962484c6b28cad82ee31f2653c3f304aa011c13687d30fb61f549568843107e45fc6d58407080a175c6538601087e32b43e7845d0912104273ccde51bd635846ff804704da4ab46434db387a60f547298d8b1bf6011c9c6866d05fa0c2c74a82ff020a353470d84b104d61f6c3d6813502ee32e239dc73b1ca6362c7568047197236cc68284551cf136ce0238db31d0e111c73cc7791185398604782b09b6739cc02c804707aa0f5c6d9826b002a1f4c144884319d936ce0488e7300b2011c147826b1c361f6c3c5883f00de01c446180e902ee114405c8d4d03d63a7a676c5990b8246d422e8414994301ec057473b8e7633b464d8cbf1b56329c9de8ca10bc63212650cdab194e328432d8665195b011c1ea83d7195a09ac3ed883f080a114422a8cb3278631c2650c04707e6328412d93b70f9932862e28ca09b57111c0238daa99db31f439dcdb31c7235cc73c80470e76398422393b908091cee02383d707a209ac3ed87d70faa1e2c41f88b322fe230c22884551cda33b439d863d26e51cee9de8dc90bc608941ea873b07ae175c2ee86090b821a8c370828900a201c40b5857509c6153427c84ce9b670f1c9da8d6d18ba36449d98db31af14ece01d85c500b20fd412d84470bc2101441b88411072210c3e7878d276536ce01d8c5d0b8a01641fa825b078e4ef46ae85e31b6622a43e585d70bb2196c33286630cbe1d3431f8d7f113621dc9e28405106e2104421878d082e4d3403853c587aa0f5c22884551b0a332c9e1c4f9012212a422080210b320a226d9d3bd1aba178c01d85c500b20fd412d884b0f1620fc44a841700e2230c22e84bd02d611446d98d8509f215d46bf84e30cca1a8c3e788a326d14ab601d87db107e230c22a844725594ed62e2805907ea096c39a873f04520f1c10f80392786319472d826d276a1f4c3ed87d51b86210c3c5917f277a105c03785d708da38fc25e80e90c7a17843e784830cb619942ba8e450a22128a9e1d3c52786230a9e2c0390b8a01641eb83d1108220e43c6917f00de175c074863d05c54f0e01c83f527861de446e53c380724f0c22a844704da4ab62e280590fa61f6c3ea88430f1645fc44a807100de175c11b80cb0c7e4ab29e1c0390b8a01649e08843082e12f413687db0faa1e2c8bf80710bb205ac35184e30aea3a9425984ad1aa64b3474c53c180724efe3e9826ca77b0f4c1eb93bb8bf2026c15853b990824ede3ee826ca76b171402c825b0bc609ac3e987db0faa210c3e7878b276745fc44a84170cca198c32f80710bae1764310934d0e9a21dc44d53b1807209b29d7d2b30bad4eae2f187cea7531eb409b4aab95562fc65e58343068e2fc295ac5b3256a09b29d2c8d700e14e8e2af80d5041d4e56422876c943b28741a28a1ea71f19943e753758eee1f6a6dbc04302ee4dd26d9c3d507ae10ec21e8da18b32007c1444d598bda46b2668c5b704d646543b7432d9b420cb46d98d5908a2114c6db8cd127070f5c1e8865726e704041714d59a70635646dac0471b5f16e46d5c26b0fb6))) (q (q (ReplayFast.packedGroup 6 0xa8c3e680830cc60e9c30483a9075a1d5411991b2874f0de454984f7074d2a6e2f6861a89ef1d2c044827906460adc1bc91dd1a7a316412b83d3078e178c37486e505461f346a3889b010619944138d4309ee13e45a74a9387a60f441d28b448f1f0de441083a704721d2c1f188311052083c3e8810f01061b043c7481f808e16e413587d522fe1f6441087db0f161eb43e98801230e0d0404483d3078e042c25884b30f520de417691dd05e20c8419185890b0e196c14f82a3056a020c40f836d15262a6c3738baf025a0e9c11c83e3105a20c4466820f0d5617646364baf87a60f4409783a527392a6e1d6812d06d62a72549c08904ee0d0437083ad025a06fc0388c531535207e549836d103e1a0a549c5910b763a947468bfb1d31207e1a086e1075a04b40df8a9b18d21c1c63747a9808e16e413587d711661f6c41f87d310864e1425984b10b7202246e78dd10cd61ae43d486830dc21c1c6ec881f0c1a111c6e584f9190a4704251805708ba12f42098dc8903f177c2f08bfb1b951ea62dc80470b2216ec5fd8dd91b961dee2238404884316e402387a9103e09ac08583f30112095c1e383d507ae0f443e987db0f5a20fc09b8409037e06ec0e38a93073e2f0c5da832105d209e413b87cf0ed2177c21080cd1cc21dec63087c6952720041a0808904ae0f4c1e383d507ae0f445df8baf17be0bc4190832304ee0e9433286630ed22fa4066836d17ce1d44355916711a22f94413820f09e631a42a28be2903f042c1a085b9008e02241e983d507a20de41358bbf17be1f6c19187ad026e0db40df93fb17cd1ea61e993851a320de45a547a7a70a346239dc83311a50dbe9e88d6d19961cec3d3836f1a220c446b2436f9ad235946b08217043e04a40858045239e06dc0fa8a9302d60dbc09787a917aa207c37093851aba0de41d64a938d722a4c3708bd597aa4e9c6c885b5008a042c1f9808904ae0de42f18d730d0616446c585c7101619946bf8bfb1af2111c8ee8da70fe5202e178880b0f9935ce022810b1ae54e9e022810b27a616ec6ae868306f235ce32d866b05e235fc40484b127512a4e0858a931b224f4c2dd87071aba1a0c1bc865b075a0bc4400881c952735cc9d385df0bc62a4a6b9c089088e35e42ba93bd09c6357425e83791ae60eb48d0884b10454e9e2da80452285473e6b48d65274e473a9fdc75127f31aac469883307c52a6e04483d3078e0f44190820f10620dac54b8a9b27cb1d441f153a787a64e146ae8379159604b41b58a70a39f35a49c28d5d06f20f4c5a54d85874a2d5a3d3d3d11ada1cec1868d648e77332c39d87a71ac2022418e83d307aa35a49c28d5d195b0de459747a7862a1e9a5eacd5d1cc22f4e2c885a10d051e9e1a08d11096636143d38ae98e160c62549ce611ab91e9e1a083d307a24e9c18c473b9ac2022418e8ccb0e7616042da8d9127a635741e983d10f4e0de46b48709078a0c540db8d11021601148e747a787a60f545df473b9ac2022418e83d307aa0f4439d8d110f4e2f0c5df834917a60c5433e8d6907422f523d3cd1101120c741e983d507a22f0c5498bbf062a04fc6b4839f15d11cee6b08089063a0d0466581290216011439d8d7f020232b409a87a70f56200441e82ef0812196c9c18d9108a2111c6c28d7909f212a49f281ef06314fde3be8840a7eb161c177473b808a042c044831d0cca0bbc39d8808a7a30f4c1ea93d10612332c33682fd27e700640139198a7e30e8c5ef53ef868a2d0a9f6d16904f54fae42087dd27d3011c13553e7803e02ea9f2c019004e02e29f1c027003202ea543c34506922a1a2f3c5930bcd39861e983d71cc14f860238d9ea7bf18148d153dd80ae01c29edc08927b309d414953b9a77223729ebc019004e040405c53d58b8e175a9e9c3d307ae17bc73053d184ca022413a93cf85fe0a4a8cad1950c1522de6cc88b68edf02c4294876ea79b01bc8a685d6a3a716dc8e953cb8bc617846ea93bd1d0d4e1e1bc9386a7934f2401d803519cd4f2664d804118e133ce66b93bd19e54f1e2e285d6a78b1fcc3cc9380a78719ac8fc4cd18dd233429dbc34314614ed68e28406a76707ac05c514b80f601f46e193bd1c7d0cb601d8407238a01ba044c32d05160222739c84b0f9539b601d884110721e348bf8071068e47aa6d0c34706922cc265cc5990c3518961e983d507ae0a6e1558da1055102260448119823216cc2d88d6c8233394c2dc8d8a81130cb408c80890536394c65c86249c73203c3db4cb9851e0cb2312ce1b008e39cc13587d30fb6461c41f8cb900b239e42028d4d0c4a16ec33e830b062a37ec71992a50c3637542f6837923ba3a1a312ce390c4a3a7a71cc4532706341214dc32d0112046414d86a30cfa38e4023826b0faa45fc73685dc9ccf1664309487590be21d271cce390b8a399c3ea917f0bae39b631e86189ccf09ac01c8c9a85370cb4044829b1a2f345c455429b853638e42e285d7065a022408c85bb0c7a22fc33d87070c2e38e41fa82550e6a0f4c10f83d507ae16642f685ef051238fc2888dc300a2008404384a905fa326c1348e451bca00e43e98d3782261da245fc5bb0d0616843094427851e0c6214dc32d01120464023826b0fb61f6441f8821080e101421392a51b920a6c69b830b062a18946f58e291cda0de429c85370759) (ReplayFast.packedGroup 6 0x35fc75885e30ac2158c6c785b7007e2aec5628ce50a9e37fe3708eb1036e034c95e4ce5958a15842b1813f0aa12b1671a8eb1013e1ccc395821904423a8c38781f70dd2072456f4abb956e35446bf8eb10ac2158c55d84571d4607b42a74abb807e35fc75885b7157e375c03d8abb036e33940584abf8ac6159c04d85f908852aee6bf8eb11cae0fe42b08563157612b455c8ea29577238c42087dd24992ade55b8d7f1d612ade55b8e57007a04341fc84b11c52238a55cc70b0aa12ade0e28ea3036e2ab62b085630a9d1306370855088bf130425f846108be46ca552caa50dc22adc553c5610ac61532552caad14f6158c0698aa7154a121c6f940d39d62395c6ff84471d15033e06780d30ed12ab62b185671afe3a2c55c8abf156a106c5564ab98e0e2ade55d8ea30ac62adc75185610ac62ae455e4ab78a362ada55dcea30ac2158c7178abf15762b12746c5650ac636ea730c4530811392e19d833d05ee38c614385aa9c5f15842b2867d09c52ade2968ab69573148455c4abb8a2e2aea715c5630ace470421d8d7f1a12177c7588e7707ea16d46ff918511c5305606a92b694f715842b285631c5e29ec7518c151886147c60b4c159d4615942b1852b0a2e305253dce2f14f6395c71585630ac204fc2a74e2f9cae38bc74585651bfe3032717c5630aca30dc2b38c2508363032715cdf51aa138a644e81309bff158c2b391c11afe342422a8eb09beb12c46f9cdcb1d2d37be3cb87869bd71d4c9278de1a3ce19226ecc7970ee129ee2b28a7a9ba34a843764dc9a6ae01d26d3c5650ac6372266eccdd008e01146678d73862e332266ecd090b62369c203884110721f748bf826b1ae6333c35183170612332466e810b2426373e0b592049b4f34242d88dcf1992369c90286a31ae60c5c4558d99199d369e6e78cc91b4e0c5c6674dcf896233f46e5c66b2405369e13587db0f16369a6e4c11b094936fe35184e29b770ff48e44da782d631d49b98cf09aff158c2b38d798bda10ea386c5610ac61c342a64d73a6d233c26b0c53d014e08c43a383a525364b7a6a9cb0d0a362c226a3c6dd036a0e6254bc3a507462a5a331c6630d860bc26a1c5590a5a15bc90b86aa9a7b0ee48354d2b8eb6465a68fc35f0679346697985d69a23047c8fc4cf986ee0aba679c05f04f533963cc917699af121428a8cd699b31b442854cd78a16139c2268c0e999717bc30d4cc58bde185a637c2c3264d31a632b861698cb070c27b4c618bda10fa62cc5f9088131560b584e2831b01f422780ae82230fe408880790ed1061e0c681870455314e2a681ab0aa92fa62a6855517cf06ac2894be58b8e015c13d442d80fa17842164be38b8a016420a4bdf8b8e4c625eac5c50bb12ebe5d7826a885b113c2164bc78f5e04d25e1c45508092efe34f9340976f00fc01c8ebc8f4f044c17887a704d52ed6021837902160a8c3f89187100e1f4c178858104d52ebe8b887d495cf19ac27c92068e771d441ef873b0d551e9e40087d2837f1e9c0df4a93a4ee1e44414481fa4da09aa3d4c1ef0ef51e9e18693da8f1f08cc96f477b820202f2373c5b927d5196e2dc93e089ef4dac09b429d82260a721b7c5b927d10a76332849a837f0dbc9e881bf1c4a339402385b904d61f6c41f84071a5612c4717866b096638c414e8e37008e16e413587d522fe1f5c45987db107e1f4c42183f3011213dc71985c7230113de04484211c5613e425184bd234238a214ecd2b008e16e46f0810b04d61f4c3ed883f192a4f4c6df83f30112095c02b8769010e38ac2f68407096212cc7178bfb1c6106fe1b793d1042e087c14e8ce719b233140f880470b72042c13587d30fb61f643eb87dd10021eb441f882111660c6427b82f10cb606fc68586b90b760dec3418cff0dc2071c1d641bf9002461c62a81bf0ef633ca27bc10b07e60f541eb83d106f2335c67986e7026e12c42598cf919fe19ac35c837b1a1610841d08ae109ee2b9a373c37919e6335c08583f307aa0f5c1e881c707460e7c67f84211a161c1c5e38bb709ef0ba41d34421888e178430643a78112095c1e983d704f209dc3e687690bbe01dc158429d86de4f4414e8d31008637946328319084213dc72d85b704d61f4c3ed87d90fae461c40087ad11660e9c0dfc8210682042c04483c706f2178c0df82f105da0a7c15186e70dca197c19082b7056a020c44d8baf041e08bc3c744f78216010c044825707a60f541eb93d31b860de49cc895b165e2c6471f8277010e4bdc8ee44219a620f4c10b821f0dc2108472d93d30e0e370c72581f506f2071c5654421808631942db826b0fa61f643eb91871002208445981bf074f4e146e141bf821602241e383790bc60a7c15182f107520eb41768609056e0ad4041865f0cc61d540df832123650a7604480470b720c6413587d30fb61f5c421883f11660a7468f83a7080e12c42598df31bea19ac35c84210d061b843838dff0bc618342238def09f2321c8e0805708ba37ec44a8dea884316442dd8bfb1bfe1dec6f743a7808e16e413587db107e36ec3d493bd27a610246f784471bfd0a7602385b904d61f5c45987d910421f4c40091870fba108440f87a706f20e9c14f829d0b12004417843a786f20fcc9c18d530bc60e9c151801105d90e9e044827906460c8415a82b706f2316412b83c70bc6)) (q (ReplayFast.packedGroup 6 0x2b455f8d1d00b634546a58d3508ae178c2d7804122861ba41898d2c954b117c02d80ad157e017418b8d5f154a36246b884570bc601ec2d783f30082369c6c184ad11c620dc420883b10ca1e6c459830b016218346b1852905392a9655f8d5f1ae2115402085af033f10142f1807b08aa01040cf448fa5e647aa22fcd5700b60c5c6ca405b815a017422f805b1aae19742478da71d3919762e28e7c891f158c2b382550b66197424785df0875197601f93be891f0fe43e786650616380a02dcaa5015a01742478aa70832315c4fb8d4516f634ec03d803f0aae0fe42f185b304aa09ac3e987d5230e210c3e7917f0542198432e85d70c7e190439187fb10be0b049ad805b08292dee1fc85e300f600fc2d982550aca155c2b1856704d61f4c3ea91870f9e45fc15086610cba175c15a82b70c821c8c42f92b916fa12345bd4ab780ae23aa553cab70159123e55280ad007e01742d98ab7154e09ac2f185610ace1f6c3eb879911663284247860a954f115401f85b304aa38f424c8e4907ea45bc2f187cf0cca0c2c6f44aa5815a2afc22f8d1d1bba2a9418a8dc1157e2a9c5678aad0392374a553c5610ac6115c2a78dd2954b06dc01f8aa50fb64932552c799157e158c2b3843d00ee02c422a8dc6916b0b8c14782d088bf35fc056419f8ac2158c61b40ad833e158c0568561154a117c6138c3b089e303403e85e100ba16bc55386e10c1a22d43cc80b1036e153a553caa7033d30ee606805d08be16bc6be826b00ba32ac3ed883f0b5e390c22a88c2986f210441d879b116602c43068c2b836e1302613c3170159303601a8041193d117e748807d07ee369c74e805d062e0c2c6ca8e0304aa00fc22f81130fa61da473e805919852aee34587d0954b2f1c0cf470d8b8a35da303c2410eae0f8c8d59232815b067c6a08d35008201742d88449080a20ec45988410f3601f404f85610ac6159c2a7854d0e1a06dc3708d57015a1784247860689271da424987ce93ef171469d49f3831648124f0c5c51cc9274635193688e674c2c23144e981964c6a24cc5c51c79123e074863d090510362e28e70833f0174274819f1c9e1124020805d0b62372c749807d07ee15942b18567093230346078c0513a2102424788370ed2103473844998892372c74985650ac62dc42438b6e833f13a439989f30b6227dc24c819e88c315842b1852308c1126602085b1089a01f42b08563080a21043cd89e108c202c20cfc44d1b96027c0cf84991d3927de2568cd693e711346e585631c92139c5b849e1889a01f46e584e70a4639242d888a5808202c43cd884108091ec62f786148edf1d4c92944eba3ce191a24cc561043208842b18c0f1822146c28e8c1309322bf2274cdcb1d023a1472184ad08a62db224cc70903ed11862978c1888bf16cc137440f89ce0a720cfc4570082102441b88411076463c3cd88b3033d102e1bc91dc833f01f42f0842f00fa1dba098c5630ace4702069c23b033e117a067c6a9119a2262040c5610ac61c1c2a9405d9cae02046c785b9008e017413587db107e034c202405d9b963a5c02e84ad178e3a8a040c05d1bea2aea02ec08100ba01140238d51062e363a040c5b91b1e0a440988e1f062e103a02ecdcb1d2e017408681131aa20c2c6fe405d880e20dc4fb8e770aca372c74b83f90ac6159c02e8c2713e630dc067840d0ed202040418085154902062b18565186e04c40a78567184e08ec63585570f72218c8e1871308c6107c607405d880e20dc73b8dcb1d2e15842b1808100ba13a42758ea31d1638ac370854c80bb04c44fb823b0ac215940b584e30d72387c6e58e9718d6155c02e84e708c215b44458cbd02e21e4202ec131047621944218dcb1d2e0fe463585571d162afc6eb8259019e102c24c8587082e1ec4330805d11491ec62b2851b0cfa30ea205c3f9091a102a040c1310ac215940b584e30d72387c040840f9aa205dc65e419f8ea61d2430340819b963a5c2b38565184a1234098814f13c2101c41b89f71cee08ec1fc8c6b0aae158c094808100b60164207817d0f9e1ec42ef879109d610ec7454081825204c42b38565184a053c4f08407106e27dc11d8dcb1d2e0fe463585570ed2067c615817d0f621e44040807f154b2a947454c2b8ace15946128131047631ac19680c523861d4c3ab8c2b05ba2fd2672c05f0b9610524fbc5610aca372c74b83f90ac6159c61e8c39185227dc247848d081639da55dc3171aa1102e2b18567081a102c3b487cf00ee10942ef84431d152a9655f8dd694f708ec3a79251242e1ab2098ca7b1d2e04c46724a7b82623a8c6f98aa51d16395c22385650ac60ff48e48dfd1b4e354402284b302162aec46441319be62a947458e57088e29ec2b085630a9e06dc6ff8d0903d635440228df51b9623246078e971082123c3d781309bff158c2b0854f0a9a37cc72b85b5154a3a2c2f085fd00fa01046ff4cb98b1e32e26f9cdf31d622f1c672cea3154a3a2c2738ce5095a395a672caa51d16158c60784451cad2f1e3838aa6958b1124204470d8ac2086411085630a9e1c340f843e587ca0f1255bc5650ac6159c21e843b004e16842554aa58aca158c5528e970ace2adc221802709492aee5e38840956f2a9474b85a124052a962b18567154a47046844aa5956e354418b8abf1bae01ec5528ab71aa2) (q (ReplayFast.packedGroup 6 0x2040698c3b1cbd034e040840f1ae216cc12a8dcb1c9212ac1fa840d01a62f1c086804304d61f4c20b8dc7093633ac0988e43010e123224dc081081a12ac1fa840f1ae216cc0698bc7082e371c0218dcb1c9209ac3e9810d04aa01ec246c76900b2327a20bc0431b96392413587db0f5a1f4c12a8abf1c8617843e786651bd2010c6e58e49021a15842b183051c4e04dc0db81c70a9e393a069c5b304aa372c7248c6300b633ac0988e43193e00e413680590bc20fd420685610aae158c3e987db0fae210c3e7878b11662f8c20b84890cc2124424693730eee30f4042841f01a5103e14589d0851b354c5854081954e0a3420780810b62126c22f8bc7008a043432e840710821ebc64b84ed18e9126e553840f010212ac2d88c5b00b6309c6678d0f1d2a126a62dc5b1178e0114086840710821ebc3ee826b1ad613b46674aa7851a0204189849b095616c401d865d00b6309c6678ca71a1d197601d84ab0b622f1c9da8daa893716c463a8c8100b600f424d428d810216c414680470cba338c24d805a8cbb0a3402385b1197a1de424dcbc71b3d0a3604084ab0b620a34667845f178e011463a8407108220e43c6917f0cb90a3602d8bc7051a126a276c1c3026d126e20685b100b600f4203883922fe1764351812924164812146c4ab081a16c402d803d178e101c41c917f0bb2175c3a688410f1a20dc4328843081e04342ab828d18b6320402c8be326e6105c196862102da05cc25f933f0196232c46987b90fa213b4330849a851b0a344e8465d881a17643518dcf26e5103e0408dcb13a233f432e805b007a12ac2d88bc7080e21043c6803d1b5632c2040c4ab0b62372c4e88081081e2f1c022840710821f74145826b1b0519761478e14881f16c422f8779184e369c74e8d83008e09ac9568cb08103322c32e84ab0b62158c5538bc7008a04342038837108221943d787dd026e09ac0db8d951ab202042074aa78b6215842b28c271b2a011c1358db30fb61a8c3c584e302d64dcc661440f9afa3624553840f060a358a645c5b108be2f1c022810d080e21043d7813502d6117c02285b1178e101c41c917f081a15842b28dbf0bb12a9e6c481c71ad519764e8828b095619742d893e1154e00ec6404aa78b621034203884110721e348bf85d90d4648140b59373190119762558bc70ef2197401d80471901197625685b107ea1034553865d1086322c3e7825504b60c2c6b14c8b881a1224332841700b20c2c645465d8ac2158c3e9826b0cba3622553c5b10bbe17845538d7d04d64ab465549d189560fd420689d100b6117c3bc8cd51ab6369c12a85b31b620c2c6cd86651b4a3424613826b1b721f4c67887ce93a32f1c2558da51a1216c4203883922fe3474909816b13a2481268ec5650ac604340858db11b76366a684c045008e117c6ad4bc79b96347402185b3095615842b28d091c92327c257826b1c9e1f6c5e3878b0d7231549b94d099b96010c2d985610aca12c46588d0904d61ae43ed84e30f16466a68ecd1d0956372c7248d831b6216c4022828d1a1338540948cb12416342268ec4ab096212bc6b88da51c9e0a345e3cd1d0b5e2f1c72f4d1d993e00dc094920b1c16342690281770d4647da652c0371b5512ae6d484ab051635da255c4ab0ef232946d38e6a99f31f3c8b74cf18bbe17845538dac994b0fe471e84ab19e2329401c93b899e3016c67887790ac2158c6d38e6b1c7a12b432e8e70895712ac6e58e6b096238f2255c4ab194a36dc6d4828f1c1d12ae086810b095639ac33b8dec93ef16cc6db800d1cf127869d7826a895715942b18105021a12ac735470d808609aa24cc80104b61f3c17885df19f1103624c85c513ee103425889e0881b27dc022857d081a17142e3840710821f746d4826b051a1c3266ec10b05dd27de2068cbd0ef127866e58e6a8cbb07ac2a7440d8b8a383c20689f7194a05dc9058a790b8a372c73584b1093110362e2812916f61c3402d8cf1081a19744f08047093127862be826b0fb620fc24c857d0ac6159c20284472382278266bd1690f05332604782ac984f016c61d8c26997b1ae44f94c6b8f1a2132206c05b081a30de61d8cea881b30dc351805b00ba158c66e8d59008e16cc13587db0faa20fc8bf84050bb227845e384450819315e01c805726b130de61b8e3d00ba327c01c85b304d61f6c3c592052336327a61bc05d0b661de46d3805b0ac6011c66e826b1ab21f6c3c5883f080a101c5e38c37095a39c4902816b26e632da61bce93088a3a02613ccdd19d51de622f805b00ba332468a85b3184e355c69a80470ef230da61dc5610ace195c6064c378ac635646a08405088a2f1c6a542d985b202ea613c45f1a2a016c664805d1a6a16cc2b18567008e09b43ed883f080a111c8e08d40954f158c2b380910885117e5bd805d08be2a9c6138d571a6a16c46e58d4513ee158c2b391c11a82178422383f90612348c12d86650f9620fc4618c7a984f34d42d88dcb1a8a0fe42df89f70e0e0c2430c861b1a4618f42ef825b0cca4bf42eb4c0d8202120a5bdc45f154e2ab60f58aac954f016c6b94aa5847e4582405c2590b5e4eaa22fc05b0432088418b8cc9062607d43bd419f8cae1862056c1130cca202a02dc0ad1afe02b402e845f154a016c55f8d1d0b5e34d40208455033d016e02e845f154a) (ReplayFast.packedGroup 6 0x4fc8ff4a2385e64ff41cb4a1d944628741a483471491288e5298a230686293a526c689149949de398873724ed12360cb848ca84f43a47c48455219d50962cf85a50c75508e08d8144864f05341935421889240328eac60523a92ffe3a7875117fd036606c8064a83f0164475519d80724674133541d80c6502aa0dc241046a08ec532534b98c64d2a158c5f3056150562c79414a833008c00f8015050a45740325417954208bc57a54158b2218ea5ebc68b17ad504e29e852918314e9e2ce93a6a8171cfc398873d0e52502aa08c08d011608aaa07c5f30559503604b822aa817480414453aba2b64eac018540986261c3aa03c30107355016344936aa80705549e95401a62649429ffc2f31a7a4ff610d833aa7db02fc9f5c02702894ee61a393b8a7d31d142989250a7c30d24467433f828e0cfa9e9c51d0332459a9dfc5f305554ef62ba9106a7731d14117812d0d914a2e117928a8ee7012c3b953b5825a489a64bcc97101a36929d5c13b031d4ea60648b1ea683166c2d0863aa5d3157c6a986cb26810f7e117820507bd233e0968239074a14ec4678205905a20c43d987c304091b260a6868b0d912cee6ab8b3a85f70bec974538383524e0a745c1b105591ede74587b6a4db14ec93653a78b4618ea9c1c731076e4ccc9c181f0a74708ec6a1539d8bd218529c9c1a9076e0bcc1cb538984be098c19c53838be633229b6c22f24a2223c44687b30f7a0816102817ea6d749ac36183a311b21bb29abc55d1a961b049a0c87b113d4c1629d8d450746065c98253318bd2185a993c039233a4ec2553c635154d4c6e17d8396a6232b6c1d28ba8a6171d1435552498a5e04b42b6924902f94c0600e802b017d4bf61a18b4285ef0d4c13f82f692f30ff44bc8bbf12a94bde024814485ef0bdc19c4b419b422d02979c05300dd4bae48b891b0b5526364c5898d0b5526164c089850b554b7e0ed80bea5ab0bdc19d524b847604b49259214a58f06ac25452b78e924ada95ec1ab03e54aee36186eca573039c11552b78a6215aa956c52b0a5a2de2246c48d0ad94a865b18b5b16b22d8411d92212626355a94dd1f90a254a465bf8b7316a22e64940cd53258e355a93bc5130436133a936c6ed0f8b1f140e65243874a2b620e8c12d03a148962a492749bb3376405846c98d921aaa910c74f0ae5482e1799174a40f059c19f520382aa13128f3cba3068e2cf28e7d22524a112368dc848c98d701649b88c6b00dd47267138cf2a38b1d242969250906b14d41d28834a3870bcc69e519b85e634f410d833e8f0b053464b476d8f0a1db28cbc5110a1606bc8fc51918d12131a8c2c7530ae545de0a6817ea2e31d4c2b5516f8b8a4ad28b0c047081145660048168a2a32e442988b6c9b9300e46e45143a60205fa401c803030143ee8a88f8b1f02111c7c2505f96360d245364eb180724ec402c919c9d47060440186aa9d3b059c19e4e99a7da1f4a74bc039007e3b1a74ad3890fad33ce2e58cf283a744ec7dd8449224507460e881fd03a5081610281cc9d17203c64b4e81a0ba3d9c22490689cfb06d41cd4dcf9b9e41a482e844520d939de8e280749cd711447ae4e6580ae371a3efc5c717ca1f7c2eb47718d16350a0d1c1a30ee13986345814d2365395e3a78e3d847615ca71ac447118538ae8b6827a9c4f1f9c42591a09c3f113c2314e0fa0a6111c82f4a6f868a29ba6ffc0371db937f65ac8df58c0a2da26f9c2411be520d691991ab106937ce3ab925f106937b68a6806e9bbb09fc19e4dd78f2e1f8a6e7cdcf20b2112c82a4dcf888e11448324dc7807601bc6e0d1c5118536fe90b85729b770b3c31d4db99f1e111c7c64db79b6e41542278f5c9b6f11542238f609b67023c05d4db196f236b65a38dab87422d6266bc03b00ae2f9466b806e9b5309140f84da788ce46d268ccd190809369646586aa9b3f289451983a3148d01ae01c806a815b0fe405647a78cca1e9a688cdcb1a21366e11d91c29b2b16d48a1449b8a2e126a6a1c7451a85363e2da92ac837308e40dc4d7d8b6236ca6bbc749262135ce11e9280925708d449549d1847e2742562c041158935ae2d892429a570f4c6954d6380823982210c5b50841357e1df93929ab70f3c9d14367849a0d9a6abc0d52575354e0d092909aa308f49554d4b8a4648822b7c5590add34262dc8d0898c7058c63144618a72118268fc15b1a3d2ede0238bb69a8b0e8c96a4d41877a4cc269dc23324ed34b612492ea91c70fcc47148dd87e62372460c259118120d63ab883496f704a45bd4d238ebe464268ec56322b13426023840499fb16c44614cf180f6338e2f182a099ab13e42204cbd8a2e48ca653c5b127d1325e345832a81ff009c00c80ff03ca02e2645c1ab0a1d319610d821303e5318e142833c80d74d5c0354c5b847205fa495c51d24a124a6494892b0b55309e119823d047228625e3cbc708a2111c87d4bc7a1e2112c8764ac38bf2026c2a48440954f18c42d549d181924c74927466181961884232465d8132140422042af811e0aba27bc519249d13b612383ee8937239c971856c891b08d40e74417868a0d0c561440f8e9e4cfa069c10d26d9020604080d31cbe309c04080d31cbe103c6b885b31b9639245e3810d0086105c6758c651c4e1c24246804309ed12362b08563036e07142a88e4e882f))))) (q (q (q (ReplayFast.packedGroup 6 0x4b044478891119a22e4354871d0c9101ce1a491a8800301d40008072a8b7097c1685459a3da0b42a2bc23d07c11fd631186470fea0b029c4c62726b64e241605455919a1e7aa29d26501e551460d483b703e94096021826b204a04baa27d11f095e446aa26c66b0945512e16882e2a8931884a0b4e678b1e399aa23c5f50875497e1df881986ca09423fbc35f25050e2e120925e83fb1fdc8de881910520e2c0fe9268a88b30549ad938990c21ff209cc08100b9034e2dc84b101a504ce09c800502654dd612a80571b774dd41334bdd95e22f741d18bf883ff145c0ff45f38be636ea991c5b927112a663698a98945308dc5144bff8e9a2ffa17bc69905ed1e161a3878485f71b7417d528f8c4e4a3a912c6d124493a7634f8e9c9b4f17c46d343bb87764c8a249c3f9092546061f991808e67157c39948e991d24612a21c709063150fe5028a0b090e27f2a18cb5928622b3aa1cc5270a6630f2275c75309d645c28f9c75323e6191a463c8c7288150de17990569b7717346dd54358bc2178c84c542f825a0f7a6cac4551b295096a1b8b62a82f231c934541596ba181c5c548c7918e50caa07d3f916c9502e5ae8ad3073e2d2a91dd23b18c14ed612783bf23f546ee02f91baa74f456c90f502780ae01648135213821a12c490953898b6a16c483753838b6616dc2dc91229df3042c0868ef8a62716cc55b52dd80ae01aa950c6810cf64872923c057248d0b3e167940ea48f16dc4754e77918600ec73b467780b2015c84541258cee0492589c0431d9d2bde2db826a815b09641bc80ac95eb0d143034ae1873e271254ad42f282d293e1a48aa8927b2d04539473d8e7a19f454a83c3048a0dac09f920d020207c239ec67d0e7923a63a98de0891b08d4246473d85aa50e43988729152a092c1b5873d0e1e0c4c18a818f149e0a4a39ec2d505be11cc54a824b06d611f408084d901f60b6ca1c861f0a2a153c92388e90e7a2b345b1823516ca15b43a9888b24a6216c58d8b59168a2d6c9ad844f09191cf6a0a93a726821cfc398920f1a221cf410d8513083224f45b1874f046a4944445885b16364d6c5ad493d927a2bd45708af722e22bae989935a8e7b483c39f873d0c3e063c1158129062e06441498275159a2d943a68b6322e223bca1f888f10da2d745ac8455097523a616f82d5274e50942a7851509b24d04398861f2542488c474821b02ae47e4289841915b208cc5d09269106221849c148e98a2a0dac91180fb04960b7c39f873d0e6e063c11588e9025205040c8850126962bac1198ba1039a4b749344aeb959e2c4c575834521f54e0e5bf8b2701aa118a950c2df05aa4e9ca12854f0a2a0b6c90792a102b64ed49c4839f2706181a9dacad92522181a950c36b01f6092c39f873d0e6e063c11588e9028214049a592a128620e7c87d9383868a2cba950cacf21f64a461a28ac8a48f0ee4a05522d8a3a303a5cec25d04e200c254ac0fb152929be5a08a6f15052a661dc83988d930d1c3644a9585be0b6c23e8b9d073a0ee41e18a9516c60ee41ce922c952b1cdca178a951062224c54c92470eae15ca923cb7315b214e45c5522d94e6357c5ae8b67168a065c9da4a998e6e2a54418942f286a488c56c8a7f171604b454c4b9d88fa0b7c16a82db28721cc4394861f0e1e14549168245235e491c2398b9d16ce2c6c9508a72973b4a445d19233111621e45aa8b83173a354c5bb529187921d449c192910ab248cc303888b11220d2445c86490d4a1f4453e86cb14e14a469488b26a83708e41a49440a7072e8430383491501491e9c1830b264548b6398872928721c3c23e82df05aa0b6c2a7940b245a2d9c2a78b650e9a11cc28a8acd02062c6c5b18b4514e62d6c1e780d5032e459c6cd814d16be491c5985417a836505aa18c39f168d48b616d847d285e0b54398872928721c3c2a7940b0a2a138ca1a8103248e48b4a1852478e7e1cf40b39247177d50c6530943115b150d69079223174548b6916922325aa2cf2a05c7371a8e50d40da8d3d281e0bfc184801f28160a4a916d389245a50c61a48606894b047c25253f9a7f22b6a5edc01b005202fa54ad42f28621d441f04417882e2f6c1a48a949fcb0c747f254418eaa0f8a5ebc68917ad2a461a2834915210ca6345832882fb08e40be543f96ca1d3c9298647040208d445d8ae1237a0b02a1ec23b0edd24f649e8aa715e150ee11792e4a8730b7c16a85e90c2e11cca0a525fa4be46a2a1bd38915b14fe61cf8b52a7130e7c5a852d58ea21a8c345841727f1392e1a993891c9538c61a9938902ce3a7496a8e3095331d4454c834907bd50d61a993fea86350bca188341286a4ffc907925d24d2313aa1acb41150550ce3aa8646a8630f8c3aa8ba6a45b0e7c5384a9991261f0c9288a99245a29a2a17d41b047208cc53447c58d86065c3e286ee97b7105c5ed542d888e12d2a15c85b26b536fe28a91ee881f1d3c6df840ea853086c111809d22b544e62f8846708753eb611f942891cb3eb489c88e508ae114c88c5429814e14cc92a541d80be09f2401c14f10064cfa325c53b0c954d7e302935ea17f42f48628447217d4ba628f92e8944f0e841d28a26945308e41178a28897314ac25c53fd848215ca91ec8ad0dd5294e39f873d283a48f414448b191621822092c1250951293e0ad941c9493) (ReplayFast.packedGroup 6 0x42b4238876b2126178c03d8259216616bc31e8035045a378c1fa85c500b24d7c3ef85d7056a0adc45188430ed2020c9b88be302a61cca9afc455216641c49af828b20614d7e9c493c117c6461c9af53798cba08aa9afc44f08aa42b422e87b70ed633c484953558bea13fc220409b813617e4156531b8cde12a2977c09508d210f2937c4ff288d46ee28081d70a9d4656335915989f212a28a5c5bf0d053a4e29786069c73053471c87849d1b08c405392ae839f065c1d181ce86eb1d8c1ba4e8581224662174c2e926f91a5e2b286968ce319c417e4e4f8e8e4f7a100c5930c2503de20d86cb0342354c727887f0402217c23140f181e2080407b4e71879a05343dc4e5b84360e5a435d251097621ac4464e538a32106c727d25125c613d2722c20b01e538fe3a794029c4b1b5c98d4e078da61e826fcc74726bd37960d592250a9207d4a4181f69bc30aa4049940c9ba70d4474e4dc38c461d4c6f081a293973fdc25890d0939304945df4923939627240184921924624840184d89890e4d326b6c23925dd0bbe08982ee84d316cc1344d31a2b208aa537c72f099d24f6537893c99cf00fc1359379015532de99e8ba68a4b0e742924c9b84c2516a4a9c69506751f9617a8336885b4b4c0f843a78aea2392174d1870fa649320fecd890fca374c6f281fd19ce06fc9c289531b8507f63f28d6d007e099c8a583d107aa0ba459883d7162e374c6f28d890fca35b41e987d30fae463c45983a7021634c464d8dc323da4a941558e3f1cb6177c65b85b7085a49bca3a860b182a0e8436081fc9937374c6f28d8912a70de418a8e24874f1f946b6803f22960f54174895319360222174cdd31bca022418e8e0705d20c3471242e99b120ba417387e51ada0f4c1eb83d106f2370c8f692a5270a0aac71f8e5b19ce177c1fb8cb70b6e493401f926f0fa61f741d083a71635374e6e9830b1a61374e1ea83d3271639141fc87e51ada4f4401f914b0112043464dd375193536263f28d6d0112095c1e983d507ae36246e98d31037e010c8a58b1912b609dc13387d30ed2042c0868de5271639126e9c0891b12374c18e830b1bc9374e6c4808907ae0f4c58c82771ba6452c12b87e51ada00fc4ad82670fa61da40a883d1168a04a4703836b06da29c45aa82390ea251926e9cd8901124f446f2831d0622381a6c4c3d307aa2cba3f2c089061237941488e531936381c2e38057063a09f43f288071ba636241764dd39ba64e146e183091bca0de41898e249ba7022472985c7061237941488e07063a326c02b827d0fce095c1ea8ce72792452c6e989530eed374e1848de51b13042c18b8d309a0716dc8ca924c996f0f4c8f693851c7e113c6734c6796662d641a28b7694df0f645374c0d847208f45104abf8bc6183213dcafd182614d46084131957e393c6068d8908be011402e85b1080e04c441b81391c9e158c2b3827b00ee10f47428449088e3a3255fcc0d1b12117c72784b11d2504c60988cb684f7393c6068d8908be01146fc83f304ae1da402f8e708263393c02e85b1181a362422f8045080a20dc6fc83f3296a09ec7428abf0262374c681855784b201ec3b4427ba96a393c02e85b1181a362422f8045080a20dc8b48df9081a0fcc63385570272095c9aa827b0ed2371c0b68173019201f404292ca9d27372c7494ea984ae46ea606ce4f181a18f465b85b900ba10349d793b0981b3aa42b08567181952d602c8e709d53340ca5a8ea91d0a11247274ea99afe3aa422a8e4ea96b36d47274e8d9a0630ec7544df9821a042c6fc8e8d1d2506be0d781269c5752d42bf857d1c560a82a5ac26b1d321f4c2c2918705414ace2d993b125662f5274cce9904d552ce29a8235250946ae0d191ab288152c60d582490a8e07d2a57c52111cd52b606492ca90e321ec43854ab87ae18dc3a05255846a4952a4ec1b3293952a61848396a60f4c1c37654a786a20942a51c1b5251a129ca5154a5836a528e36e839686eb0dd412683eea9433a6c2588e5ca5ff0e9497f549f8b2e16a434152ff8a764bfc325548b87f616eca45549d835e00c2a4dc3bf06ca0fbaa4cc223099d525e10e8512a92b1b44289528d836a4a3236ac6d50db216aaa49c01b005a05129f5c01727d5524616f80bca91f157c2ac8c288857157c2ad842aa91b17ac2f6850aa91717b42d55489808251ec42784048c9f193c3a054878abe156c04385e5086152160108144a907024402480baa903024405d442b908e210c42888370856000c202547b8abe156ca3d547f9086104aa3ec55f0ab617842144c838abe1574641547b80fa10aa8edd1db0ab615740868496a8f3210c9b8547780b2104a041d18701060a8c0cd876885df199417754758bc210baa39c03500dd4e2642687dd276139b62e38057106e39b48b49318a5cf461497384c68f6f03549c441078212041c08587b6a8e30f5434a874098b3026c62c546f803600a405d5145a28a0a22a36d01f201a111480b466f8ce619bc3a0546b8cd2199c3a054698d8214843755467827a050c91b51df81aa477a1c5c757071521be096817f10de1312a32d2ef02fd49963b1836928bd201611e9264831b0634402842ca4cb499407a54638d124feaa30c8cd0d5546460a79190a8bf0ef42765229a45251020d1c753258101e603c81a2a8bb10d423640758e9a)) (q (ReplayFast.packedGroup 6 0x276c4ee94cf13ae24140ff85590a2e1b2c9278abb13a915de24983fd1ca626349c1857713fa283c50589a5122207fc2ac81a1019208fc50287cb177e225c4dd8e7109b224ba2bbce53131a4e0c50883cb092615dc2ad86cb11ea52dc4fd89a329de243c391889f0a3e032430e88b910f6191c93e88e7089e280c07984d9046e24b247ac1a10d96156c9c18a110796124c1fd85190ad6225c44988f51136187c311846d133a23fc06181ff047e53e44cf8e7109b2247247ac6890d1653e43bf88f48aef0f2c24983fb07fa27d450489a12316243429585590ad603246e18623047e2744445889123e646f43e8861d089e115415f86c701ea442c2bb91129ca7117424149eba45e258207bc473131a394c4f580f723ef188431389a481ef284407b518b87fa1a2434594f49ca7157c50883cb09260ff44e989db13ba533c4eb81ff0a2e1b2c4ea8abb22e127ae239898d0abe28441e5849307fa500c4f589d313b62774a6789d703fe090428b86cb13aa15bc55dcbbf11162aec4d649eba80611cc4c68a1113d603de4be8e530a3203da729c3cb092652dc97489fa93d71c643108a0f141609040d08e52931b28441e5849313c627ac4f689e70ab207fc28b86cb121615ac34588931136188c4cd8af52805124e2d385950b4616744c64425a3162f52211c2410a2e5104a19934f0196198498a8deb01ea171421184250b5e00d402c85d923ee123c4518177092612da06dc3fb01b553f61a08349276a2582a76d19911c94fa611d93e8a96f0ff4344868b296d28062ae855b14014c0606580c929d948ae98083a693870e8c915490b87fa26bc5df89e491eb0ff448543f187e223d44e18a050d1a53e24a7c23524a2225c2ac894f079e03248b38e71029e25e28c8cbe3232153ee34586aaa9930ff40a7814d299153e61fe8997177e267aa7bc393072a084439283eea9eb28045df89b4a47b48f444654f38a3614c44eb54f18eae1d2c5094ae195c2251a8b2c66522c9036e06d846ca9df188431194ed93d64e0c4d14999819603244cc54eb88924442a74c5a70b2a168c2ce898498bf317ca2b54e7814e2742a72c62313d9538e360874b0dd953862dc8ac4a9bf08843a054dd8fba0dbaa6dc69506714596089837905e245948ee54d983520e4aa6bc10d204912762ae855b09390d2e1e683c9069533e612a85b70bc233e2a6ac74927a54ece015801d2765534e2f084470c15396e1798339066e1cbc72d54d19cda33f271ac5b51c69533e3118621133326649c189cea99b16d4305917d118537066e08070a83b172ca0e54cb8b2a168c30b54c9937a2efc5034a158a2a14d428d8a14a98f0f341e78996a98b0b744b054c385b62582a60c519250152fe15692c2a92b0fec1fe9494a7bf08fc079531d847e4c7492852e3827e07c2377c5150ddd352e29a82350e92352c9719250a78b4f149ef894aa97b15149e854bb8c0a25a24a4c94709ba2522a5cc3fb07fa06640cb897d25cb4a344ae47c9846227ac4e2892d13f6157c06583cb032e52e43e492e4a9730ff40a6814f296f26e45df8a02a96b27547389483977e26b2485c901177e242aa32c21107dd516e3a7856a942b23dc987890c9423516c50887531429516e3a6874f141d503612383c123f5500e1698960a7bf284c28e8a0ca7a30fec1fe8cd8a79318843b753c5a78a14a429a8a08a78b251c28d8944a6934d2429d853513f54d264a0852d128d49ce2a3930ea36f032c224845524e646dc9a453c18ed2054c24584c4a75f08fc07a93898c3a22440d153838c720fec072846ca6fb086c10981f4a27b44f4258901ca6f30fec316846ca6bf1204015801d01764d7a987c1ab261d4d7e1fd89690cae0e9a99ac5370a3e2832991c73108d9378e95e93230cae378a991c3fb11ca274a6f1c5950b460fec6f189d2a57b0404015801d0175482e1fd80c90196482a95cc51913a527c61fe814d029e27c23f0c0e50fc148fe121813f03e94886179895293e326c45df89f0a417278c3f0899ca40f0d844a95159834a04f40fa46738ce6128a870c60523e53a0612193349b6f36dc74050b184864af2857c357241542b62dd8616a1271ad43b350318e82141498d4de99fea433c25890e08aa7154c4724de38c2e2392584c5190a6614ac5844bad8bd217ac3a048bda8224ae2049c093012a17ea43ad383264641742d7905a8fbf0f5c06e809904551f360228404837716c42e38d18821306ec0848136855f17bc15747cb847e48823c2c689029e1884065846310ea1312321c6eb117a190a3bed23f02651cce34f9206891f123c67e458da78a4dea248c24d2611040e39984551dee00d408181fd1bd2115c858844f215a21344558575216642ac2d783f50b8a01645f193c708ba18f4300935f0ed6120c12b909301d203ec3e6807b00de16343c18491215d1cce22a90ab08aa1f7492690310f1a3bdc14890a5194a0c5c7f1458d823e13e42529159099616849bc449180b20fe4421876909224dc22bbc0590b8a0fe401a85af04b201ec2f1858d0f9621143bb848b26e1040e22a8ef708aa040c22b90b10aee1ccc24190ab00b20fd422e8035045a378c6f387df04ae172c672884d10861df43c688a3216616bc5ef807128e617640a680a301d60d1c3c28e39002620440848bac8fbf11549af90aa8e6711548558455089e) (ReplayFast.packedGroup 6 0x49ea292c8090a4a242415e847d13450af63a5806d040e0ff41fd928d01aa279c485922105e6086ca6d89e304ea148424391d710fe220c3fd8833057a0f8414a839d07251496036869507fa0fec94680db08ee187c39889db1412283c2928a2291ef01b401589a71226035491082f313de086c48294da904720241a0806d005623dc41189a524420bcc06a821b29b627b4482c0db0e620b3c1cd48f780da1a5406183fb11fe285491180d5073a241c9918a229047202410383fd07f64a341a08823134253e428d9233111621e48eb84871339208e06a862300da1a541fe83fb251a53cc8709223139e0e7406d8731144520264cb80c901aa24044d7847901b611dc4dd861f0e7a26b4a7889b924a618144de402587fa0fec946834100da500c4b087631046017c012880904a20fbc9e2824f1282241447b88fd040e09440649301134e1d244a7490580da1d8c1f78213244123de1a0940312c2208c036876300be009440482511282169c2ca85a30b3a531c4d8814d130a0ff41fd928d11ee28349e982dd0ea6285a47bd4d512f920261d8896080bf0ecc27640258682208c03689610ec6500c1fe83fb251a05ac351802f004a167400e8145076209441f788090aa2084c47b812d2012403c89e85b10b8a48841448fd700be17646be88a31f9245a41848fe504f923de41183fd07f64a344b083b104a201b43b183ef049e08b4a01894b127225144a388f7238a135c447888b128621cc8de8487029e131438e868f11aa24ec13a8e5a904701b44b08763280600ac2d186d3076a208a42cc74f0d16053464b482387de084415683989013202428b852f128920264a385231411124e01d8dc088030ed4171406d80da25a2177c3b7055a0e4a07bc68b124101b64ba89e5131a169c2ca8683125e25d407b83fb07fa01b488a9131125a0ffc200830b062e42dc3d3906480db1b844f2892f12ea03dc24983fb07fa1c1c385806d2226446487688091f3253a4a2d888f10da12ec08681c3007a0eb440e8823104220043d687d9025e49344ea905505de0c24081480993ca24bc24985a70b2a168c2ce809f08b22164448945b130901b6383892f07f60ff4036913508aa4af47d5406d92ea1c1c49783fb096201b480b8455257a3d3a036c97508020ffc383892f01ee0fec1858311062e01b485c87a720d101b622a892f00da0fec4828f7a80db11544ba840107fe24bc07b849307f6044c33287a705e2383c7b0903d10124ecc3c580e929fa3b7c02c806c925f24fc015801d13be25b4a5e9273125e16542d1861b13d525b64ef89d7127e11d44b649eb87f60e9a4f2c47b127d263628a898d27a21f224efc9df01ee0ff41fd92e493bf24fc4ef847913ca15342ca802b0b4600741fd861b017623924f2c93f26f208749c1802b0b46279407b895c93cb0ab454c49df93ae25b24eec68b068a1aaa4ebc41b12f9275624983470e9e15ac4e9c88f133f2334a7d493f81ee0fec1fe893f257a532c1d3899f25ca153a4cfc99f01ee274c9c1802b0b4652fc4ae49d3a9960fec95e83a7133e03dc01585a30906257497692c2933f169c2ca8682920b04049d947c98f9214dc482894a933345547c3498d8a56147c5044979a23e3e742269116925f120405c492986ca13b207bc5a70b2a03dc3414927846e1b22492c34128bd24861a393a2921347dca72899a920b145498793348f931f2429e853913fd1f264ef853b13a51db62ae940483ff2f1c87e90f5088a441a07bc76d03fe03dc9e88515297a169c2ca85a30b3a0b6c4b0839f244626123b6c0f707fa347449b41ff81ee0ff468e81ff126d13ce3b6807083ff00ac07b801d292a0644a5e83cb092600bc01281ff09e6276c482874f046a48544cc88970f92248469189ea8f9315641fe8d9b296913ce07b93d10a2a525410e94bd06ee124c48484f30e9e28449bc87c889e703dca4a821109e625843af949a8f93243c05387c8921303dca5e849312121d44a628a109213348c4b084f3873e03dca4a8191297a23f42d385950b4616747d6898483ff03dc9e88515292a087410d8191297a0f2c24989fb13a62424905874f1f5a029c8b3839f11de27c44b0812906ce249a07bc4f312fa1b2c07b83cb0926274c9af855b005e0094015801d13ba07fc26f84d110ee24846c489d489e725f407b84f3125211f4237802b003a06dc05c852707fa278c48380a70aea24942438fb2925324a44be84f30a4e06dc07b83fb0836354c43f8859125e116c2fe922a925f16542d183fb013e185c1d3492988f603da279c97d09e6145428f8de289e725f407b892909e6500c4bc8939250224ba4bcc54b08f624fe2ca802b0b4600741fd861729d924a64a0854b1bc513ce4be81a10d9603dc49f854b125220cc26f84930b4e16542d1859d09e524a607b897d1106354c473892588de13444f244f388de11ec26884f3090e50fca0d892890fb08e4a2044f387f60ff4279913110fa106c43989e5269a249249fc97d01ee137c017801d028a15d4496841b125f11bc49f492d87f60ff488a91310962404a48ec751069250ba0ffc74d07fa533c44d86890d16520c4ea40f792fa53a407b94c5123a25d424981ff0c0e0d144bc491d8a2e4ae2486cd2309c523d60a6928a913f121c90145778c42188c483938311fd03de50883cb09260ff407b857713a6))) (q (q (ReplayFast.packedGroup 6 0x1c3a190c3a701920f3c131825f1ed63ddc19092ca91e323c40bd83a705b60b7447c89331302261c8ec86230ea61ff48de88931176493c49586470a2a25ec2fe86d10f4123c64c0826304c205ec82b895f1266202440ac69112c914a61d383dd85660b8a1c9c99f10590c9641491bd10620f3c064823d11aa0c94107417b91ee098c12e895f13221d2c1c9817b126608cc69d882b115a0f7418c81290a5225ec01589590d86065c936897087bb34ec416874b068220520bdc8f713220e4c4af874b02f60d041ee882d102b0d4c1b68951133e262a0bdc81512b223dc4c8839312be1d2c47883a704c6097412f8261063204a409f8917293e08e4a6d83e112a220b41a1814d0f66428c81b9073212a05ec1738297121300e49ba481584c60984a6c439392be098c1308815074a0e4c0d48932920f098c12f836129b5205640a895e920b112c790433f8d0a0cfa480c6890fa123fe418886126b523f602093808f4f19949c387a691ef220ca4f435984c6097c1ac88f386720cdc39388d984260fba453c24725a1227e39989b6874f253416a83a691074994131825d06d20dd4a4983188de7097412f8292874f253437983a705ae120a43fc38506420c8c8d94871873a48fa411c3c3247d20561d08958901324cc1cf89588f9308f4a2043a7929a259416b83a68e2f08f4a2443a785aa1bcc2d285970c2e51bc014843f074d1c461d094568de7039431c8c9a8de321c447345298a52538a348c5332445185609f836b0631172ea068d23292500ae0da802a8b4f098c13083b920ad168e31982d08b3b1bcc38886f08b2b0d44a2f45778e5e1c9c1d89465072d143600e93a689870e5c1c984bf8bee332224dc6af0d6a1d0223fc4b30962437a1f8c6910ba10bbe022810d1c52101a0c1c74b1ba20f72036c5cb1d5100be291853b0a5e3132015c26304c21b741cd40258a2614343688554803b009400e849b12c1009603684dd29d1007603684dd0b4e16542d1859d130a25d403684e1123600ac3a983d9280601b427082ef0c7a0094017801d06d249940a2867d08fe4854096852f0306492c7f78fed1fea4db40a6814f299200ec1ce83a307e231aa23fc06d24ca24da23bc2392452316a1fdc23f255d00ae03684dd06da12fc507847f004a00ac00e83fb08ed12fe4c494c5093700941c544798a56181a23bc0bb13b6195c87d44238d1e227a1fec24325c50d36061846c804b01b427080250b4e16542d1859d25d5036e383861a804b036c23e834d004a036c4dc8343298500961a682ef01b60ff416d802512c20d0c4d589b1137a0e8492243fd8476036c012834107fa4ed44b08343135626cc4d8849b246226d468e893a869b036c239847f00da0d0433e94c305aa242401285a304720bbc4c485950c260d3421184772976265223bc2390edd108ea7883fd138a53bc5018a1313f6276c2ae83a10f9237e430290f911b2440c25f926a869b530c036867d08fe11cc1ce830529b609fc4849261268e505a177c4d700d9036e036867d068201b4177834d09ba108c4b0806d01b6517ca7489950e924d2449b88fd2972253a211c025068608e44d589b9137a0e84930434d85de500c1a1895485df01b40b583410d4600bc2ca802b0b4600741fd831b084625843b182dd05de1854a2f834d028a02dc40a8813107e1f64453847710ea3cfc1358db7080a414c5ea905a88ef0a2c18494da884701b426e84d7004a1a8c11c895d08ee108c23c890f12922b8433e8197025a53c4509934918bd11e611c806d24c248c41d0867d129511de03689fb24c219f41d089fe884708e40368423140619f493083a1140d108e11c806d0846243c33e94f114260e843619457106220ac41388ad295e282498785150dd9108e93083a1132a0bbe33e806c857b220494a88d481b71d8c3b082e2804b0fec1fe928d004a0d0c15e82ef136a036c4808423132e11e44dc83fd07f64a344da837700da26c465e8517111e222c43991bd10f2135c4d9814f090e131426187170e3a13bc46a8477057d11e6177802506860ff41fd928d136a036c21183d908f60b8a211d383135e108c16b89ba88472404479806d0d461d54310847913724b0498a888f1116224444b841b10da216c30e88b91066108c4d8447989ba01b206dc02506860bbc1fe83fb251a26d41bb82d5132e036c16f89ba81b7036c4d7823908f211f44dc4479a30a222c8de885b23be3054947935b08ef50748b691dc81b711e406d84771376187c39e89ad137226f428c860509d50bbe0368341004a0af426e806d05e6536c13f922104361a549ff83fd07f64a342bb8a0d14120bbc9e28945074a488a2bbc06d0d2a4ffc17994db04fe488410d814707fa0fec9468bbf140208e42bb8a1305de14944a342ef8056168c177457780da1a549ff94f127fa01b417994db04fe488410d8897106600ac2d182ad07260e7492e45258792066454942bd804a08e41a1834100da0af49c18577019614944d74577804a0d0c11c82bd0aee0b544804577804a0d0c11c82bd068201b4292c2f304fe536a15ec34100da202434a852527fe0af2292c0c300da00ac2d183fb0192032c4cd922105e621fa15ec80901860d0447b82bd26f20b7c47f80d5120d0af640480c3068201b401585a307f6208c29288ff122215dc91082f3057a21fe10d846d0e62) (ReplayFast.packedGroup 6 0x8e035887f12bd006e015806b073a00b40118029003623e4294847505ba251c491926313b1251e4af806b073a251c4c045298a52261a4a4c74b1ae514a6035894912660ef42944949874e4b5c4b249478a62488a379c7470c0a4d82292c79327010f96064893887bb181446343898a66539a015c389005601ac1de893287130e9c192863d07b900ae47c8389005606dc03583e50de50e26192838912be0efc0354389874e0324035839d071219d2200c14d029e176a015c3a7064a00ac31e806b056610044c8402b91f21b840db806b076200aa192c32505ba261a192c947130201ac1ce926312bd00ae03583c500560e9c06483cf0b2e16944bd8933132225ac4af855b0d8206641188d3b0c4e1d2c2928829028e1f443428325122625424a3c47b130d25160539278872f06d436e9351094e0e5a4a1cd59088217d43874941848648340f8493f848e0f040d58d1d0a924b3a071c0e300610606105818092770f0c0d58549247d24e611f91cc85b3023c99582d9198924de7398414925f019401846f184aa36ea2eec53121c1176e713941c8afb17742be85da8dab1bc4211401d803a1b52496c01d293910b600e842c925700748df4921803a4b4a48fc01d28cd246e00e92a0922f0074a144913803a392a488c01d1c61243e00e8b9c92170074a0c4903803a4d2a480c01d275523c600e8aa681af007406b48ed803a469a470c01d23d1227e00e921c818300740604899803a4572441c01d22b5058600e81608063007401845ab803a16aa43fc3bf132121c62da88ec902b087ca6f4809847a0f8a388c74b0e211f9622494888f8b09048d5435984760d621abc357244112463ab93fc86b70d6c248478f8b661c32399c2411819057e0af87e48d970ee4a1b464b803a0acc1d392368c2b0f3473045cd87461f12240c235239d0fee1179248872708bc32543598a5615b215cc66b1a2105ee29c943881531734529406b86b202a403584751302259416e895f07f6488a035c17b00d61694014843f244a0d641c983a712ca25ac4bd94c1130209242a584810cae51bc15c43fb8a5625c21acc35900d60fec12285970b4a185c4b2810105710fee0bd806b0a9614541fd80a912be488c4c043fb85b60d621c9c26304c205ec82b8958815325942d28597072618f430b826304c205ec82b895900d602a412283a707f60ae428a854912f64a04239896a8b9742d40818f7887f704040544393930e0b7c05442b983ee454c47240a9872623e41fd85cb0ab6068411e83a701920f3c131825f01520ae448b898b0ea20d241f18831041e05340a789510e6625da2e5c3fb11f208f40bd835900d616a4131802d0052169412f897b244a34742a481ab087e21c44b289170572262c4b891f9069211e423a92d5113d0fee1fd895e89eb08f43ce861d237a20bc46a871307c50e4e131826102f6415c1c982b9138d0e4e131826102f6415c1c980a9123d0fee16e835887270d64131826102f6415c1c9875105ba26fa1c9c4f504c609840bd905712060d641c983fb135113d6035826304c205ec82b8341069250344df43fb84c609840bd905704be1ccc4e082370eb601ac2ca9463137d0e4e131826102f6415c481823706b20d1c16e89bf07260f8a1acc17b00d63504294433f8ea60fea170c34907150ae633e817a831b395c1a389d2815301ac131825d0c2901ae49982e111f20ae4170806b04c609840bd905712be2024119826304c205ec82b8959032e25941d385970b4a0b7c30b898706421d54934897b10621b2c293882709ea1e3c6a980a9031a2382170c06b10320b8423d806a86431d7495842e1874e03a41ee42b9903201aa05bc623282d01ae478898100d61564499823504c609840bd905712b2065c1d383cf10120de41c0895f1a46220c48b898b0e9e02dc1a0835112a21a2c4cf8e390572226205bc17b04c609742e5831880d726042ac8933046a098c130817b20ae25640cb88f1074e0f3c12e825f00d6408c81782b7056a02dc4c3875310fe25441ac8320816f098c130817b20ae256412e902f070a0e9c12f9023056a0adc05b8951121615641d383cf04c6097c3ab925d106220a4107833f0fa102de1d382b5056e15641e7890e80d72604499823504c609840bd905712b2065c47880b700d6205417085970b4a097c5ed89650c2e3dac83d845520ed23de11a8570902b24cc40a895e80d703a42ac826304c205ec82b8959074e0f3c15b82b511ee254413b82db12be1d5c92e887f1062083c0a68ef5215216cc03548f7874e0ad416d832184c6097c39989770ab20e9c1e785a90b2e16942cf895f24ba20c41078147029e0cdc1af92ea816f2604499823504c609840bd905712b2065c4788029003623e405b832111ee24041c48f7692030e9c15b88f9019215641e7838512022544487c87f0eae242e16e895e920315641d383cf04c6097c399897705ba257c3ab925d120e20a4480898a91ef006c01480b711f224cc12f8f6b0713029c4b24321874e23e406489810ab208d4131826102f6415c4ac819705321b84159898705c61d4c1ac8fad12a20c841c492710fe90e261ac895102f61d7c3a983a70c4603242ac826304c2415c4ac83cf0b52165c2d2859f10fe0e240a6831f25d60dc485143898ea615643c8820f111622ec40d924f0c8e0e2428a85fd0d7a)) (q (ReplayFast.packedGroup 6 0x1b5e3a7874518a10e6e1cd86d7135d273e048846c938f224ca2d40d382ee034a4dac3d3043208844da49c58e5e27121c6c38d0ce124ae059892a871f17dc1c749c58bf61a624e0c6dd1cf926fe0ec8563117a005405d438f871e0aaa2b0c56123f126f61e180bc937709140f94705844e118237fc6ff0e0926e634c82188eb31d6422f49b782b201924a9c36b12a526d636b85aa8d2f1a5c34d85aa904720f441149b3809636ca4d1cbc5134630024d8c23b143d165e2988596935f1b6c2d549a98ac23442382c7050431257e4af89a8935b508480b49ab9e963d4c2238f4e93530d1c5e046998d3a1a642d54511803a24b428849a78bea08624d2c6a104311aee81c904109663efa1c6c38d03291ace35986bb0431268e1a38aa092a708541118953031d268639e939c933b090c0f844c38352130a4cdc61b0d9a16aa44ac8952189265e0c28189032925361cc86db129926567ef8177212d130e04784c305511ec62de87b093231e242d5498d811a4b7a44ac8952211139e87690f11ff2139c877494d80d609cc4a6498b843a08540fa498983ca076c0ca4987899a173c19a8169130b1384350440d881a07ec2a64981897a138a06dc5bb01b525f638084aa92f711b424149778b6234624bac0570b8e4f324b8c563017503f607e80f9032925b64b68f670b5e3d924b6c5b30b6e3eea093c21d0446049a4b5c627262925a651a8a31068a29124b2cca10aae1e4a40ac3a115951426284881492c33d6482081c51f7d06b60d881ad0061257e1a1834917952576575931692b30854949495587aa056c0ca41259a8e04924a9c13b0282192a4a8c4330db2525c236494f86aa29222bbc2f3076215da09cc53b0271167629d859c928f16e48b049238c960b42481c06300c2065244ad0031e360d0487c8059194a1e0c3c68843108222ac44a9371097a240c87a845d0b8a04a42d88d6b23d64f1c25886a30c7a440c9de866b09c6120c8fc8157243d240e78d8ca50f1a210487a84b31ad523b674e84a691b71b0c1d194b291b3091c0d483b303e111d61a9890280b7016c23a449b80b6126a3efc05b0fbd22f602d88bc8f13016c5d6477980b640c23a0c05b26351cae02d8e808dcf016c698418780b6061a338c05b1bc119be02d86708acb016ca5544a580b612922b1c05b2821158602d866e8957016ca35446180b6451222fc05b28e1103602d8d2a8697016c476411f80b6047a115c05b11b5089e02d92008443016c8d2400980b6002210cc05b0e81065602d822a82731d143764131832e1b0c9834081825a1b2202ec1c319cd016e040805d0252016c46c8c74810304e4040405d8432089c0988341031e0204902805d0ef21a8c2068654810302046408131032a05dc1a5805c832b020468a80810252016c2558cce8263065435c80810262065402e89f31a2a15842b28c55069504c63738039032a04c402e8779081a062c3c492048263117c09484610262158410c82210ac615342a783c303e11b9e64f894708be31d439586e71245251e22f805b18e9248ea7088e3195635fc661445f88be236664f84ab18f61cac040865b19011cae2588dcb1961117e0ca845f0e551e2635192b48e5715842b286b909c512ae2308aad0261117e02e84ab032a02040b5818b11b21de41a593a527610d2e6b885b12426372c6c1431f8faa45fc9e341958102359c64881398ac215940ca84e302d6017409c892327610656351803900ba103495a408180ba0a4422f8b7b128e382c10c822705222dec0c7845f128e253c6e58e490102117c0bb84ab006e01c43c1916917be0c743c487ab08c204c42b08563021a04bc0ca81b70b5e154438383091c05065608683f902ee0204255803704ae103423081310e56158410c856300e21e0c3c4878d22d21da43d5881311562f7c5f280cd025e0d2c2ec831f068a06dc0ca86a70aa2459c38583ef1541253e148845f16f6327c4a3c219044e063c2068dcb0ac2159402285b1129e32c4258894709c5253e0228219044e063c20685610aca12ac27186a323d622a43c5883f00e223740bb84b11c29253671285aa929711546da492391ae248a4a3c6a325ea101a491c03927b923e673688dc91b32364022803b18f5236669a8037193d176e18e85da8f4f0de43d3487f8b621df6022877c904716c402284088cab010c95a451b9722146c5c445678a5a145c5cf44618a2a08842b38461104638ba2b3c5670ac2158c32a8c191842148460846558caa14b428b8c1a8cab304c28d8c0e8a3b147429a8c1a89cf139c2578c0e88c3159c2b184610b5316a4297922c8b532bfc28b8afc8b2716842c986168acf19542b385a88cab1114225844d186e397a2b3cd7f0acd16a62d48e431d22114c61d8cf68957015c02c84aa8c9f00549f345a988a2112c72145678ac6159c8e085a91cbe115c67545a988a2114c68744618ac2158c2308b0b1602147c58744618ac2158c230817b1821169e29886068b4b2a5c53183a114c9167e34792028b2f354c43c888b256d15de1a8857714460cec39288d88a531d8c46c895288eb19543274425862652a2016c67f0cf216aa015c42526e1008e17e83051a8d006e47c806b005a0f0c499801b005a008c2d38959032e01ac1df83a700560acc171806b073a16a42cb85a50b3e11d44c287571f5a2592016c01b1321) (q (ReplayFast.packedGroup 6 0xe2c5ad8a1116352bfe149863d04e633e44f5496ba666351ca23495da1f6106431e8d0f05be257457f9425241e0e2c3a78b5b146a25ac58d4affa3e2351c555495da1f6106431e8d0f141a2bfc4ae45539a8e154c1cc4d679f263e346acd0f508ae43c2698c471011a1dac16e8c03178243ea527cbed149e307a601c2dd16192f065cf893c977743ec5864bb3967a2d8c96a8ba2973f3a74271495d8c7a343c5068607159a2d6c5b4895d16350236046841786260a4a046c2dd05ae0234328809f0526012c16f89b301760244238841709c52a1e4488490943b4f7c9a793a893b3457c2b6441785be3a7434d895f143a105c69589d90c3a224424892b70f96300a4ecc23f25564d3c5d98a871775023604684e2929b35644ec84511781144687490d120ea0e3c0dd408d8526012c16e82d705be006c23886590ca202f44d980bb0d360234048894d1a62276c6958091011a253400f804b04e634d42888d59173e1ba470b89ea973f2e7c5c88b2d174a2e145ab85172501356686890e7088a437269ac54d272200745f34d318526012c16f80bb012226cc6408d2b85be006c13980c10cf62dea68cd0c31dfe42f4839803b037534564d9804b1245343e77f90bd218a3dfc5f890949a1708c45104a19847e08d450c49cb9396438a67fd0cd1b6a410247ccf8d1f2a3dac47c8eba93b742fca4089da953b47d42eb49d9a19a112c86449a3a1a2433422b8f80925f16d44d18406813b027448b892e8b4b16944ec8aa3073e2a7267cc1fd19be36f47108bf1191d33de383861899d7196c85e4ce78e161552153c2a705a1333e31c87e101ca5162284c5090329330e662933105a10fa631c80e505a1005600a948487cf16c42da90e8871f00ec0228eca822b4bdc9f58117022a03f493f42cd87d20f9c1c7829b277e0b3410c8335071932f608e82fc817f023c05f4cb18b8e123a655c6230edd1d8e3b184ec99433d9c0e18fcc992f3d540e18fbc89fb065408f84fc97fb51041f189e797fe313a017c02f0a5a279a576cc9715da4fc45fe4c9f934e1a0a64dc4af21dd325e9d68aec93c316cc2e389e096172384168417b82f62c2a496c92d1555324656c819716a132065a38b791b5627f2571c6230c422b8a4c3c9871f36071c7a549878392070c80444f1833213c20f3c21b130d07760f381dd032931ee03581e9292507660f181d90329271639b89c498bf117467249c99392138a090c0452481047608e8120935b306c30c4999a2aa266462f84451f0926ae4d589ad089e11548034b098be210ea284c509161111062f88440934f4d0425545f18be2269a63accdf08aa388262fd1551f01315638c92a293730f544dc44fd89fa12a2516ca2d14e531465ac8b7316f21ba43034c3b98b252949dd4b0d96ee2bce53a8b5905c22dca576caed161a0e8457946b78c4650f20a2c6b7028930de117812d0a76173260dc5bb0e021e2430b42018b420802609cc13183641642268f5c983711142248f6298273d8482a845320c9261e10981f080c7018c4c34081845e0202177c4b105dd21661a3885898231d143644bf188aa2fc2216c06b085921be117886e971314cc5c449a185be26824eec5b7157d1476299851c92a31d444ee40238cda008a488c69f12211b5e3a686d68c6318c44a8494f82b6253a294c74f24290d761ae8528844f09d41134c0f8e8e190a606c74b25fd2fc62f194cc97b70f3471c408384b2020a083c3cd020d21be0a7886e97970f3471f491b80d6246a5e3cb7307162d6232ac5c70ca92a465488b6696f70b7c00d8b7a95df2fcc29a8aee934745f43044417882e268a5e0c44721b104860908194975b2eb422884531a152eb6752845519fd2e7678084551e192e2629c853d18812dee44f85fa96232c4476084471d8d2c4622a84491e6509ee2b4933904f52c0e2958b029613047c3a0427b84f62c0e296852f16052bfe1c58af98a6214cc57c4afd8e9248f49284ae194fe2e8c1a48b6295772a9c8ab46978d2e0862508ca111689278e3ad83b90da61c3c17f89e31a79283e5078a72955b1d6c3874a0d941a2d8a555c09908792a9e05980b500612a7e1f18b62952f27d45c54a05940a29ca41acb7316b22de441a8ace952713ec2a6492b82ca24aa548cadd074a2eaa531c39f1b09294e1c58ba2945b0e2c53f4a178472518a50ac7310e1d284e542853114e92846a608b60941f2a141d08a70941b490c5d24a0b87422d42504c13d028600c2503c7510e962eaa502ca85074a2982501cedb1b6a3c3a09dc141027600c2500cb7324c62d624f2c92113c918ae74a826a8c5318a4315802c844f022411349ff87ee33e24fecb7916b22dcc9228b6c93f713fc2a649f5a55a45424f9c52117311b9e78790bd02ee3fe2358c9210dcd0516358814493e316ec34146dd8dba4a6a4f7c02718c105163c4802c801300240a247f785e61fda4f6c5a9183230442918b008b532c242d449eb89561a0a34dc69b0ba1279e28b8b1093cb06b41e2487180b221c22cdc58f0b361a0a221c099125a110a4f1c1b50a9d01b61fa806c8aa7511c2a949df9b72113c8a749dba18a3dfc22a90bc93b3169453546fd8dfa17ac30d490184ba0dac138890092bf2aac4af8a91153d257e4af8bf093af08dc51649d5829a4e5c9a249d3a80e0f122fdc5fb0b55063e10b8225031d) (ReplayFast.packedGroup 6 0x43040e28f7e9b7345d42714dab959a2b6456d87c5144927566c489d514593626598838b167936169f180bd25860bf26c1c8ef040e4c7250cc23b143135fe13f82e29af31f84241492184fe3a720fbd14903ee242c4904ceb99d640da6bbc699122535c614382928a4f504c29345798af21d9a284c4cb09921422626c68b029a3a8a293cc210a4e313254ec14302c22a726acc71923e53456123842c8d63050c3584c618e9a191a57cc74f0d5516a601d80451d91147e2d4817b8a3e05ea577caf915dd304e6eb93809807087410a81f0812b025463040e381be038a5b8c11d0cdd2d2634593fa962b48ec6bc4aff8e0e22fa4f7c4a323f227bc8cb44c38cba130a54ec1e103ae0652513d29f0155060e1d08182942301ec074805c93db070c7db497998262edc1b7826b0b6625e24edcf351df63c5c77891651e5d05ee2d4817b13d9147e4f6851f0a722c3a290cb150a422c3a4ecc3e9090525661e794ac929f1884727493b9e9211247fe48f9a2f65072092c125271522f611b8c1090ff496c8ef48358892115489d47ef85e61fdc39783948c172e145ad83a11691076e13a808903ca076c48183e68aa717d48da44a5817a050c0ef897087cf07940ed88bc86032ecc305408d8fde3c9422b8ebc809b02342708301009a02341e1813f24121c1c046804d027e0c041e192091492152c4a0809f0a2a0b7c0ab894f281a11c448d83e7052634544b489d91a690f9e046804d027e0c041e19209149205742a5822504861d6c49d82df128211c48e0891b0446129428a8157129e50340db816b052609c44ed85531366300c33785c1106a50d4a0a887f07ce433c85290cb212e16bc05643e7a86a0f9c2239099214e02b486b487f96662dbc5a386d516e120d67fb89cb21d221fc8684301809a023409f83008dbb00ec02b8dc0860302340268301082e4822180c65705260c4c0468301175a0132180c2df0036023402681eb23fe0a4c02588830122055c0c7824303b625648c185750cb219442a6856117ce1cbc2e88c02809b195c02642fb9a8e0bec3b586dc809b0a4c1898293009a1d6c16f801b06024afc38785bf0e621744060430185ae0a4c0268471011a11ec16e830129220b7c2a9854f06120c5c90d8c67106a23e4907896912ba029c94848f99422019241ac515106a5094907945b1122187450e8968906b3e5c7c688f9088e2bfa36ec1b5294a0be436e45538da60c5c906842486035244046816b05be18f416e830108f6195c2a989a30a2a257403284792829154e02682dd052611ec32b875b0aa614544f686d12811154e5ac860716e50c067c48f811d723da42d8803b00ae171c54e404d8cae0132032ca41014e2b62026c47b106a0b7416b8d770526023416f804d073a0c0490d8d3512d2498c238895d1ae101366bb82932922023416f801b0aaa23942388419013601342a98065141a289c90787cb1116224442d861d143a029c568935b158d01960328f931ab135de5bc8acf16e6045e9088b5880cb3e342aa8f92809b086c10e920d022e0264032804d0061289e1ce8969146a291c72d8a2693b308fc4ec8a1c906b11eca48939f13460b7441a4d73a2be1f2a6b8cb6916b64c7c5664d6588661a62354c74f0d5134d65b18ba3068a2cf2693c4330a9d337e1c58ad899632cdc5c7834516b92eb609f894096f706142b1927e91f33e4447c4aff89f23e3a3bcc3d326a22c22046c47b01191cd62648778898711a40ca408d811a130c28894da8987130c046867d0d4607f46588aff0cf219fc16f801b0c520a4c1388313062e195c16f8735017a15545d647358e6a085c10f82df03e24e1405d809107e22dea57fc3d307a20a4c6d8831315fd32c61f9808904ae0b7c31e8c8f1c3632c402b803b0b8e16c48f592b512ea228c6b28309062e377c693810b0ed201dc0518cdf009602ea57fc1fd01122bfc7194cb18112323c6588e1a8987105c2614d3196d24bf45424c5194c20d0c56447738ee6286a4fecb5906862cca4dacb6907162e92444cc5114fd130e32b84c28a230c2414944c3811a0b7c00d86290cfe0b7433e82d7052609c418483170a22130c4fe8d310ee6314411b89f50ada224430e82370ec20b7c00d84711a3205dc24d86af07e226d444489ab1b6134c65028a0f03f234aea52854c9a33467c9d480f493fb02344fe8c5124c62d745b48d770d7a126a4feca7f24c629ca261c08d05be006c314867d05ba19fc16b829304e20c2418b8511013e27f426180bd29b2283c3b9823718a227d42b688910c3a03cc9a780c908e22c7a628cb6306862cf23b9d3b71469130e9bb84c30ee527f604682df003618a433e82dd0cfe0a4c13880bb13fa02440ff854d18a2126a288c08d1a56276c68c81f9093614444fd90fa9a33023416f801b09362f1c05d8091129a1534628c3f10039144631e8c510a21276e16f863d13b63462695d4910aaa268c41a4d0f88aa3c824e7c08b139d2e765ce8eb899f314c457e4c0384e60b7c05e89b3003634ac69a4bc1946a0e2c5204bb3a2fa1012046c65701192bfea688c949423498c4ae408d882e02324d1c9a312d725ac229845521cd25ae7c584511f0d023604682dd1781257656680a71469023616e8c031a62194432c8471011a43ec16b829312ba25ac57f91af087a005c00f831709c610b474e822d1766)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x494444888b90de60b4c563492d8e9e1d245d549018bda42b2476d1a11f4d22fe2f182a2912b479c53f487186922da23f5c3d503fa24f463a47798e522852382c4b31c711bfe01c93588d531ba4306463585160132312c8ed024917ee32b93668be31f84236821d042a088c53787048bb718d400e418d8e9e06322ccc231014e072a2c8cda918a607e22c5cf1b088e3c4a2c1c06f229a2f522b5c74f0ea62e9a286cb7700da2bca275c34106a613aa281cad924c62b32275c06d05be36242738bff145a0634275823916c513ae2738bff031a267c5b1882d17f905ee5938b7f173205ec9408b5089cf294c5b344bba6222d9225ac4cb1a21110e9cd8b688497162c2c1860c844b35944e240a99bda1762036c24b00da02a4112836b23fd10e61dd8d2a81531384036813f0151092e09f806c81530dac16a82db0202092c03682df241a1fb44a089bb08720a4c04e80a90b1e173c37f857913d510e60368101062625021c8cdf9152d0e365888e02853701f4a3a425f9fb2423c2589080838332c468b418f9606063a036c10100d906d62598c9a831f2e9429d8ad882b319e433f88f080db137c0364103a19a11fc7f9406d80da0b7c081818f09c205620c7c5bd19890566081806d05aa026c16d80fb06d6092c16f847309b20c5c2df920d031e0ae4012851f0a9e05642bc8c9e82b3026c4728317241a05ac0748313061234f4a18889510e2139c7ff90ff0b5e484a081c4e106d603ec03682db05aa0a4c16f824b0206189423984d90be60ae40ac859b0af202744f58185132e1644745867082b30a4c312809b049605640c289970ce20e341c881b50a3e153c47292bf1446319c67f41598526026c130824b01d24c24906804f05360094286851f0a9e01dc1dc89b111ca319a081cc6f1512007c04b8955051101b626f806c815b026421f409d84ea0224984920d08c101b607d836b02d60b7c07482db05aa11cc27084d900da0c5c966829304be09d40448997062a0c2c04e85bb15fe22fc2c98a890c2e03044ec9057291a147c4ed8c2f0002235c4bc409d8616050418a82750112097c966831702520b7c43a80ad0b3615e42aa89a70d06164404e82850fde110c71f409d84be05ac074809d05121a846a3877900a2147c4728e4b13b502b61858141062a097c18b81290cf61cf43409057015a4afc941809c815b097c2a785030e0646ec11385fa813b30bc0c882df01d22aac4728d351962392420c892d0a56483ca07805128b6223c446886d10ae12ec0e084551d8623ac7b1406d89b213841b5824b05be4c240c7806d1c5222fa036c4d901f6092c1b5818f0572487c0ac8157028e483498484e108e60b5416d82df0b3201b42cd857908c2269c8a5829280db01ac0c7920d04964c2416a82db01f605ac074867b0e7a1a048f882fd06320a2c1388901013a01dc20c80ad0b561a842f884390e861c0c28f8aab18ce34d4658806d0ad61b54907888b068a216c59a8b3b162d02b690691f102d60b7c07485c10ba21a1495f8515185e01b490794252816503c5ff856b111e2234439886d119a215c57c86a90baa0704300810308b212d42588f43015a3d1225acf6f1efa3e8c26285da8207115408184b50976096c33283f9038600f451341c189d62c7c22d81c115c501b644a88711cbe16bc7c884550206426c7fc907721d63c3c877810b0cca178c01b806c8b33056490684e106260a4c027825f0512245c2cc859b08761c2c3f54e61868a2d6a72fcb8b24c62d72725ce7711d64162724ccb11a6a498c5b392271599390e2aa93509c7f2394617472d8e5a4bc271cc4511b3938c61c58acc9557268c61745018a022aaa41ac835089e445a717ce2f1f3a3eec2288fb69c5f38bc8918453228138be22b8455223d21c67ca910921e63c6487b845510e138a62c989908f4f178c3d34543838a150a4d8d0c1208243947f98f870b660172399c733136129463998e29046e2942526c68b1499342e1178d0a9c531ccc4d88aa09c4f1d242b94e259662181c59e4959846e2562710c5070879385656c8ba507462d42707cefd08a23bea482cf25120a3c72705c451088e404a701cf251e3a113c75e49ef817a07944b849d993de2c524c8ca890d42306a2f7c19f0cf61bd438085bb0cae0db41b5835306ca006c14782e307ae23842f78a89132117be00d88e107ae380c2f789d89c071a5c271499189a2264236acb5f16622d8436a8b44936308fc4d84df993ea14dc5d24de388f618625e5c63909052cce53a8b7316f22ccc5bb80f716d9035606480d51471264625586a11321039e04580e6969f28ec5128a31148e29149dc8a1a8d3b2d3c5e58b2e8acb1a742b24d1796ba37cc5c54c2fa8622802613cc2714c912be25790ca981b15642ae855f185d173629e85cc8dd7089c144451d8e8a1baa017c51d005d13d627a8d50942f08642e8801c824f0b440938922927716cc68b85d88de324ec7fc469b8146019c3784527920e00b228ec51d0a4d18d631a869a854f037415349bd8692285a4cfc347133d24de1fa8936928702444a1452184723032146c2df137900be146802f0a412ee63108bb89bc314d45c54b1f99564f2458f4ddf9ba6138a6ebcdbb0392071c7a34dd180f64e048f282a09b972c6c1c58b269b830a0c1684dbd9bba088c99643e9851e0fa41714dbb9fd6) (ReplayFast.packedGroup 6 0x9fc563410785ce29840368a25047e461444b8833111621e444788730ad2041c5648303159a19f456f87111596106c569859f084612147218ad686070b9c5308d2305ce29840368adf12822b3a083c2e714c20d8c91a8695020e0e0c126837506064c22083c2e714c2041c3ac86d30da22b4c5658ad70a2e239c20dc4db15a90e0e56682e714c201b45128adf0e221fdc56542e788c62b6411d838315be1d242748adb0c72289420d8add05ce0d848c28465112e0b4c13f8833159a515c388839d0c590b9e2318ad9070605ac3248acd18a20b9c303464985a611962318ad9047613a456d8639144a461444888b90c3a222c8de889708360e0c56f8749126a24c4563862308ca370a20dc46315b20e0c56f87491cae223c466841b15920d1ca7d441b88c62b642748adb0c72289472b88971066506c566884b1122187444591bd04760c6c1698ac70836188c8ec88d50192370c0348bdf182603ca31cc4e915b60e0c56f846315b208ec56785dd0c460b54563462d9cb62b2a274c46315b213a416e8e3089d3118c56c838315be1d2411d8573112e20cc1a084e915ba1d8416f8a2507062b7c2318ad9047605ac16e8acd0c923142274c2dd159a0d242318cde8707142c2318ad907060b84566438385ba13a4512846315b21b8411d893512622b6c3a981a31116224444b91bd0c3a22e41c182d3158e106c311936111aa370c8ec85af17be269c2f187e310964dfa1c1c46315b213a451281a3112222e430e888b237a225c3a983d90476156449a8931079a05346af82d3158e188c9b0868d0192370c8ec8acb0f22269c1c1885889d30b6c2318ad905be2b6c3a98e3d112e20cc274850b8cfa2b72274cacd08c601cc56c446389d2289416d846289d3142c31c8ac708de2b44313847b15b62b3c23184e9068209441ec84d115aa1574344874d1abe0ec456f8acb0de649ac45d44e989a22b5426e8add0d1218e456380c9046e118c1e7814f0aba11bc23d8ad115b618843a6933f11a2232c40c83b1041e46f43e88acb070e4762231cacd0c5a11f451284630f9213a2231cacd0c722b1c23e8a25019220c441787a310c222e4237847b1aa22b445678adb0c42118c3aa844f26c119263a5810708be0f84388839d1596396c293c6db050e149a31cc4d115aa0b4c56689bd0a1518b61a4850a8b1b0b5c56d450b89ba2b72274c47b15b50f7631083dc88371e0456342e7831e2b4a083c2e7020e105626f8ad8820f13a4173841515a201b451280cb047e35cc08380f285cf2984173841b08fa289220dc41b14c215d4173441b94c20b9c2378ad1019608dc20d8adf09d22b4c2c68adb0e9a187c6f18acf0a6e393c30291b72241106e2858a2508362b3a285ca6108fa0b9a20dca6105ce11bc568858d15b613a430f80e9046e032c05e862d159a142c4628c610bfa106c92c885d10c621ec3d280f308ae18e456b8d5315960ed440c463985ce357c190441b889e106c223844b15ae15147cd450b94c20b9c30f846f15a213a4065873110ee2184231841908362b5c2a2850b09a212149a68ad48c5b032c11b8349283618a646388310f46218470f80f28b1b298423d82e689d32b742708add14c213741734465934e4d82173cad905ce18a456e42e795b20b9c4bc8ada85cf192451281a311220b9c30e8107269d105622e862d08de2b6420a82e7144a01b43248a60882b2b7420a8a2500da18a4530441595ba2b6c27484e114c10b9e20a823715a218e456380c90c5a2b6c30f8935126215641708e57159a1dbc6e1888b1122174c8de861d23b223549ef80f5109601ec2f1803500ae02c42c6879322d21da4041827d05ce2f6a20acad10c722b1c064846f15b210546b993de882b29845688639158e03243168adb0c3e1cdc11f84d915aa1f2c6e1888f111622442e98873237a187446a80f504ea015c01a80711a3e1e0c5648843082a4a22083c23f1ae6467c01a80cb0e9e156430f893512621f2c98a888b00fa46f442d846500b2198453082e1159a212c058879322d21da40a48795068e041c9a947958c3e507416988d5158d19863e5888f10e601f401a89351262136456a8ad30d12198405893c10f2519863e5888b237a08fc30f87370a56113c40591f3159a2b6c1c583450c5e2b2456393031a3d18a649986610c522b6a330c6a309d22894324c16b0ad21cc439b864915ba0b6c566850307160e741a08c510cfa288c40a8ade8c930b8416d8acc89d308ec3a9861f126a24c40d1876f1116224444b91bd10b6187445c86490b5e269c563863915a213a498a8661269e01a4227807d17aa1e5405849a78b5e08ec2ac83cf019223548ec93df01ea015c2e385e3006a01ec2ec88a322d21da4041931902a21ee24bcc2e105ba2b32405c80b12a9212e425895585ba2b6a425c84b14c2202e036894115be202c2958ad29097395c44788cd10960d1c3458af890970d941698ac710960b6c512484b9cae224430e823b019203d403393df159222e4445885b237a223c439874f26c2188c6e1844f08c60b042e9827504fa3a743f38ad510964642405c74f0ab224d40b5806d049a289411f9251111622448de88b905ba0dc456d82d323f62b1c1da83cf019227448ec93610c462b2c49c80a5058237ac2e3805709b201c456a87830d12202c36387d0928328942988749047e)) (q (ReplayFast.packedGroup 6 0x107e42183f702d605dc09590cf0d72138c209c4bd221e01643b4841f082504ce0db81370266042c0bb90b305fe433a27ec5e10aaa153c37084e50c1210c431e8e528897022c223844b223d0bb604584470896447c045844720b61fa40458447089e3e743d490f309fa26cc84f8291219e0c24859810b06f247743f8880705da0c748bc44fd888e113c0808f9c85df028c12d408b81163ebc2fe88348117022c0b5911708a244dc2f49015008a13f40db82ef20ce0dbc3ed87ad026604bc2588105226613649e142ef836e05ac88b85e9202a16d42df84d909c20bbc899944d244a4e4227ec9330117040405e911708a244dc0f281b7020217a480a80450b6a15d4798877d096213f4899866b0116419c1b787d30fb6210c3d6899509c647e435c810521b605dc0974995a26e3cc411184bd224a01644ca408b8cd60794743804b01151df674391371e6215d40db877d1336262426589a48efb138c35c90db02ee1df24cdc04513352696899810d0241266e25e8223226e449402c8407106e210c4cac4132342117484682c903b513f674384b1226619ac40a84fc8bd33a1c2f4493380da02f225ac1e5096a2622045c0bb13de022c25a490780da0b7c99d4741920e24ca0d6c06b035900a6014874084b70fe412d462b8fc618aa158c261056126462da94d292f316c49e344a58fc612921a5c7e3069524ae296892a876b0ed470340df81be5172399ca510ad21cca4aac2351a15026604c8e20854f18cc15348d785be235a358c13f0d611cd68d48bfc8ac31cd42b043018b6a0c024a0c4c9271923e647c8ce4926b222c8de8897079e1ee41608147259124ce34a84749263081c7d6492b84764aa2493c3cd0e8a1a2c3914923845e08c41198a1e91cf375c6dd8f8703863fca46bc5bb1989231e3ae84d11349063e03c818f1bc22e4245dca7916ba2e3c4de8b86895308fc94b8464823f047c3aa874b1845047e5f7874717e503fe5fd84f90b424bbc25480ff023d227667993f71185220635391b68c6b0b7c32742d980b200e437f826b11d64acc18f82370fa61d346769478820f012c0cf877b0b7a0b64148863526625034083487b812221a6025919884fb171c02b803904da1f4c8b4827d0faa45fc3ed878b0b6647ac03793d518ae1d3449348638d4e468a42ec059272a4dc242cd27717ce11b439794988bb7176c34b484b83f201e240ac66b0969096e12d8d369017058c19b429f86f20a7a3fbc0f3253a05fa3f7c1eb0ef51f8e18b831127b51e969e58eac8acf159c4f98ba48d8f21a45ef42eb8d8e0bac97d4409808a04dc44e840888c70b0c149424f8ebe093a08ec11d197a118c19785628f2b24f44cc424f849e0fba3c9c1bd2285002635880088f0b325c8114781845e08cc53943c9879a0f2459841ad835a47c23acc6810d311d062d588e1054d17a60f581158c560452058d24d0fb61e643e9918f007e178403e842f24e202c42728c2a8bcf1c1c06d85e7197217a41bd85bb0e82126a1f3c64f07ce02f23a0c5eb13351cb60068067204900063c7817700011aa60e180788003235c000466197aa4f1c5f193710f0a4dca324c4510d5118e602c94728c570624315411190ee083c08884c4863f16cc18f93b08c5b16cc02c86fe8c5701b45bd458d852218d22a5c1c506a9142e03d91630f2e22cc9bd80b107462afa281c441004e1d02274d25b23b1136e7df9039096240fa158c8e10561122e5108aa115164c84560446581e64f7c528446380620a1417e4427989e300452f932117790abe2db862a83ef11f400d875d055e07dc2bd854b07861a04a28937d03ea1cb438792bf0ef2030410e86cf0ba20a2c6bb8b71084d106ea368e0b2012112c803428185020b8a20ac2e307070b2414942af87860aba12ec25d05c60a2c58542af8cae152c0fb81f90202152c0fb81f906be164c2bd81f503520abc10f821d26fa25c402584d109ba17bc4c8940d1836510c198944a870312d40ca41f78eba152c1e1806b0622503423e81f70e1e4afc3bc8681018211ec2e8828305c507de268831707860c4423e81430cfa0a4c13a808908f6164c035857b0a96264460d8335094a07da1b1c06b1256455a1afc7370e7e306c3bc4355807e27341374303932a3bba173c5390a662e2a15dc1c900f108960a1804e820f0a2c08082e327c6248a03cc2e714c210541738a6100da289411f8559126a24c40838adb044a2b7c3a48e27111e222c448889710e6187441982bb15920c0c56380c905ba2b3444088091aa21c441a28add15a6106c01a83cd02aa167c94484230f22122c02c80788607041c2c642bb86062b341738a6100da289411f822515be389c44b8833111646f40838adb0ad20d7c1aa82d7158e03243888acb0fde396c14a827505750d561ce85028607041c4aa42258a16041c56d82dd159a124416b8ac707160d042b48503073a222c8de834515921a043ad893305ce29840ad830307aa01b451280c91aee1b3c115870f06c609d48ef82bb15a20a54112854e8607183c3088d76820f041c56e82e714c201b4512823f230a222c31e856906062b346d58503068a0e74564835500ea2b2c566834515920d041e491bd0ea615641738a6100da28943528383158e188c8ec83810fa10e0e13f836385260c2490d435585ce29841aa806d144a24d4498868d1cb6) (ReplayFast.packedGroup 6 0x1c842ad8203041a1c542ac81f7244a31248d18a5c800339e4396800090bb157c2ac847b08e22dfa42ac041106b16d45e1481f8abe1574a3b481d888e51f240ac55f0ab61784223842929ba21522f8cbbf0be1201e2af8beb0ab211bc5f647f19d6a3b7422a8ee48fd740e422a90448fd33c046da8ed88fc712b480d47a7847a514a3b1c67700e10dce1b987628bef17dc24d47a5966e0d0c53c464984321b44324479f8b6e207a3cbd2bf0ba200ca3c9c01b05c6238445a478985960b8a31bc2e30c6e37023c0c8af157d1df617183531b7908ce03c8233046228d20edc6a10431017602e81da8e7f0174463408b80ba022a099c05d026500ce02e803281ff017407f44b580ba12d2387c05d19791bc602e88148bb701742ed400980ba002208ec05d0239045602e811487cf01741f346c780ba26fa2f3c05d0bcd0b3602e82cc86c701741b145f180ba17c2359c05d142d142602e85088d63017454e469780ba1ac234ac05d16e1158602e856089870174261467180ba2622337c05d12e1110602e844083bb01740ee41d980ba0762324c05d161118be02e89ac8c53017434b462580ba27aa0a2c05d0289183602e89968c13017435945fb80ba25f22ebc05d120503f602e80fc80b7017402d449b80ba126a0c3c05d030d158e02e867089d7017433744ab80ba158a250c05d0955118602e84608573017415c422b80ba08aa10cc05d0431065602e8194870301744d442ad80ba0e02130c261055a0a0c01641cf8a6a08d498b91b9039d124e02c8492888708f431080cb0c521f221ebcd47064234b41eac07914c6110a1e8c22f22ed06be25081ae878f19ec34085aa875b0de42db86e90bc60eb440e8821230e1f64151800304d50a967fc8ecd20020f1c80182a51e9211541ea83d11f810a961ea8fc1078e400c1eb83d51f8240041458fd11cda0a921ebce3510f63ff21ead001078e400c9d88d8f1ff50f1e1e38ecc87a716ec15843c7a0020f1c7a486570202186405e810703ee3f04241845d27621f4c4218be31ff50f1e8008ff9078e3f042de809f05621bc41e8c29105163faca688fd0878f3fe415a8fff056f114c6da42b58cae33da155c06b0d2a396c51182870cfe19e44d7426f8b8e1b1a114c00d20dd087e3178bca842f15f445587dd06de4ec448241fd802e448a0f8cd6d18b506fe4cf879f01e5054603d885c823316dc62b4089924628a4613405d81120c3402e408981124f6a054c5b126510226189805d811209d410b829303e2085c95281bf0112015c0fe803b02320fcc39f8229078e0f441a0821f015231b47198dd51b1601ec13786571c561f4c3ed82b50aae1e6445a80e900ba4b74055822f02921e4a054c1f10bfa085c952821f037e022402b81fd007604641f9873f04520f1c1e882ab18ba35a46ae807b0cae22d4074806d00de335c05489750f061e1c15a82b722d2155c3cb8c6117be054405588c50f0206f410742ab8112015c99380e90bdd087e10b8624837f1f8c10b8c7d192a07c49528c85023206fc63b8a110bf5085e0f881fd052216349b380e900da085a054c057007616c42e380a8842f4a942de808907a60f5410b821f1c66375470d8317061235346fd8177063a0de4547421f8112015c01d83d507a216c42e38dc700de1e3430b8593115617b42ec86a3127a38441bd84451c2d085e04483d307aa32546478c850612321c18e8cac83e3085c10f84eb05560a442c6936707ae32542eb809f062e07c43548c768baf0f5c0808c7087af01b407480890b8e07f42d883d10076015c6e3806f0f1a22ac2ec86a302021faa155c62503fa0aac71b894b1ad10aae1558d9103fa13ac2d880890b8e010413687d522fe17642eb86a30c7a4d9c30480e926250aae0fe83d307ae18342ef85e30556252c6ae460d83fa115402084eb0b622ecc0fe84eb0b6211541e983d11b5a1832275cead0f4a1c3c0448275052607f42da8e331b16011c13587d71166192474f83d10c4a1154681863d0aea1ae427593668e1f38cc10b821f0b1a4d9c0808d05062e07c43548d4c8c4b1f8c0df4609929636d465f845315fe32ca097c10b025d17a637b8703044d13f627e90031ea6072480f45839c1e3bda281c379010e22fa27ec4fd038e070c7dc44fd9f2e0714883444b8896071c0e28f94889727b4882441f8b4a04b45764413848e07c21fbc23327c90bb60858120856317b463442a180b2160a0edc4f92272140a099c98d01fa27ba082cc59294a47b2059cb850f6e2cb2045c0b303aa226407e40778c460b02019c5ab01821e2438740258b6e1e9a00bc08b088e113c7ce800d8116111c006911b05da112c03b804920163c8c01985b704d617843eb88b30fa6463c08080170aea04142aa84fd0a9e1b84340867b010e009494682af213e0874158863d12f504162ba87db0f5a1f4c12a81b70266107ca6b400d8116111c17680770092402c7918019006616dc135800d0fa6210c12a83f708264f0a006c00d021642cc17f8e79219d01de08282ed0b6e022c2238f23007209ac3eb88b30fa6463c2258575020202e403b84fc820b0bb42db808b088e3c8c01c826b0fb61eb43e9918703fa112c12a85e1036e07ac0f7900b00d643cc09981011b66427c04382a1176a0acc859866d0aea107c0978105021a446c17f84a7096a189426580e303b5))) (q (q (ReplayFast.packedGroup 6 0x2e2089c1130129054604a8d4f02271fbc1858df6800b001441b8843013100162ad855d0bf6125c24a80050b02101a06dcc790616322204ac505012a08240a8855f08de11ec48085eb1809025610480db012a12cc7378ea109aa0f4c2f540958226036c04a8d4908a634e46a784d581b616c404a8041115e1012104c50509aa044c04a80db0082156c2ac82091d0634fc0e284b30a82221c41e84028413141426a809501b60104a3d918f106e100c04a850509aa51ec8c788370226036c104853f1a9d082628280db09663a8428284d5041114162ba81508413036c2d887cc82a3156c2ac820902a22c3c2af8c33012a11cc2e78c1882a3141410480950bbe025432180a701b6115430981130ab2194c67b81511aaa13e4a508a5a8ca7157c2ac89028c87025406d855904122c0422a86130226190c0a88cf709f2355473d94a113123aba321c2090ab2157c2388b068bbf0b7c2ef461b89920862309c61300da11cc104811301b602542af8559160e3024559948f08a604b46a44613841202542efc5590a4301945b944398bc63742104c1130e3e156c101855d0ab208240fc839d087217ac60c8c17035642c40f98247100e135c60f8a4f0e7510e6089820903f2156c2ac85bb0e12186c37e85ed24ea135460c42098412184c104811301b602542ad855d0ab211c421c8c43183211540a88d5508ce153437b8703187a086426494a0887308242388515036e036c04a87210e3615642a4843902a2307461085211d1e303c29fc5b10fc9148604a80db0082157c2ae85b5106a1f9441b88a50bbe398a21cc549041211c428a855909f24d1c08980db0e421c6c38a85591aaa39eca508989187e190c62042098226036c04a855f0ab6156461982091812115421c84f90a9230a49cc94a11aa910e62af85590ab630cc0d58113137614fa104c5590abe036c04a8c090892115426a8e8f10ba33da089c0db012a157c2ac811304121484224845509aa3a3c18585bb0e0e37c42aa81ed087238b43298be119960de46e646538226148426a809501b6112422a8e8f0c271c1c23886188b4b1a0447845218412141226ac0db012a11242298e828413044c2af855d08de11ec0a884d1180d054606d8095089211542298e8f19ee3a0a089c61308de184c18a81511a5a044a0a8c55f0ab62df2089c11302a217ac30984d506220c54128830b0abe0c84a52865322ea08245578bf515da2f341a18e0484130c2c18a94a502a2184c19081130bd61354188825102521c6c2af820904061c542d2852115e22fe45ee926c8b4b1c6c2af820904061c545338ab50b4a49b2290c613062a044c0a885eb0642157c605811302a217ac38d855f0412148457d46538e36157c104855d184a2c145fb8ab10a4230c226ac55f0aba135460346298abe080c38a855909b2135c55986c91869184e08981510bd614162ac8b7289f7312c3648abc82a317b427d85bb02a219ac8fe9363062a14140358629113e4cc20a8c11302a211c448044fb8b761c04329861282a317b42dd8b150c35044e2ba91bb022611a423384fb0252183433283d302a119962ad82030e2a156460c8aa9179213fc364849b183d0546573830b01b6199404a411395ce0c2c04a80db00820fcc2af855d0ab21dac2ba89e9181211541e98e7b1d3638046ed8eaf1982044c0a844fb95ce21945df80950abe156c2ae8c2d181a151c27d486595ce2efc18580db012a15742ac847108de305c67b866588aa39ec74d8e010c9b0a742fdc867108a02622f5c0db012a11542298ea68bbf002ca3f45cf814e297229fc85d090513ee2af855d08fa11bc5828c07014e296206dc0951c76157c72a85c519062134421878d0fba228c06d8e5d0b5e327401a93b11ade0a2c14893730bb2368c704834711f1036e72a8c830b76036c1588e4081b7211c428855f0ab601f4a3d8431089a177c06d8e4c8133320c40f8cba812b33a46838099012a34342288d0119de31cc40f88490eea25f4663899519f60c2c66d829d8cca044c24e409992fa331c18b8db5199902564be8cc70b7602540cf87070dea1c0468084ad19f64b3426488c7043102562dd897d198e157c2ac829d259a19ac264853f0e0e1bd4384870109f6340410c806b088a23c467a8095185202642bd82ac8a7f25f466392cd09ae4e4227dccef0ab6156437087071a0214fc639893311090a764be8cc70ab633ec27d8947106e219414e830b19b513ee2dd897d198e15742f58cf50bda13ec9cc86f50e121c0458a806b08ce26e431485fb04322f44185948b0b9e0c4466d8cd3063a338227dc5bb0abe15742ac8cf70aea1c1c326865313f2153461484fb187117ae2dd855f0aba156420c84451a0233dc2ba870717d2193432989f90a9a30a461c85eb09f5251e4be8cc7128e0c5c666497d9a0e25f46808cef19d212cc4c4497d99d225f42588cfb1a0e26562ba866b19de320c4238851131a343440e8cf5232a13e49c680270a9a13243818440931b15d433587070c320dec549864d093525f64be8c72931322bc6b5497d99de33a440f8843106e35ac68349759a9e0c5c6c64971996a114466049339086207a491cc791aaa34fc40f84470855241601d804518f1240e2398b7e918f193499845f18cae331227dc6290bb613fc27d85f0915f46346414899813e17f43bd820d8c32) (ReplayFast.packedGroup 6 0xb163a887a6853f178c14f42a989ce28b4712818d25aa2d8a131c219003a1102015ca45146200ac520422d80722c4a0eac4551b39046e804900d08ae3d2a07cc565005101461e180198d020062010c6510431006633e81f700321d6c08d80f90dee0c2c17f8c0303ce5034184802125861cac1798ac305ae0a4c375805110ea2eec4af838d1b6e39e44d540218cda00643ad811b01f20c2417f8263113e1bdc10c82d703aa13ac01086eb0099075619882928237006408d8aad03aa4f8c91c41d582360064185937d257e08ac489411b8cda098c00c889f0eb61bdc17f82190612046c198804c82371d6c16b864f01771bac149401980321c0c05d4019803203e618581f88033006496183b513660b8c16193ce80334afc336830b26fa03e40478db30552006416182fd05fe0cf207cc779257e03e207ec0c9095103e633682ff281a1df46c240bb80b646bc05d867d03ee145437b830b05fe0864a06868505c603f460180f9045a090c0ea932d05a224f4712827509ce2ffc9fd811a83ab0bfca0682e303ee2b0c6bc40fd8cda0c2417f805b01fa118c6c240fd84c61d641988333054e19c416280e5087a271207cc2ff281a0b8c18480bb0616300c99b869508c64cb205dc66d0e5213541d382e305fe13b202dc05b0dea1c0404585bb1342086202dc6f50e02022c384805b017624a417140bb8dea1c0404582190b7619ec1d3408b8cae1c24383808b0176452439b81f7120225ea05dc08b0e121c1c0fc806d0cae19f40fb890109c61a7c188940d0f2a035a045c6570cce1c2403587070cfa13ec0ef81d5009202ec07c80fd01160d8c54486a0817713ec02486570e6e07dc24189cf017513ee08086570b763314384870726fa262c33387010a0a0b8c3c9825d198609fc27d4505848e17bc1f744fb894a361418c44d585be006c44f43a785660e9c47040038006249a265c0031269044600181108987000c4ac449d800646ca24bc0032589125600191428863000c5ed442b8006464a214c0031ce1033e00180ce8807000c30a437b80064daa077c00301dd0de6001926a8563000c965429d80061f1a107c003041d083600187908413000c3dc420380061c8a0f9c00311410596001889a82c3000c3e84151a0da12cc7e6411b8d161aac46888cb112620342b993451541044e0f3870b18c9036e33d85a481af19f45864099848648340f9402b8e9e286c11d814d068e026406b888f0ade00ac52380db00f2492c51d40db8782091c6f28a3f0a2e28ea015c68b0055035e34583470e9e518204cca35012a28d44168072812b23344a8402b9a8628ea002c1d90789000e0018e3b000600ac00283111a71001600280031aea39d406b80991cd2025473784b30cb50256001866b00561ae40028d75012a0dec07f8e7b102a398a015c005000635d473a80d7012a00ac73787ef1a7202643c78e690fa6263407f918f01b500ae0018e0d1cea035c0028d75005634e425989f68057044c04a92cd099600ac2524113800600146ba8e69095a196a06dce63103a39ea002c005000638ea002c09501ae21ec083800301b6001473d40db8006398a06bc0031945026625891db11b900ae08d804900da508c63d81d503be2a9c06b81650329001671a884f1039000e00280031c8e00ac73f80990b6a111c215881f195d026604a8101013e3a6c3bd8657041900ae0028003195e00140018e47012a21ec6c080470b72207c6cc884c800702540158c9d103e213442387dd10a2026472e81010006390443d91d31add000e04a855f0ab61784a4384311b8a000c4d98d6f022609aa05cc3bf0f41026604a81010b76195c1588898805700ac04c8cbb109a1e343ee80b906de38741878d8c817332941b78974805700ac641884d0fba02e46538c7e817300ac6418843106e211c428884d0fba025446e93b10172344c2598d8701fe26346bd881d1b2502e6641884d0fba4ec401580db012a1fbc6c38451088a364c1e98d7a8057320c4218837109a20943c685b1017202542ae8313061e0c5c184890502a2101c02c81611a520a94690802b0d4601bc9b9939101d20d2437089b307520de468d41619906211c428884d0f1a025465284b31c3203fc4c68e13103a388a0a8cc83108e214404a8c79131212cc65a80ff131a32a440e8cc081b7036c2d88c83108620dc2028151062e241206dc099108e210c42888371a1225d42af855b008a1f34201857f096610a404a80db1d1102e62d685bf017202640a8c843106e34244618c7e817302e42dd80951d5e003422880db81fe3a8205cc5bf0b76320c42687dd0172364c9d88cc08173320c42687dd0b7e111c22880b906de35ea05ccc83109a1f742df85bb012a03fc6c393b112e100de00d85e6800b001405c8d33021a19346f380db193a213442480370fba1dd424e858104d60c246b741138b66395205cc00501720a74433884501b7207c64e40b98616379a002c005095a12c4242864d012a036c40f884d0fba05440898d211a92098c05c804b2762344a05cc575103e210c41b8cfd0b6202542af855901722efc104820302c218a45e742038ab6080c38a855917b2136426b84fa841315d42d880950aaa1c1c92b892282c318c40f28859098602440b040b98aea02542ad855d0ab23034621847108e633dc6228d55124618140488c471a3a)) (q (ReplayFast.packedGroup 6 0x2e845d38079025a088459f834707a21ecc41683f70971088623a8ba10eba2e9c1ab8079036208845b285130a4612ec5cd4513a7f224720d8c6d32386466c365821903620b3a25dc167174e01e423a8ba10eba0d5c36882190c3e1cf4521835312420cf4594827511aa46f4414925f16ca0d241fb44b9a4be2d9223acba700f22e34297812d0a52223c44688970f661ef4419807316ca0f4459f83510aee4ed45a98a43032e16645ba43d1868e0f421abc0790d3e1a4c59f8ba7029a0d1c1ab8b6507ee20b43d9928b17190d5e34f8b3f0d2601e41df835710322e821abcba7068e05342b5924b17190d1603c8ba90a762d943a584bb25762d4a192c2e505e635145a9421b96ca503c25d821b238611d210dc341064a086c10e81b106ae2a0490684e102762e9c1a2890b167d0d5e1a48343174e0d5c59f4475967e0d1433e8ba688272ea43a4823f0ad214545ba85550a9a314c928888f112221b430e8613150249945d380f7167e0ef42bb859516a61c9c39286c319f211d4209809f0c224c7223ac23f01d2006c094814310d612e422a8485269e144c23a84351701184e09f823f0a2a1d2492888910c3a0ef44ce809f27be184606482d31651183e1d58b748bf732dc5bb45ed971a2e443028b6c8bd70b4c59045df84a207d612381ab062207d22e7c8d525f20afa2e6c749126246221fdc3fb041624e22d6c72d1cf116a62428d1c813304fc04c408d811a16a2232c7331782139c6e580c908ca1874448882f0f964f945b145a99d86343c79d45a5804615322c0d33f242e15ba2bfcb19165a0e8458d440d813e1032087c44f021d0b3616182cc80a3016c028422d808e08b22b3c4dd0e7d15960f186c68163113c058450987b21cd21c0c5090701157e11186f08abb157480e900b095a40622aed44f096644f22adc2511219156630285370a833154a0b453f8a62475228dc3bb05be014228bc41916d61edc58e4511a01e4acc80e450585a60a2227fcb7716de2d644de8a7489f70fe49c744d58192068c26a888a89d71e7426ad1bd27b201da098c74502610f861f0926913cd12fe2dc941e84c7098c5db91731db912be2e280a889530d543e7448f85aa2c6a23fcb7505be28da22fcb3d1be62cc2220cee50cb63c9221ec7510e9a2d9220dc7470c0a1732206c1290a2a071442543ff8d6a1c0c9c843e78bd2166a1dac29d0ff60afa1d5c0a700f10dee2398b1e86c71a340d143558d0e1afc3a281611b49040e081847f095d0d3e3a886ad11a620cc404400d801a40821a5c0470b51011602280431bfd0cee82f8b2a8247048c96343378086334219ac617090617b43f0432b9772505a151c5670a362e2a142d16910024fd498c41bb819203d48f0935a821f16dc1aa406f9fda01bc7fb865700de3fdc67b833480df0e3c765828510821f743c6883722d2043c7a3806f1fea09b47df410f9d963fd422a80410b6a0fcc6928cfd129620dc4208fbf22d21e3419b828b01da03ac7e782570b8e06ec02b8bdf17ca123c038814d0d160acc1518295013647647f887f90ffa01f4407820f0ed2043c19542a39fea11544a58fbf05163f3c2e3848f19fa20dc8b48bdf0d1601040dd863f0c8216d441d88b310821e6c8c383350a2a3f742f1807b054623f41bd8abe866b0cd41a5839d07550cd619a833a86973fb47df83351e8e0adc7f9433b91ce212a19acfed1fe60ce47fb8451066a3fb419c8ff7071e0a1441b884122d21e340378eca8673195c30c805b0ef50cde1458e651f9d0cd66da8fbe863713644c2406f813e0a2c7fa8fcf00ae2f945ef806f00e208dc064814d0fed0a162da8405080e3fb41ff8455088e3d1c7f88fef1d963fd443d82d91f7d098e020803b008e3ad205acb8314ee0d245ad4093843213fc36f408b847a08dc53940198cfa0f0c05a801b04c60d04a06808b01260b8c6bf82f702be016c34086f70e06006407c82851412243c5744093811602d400d82630eb6246c04986fb0c1e18444dc409392361d6c1a0808b04c602d400d86810dee006410c89b901260cd40264093850a0cdc14583190e72024c504408b86825034131808b016a0c6c171875b1236086436686570116006c00c868106720a1c019431b8116318c16b835f0635022e04592be863737746de82130446455c1a5937c823b0a2c5cf40b580b6098c1a081f71b720d0413180b50e7a04740b1c6f70e06086208ec34104c60cc428840b5878601ac1229159257e19ec9ff8163067a0cec18581f9131602d408e416380d6058c55d4285850a202a131c341281a24f2110c3bf294d085e1d8825081fb2e849318b6481cf369c13140bb89c20b7c3b0865727c602f431a82d70d4618f404f847108f6135c073865105ba163405d8553097e085c0f481ef03b205a418d836101fa21d420d8dcf129a1c343ec87d5102645fc1a7857d0879085e16f80bd0ec2195c16b858d01761cbc33e855305ba1a8c00d821704421034a6c802d013e170418583b50836373c02192b507220d8a1dac2df01fb2d6451b8b73163a1d5c07e42178ec2195c16b858d0176154c26b82df27c60b74351863d042e15341f386d9076a0d840b443b585be1d8400d83b51ae200b210bcc811b9e0e4410b443d82ee003479e43b5a7c613ac0b484a5063102ee22f86090175085e10b8363801a4502199c5c51e51) (q (ReplayFast.packedGroup 6 0x472c1e98b69170a45c411d82d506861884447888b0afe23a43d991bd23be09bc0be432b96c60cac11c8a7e865702dc19544b9927a389451694150102139a253c0f707ee280224ec33b0f6e02d221ec755087a2d9a248d06d1ece114c82e41d3802e074a243c4cd032911d60f4831104a1104e09f801881eb0b6c07a42c985920a221fbd1cb0c0a498c5b443d380da241c53a43d193460f4c4cc4111822223121cbc6590ecd0e562fc85a2872707bc0f5831886eb1fac7ac4369a7c6193c0b484a486af08f41208a408207040c0374045808a3f0a115d2bf04550bb625982ec81eb13745c5835700e6138407a807909ae17ac3a98a79079e03245c3897312de068c6cd819716960ec434643578bd603d451584dd14b601cc1ab8b6c81eb28ec270836900e60dcc1d983c10ea629e411b86a305a6135c59083cf0c4603246558dc3034616bc5c88b4b170e222c44886c3237a058430e88d50d1e09bc07a436989ba2e2a1abc38914750d4611892aa869b14f45b6434786a63a7205cc6d101710d1633f83a6864b291450d89bd14790c8604a85ee853b255450c89d6849f29cc50d871714ed086e35285c32569080607a861d0539073e59a8e611705004600888be828b09a41b7935d201503a60cb86c30939025604a806d05be03a423e8cf70c3218bc480805b0e12093c35784e3097a1a7c264893d19b2147c0a2417b9526186a0a2d0e51e12434c0e790cc812b051437a82df0e121c1c1af860908e60b6c31785bb0c2e235c17f839508fa016c03685fd09c61324a4682d500da2a5416f80950a1a2c7c0bd41458b760b7c186806b1cce08040a28682839f00ec63541a180da24f20bfc4d9094d04c602c8fa680e7025426e807281ef11f4039cb7500e62e3429c81b71742086c16d80f681fb46e44e140f797422dd40398b8d0a7203f4540812d045e06dc521860f0ada223444887bd0c3a46c42cc409596ea01cc5c6853901fa2a04096822f01ee2e540a78ba7137a2d9404a8ba10ad615bc925888d06820d1c3de8b3f0aee2d4c0cb89c30b322ea49da8a42812b2e9c07e8a81171a03dc5ca89bd16ca1a24039812d045e053c04a886f02fe121c3da8b9b11a24c2c5d483bf04a20c8416d85ee812b03f45408b8d01ee2e544de8b6516ea01cc29c822f036e0d0404a825114860e741df83b10c1e2ea40988b52812b03f4540834906ad01ce03c8073174e0c9403c8b7501fa025400c8ba9034203f403c809500322ea40398ba706822a041a18b3f03062d4c1d0922309ba2e820c1c3b71cb6149c9c9409581fa2a0411c807916ea03dc5ca814f039e2ea43a5809507c62e844168831105621b441388ad171a14dc0f8812903062d4c1db94b117361b042439469285a13ba0c1c6c30305073e03c8b7503ee2e841a88606812b169c5ba407381ee2e5407e8a81039e01e40398094834314dc5c6407380e62e843b28924812b01e40398ba1012a151c1de85de812b2e6c03c807317421d942ca8b3f03ee2ea43a280f7172a4cfc468887708462e32039c1a11752025459f807316ca1d7c2ca407381fa06845d4801916ea2a0407b8b9500e6181c416851910e62e6c2d4934c812b03f4540834516ca01cc04a882c868b03f40d08ba900321d3c540823b16ea03dc5ca893f173614642c041a18e9e03f4540823b01ee2e545ba853103422cfc1a38580834303f45408b7527d2225c419807316ca03dc5ca888b10f214c411d814f0aee16545a9872907960d145cd8597264a06845c08419069a08321a2c0f7172a03f45408b7527d2223c44b883300e62d942ca872510e64d3424286e119162e3420983d084372d94911821b0c0d073e4de8b6481fb2e3407b8b95039e01e426f813f04862e841a28b6501fa12441c5839d111e0d044398369175248242a48b9b08464c2459f4369839e01e426f8ba1171a0d145b28243027e14b42708ba715ea1fb459f4345839e01e41de81cf00f203dc5ca8375174e1a240368a4309be2e8411f813f171a348c5d484131a864df41a091fe839f2e340368a4301ee2e540db8b750c1e137c5d0834506d22ea42098d4b0b9a073c5cd839d072e2d4a1b4cb8d1a460d165d081b716ca03f410d8e92844314f44a240f781ee136454040f789a22e8426b8ba705c22d941b284d11742135c5d38e57111646f41708b65068a290c11d8221281a2ea41c98b8d01ee350c59f86850e3a059c19e892104ea0da21c9c4d11742135c5d382e116ca0884a068e57112218741a28a4302d60d1c59f83bd22ea248459480c927be027c4e48b8d0826229a1a2c34506af0b6c5b243518a562e321a2c4d11742135c1708ba6864b49945b2431d868e3132110c07904422ea418e8b65064a2cfc1a188cf17190c961928ba704422ea403c831d16ca34ec41588ad171a42bc1a2432584422ea403c831d16ca4f845c6431d86ae08845d4807906a209441ce83b116a6065c18e8b3f064a206c3e1839317190c7603c835706a209441d88b53032e08845d486c3073a08bc5c682db062a04b41c99305148649b403787bb063a1c4c16991bd06d32354594435184422ea403c835106d22cfc5d393b917190d5e5d0835717190f4616d8a42864b0c948ba435780f208845d48535045e24ac096888d0f7a270c5a98079025a08845d4822f0aee2cfc60884d7174d088633e8b8d08ea) (ReplayFast.packedGroup 6 0xb600d802c803b006c00e44bb8036522a25cc01b123d12a600d8916894f006c47840c180360302247c01b11050b8e03682e284a701b4129448380da23ea018c01b006111f60368a3a88e701b4523444b80da2902217c06d143510b60368a34884301b4522441380da28c2204c06d14650ffe00d85aa87ef01b451743d380da28e21dac06d14950dee0368a5485bf01b451f42b780da28f2112c06d090507ae0368a36826b01b452b401b80da006a083c8b713b903de09681f081df0ecc8a3805e817b196c7c04043879603da009cf0f002602f41488eda802707ac1528013017a3b6c2df80431d76103478b8575008200dc2d8810709623c6c78a84550cd60ffc3e688410f360174789807d1b2e06dc077405d92820172077c5e1106e20ec8c788b3085e108427284c0802707ac15280bd1db6010c75d8041006e01b451d83091dea042c009816b175a04d41d587ab1045004e0f582a5017a3b6c1848ef50216010c75d840d1e2e15d45c5806d147608fc2b6896f1dfe010401b85b107e6324c53c816f080e048442080a101de031c00941eb817a0c5c76d41078cae12cc67b8f16817b010c75d80bd056e3c5a05ec0431d760ad44a58f1a80870ce4083806d017a010c02481eb290207fc501404380860a947878339044a3c6a021c10700863b6a083c10705be21ec78984471e1d0b7e16f8f0f006e16bc036804b017a04cc0db81e5062e0a941848ef502161024258855f1e290b7e7878317054a089678b84510449041e0838f1a85570fcc8e3885480870a94021803704da1f548bf87db107e16cc7878f11080a101c4bc84b10c7a3c5467b80ff0b150a360b1864911c908aea48822b06820b5c05d82dd013e0dac0fb82df08c908ae115804d05ae02ec16e81eb03ca027c14685e901390a360fb82df00321192115c2df05ae02ec16e80bd03ee08ac16f809f06820dac232422b85be195c14680bd0b1a0b741158aad05ae1b448d6809f05260aac13a894d146e2c7427a8b58865702f4046430182b6292217dc5b30b5e414216dd0431b6a433a16ac52d16410aae1a080190826482213dc051077509a6145815f121d09162ff84a8848327ec24d420f8d9e1b6c1e240d3827e482201bc0d3013e00dc86183210522083a069cf95006e430c0698311054a43cc19091090482114488280ff220212c4148865b209d090601b90c301a60c44152824101fe43cc88084b116d90906882803721860c4415290f3044b12cc5b640d3a1e600dc8618291209e00dc86183212212005c6da403781a643cc01b85b500d60a941128f19051605dc36e9078844b034c8278db521e5034e01b90f300d60a9422a8451002e3e54882809110d2413c07f910101a63c6201bd10900da00dc19c806b054a112c425406b862e01ac82782251f2a083c2f39105056e43ca112c33922121fbc879910508a2089211dc12d164108966da904e841f3e548279109129643ca0e4cb6316ce1dc45ae41a1847e4b848cf417da7b21eda0b2c3010b0a25da0a5c0a725b504e6361813882930f3c1da403f86de099c134803f1f39045e19082928203195c30c83391eae016c03c87070e1240cc0e4902e81f705240a5877681ef065c10740d98d16059205bcd5915f9025642a88c31d7101b604a80b705aa0b6c23e806d01f62c3406c80b704ea11cc23e806d05be03dc03c8ae1067602d4299887f11ed03ee04a828f0975025616d80d908fa01b416f809505260db41a980f700f2143421e82e70971025616a810105b60a4405b80fb0342025207dc291016e11f40368b9e816f19f416d847d01b2045c50680fb00da2a545b182d5016d045e06c80fb07ee045c036847d152a05f41128b790a6647cc31182d51659089606c806d08fa2a5407d83f7022e05f413d91f30c460b54572417d80f214d41d28540822f01b423e8a9515de47cc311848e81f70b7c07b80d900f203ec0be8605022d05f61e980d900f203ec0368b6916f20b84299933d0d22181c1b6839d07aa0aac69840fb88fa0b7c9a340d981f60a4412280d901f60c3407d836d06a60c4408081f90a2a0b6c0be80fb068211f416f83d3268e17ec0c68e2482fb03ec148824502fa03661e18101044a0a3c188811301b210b20bec17d01f609140808311266d05f623982d501f60d0423e82df020203dc1208dcb0d6e11f40368b630a260caa07dc23b00da12ec00c83d3097601b400c82db0476040416f84ef06f611f42c882fb01ee01b425d801905be17b423e934705b6129c6d8852b028604a412284ef0d4603ec30184c9034e06540a3817c89df11f416f85fb069203dc6fa850c86f708ec1ce82db00da12ec00c84a684770b7c16a851f09de08ec1bd80f68a3f0b5427782db08fa2d8c16d806d0976006423e8239016e144c5708183111102de23e82df01ee02dc593451394162e92277c10105b601b425d80190483091423e806d05be03dc5398a7f05aa09045368623016e47cc1ce8dbf141d132616f80f700da006423e83d309921d04586933d0c0a21c2264cd310c0a27f225dc2db02020b5404ac2df01ee11f40368dcb145a02542398bc721f6106425d8b6316fe23fc43e44bb84760e2c8c28aeb16b50bee08082450cfa11f48f7854d08e6135c17d44a788fa0b7c25343f785be03da137d06d1ec6115482c417d88e6181416d847d07ee))))) (q (q (q (ReplayFast.packedGroup 6 0x36d47ce41338cae448c6da906e82470b5c05f84710c7a048c82d8d03163a2dac2f0817c8247098c32b88750c7a252c2028ee310762fc4459902d01362644833410da19e410c874894b1f1102fe02682d705ba08ac289877b0b1a02ec32c865116ee0b6c5ac80bf06920c0453a40bf8512163c312407d8b1a0a4c16b8657017e005c03e8f3c817f1964238851327e616342a98e85236a008437580490b42018c1988565063101f643a81fd002e08a489790e9227601642228e7922821fbc006404b8616481c6dc40419e020104786833900823c3410a807d009615d4784404b8096010478685bb042a12cc256806f1e0e4b34269939080fb3ae40208f0d042a07dc38387091e120aec009404b9e1616c40208f0d0b76012c784870715363c1403e8eb9158a20dc8c380bf0b563bb418983090026102c77940bf80963c240208f0d0b761c1c54d8f0500fa3ae4224829a8097012c03ec04106723c32025c04b1db214541e88d9c80973c2c2d88eb91ac620f444388410f3614541e880411e1a08542b4831700de150c0e286e10b5623f4776404180820c5c221804b1e12010418b8ed9017e38e2025c04b0bfa2e743f4828b00f9010603e828b1db201bc780810d1d7201040ea410d9db23c04037804b0e0a3c22025cf01021a111c78280ff00963c1a086cb6d017f01f414580bf1db1012e0918133088e1dec3f78f05036e01bc1c78e85021a012c76c902b06dd04ce5b6812389621fbc03740bf9e0201f40918f090fde02fc037844709624fcc78291951e0d048e25984ad00de3c1c08a866b0abe077c2558122817f36d4780407d9e020a4c03e831700960e3c43d8f05088e04cc46488371082461c3d7831700de012c189830900263bcc0858503026e3bb40db80be826701bc25884b31e0e3c242af813280fb0a4c03e8041062e01ba03ecf011e163b9c75c8477052a17f45ce85c704ae16d464688e3106e20e44219169231e45fc78191a119ca25e49b48cf30d1218843208c15288a1fec03e85e128ea080c36282aa8537367476c40419d723c0402085b50bfa2e7425884b31e0e3c243358405106e210c8c7829b097a3c0c8d08ee7087a0a2c76c429b89464e34272829b1e0911de75c8f010b6a17f45ce8eed012a01042da884110761f74285801306260dbc76c44439db210f675c894b1e0110a60fc86a88247048c1efc5d70b210f6ea759126873f14ec5bc42eb8c4603241e7823f230a4ebc6558dc307da222c44b806700d246f48ec88d50bc601ec17583258106064c29242eb885208345ef80fb0fcd064e0648192858b015c1624193832e064c2e742c58bc601ec01a807109e61e0c3c391870f9e142c17588be858314bc5b642078ba60aaa102c0cb129d074629a924f111a22b43a492ba8363187c16041138456292409f811281030d0410383db040e0f641a081b7085e07441d2839f08e6102433e84210ea2020410283250eba1a7c0d84081884210bc0408412840f0dac1a082c5040e11ec0394207836e0eac29c84430eaa1f243d3883108de081c3e1943b14ed0b161a08479036e0eac1ec8a7f025a074450694250cfa10f45d18073058a082c23b43db89be0816749844a83a301e429c8089068204b41ef807303a208141ed41d180f214e4216852303a21f0430e814b08e22d6a1efc0790a7202241a083df085a148c0e887bf0f821ecc30e8e4525150f7e03c812d0a720d043aa83de878f10541e3459382e2459a28dc68d24a103d616e80f4887b146c2c9414b8462052a09cc3a302710d8631e843c83070d840c145bd827e18aa080c10120690a760b5829c8a37195c28d455f8426157a2d9c657151116ae32b87b08b53137410a45a380b60f043af91ae8b33134410a459580721a6a1ebc39d07ad039e04880e6883f06dc20f4593842a278a2b2c5650ef5008632c8020894f17dc01640d9879a03621ffc2350462112a1f6d38927bd0d2e07a8b5c866b195c2c94215833e1c2432b8321069608548fd833508290d2e32b834b120215fa19ac5bd06690eee32b862e8697195c39b862e866b195c19a82e2866719a436d83fe845b0f3c064820883eb0ccc79c406d8cfa01b40fa836b09c507d633d830d06421a04147875d0aea1de42ca406d84561dec0fb82250cf61a043bd84a71a820bfc1dd806d0456058c266867101ca0b8a022c34b045a0112036c321061a1de43bd8311131611b43bd822b061a47b41f483ed03ea250a015c06d00550cae036832a84f701b413d43c780da18da1abc06d06ad0da60368368849f01b4127429d80da0a72192c06d0649006e00d83c688cb01b423241598036056219ac06d0669039e00d80e680a301b4028423380da08ca2cbc06d0f11165600d87968a4301b429040db8036036a044c06d0111087e036821e8b23006c5044033803600ca2c5c06d1afd160600d85da8013006c004456580da1592245c06d0915105603684148277006c09d442780da109a2bfc06d12f50a06036828084bb01b412e456f80da22d21f4c06d07d115ae0368732894b01b4252454980da2d3a06ac06d01a9151e0368a4c8a8301b46cf452b80361aca294c01b0d61038e00d80e28a4f006c34b406580da0192291c06d12b9147e036866e8737006c1cd451380da193a286c06d12d113d6036877289df01b45e044c980362792260c01b0d31) (ReplayFast.packedGroup 6 0x35040d2821d02460b1496181a105a24cb414581bb22a6168417e82c0858b09ec8f642c18786164418c42bd86822eb400c42bb80ee235497942afa6e63ac411b916f17c64dc49e380cb0d1245aca2a80f282b31f84043413782b204da130c2cf0bee0982155c0430ff90a6e1598122852b0b1403b418184720f8c41687b303022012144c30d29610a0626e89b4804300841e3426d80420d2a12ec021212501ce010807284af00841f042438042165a08fc021023d08ae010858a845300841af42258042122a0fec021082907560108426838b00842bf41bb80420a020dcc02104b90686010856e832700841f44187804215e20c1c0210a1105f601086d68297008465b4137804217ca099c021268d04c6010863a82470084171411380422ec206bc70b01ae206401080bf0226035c2a292ef18b20b4417140d78042035c091822508d2044c05f81630cfa04c4149818707d6121c27141318042035c091822502261c2c1718ccf05260bfc83540d78042089423481130e0602fc250870b0cfa16fc1878309020a09746a0855b01ae16042a7412380421c2c10882250cba044c234839500424cbc171411380421c0c37b82270036044c02881f7044a10dc1458123051e2ba2091d1bb03c20f7a089c7030dee089c00d857501af00846938224817f008423391390a8a089205dc0c9046e10c205ac0211bfa01ca059c02100e62dcc58e81eb12c60bac53a40ab8a462d62052c1c707590276124930c810f00841124083a08e412c90982a480fb11cc20483a1085901362ba8fb8804311c416b82dd08f600845ad8b1b085a2d8c5ac823f009a29cc052889106b22d72026c2dd004211ec5b1847105ae01f41b5804c80fb10b411f8b5916362d6c13a84e10f6e477c5b387fd0e9e224c3d19251089a2872010c47b08e20b5c03e802107160d04026827509c2020c121813f013a044c2cd408386ae01e404383f707a6477c3fd8082810f01e41ab80830c3a1fec50e83ab16d6477c58e402180fa05ac23d835708e20b5c2c680210cae2dfc2258b2716e6021c05588310f46218496d919f26b64a3c22784490c5a4172043c47b16e60b5c593844b08e22dfc16e8341009a09d48ef87fd0f46052c03c84e1060234d203ec47b06ae11c416b82dd00fa01e40438b7f08962c9c5b980a5105e02ac00c8ae111122e940c1871116a102ae1ab83e327ca1d2c5d1867d1749029631e858d0042195c30e885f25b6467c9ad928f089e112418f905c810f01f403c847105ae2a1c3fd885f010e0fdc1e991df04ea01341a081eb26b610646ab82df244a169c2394087950e187423882d7143a1d5c23d835708e20b5c16e809f010e02941c58341009a09d4055844f089a1124928888b237a02cc19d91df016902ce31e858d0042195c351857d11561f74136905c81570d04026827500fa01e400c863d08f611c416b858d0ca20b7401086570166127429886a30afa22ac3ee826d04de09046db408780fa18f423882d700422dac58e8a750c4e0b842be88a90f32021c0d082bd068209d40264087806a06e46cb935a80fb11ec1ab847105ae0b7403e80ab0176021c041861d143a029c06b4087836e2dfc4bf8b2713062dcc2908a7f0c4e052c034879d237a216c8ef8c1526b64a3c20085e5010e064c26140bb836e02ec5938ba50a4228344a440bb836e1d5c9088b79165a0eac5c480d5263902ae0db847b06ae11c416b8d190c3a20bc69d808305ae11c468c879d237a18f43bd847b0b1a008432b8b7f164e2dcc29081bb23be25b4763841d11624f52041c8910eae494429982c080fb112c217921105c211cc33e8420804301f41a08021013e0b7416b847b01760dac2324021804201f41a082dd08f62f1a010c65700423eec71780171f3a11ec762803b010601f432b8fbb08e21dac7ba85e30c7a196c15786e10a9a13e47da84b106223d42041c58d1ec90086238865700421dac0e940218042115488783f508f6115c791909f00b2163403d85e304b200d4728807d0682195c43a905b11d6493437f80ed01d61f4c3ed8769010603ec16e849502565052010c6572142074c32b8e2f017e01ec0db84710a2a49bc23d807d0682195c79e912f01560a3c14882dd0ca20084848906f10ea18243428c5709ce0d3c53d8b62815700d40558def0c7102fe05f847b16e601e403e834105ba2d647498b6c817f02fc32b81d2817f0b5c238876b00f2106423d807d0cae18f405f83d90102048c7dd8e2f1d8a3dd4280926f1f3a178c01d865b125e3d9437083a513a600da091c07907fe029c29083f707a61d5c299940126b502fe238876b00f211ec05f82dd0a4502fe32b8fbb1d8a3dd47ce85e30076195c7dd847100fa18f414882dd1eca10b45ad8b63263e0aba03ec471017e195c026827502620b7403e8e2f284e074c091847b0a2a106418084e1175a073c69a839d0f6e0b5c9118b1a80fb01f405f412385ba013423880bf0cae38bca1381d308f614549378651083215ac24d81228263013413a8471017e195c3bd81d3083204c41d583d307561edc16b83f682631dec32b8fbb1d8a3e742da813302d616347b281310dfd04ce3bd8471017e195c0e984191c5e145423d9427009a04dc03c83ff026504de33e855482670b74091c0b515c224f42b6827f111650ac19d40bf8b1a02fc09981231eca)) (q (ReplayFast.packedGroup 6 0x4765d68099073a1bba089c13f06b501d653680730e92395c4478891119a22e403a81130c8e1c748b5411380e602de3028b1c80eb01cc72b888b0e9202dc07180750aee18fc3528379163102de72b88911172223445687490c8e1c6416a851c813701e40918113165614d411f874900e6493c4468893115a047458c83b10aee2c5c3458b212432026c05b863f0dca036204dc07323c62c946a3809b09b2528a08ec5350e921b0c1d186ec822704740898b1902870e8c0e84113a50e044a08ec5770409038e0d28a6c801307840a1813d027e047400488191a820dcc1f784e30e52059c071816908d9059e09f800910320dcc271816705160d1c01582d31a8204a40c68249031a00ac039823f163e1814599418d96862a145d2818d1755059e08e81e10012206409f837309c60b4c6a081d70526094c0b3804a84a7166c230424994fe2e8c45e8b3c840b29b459581a5831a2c5a004c1d703c2050c09f811d0252048c25c801f062e0a4c13a85d70456002426b81a483ff47b40e2418b8316283a0ccc6d516b9062e3888343165d04762ba836d03160d9428a8129023905f60be8a07125a300208ec07306c204720b4c5550a9a10d429440dd8ba60912059d05909264182056c967016502763d2826c81032e8c11f8420804f1cbc392852a803f11bc2ba812b033e01f426e84d109be2f4c00f831506220c5c12884ff11ca359c23183d70875007e26e812b17a611bc2ba857b033e01f426884df01022db4472843f0ed610ec056801f004e1f7c06e93c302d2143c398932c810313742ba807d09a2137c040830d05a613fc12983d1011708ac49e40818aea04ac0cf807d09ba134426f81f9009a01e427e812d054a261c169807909fe0f5405a8081033225aa03ec12b09ba2f4c9b282d303d2027c26884df00e61dec27f804d049252c48d687e10aea07fc04e807d0c16022c1028b69175626f45cb424986220da418b827f052507a6169877b05ba137426884df049207a40f78313061a094c0fe827f057224f408142dd89ba134426f88ba85b703249d740e58e8e181429e80e485af4a6418c42d1a3a2427a167c5751c5d0b2627481a2823b0d0451681f1029a0d4c71240f78cfa02f4095811d00e60d8403c8a2d09de0b241678b3d17162d8c0a680f6859f01cc0d187c5111e2d7459887b311e907c60f8935316c50b26145812b173d0476095811d127902f6095829304ea08ac05e81290cfa069649e81a4817b0a4c115877b00f204ac10a804d0cfa00ac49e8b0d00de0dd41d5812d01790b1609182b3175e2f92160c3b1103108c629d834c845f08c4117842e857b351c04d94a2842347ec369821108490ad633c8344851b13042e8427b80aa131a137c4f300aa016497341598aea21ec0ac4253861a105a127c05f11b108a62508679072d089e184835c84433d9c7d48e9722dd087e09183b10599087606b855483ef0854070819e80c3018416441e7a03e1f8c80641a98ef602e6024824706220ef427684750e5202e4111851e817301248cc80910389017e1d883650ef60b4c0d4805f0e4a0e64664837317a609ec3bd404d94ea00660398019009a02e2072c221118a237c93340b981ca29fa026c019009a04ac53f404d83ce013405c842f00f2358454241e78032181453f812b150901363a6842f0172006410e804d14d23a340fb404d82561d3421780b9009a29ac74681e6809b29e4095819f085e02e41d5877b0099087605c842f00322994550812b1546281411088df0b3a29e2026c537009907de1698a8a8173006453f80b901cb137454140b981721a8c00c8a7f02562a14302842f103229cc04580e5141e06641ee846f14ed06661a081f712790396237824e8173006453f812b150a10bc1ce83bd14e6022c2ac8a78803310bc11f8019150a284c30280b6803302e400c80e514e611e453c40e585a610bc48a8919017208fc3a98a6d0c46177454281230782168c53e85190efe146c53840b98ad21d4c21783ab010e066410e8605150a01e453e83890a6623dc536888d01ca215c33e82290832116427185690ef610bc1d58087086a10cc03c8533042a29e410f8227093e335428382ad0172094a113c4b101ae3eca10fcd83085d08762b4842f0756021c19f807914da14cc47b821f01ca223442b845b083207120ccc079085e13dc4468857075614644e88753033223bc10e8a6d045210641138458845315a40ac42278c0613dc44588790a32111c90984f0843b10bc1d5851909ca1dec2b482150a9e3ee20fbc22b1cb5079e1698a8c83b70c1c0f3407b91aa015c03d80350649069e11880e883430f343479356826311ac09840e1856a0382095c57501c1045e08b8fa9202204ac2ca4117a6e2468484840f98d9e1a0418c8911247103860d080e10eba4afc3bc88190cfa07dc23784df0ef60a3426884fe81c3068440c867d0eba08a419a85b30b320eec2dd86f50d4217c4190812304564cb407c811701c209a20d0c30d082e06841df875d0df219ec11382430acd006e33e801b0cf618cc0ed41a1877e08aa0c9c26f08ae39aa05fd06320a621547af405b858a35040fb805b010e064c742804910f601461e180510631016e1e18d41058a016c05f81a107fa035c15e867d024607dc0fc914902520b449968275034b15ac4ea84e6817f02fc3bc41a1834e) (ReplayFast.packedGroup 6 0x15ac015804d80e601540268b3080ab01cc02681c916d1014e50383e28067032406680ae8047188c15d400f85fe0c2c132802308c60c14149827f00c2049416983c900e60b2c14182b305ca09540a2866d0fa6030c0b584e109be136418d803310ea014c02081031bd2272c37f81630c7e139c00780dd1369014e132887502d605143e99187079201cc2868d35047e46144478891112e21cc30e80d501b61bfc029805507da082404f81bd175a01e206dc0f1013e2eb407e83ab1b6903560a287db0f1609940228013054a00dc0da92230dfe4dcc10d827b16bd030e132829304fe0b2c141827505a601cc00f82150ad601fc0818de9139614543208a2d1c4a0c9c408880d112620a48c28a9e80ff15ac03984f5127a222433e867f09ae126c0d18d310d7a007419988970a5a4a14419818b03310186185802304ca0a4c039827f0506118c16982b3060a19b408e806109c2007c5c5847d16ba32c43e2406194f2196c0a287d3230e0184181807f118212ec864407f84ca21d432d81450fb61eb43e99187008a0f240308303008201bc86891d119c605b40b98109001601fc15888ea80c302745a0402380460d9409140238616008c0918247049e0c141b98265052619b4050806100e6008c18284ed0e86091c1b9825104ca0a4c13a866d00a2001c27180ad13922efc0d582ad01861fd4302813309aa11ca030c2d70e1e45641f380608067085407089f080470c2c1828265024620641ec807900e605143ec88210066001c17280a1028e008c0ad86e10cfa0ea4015819709aa2cf405d8ba2814305ac03b4023860a20641ec807900e605143ec882104ca0a4c0a3815b02a60ddc1d4818f0046152426a8b8b167a4ee45d140238d461abc35a80f5004604b42a885111da5008e17c8023026e07ea019c2f505e60c14132866d05260cc409194a706b609941498079045e001c039862307b205143ec88210fb60a1c13a804504aa051c0ad81530dc219f42ad875f0d020ea407c8033032e086428a80db01aa06c426587fd0ae21f0c0218b8b0896260ca1d80a101f5056e15286e7025a196a0a9c07304ca150426a8e14828f01cc1328143885e135453f411d84ca004c152803713ee33aa089c469032903f675e8f2519e23bba071cebd1d9e3c742a58f20819f08dc06740d98d12053c0d340d18056225416d8072819f0f3c0648200818f448c1688f9c816f3e348e8909a81371a941bc408185a6001a03dc44b1a462d8c33e8ba300e609d403d812304562cf469a87c9105a203c194934305ca051c14782c31492415ca12407b84ea112c6918b63047a19f45d18073042a095c416880f024608ac14782c305662cf469a828b212a4d0c862903723a2082c33a4077807a048a02fc42d08961434749847c809b0d5c3e28ba316922cf201ec0351a46013201ac04d09c201cc038803d006a2e9403b805f00f101de09f824e80bf2e8c26c8b930d121d1c003862309b22e4c00383cf07622e2c15e9357173100d601e800700f60ddc003805f019208fc0d183ed05924ebc655888b0bc63ec401a91bd0fe601dc3c593dc80bf017c26c8371076211f415b8bad057a01e46a582de80f70ddc4c7899308e6032411f83631b860fb41648cab076616bc2f18fb107561e0201ec0070c46136403883cf016e1d4c01e8b57172e263c5d5899308e61a24064823f03460fb416493af11160a5c01a816104de0e1c0a9820c807b001c03880b70ea6188c26c83cf007a255c5a6895b08122d540d180c9047e0fb4344888b0bba32ac0b086e3013500f600380c709b20dc401e807913ea1b0c3a9862300f608fc0408413138e036203dca49028e1d4c31185dd2552222c44b91bd06f2033c06483ed05920f9411682590532259c03d40cf8a8e108201ec6c30ea608d41d1853f032e0e8c29a8235079e4c5c92a888b111a225c40b87bd1a8a4a9c0e68129021600f41b38147041a08b4068848312c9031e1b8824d02b61fb4524812900f2063c98b823501f902de31184d906e202dc0ad8a4900f2063c5d28ba316a22e4c3a3876c816f13645a88ba508962cf406486c30e8e188c1e78ba312fe260c5c98bd701b2000c43b882710c21fec45c807723b21bcc5c5827904ee0a6406792890b3e0a5ca5785d50912214c49b409b8192188c9278deb07ca222c2d785d3237a205c14a91d880e301c426f801880e3137c53a4007800e048c160809a800f048c08980b702462c9c038800706e601e426b8b21057a2c8c6a58b2480e3048c0718b2700e2031a089c3b10135031e0638bbc816f048c04dcb19016e044c04d84dd164e01cc59683f70286499403c409b816e29b4089809b09be2c9a089cd2314d902de05b8b2d022604ac5934113818e02dc071c67d165902de05b80e3164e499400340e380f22c6405b8073164e0e8c0e883f6816f01cc05b8b210e8e2c6461b876506ca517c03c40c79656048c038c0710137001c59640719a4601341fb80711a82348c3a7807900e6038c2bb8b190796065c59081a3111a1ef4297943b07f603ac2c940759a46377a038c3651a82348c03c856901c636e4185823b00dd001e1fb8b2b0246026c03a807306e205ac11f8749022602dc0d1876f2792223c44688910e3221cc456861d1172191408e809f27be03c4063800700e229243c1815d10862c5c5918be32511))) (q (q (ReplayFast.packedGroup 6 0x363c7a6400b800600e46d74003801a099400780390526099c3ed878b04ea0c6400180730c0a002c003812300460ef41df87fd00f211cc3d180a706a1002e0068265000600442db803904ce1f4c8c382b308c600940bb8e791b92002c3968ce3036e029c3bd8f728023000c132800d052601cc302803904ce1f6c3c5806f002208ac00c867d09c234c2008c003001a09940078319077a0efc3bd939f0235000e0068265001e00e414982670fb61e2c13a8319002201cc02382d30762001c16683cf0c46008c3fd87ff000605dc01e40038b6e099c3e98801001a003c86790a5212e190408581070cc607cc2e1865f1276000c66e404784ca003400885b70072099c3ed878b0fa6461c09182b308c600946528e790016338c84e402584ca003423182b30072099c3ea917f0fb61e2c3e98843230e433c03082af218d0046006826500720a4c13387db0f161f4c8c3806f2016086c03986410c7e0044091824300320acc2318283093600b47ef85f51182401a008cd2f001e3f8c2db803904ca003414982670fb61e2c3e98801230e09d418c82d30762001c16680231fbe1fec0838203070a0044331401984562d049b99004801b0c440238365001a0c8476a802500320dbc3e9884306a60dac1b6834104ca0a3c775805300da11042598f3b0aea0152029c08d0aea021c62f8f2a808f0c4414780190b720fcc0068321001e196c029809f008e42ec75590912042042c55b8c57096212cc484823702da44fc8a080c5056203fc042913a808f014c036809f06ca006432d828f06de1f548bf87db0f161f4c8b48843008e16e4006836b06da0c841a082af00ae12cc89685750cee422c2b5817d233a2f9495789e080af09f47ed40538032196c186828f004a0dbc3ed878b0fa6210c02383f3001a0dac1b68321019a15d433b876309c6467425e8116804b36d400cc321001a3c9401c836504ca0a3c43a9123058a420a006c31106d60db41b28265008a2bdc02e800d003201b40578025088e014c32d84b117a6166c02b8f2f1e5a061c2ba939f0cd6021c27184b50fc204c40bd405784ca011457b87d300ba003400c806d06da0dac1868013015e009432d8bd3088e014c25887d522fe210c2db83650682003c048843f235a1174a52841f00ae03fc79b8ef91e4e40944bc8d7d0b8a10442ba86410ad6200a02bc265008a2bdc3e987db107e0174006801900da0db41b5830d002602bc012844700a60d940078bd3235a529420f8091087e11743ea917f0fb220843d688430642160c79c8f2903ea04bc6be8411230226f41d7405380da0dac1b683651da63b440488da726aa061c2ba939f0432021c2718c5303ca1334089402586a60dac1b68365068229d408f8b59030208e41da831d06f5006600680251e4209940228af700ba0c34009806d1e46003c77b8c99013e1f4c1a9836b06da0d941a0828f1dd2171c02980571e3a27fc32f8019016a052c11c93fa80af3c8c2e3800f1dee16dc12a80ff13c23c7c30084fa80a729d408f8b590472014c41888330f4603c423f83b5026a18fc19186e503e500960068ecf061a004c0078ef7066e071c78e83ad020a3bba006c05700ba09940228af70fb620fc3e9884306da0a3c006802500da023c6848017012203fc32d84b104be2f4c21f845d19ca44a2047c00f04ca011457b87db107e017402b802500da0dac1b68365030e342400b8da70cb615745e9855f0ac246b49eb81af0512138a012c057001a1c14132804515ee1f6c41f805d051e027c3ea917f0fa645a432d8d8f1c6a023c2589089210a03fc843400d801e09940228af70fb620fc02e8057061a0c8415280a51fce02bc80e8d09001a03fc80c8025020a3f82057c7db107e114468440a584ca011457b8057051e363c13e8fd4811f16dc5ef8be50232491c9ea8655019205cc32081be80af0d94186800f016209940228af70fa620042db836d051e023c01b8e51216642040858057050a0c8c091807305660d8474c85870b920bc41be842a811f01741a9836b06da0d94047806d024601cc302801f0319023e1b5836d06ca023c2ba8b0c811f02c4007828f04ca011457b87d322d20d9409182b317ca41c408587d71166017418680af0b6e029483f808f0dd21e7c12585850b121262052c00f0162017404f8265008a2bdc3ea917f0fb61e2c3e988430b6e0d04157910d2156029484e40af815e41da058c2652016011457b87d322d20d9414780af1fa50176058836d06d609940228af700ba035438287d310860a3c4a58ec31d6e15d427184bd23423afa02ec0b104ca011414780c312961c1457b87d310860dac1b6805d1ee23edc2ba84e3097a23b202ec70515ee1f6c41f836d06ca196c6c78e3509623e947d08fa301ae19ac0c3805c8187252c7a8827d1e8102c60588ebd1d9e0c3400981c3021e3c741a9836b06da0d941a080c2816303741a0830d01b60d4c1b5836d06ca02c401b81c3021e445c061c0e10aea035c02a40b1868209940228af70fa645a4186800f051e036c421836b06da03842ba80b109c612f49b890eb20fa42ac88582e917ca030c84e40e1861a038421490f081c30c3420640dd84ca011457b87d322d20a3c1b28f9d015e3db206dc5b720160b6480240d592963aca066c32109fa212a061c2b3187502be14d8be480c3425c67890d080ab) (ReplayFast.packedGroup 6 0x34d4931852f168a02ac24640198002001400681150f521aea00bc001208a40a47ac85e31b2a40e2007c313001d004649e8054801f0014149800f024608ac0dd824308c60a0c18a800109ba0e7472f867f09ae004424d802d003a19cc10781ef1f8d0046000867f09ae1374270839d009e1324182849b0736007433982a30332488c72f888909b5003e000800505260e7418a8123045607f41218463003e0e5c43a800f0ef6078c0f783811f8e0702007c0010486048c00f839704520a0c159822b062a3cfc027800f036e0edc008808b208a40a41ba84391eb10046524809906361a0c04984a8801f00041828315078a01e44e08ab9005e003c4b08ee1168202ca007c00103261242006c00110ea0dd400080412076124c81c400586ca00041b68005036e0a441a0887505fe0c441b58353001a41740808fcd021604840a884b3002d00361a0836d06a60dac00c834106da00141a9836b05220c4417f8875001e06dc0fc8025001a0044374806d136900960009047205e0a94176904c8033145400bc575002315ac154400f86da00141a9812306d60f0c1a0801f00a900163bd8001001e00341b58353051e0a441a082ff062200148288ca100f10016000826310ea02240128017000a00447aa8f5f09c612f414d91c880230004044845510aa20ec2858011056601e400c8784800b00041f98013054a40bc81180051eb64124813810b113a101415988370aae0042012c0011eca3f2c35480368033000435484551d9222747e2401780023d7482386a91f850046003845510aa059442086230c821e6c01982bf0ff21ff48de8893105215cc0c181d5044a267c5e2400f86820dac1a9800d073a01cc03c8a2d08be0d840a681f1025a0702006c01f0245002e000803705f6020a002c001208e414422a8f5a800309940068293000a0004020800f0ef60e4c005831901a6012425281a901163a14111824309ba0712005c265001a0a4c039800527e61dec04f800100820e741e1800b077a07f4121822b0042048c0ec807d140208a412e81c500c6039c33f850d1a6a0e44552400583ee0012005c00d04ca0a4c231821e800b00040068011000a02341c685752376021c234860d008e07b400b939e800b09940068293007e1f4c8c380011b6a00140058123062a2062008c26510ea00341498275000200442ba808d1b6a11bc00f851701c50046132800d0526003c18c804f000201040438005011a0e345748ce70a9a11a423383bd03ba037c120848f01150016132800d052601cc01f87d3230e00046da8b7303d60014005c2b3058603f2002c4d5000d00060fb8001001600341328293000a01243f785bd27da02e40ef91990a2608ac0fe80910a4e253426b808a800b002c0008315000a0b3c0e980471c5d00160058001000a00e4132887504d61f4c008803108a6009418a87d522fe210c00c84bf00a625e200cc3db003244b2029cd7d11022f8a018c001000a002c01c826510ea09ac3e98011004a1f548bf87db0f16210c7dd8fa9044212fc4bc937317c61a9c96c4011908600e400791231f3e444402c8eb126e2028c25e92cd00210096132800d10ea00140008129021a0b6486a4017877e03da005c0390016099443a826b0faa45fc3ed878b0fa6210c04f8005001a36d4868912322223ac49e3937317c645bc0bc86210196218a008d0b504b64472005c00500720034132825510ea09ac6da87d30fb61f548688e591f3e444489188430f1645fc02c8eb1278e4dcc5f1916f26e203b4075821b02e218840888c60800b00040068265052600140248115035204f40dd8123006202443f0801f010d001600280010016004400b8e2f059e011a008c00b000a00e457b87db107e0004008894b1c6a11446c78fa11f4a0066004857504390046132800d05260004002800f0016014c01c8af70fb61e2c3ec882104ea015c169846304fe0acc3e991870b6e172c008802505d20062029cd670aea014a02bc0730c0a04a4003812300460f6412887fd11261f0c02983a9075e065c0db83ff05ce23dc03281ca80a7359c4ef804780120872005c00f001a0994002829300722bdc3ed878b0fa6461c3eb85b71b6a002c159827f08c60b4c06380b7004a00442858019a13a00e49b98da122dd00467bc829f1ee5002e0028123001a094405080ac800b0c54000400388c6001a000c039001a099c3ed878b0006001400090e9194a44ba000c00500160034132800f0006196c259803904ce1f6c2dc878b0632006400887a90ef6439c0db80008033001400580030cb612c4259803904ce1f6c41f8d090faa45fc3c587d31086112400c800d001e099489683db22562ba49d040198b7200e433084be80233e2c6528fa8800b0034132800f0072099c3ed883f0006002c68487d522fe1e2c3e983192042196c00887a90ef6079c1e183bd076e157c0fe80048023003c7f485b9108600e47a98449202212fc02c82ef0cc1002e001800d0072099c3ed878b201a4344652911080070034132800f06320e7400580030ef601cc1e183bd024637d40f492630265000e01c800d04ca000c005845508a200442db82670fb61e2c03986050032363c652810c80330994006800f1f4a2ba49cf84731f0606dc2d640118006002c228800d04ca003c01c8267063200443d4901d1b1e403a008c4551ea2)) (q (ReplayFast.packedGroup 6 0x5dc0b8822f00e6001c204841b03d5001e03986230192039446a82ab168d001603c812b0aea0cac017839f16d90006001800105160204002803d02d6001c6ef802a800f000c01e816b000a01cc0648237000e0fb4655809f001218141d5945f1a820ef4393818d11e6076c19e400982d60292003c00500062e8c4bf8983007a08dc064816b00e6188c1e78007036e35045d28009112a2cf4020806900ce002c5a8824f060e03ba005c68b00e61d3411b86c306f2100c24b879d033a066c3028dd901e50026001945f0e4e0ef406480730c4609c44798c63060e345404f8e4f0149001e001807317461d3401e82370192188c00383bf00ea084459e8c9116a2053405d8403070a0522003c00300f201cc5d1803d0192188c1e78ba5000e2cf49dc8b8a800f000c039874d1ba615dc5c980d916a10016001926500f20ffc33e807309ae00d407a818f025a00142258473056e1d4c90a8d4b111a0b7c18987bd0156270c20440058006499403c867d006a03d4096818f00e600140d182c90712223c12c886d05d60fcc1fc84b6800b000c064926501ea01e41ff80730c460f3c5d28b930e8e053c1898227167a1a3c0d080e9173202ac5a8400180060004040816b0079000600180010102000c00381a9000a517c1de80090e4e138c453915726c6133a002c00b052609d400280730c460a74007805502e20034474844a801f000c003800b03520a4c13a8215001e00dc01f805d09c612f49b885af0132210c02b88370129003e0018079000a05c4006844b005615dc20488db08e60efc8fd8213009500360018005053a01e4039862309aa032446a88950ffa15dc0218b508017001c02080d1061636e2003c00500e6001c0058045001a0144007806f00ba05cc008844b0842103c6354011842a00dc0398623079e1354064897f174a2e8c27585ff06aa02bc079400f842a05e40bb8981002100360018005053a01e4005800700e6085400783bf0ab612f4008812d001a2e2a008c045008e018401685c526de31ac42180c9106e13ac42a80f2801f011410a887500f2002c002800700e6188c1e7800f006e01bc02b812d07e6017420385c500b220dc41c832d22fe13549b4897f048a2e92007c005053a01e4039821502ee05c402380610c8200b402c800f09aa371c3028472801f000c0398623079e112c5d28ba3112a0324352857701d22d42005c003000a001c14980730c460854020802500660344320816f02ea15dc0058051048e0ef418c8013065e01f4024800f230a135444584210812026c239400f88962d441bf80ce801701040b7807300f204b4005800d89aa11f2005c44b1922033a003c055006205dc00e40018006499433e86a3010201e41178293000a001c18a830b002a4fac1ae850504c21704a7b84d71672000c14981a904ea01cc311821510ea002c000806b11d23852000c26300e608542ec88a31152210c3c5883f004600043fe8be30542356c26a8c908017098c0188039014602a2003c00324ca01e433e80f5031e04b42aa8018800b050c0394003800a0dac26f816b00ee0854001828b000e003c04482730016018c4db800d241a0c2483581fe801b183404b813a801719ec0dc4007800a0dac26f8215001e000c003816b00ee2eb405680d2800f001426f84d909c201cc1198079031e002c02f804d1a6a32c4927888f111a225c43988ad1066001c5988b6716be2da4345842302aa131409c8b61090a390c5a2400b800a0dac001816b00ee00a2001c00509be0854007816b00ee0dac1498003045606ec008800b027e0142005c00506d60a4c26f816b00ee000c008807b009e0854044807309c20d8426c807900be002c0948141030a16f43068189027606b400681910366020c65880a70a5e1b540e78481245e032c907869d1699002e26f82150d02030426c816b241a0c6454c817f0036002c38180652815004600284df09b21384008813f1492034c18c81570b4900460398361046601e402f804d1a6a32c490a888f111a225c43988ad1066001c5988b6716be2da4211813916c2351c5a2400780f2498c69d93ef15210016002829b003e001c14d8021002203dc02d80a7010d008604884e2800f0084138827305160a6c00384d7062e0c2424d83f1004e129ca26808e804319f426e802100e601542d4803700821a8c1408a2d09de181402b805d00d212ba010c29b0126001c001808d013a008403f402984e20a2c0af808504e601b4050890b04d2022c1468028815f015c01b8875040e0152002c3210009001e15a8006815b0564003403d856600f201ac2b3006901de159807681570acc15e40a78fc2001a00fc01f000d000600080be8037006c00340a5856602b2051c0010fe102861d38006813300043f540298052001a049c383000d02464908006811f049c003408da65a001a045c2a7000d02264a98006810b192c00340838fbe001a03ec2b30ac501b617b800680cb00047e34063858e001a030c0011f850176000903a80af000481c40558002410a029c0012081013e14180068093000476b404780023f3201fc0011eb100e60008edc806f0004822403380023b22018c0011dc500be0008ee0805b00047e2402580023b9200ec0011f9500660008fc8801f0c4c0028293024609fc007812b073a0f0c33e83b9017a01e40b58e5f0032) (q (ReplayFast.packedGroup 1 0x4ac038829304ea0b340cf800300f209441ce8005000e15d402b80530ef600ec1188016800f08bc0398623025605c4003847316ae032415588d4800f) (ReplayFast.packedGroup 0 0x306ca000426f8003000209441898003000209441de8081042e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32464 : (runProg 6 (evenMask 217) (s32464,get4 s32464 0) p32464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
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
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h44 h84 h86 h88 h90 h100 h102 h104 h106 h108 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32464 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R Z7125 u116 116),(R u1 Z3 1)⟩,⟨(R u15 Z728 15),Z4676,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1730,Z5748,Z1730,Z1730⟩,⟨Z2756,Z6443,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z207 1),Z3739,(R (R Z7359 u98 98) u116 116),(R u1 Z207 1)⟩,⟨(R u84 Z949 84),(R (R Z4949 u22 22) u86 86),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u104 Z2076 104),(R Z5964 u68 68),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6608,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4000,(R Z7720 u116 116),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1319 90),(R Z5161 u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2330,Z6087,Z2330,Z2330⟩,⟨(R u122 Z3214 122),(R (R Z6819 u68 68) u98 98),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4298 u22 22) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1456,(R (R Z5394 u22 22) u86 86),Z1456,Z1456⟩,⟨(R u49 Z2511 49),Z6211,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3341,(R Z6972 u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3602,(R Z7170 u116 116),(R u65 Z25 65)⟩,⟨(R u79 Z750 79),Z4747,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1881,(R Z5813 u102 102),Z1881,Z1881⟩,⟨(R u63 Z2814 63),Z6486,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z249,Z3774,(R Z7486 u116 116),Z249⟩,⟨(R Z1046 u22 22),Z5008,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2122,(R (R Z5994 u68 68) u99 99),Z2122,Z2122⟩,⟨Z3068,(R Z6691 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z449 65),(R Z4086 u102 102),(R Z7764 u98 98),(R u65 Z449 65)⟩,⟨Z1355,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1355,Z1355⟩,⟨Z2354,Z6119,Z2354,Z2354⟩,⟨(R u63 Z3244 63),(R (R Z6844 u68 68) u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4352,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,(R (R Z5412 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R Z6254 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,(R Z7001 u99 99),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,Z7234,(R u1 Z42 1)⟩,⟨(R u15 Z768 15),(R (R Z4795 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1922 u102 102),(R Z5849 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2870,(R Z6539 u98 98),Z2870,Z2870⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3829,Z7639,(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1154 u24 24),Z5051,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2204,(R Z6023 u68 68),Z2204,Z2204⟩,⟨(R u63 Z3127 63),(R Z6723 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4164 u106 106),(R Z7849 u116 116),(R u90 Z499 90)⟩,⟨Z1394,(R (R Z5350 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2370,Z6140,Z2370,Z2370⟩,⟨(R u127 Z3263 127),Z6885,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z685,Z4490,Z685,Z685⟩,⟨Z1542,(R Z5599 u102 102),Z1542,Z1542⟩,⟨Z2594,Z6308,Z2594,Z2594⟩,⟨Z3455,Z7042,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R Z7261 u99 99),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4905 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1990,Z5895,Z1990,Z1990⟩,⟨(R u49 Z2929 49),(R Z6570 u99 99),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3879,(R Z7675 u116 116),(R u79 Z343 79)⟩,⟨(R u88 Z1228 88),Z5091,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6055,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3177,(R Z6760 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4272 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 Z1429 84),(R (R Z5368 u22 22) u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6182,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3295 127),Z6909,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z710,(R Z4621 u106 106),Z710,Z710⟩,⟨(R Z1630 u24 24),Z5683,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2706 49),Z6406,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3500,(R Z7079 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3560,(R Z7133 u98 98),(R u1 Z7 1)⟩,⟨(R u15 Z734 15),Z4696,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1737,(R Z5792 u102 102),Z1737,Z1737⟩,⟨(R Z2775 u22 22),(R Z6455 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z218,Z3756,(R Z7366 u99 99),Z218⟩,⟨Z969,Z4955,Z969,Z969⟩,⟨Z2086,(R Z5979 u68 68),Z2086,Z2086⟩,⟨(R u63 Z3024 63),(R Z6619 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4024 u106 106),(R Z7730 u116 116),(R u1 Z411 1)⟩,⟨(R u122 (R u90 Z1323 90) 122),(R Z5173 u106 106),(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2340,(R Z6092 u116 116),Z2340,Z2340⟩,⟨(R u122 Z3221 122),(R Z6825 u68 68),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4304 u22 22) u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1470,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z6220,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3355,(R Z6979 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,Z7190,(R u65 Z29 65)⟩,⟨(R u79 Z754 79),Z4757,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1892,(R Z5819 u106 106),Z1892,Z1892⟩,⟨(R u127 Z2834 127),(R Z6498 u99 99),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z265,Z3799,(R Z7585 u116 116),Z265⟩,⟨(R Z1070 u86 86),(R Z5025 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2134 u106 106),(R Z5999 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3092 u44 44) u58 58),Z6696,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨Z459,Z4098,(R (R Z7784 u99 99) u116 116),Z459⟩,⟨Z1363,(R (R Z5324 u22 22) u86 86),Z1363,Z1363⟩,⟨Z2358,Z6123,Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R (R Z6852 u68 68) u99 99),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4422,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5416 u22 22) u86 86),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2538 113),(R Z6260 u99 99),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3415,(R Z7007 u99 99),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R Z7239 u99 99),(R u65 Z66 65)⟩,⟨(R u79 Z788 79),Z4827,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1931,Z5863,Z1931,Z1931⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6548 u98 98),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3854,(R Z7644 u98 98),(R u15 Z308 15)⟩,⟨(R u88 Z1161 88),(R (R Z5075 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 Z2218 108),Z6032,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3139 63),(R Z6731 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4184,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1413,(R (R Z5355 u22 22) u86 86),Z1413,Z1413⟩,⟨Z2384,Z6155,Z2384,Z2384⟩,⟨(R u63 Z3267 63),Z6890,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z691,(R Z4518 u102 102),Z691,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5621 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2607 49),(R Z6314 u99 99),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3462,Z7049,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z152,Z3703,Z7270,Z152⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4917,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z2007 104),Z5939,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6579 u99 99),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z353,Z3883,(R Z7685 u116 116),Z353⟩,⟨Z1248,(R Z5120 u106 106),Z1248,Z1248⟩,⟨Z2302,(R Z6063 u98 98),Z2302,Z2302⟩,⟨Z3197,(R (R Z6769 u68 68) u98 98),Z3197,Z3197⟩⟩,⟨⟨Z562,(R (R (R Z4280 u22 22) u86 86) u102 102),Z562,Z562⟩,⟨(R u90 Z1433 90),(R (R Z5372 u22 22) u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2454,Z6190,Z2454,Z2454⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩,⟨⟨Z714,Z4633,Z714,Z714⟩,⟨(R u88 Z1647 88),(R Z5692 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2727 113),(R Z6412 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3506,Z7105,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,(R Z7143 u99 99),(R u1 Z12 1)⟩,⟨(R u79 Z742 79),Z4716,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1786 u36 36),(R (R Z5798 u102 102) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2790,Z6462,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R Z7395 u116 116),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4982 u102 102),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2099,(R Z5984 u68 68),Z2099,Z2099⟩,⟨(R u127 Z3049 127),Z6624,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4040,(R (R Z7739 u98 98) u99 99),(R u1 Z424 1)⟩,⟨(R u122 (R u90 Z1330 90) 122),Z5186,(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2345,Z6102,Z2345,Z2345⟩,⟨(R u63 Z3232 63),(R (R Z6830 u68 68) u99 99),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z618,(R (R Z4310 u22 22) u86 86),Z618,Z618⟩,⟨Z1493,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1493,Z1493⟩,⟨(R u113 Z2526 113),Z6226,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3370,Z6986,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R Z7217 u98 98),(R u65 Z34 65)⟩,⟨(R u15 Z760 15),(R (R Z4786 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1897,Z5827,Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6518,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3811,(R Z7593 u98 98),(R Z272 u22 22)⟩,⟨Z1075,Z5030,Z1075,Z1075⟩,⟨Z2145,(R Z6008 u68 68),Z2145,Z2145⟩,⟨(R u122 Z3101 122),(R Z6704 u116 116),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z481,(R (R Z4125 u22 22) u86 86),Z7804,Z481⟩,⟨Z1382,(R (R Z5341 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2362,(R Z6130 u98 98),Z2362,Z2362⟩,⟨(R u127 Z3254 127),(R (R Z6860 u68 68) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4444 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1527 90),Z5451,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2544 49),Z6272,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,Z7014,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3665,Z7246,Z88⟩,⟨(R u79 Z794 79),Z4855,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1941,Z5870,Z1941,Z1941⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6557 u98 98) u116 116),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z317 15),Z3863,(R Z7650 u98 98),(R u15 Z317 15)⟩,⟨Z1181,(R (R Z5080 u22 22) u86 86),Z1181,Z1181⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6038,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3153 127),(R Z6740 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4262 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1421 90),(R (R Z5359 u22 22) u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2397 u106 106),(R Z6160 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3271 63),(R Z6898 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z696,(R (R Z4593 u102 102) u106 106),Z696,Z696⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5632 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6334,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3467,Z7057,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3718,(R Z7322 u98 98),(R (R Z165 u20 20) u36 36)⟩,⟨(R u90 (R u84 Z904 84) 90),(R (R Z4940 u22 22) u86 86),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5954 u68 68),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u113 Z2953 113),(R Z6588 u99 99),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z3911 u22 22) u86 86),(R Z7693 u98 98),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1260 u26 26),Z5140,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2317,(R Z6068 u99 99),Z2317,Z2317⟩,⟨(R Z3202 u58 58),(R Z6789 u68 68),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z573,(R (R (R Z4286 u22 22) u86 86) u106 106),Z573,Z573⟩,⟨(R u84 Z1437 84),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2478 u40 40),(R Z6196 u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3321,(R Z6929 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z718,(R Z4652 u106 106),Z718,Z718⟩,⟨Z1659,(R Z5723 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2738 113),Z6419,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3522,Z7110,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7160 u116 116),(R u65 Z21 65)⟩,⟨(R u79 Z746 79),Z4733,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,(R Z5807 u102 102),Z1871,Z1871⟩,⟨(R (R Z2803 u86 86) u102 102),Z6479,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3765,Z7426,(R u65 Z238 65)⟩,⟨Z1038,Z4998,Z1038,Z1038⟩,⟨Z2107,(R (R Z5989 u68 68) u98 98),Z2107,Z2107⟩,⟨(R u127 Z3057 127),Z6666,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4059 u22 22) u86 86),(R Z7746 u98 98),(R u65 Z440 65)⟩,⟨(R u90 Z1335 90),(R (R Z5315 u22 22) u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2350,Z6110,Z2350,Z2350⟩,⟨(R u63 Z3238 63),(R (R Z6836 u68 68) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4336 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,(R (R Z5408 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2530 113),Z6242,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3378,(R Z6993 u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R Z7228 u98 98),(R u1 Z38 1)⟩,⟨(R u15 Z764 15),(R (R Z4791 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1917,(R Z5839 u106 106),Z1917,Z1917⟩,⟨(R u127 Z2852 127),(R (R Z6534 u98 98) u99 99),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3823,Z7610,(R Z295 u102 102)⟩,⟨Z1145,(R Z5038 u106 106),Z1145,Z1145⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z6018 u68 68) u116 116),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u122 (R u108 Z3113 108) 122),(R Z6719 u68 68),(R u122 (R u108 Z3113 108) 122),(R u122 (R u108 Z3113 108) 122)⟩⟩,⟨⟨(R Z485 u26 26),Z4132,Z7813,(R Z485 u26 26)⟩,⟨Z1389,(R (R Z5346 u22 22) u86 86),Z1389,Z1389⟩,⟨Z2366,(R Z6135 u99 99),Z2366,Z2366⟩,⟨(R u127 Z3258 127),(R (R Z6878 u68 68) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z676,Z4456,Z676,Z676⟩,⟨(R u90 Z1533 90),Z5484,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2551 49),Z6288,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3446,Z7032,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3675,(R Z7253 u98 98),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4877,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1946 u40 40),Z5883,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6561 u98 98),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3873,Z7663,(R u79 Z331 79)⟩,⟨(R u88 Z1218 88),(R (R Z5084 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6050,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3164 127),(R Z6752 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4266 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u84 Z1425 84),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6170,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),Z6905,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z705,(R Z4606 u102 102),Z705,Z705⟩,⟨Z1606,Z5643,Z1606,Z1606⟩,⟨(R (R Z2671 u20 20) u36 36),Z6342,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3493,(R Z7065 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3733,(R Z7350 u116 116),(R u1 Z199 1)⟩,⟨Z935,(R (R (R Z4945 u22 22) u86 86) u106 106),Z935,Z935⟩,⟨(R u104 Z2066 104),(R Z5959 u68 68),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u122 (R u90 Z2995 90) 122),(R Z6594 u99 99),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z3986 u22 22) u86 86),(R Z7703 u99 99),(R u88 Z382 88)⟩,⟨(R u90 Z1267 90),Z5147,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2326,Z6078,Z2326,Z2326⟩,⟨(R u122 Z3210 122),(R Z6812 u68 68),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z582,(R (R Z4292 u22 22) u86 86),Z582,Z582⟩,⟨Z1452,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1452,Z1452⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6202,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3326,(R Z6961 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z722,(R Z4658 u106 106),Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5731,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),Z6436,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3539,(R Z7118 u98 98),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,Z7126,(R u1 Z4 1)⟩,⟨(R u15 Z730 15),Z4680,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1734 u36 36),Z5752,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2765,Z6444,Z2765,Z2765⟩⟩,⟨⟨(R u1 Z211 1),Z3741,(R Z7360 u98 98),(R u1 Z211 1)⟩,⟨(R u84 Z950 84),(R (R Z4950 u22 22) u86 86),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5966 u68 68),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6615,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4002,Z7721,(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1320 90),(R Z5164 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2331,Z6088,Z2331,Z2331⟩,⟨(R u122 Z3215 122),(R (R Z6820 u68 68) u99 99),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4299 u22 22) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1464,(R (R Z5395 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u49 Z2512 49),Z6212,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3351,(R Z6973 u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3603,Z7177,(R u65 Z26 65)⟩,⟨(R u79 Z751 79),Z4749,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1885,(R Z5815 u102 102),Z1885,Z1885⟩,⟨(R u63 Z2815 63),Z6487,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z251,Z3793,Z7567,Z251⟩,⟨(R Z1048 u22 22),Z5011,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2130 u106 106),(R (R Z5995 u68 68) u99 99),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3071,(R Z6692 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),(R Z4088 u102 102),(R (R Z7766 u98 98) u116 116),(R u65 Z450 65)⟩,⟨Z1356,(R (R Z5321 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2355,Z6120,Z2355,Z2355⟩,⟨(R u63 Z3247 63),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z643,Z4356,Z643,Z643⟩,⟨Z1510,(R (R Z5413 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2535 113),(R Z6255 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,(R Z7003 u99 99),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R Z7235 u116 116),(R u1 Z43 1)⟩,⟨(R u79 Z785 79),(R (R Z4796 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1923,Z5853,Z1923,Z1923⟩,⟨(R Z2881 u24 24),(R Z6540 u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z300,Z3830,(R Z7640 u116 116),Z300⟩,⟨(R u88 Z1156 88),Z5052,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2211 u44 44),(R Z6024 u68 68),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3128 63),(R Z6727 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4168,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1400,(R (R Z5351 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2374,Z6146,Z2374,Z2374⟩,⟨Z3264,Z6886,Z3264,Z3264⟩⟩,⟨⟨Z688,Z4492,Z688,Z688⟩,⟨(R u90 Z1545 90),(R Z5601 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2596 49),(R Z6310 u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,(R Z7043 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R Z7263 u99 99),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4909,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5914 u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2930 49),(R Z6571 u99 99),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3880,Z7676,(R u79 Z344 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5094,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6056,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3185,(R (R Z6761 u68 68) u116 116),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4277 u22 22) u86 86) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1430,(R (R Z5369 u22 22) u86 86),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6184,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),Z6913,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z711,(R Z4624 u106 106),Z711,Z711⟩,⟨(R Z1631 u24 24),(R Z5688 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6409 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3501,(R Z7097 u98 98),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3561,(R (R Z7134 u98 98) u116 116),(R u1 Z8 1)⟩,⟨(R u15 Z735 15),Z4700,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1782,(R Z5795 u102 102),Z1782,Z1782⟩,⟨(R Z2776 u22 22),(R Z6456 u98 98),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R Z7368 u99 99),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4962,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2087,(R Z5980 u68 68),Z2087,Z2087⟩,⟨(R u63 Z3025 63),(R Z6620 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4028,(R (R Z7733 u98 98) u99 99),(R u1 Z414 1)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z5174 u106 106),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2342,Z6094,Z2342,Z2342⟩,⟨(R u122 Z3222 122),(R (R Z6826 u68 68) u116 116),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4306 u22 22) u86 86),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1471,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1471,Z1471⟩,⟨(R u49 Z2519 49),(R Z6222 u116 116),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3357,Z6980,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R Z7192 u98 98),(R u65 Z30 65)⟩,⟨(R u79 Z757 79),(R Z4761 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1893,(R Z5820 u106 106),Z1893,Z1893⟩,⟨(R u127 Z2837 127),Z6502,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3800,(R (R Z7588 u98 98) u99 99),(R Z268 u22 22)⟩,⟨(R Z1071 u86 86),(R Z5027 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2135,(R Z6000 u68 68),Z2135,Z2135⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z6701 u116 116),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨Z463,Z4100,(R Z7785 u99 99),Z463⟩,⟨Z1364,(R (R Z5325 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2359,Z6126,Z2359,Z2359⟩,⟨(R u127 Z3251 127),(R (R Z6854 u68 68) u99 99),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4424,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1523 u26 26),(R (R Z5417 u22 22) u86 86),(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u113 Z2540 113),Z6262,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,Z7010,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,Z7242,(R u65 Z67 65)⟩,⟨(R u79 Z789 79),(R Z4829 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1932,Z5864,Z1932,Z1932⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6554 u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3858,(R Z7646 u98 98),(R u15 Z309 15)⟩,⟨(R u88 Z1162 88),(R (R Z5076 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2219 108),Z6034,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3140 63),(R Z6736 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4188,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R (R Z5356 u22 22) u86 86) u106 106),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2390,Z6156,Z2390,Z2390⟩,⟨(R u63 Z3268 63),(R Z6891 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z693,(R Z4520 u102 102),Z693,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5623 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),Z6318,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,(R Z7050 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3708,Z7279,(R Z162 u20 20)⟩,⟨(R (R Z887 u20 20) u22 22),Z4920,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z2013 104),(R Z5942 u116 116),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6580 u99 99),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z354,Z3884,(R (R Z7688 u98 98) u99 99),Z354⟩,⟨Z1254,Z5123,Z1254,Z1254⟩,⟨Z2313,(R Z6064 u98 98),Z2313,Z2313⟩,⟨(R Z3198 u58 58),(R Z6777 u68 68),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z565,(R (R Z4282 u22 22) u86 86),Z565,Z565⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6192,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3318,Z6921,Z3318,Z3318⟩⟩,⟨⟨Z715,Z4636,Z715,Z715⟩,⟨(R u88 Z1649 88),(R Z5717 u102 102),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2731 113),(R Z6414 u99 99),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3517,Z7107,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,Z7148,(R u1 Z18 1)⟩,⟨(R u79 Z743 79),Z4720,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1787 u36 36),(R (R Z5801 u102 102) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2800 u102 102),Z6463,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R Z7413 u98 98),(R u65 Z232 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z4984 u106 106),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z2102,(R Z5985 u68 68),Z2102,Z2102⟩,⟨(R u127 Z3050 127),Z6660,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4048,(R Z7742 u98 98),(R u1 Z426 1)⟩,⟨(R u122 (R u90 Z1332 90) 122),Z5188,(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2347,Z6103,Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R Z6831 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4311 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1494,(R (R Z5404 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u113 Z2527 113),Z6227,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,Z6988,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z7223,Z35⟩,⟨(R u15 Z761 15),(R (R Z4787 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1911,Z5828,Z1911,Z1911⟩,⟨(R u127 Z2847 127),(R Z6522 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z275,Z3813,(R (R Z7594 u98 98) u116 116),Z275⟩,⟨Z1129,Z5032,Z1129,Z1129⟩,⟨Z2154,(R Z6014 u68 68),Z2154,Z2154⟩,⟨(R u108 Z3107 108),(R Z6713 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4126 u22 22) u86 86),(R Z7805 u116 116),(R Z482 u26 26)⟩,⟨Z1383,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1383,Z1383⟩,⟨Z2363,(R Z6131 u98 98),Z2363,Z2363⟩,⟨(R u127 Z3255 127),(R Z6861 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4448,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1529,Z5456,Z1529,Z1529⟩,⟨(R u49 Z2545 49),Z6278,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3434,Z7023,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3668,(R (R Z7248 u98 98) u99 99),(R u1 Z89 1)⟩,⟨Z810,Z4857,Z810,Z810⟩,⟨Z1942,(R Z5875 u68 68),Z1942,Z1942⟩,⟨(R u104 Z2899 104),(R (R Z6558 u98 98) u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z318 15),Z3864,(R Z7656 u99 99),(R u15 Z318 15)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u108 Z2274 108),Z6039,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3154 127),(R Z6744 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4263 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5360 u22 22) u86 86),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R Z2398 u102 102),Z6162,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3272 63),Z6899,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z697,(R (R Z4596 u102 102) u106 106),Z697,Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5636 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,Z6336,Z2652,Z2652⟩,⟨Z3488,(R Z7058 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3719,Z7332,(R (R Z166 u20 20) u36 36)⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R Z4941 u22 22) u86 86),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5955 u68 68),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u113 Z2955 113),(R (R Z6590 u99 99) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3922,(R (R Z7694 u98 98) u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1262 90),(R Z5141 u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2318,Z6070,Z2318,Z2318⟩,⟨(R Z3203 u58 58),(R Z6806 u68 68),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z576,(R (R (R Z4287 u22 22) u86 86) u106 106),Z576,Z576⟩,⟨(R u84 Z1438 84),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6198 u99 99),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3322,(R Z6936 u98 98),Z3322,Z3322⟩⟩,⟨⟨Z719,(R Z4653 u106 106),Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5724 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),Z6426,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3524,Z7114,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,Z7161,(R u65 Z22 65)⟩,⟨(R u79 Z747 79),(R (R Z4735 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1873,(R Z5810 u102 102),Z1873,Z1873⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6482 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3767,(R Z7434 u98 98),(R u65 Z239 65)⟩,⟨Z1043,Z5000,Z1043,Z1043⟩,⟨Z2108,(R (R Z5990 u68 68) u98 98),Z2108,Z2108⟩,⟨(R u127 Z3061 127),Z6667,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4060 u22 22) u86 86),(R (R Z7756 u98 98) u116 116),(R u65 Z441 65)⟩,⟨Z1341,(R (R Z5316 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2351,Z6111,Z2351,Z2351⟩,⟨(R u63 Z3239 63),(R Z6837 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4340,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1499,(R (R Z5409 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z6244,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,(R Z6997 u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R Z7229 u99 99),(R u1 Z39 1)⟩,⟨(R u15 Z765 15),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1918 u102 102),(R Z5842 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2855,(R (R Z6535 u98 98) u99 99),Z2855,Z2855⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3826,(R Z7630 u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1150 u24 24),(R Z5041 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R Z6019 u68 68) u116 116),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u108 Z3116 108),(R Z6720 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u90 Z488 90),Z4140,(R Z7815 u116 116),(R u90 Z488 90)⟩,⟨Z1390,(R (R Z5347 u22 22) u86 86),Z1390,Z1390⟩,⟨Z2367,(R Z6136 u99 99),Z2367,Z2367⟩,⟨(R u127 Z3259 127),(R Z6879 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z677,Z4460,Z677,Z677⟩,⟨Z1536,Z5486,Z1536,Z1536⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6298,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3451,(R Z7034 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3680,(R (R Z7254 u98 98) u116 116),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4885 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1948 u40 40),Z5886,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2912,(R Z6562 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z335 79),Z3874,(R Z7664 u116 116),(R u79 Z335 79)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5085 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u108 Z2278 108),Z6051,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3165 127),(R Z6753 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4267 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1426,(R (R Z5365 u22 22) u86 86),Z1426,Z1426⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6172,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),Z6906,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z706,(R Z4608 u102 102),Z706,Z706⟩,⟨(R Z1627 u24 24),Z5648,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6343,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3495,Z7066,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3735,Z7351,(R u1 Z200 1)⟩,⟨(R Z940 u20 20),(R (R Z4946 u22 22) u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5960 u68 68),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u122 (R u90 Z2998 90) 122),(R Z6595 u99 99),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z3987 u22 22) u86 86),Z7708,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u90 Z1268 90),(R Z5157 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2327,Z6079,Z2327,Z2327⟩,⟨Z3211,(R Z6814 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z586,(R (R Z4294 u22 22) u86 86),Z586,Z586⟩,⟨Z1453,(R (R Z5391 u22 22) u86 86),Z1453,Z1453⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6203,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3327,Z6963,Z3327,Z3327⟩⟩,⟨⟨Z723,(R Z4660 u106 106),Z723,Z723⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5736 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2750,(R Z6438 u116 116),Z2750,Z2750⟩,⟨Z3540,(R Z7119 u99 99),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,(R (R Z7128 u98 98) u99 99),(R u1 Z5 1)⟩,⟨(R u15 Z731 15),Z4684,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1735 u36 36),(R (R Z5789 u102 102) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2767,Z6451,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z212 1),Z3742,(R Z7362 u99 99),(R u1 Z212 1)⟩,⟨(R u84 Z951 84),(R (R Z4951 u22 22) u86 86),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2083,(R Z5970 u68 68),Z2083,Z2083⟩,⟨Z3018,Z6616,Z3018,Z3018⟩⟩,⟨⟨Z406,(R Z4016 u102 102),(R Z7727 u116 116),Z406⟩,⟨(R u122 (R u90 Z1321 90) 122),Z5166,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2338,(R Z6090 u116 116),Z2338,Z2338⟩,⟨Z3219,(R Z6821 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4300 u22 22) u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1465,(R (R Z5396 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u49 Z2514 49),Z6218,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,Z6974,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3604,(R Z7178 u98 98),(R u65 Z27 65)⟩,⟨(R u79 Z752 79),(R (R Z4752 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1886,(R Z5817 u106 106),Z1886,Z1886⟩,⟨(R u63 Z2820 63),(R Z6494 u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z260,Z3794,(R Z7568 u98 98),Z260⟩,⟨Z1049,(R (R Z5022 u102 102) u106 106),Z1049,Z1049⟩,⟨(R Z2131 u106 106),(R (R Z5996 u68 68) u99 99),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3080,Z6694,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z452 65),Z4092,(R (R Z7773 u99 99) u116 116),(R u65 Z452 65)⟩,⟨Z1361,(R (R Z5322 u22 22) u86 86),Z1361,Z1361⟩,⟨Z2356,Z6121,Z2356,Z2356⟩,⟨(R u127 Z3248 127),(R (R Z6846 u68 68) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4360,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,(R (R Z5414 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u113 Z2536 113),(R Z6256 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3399,(R Z7005 u99 99),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,Z7236,(R u1 Z44 1)⟩,⟨(R u79 Z786 79),(R (R Z4797 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1929,Z5857,Z1929,Z1929⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6546 u98 98),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3831,Z7641,(R u15 Z302 15)⟩,⟨(R u88 Z1158 88),Z5053,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2212 u44 44),Z6030,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3136 63),(R (R Z6728 u68 68) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4172,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1401,(R (R Z5352 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2377,Z6148,Z2377,Z2377⟩,⟨(R u63 Z3265 63),Z6888,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z689,Z4500,Z689,Z689⟩,⟨(R Z1550 u86 86),Z5604,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2597 49),(R Z6311 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R Z7044 u99 99),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3697,Z7268,(R (R Z139 u68 68) u99 99)⟩,⟨Z864,Z4910,Z864,Z864⟩,⟨(R Z2002 u40 40),(R Z5915 u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2932 49),(R Z6572 u99 99),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3881,(R Z7682 u116 116),(R u79 Z346 79)⟩,⟨Z1235,Z5101,Z1235,Z1235⟩,⟨Z2295,Z6058,Z2295,Z2295⟩,⟨Z3186,(R Z6762 u68 68),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R Z5370 u22 22) u86 86),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6186,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3300 127),(R Z6914 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z712,Z4628,Z712,Z712⟩,⟨(R u88 Z1643 88),(R Z5689 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2719 49),(R Z6410 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3503,Z7103,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R Z7135 u98 98),(R u1 Z9 1)⟩,⟨(R u15 Z739 15),Z4708,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1783,(R (R Z5796 u102 102) u106 106),Z1783,Z1783⟩,⟨(R Z2778 u22 22),(R Z6459 u99 99),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3759,(R Z7374 u116 116),(R u65 Z225 65)⟩,⟨(R u84 Z998 84),Z4965,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2095,(R Z5981 u68 68),Z2095,Z2095⟩,⟨(R u63 Z3031 63),Z6622,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4032,(R (R Z7737 u98 98) u99 99),(R u1 Z415 1)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R Z5177 u106 106),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2343,Z6095,Z2343,Z2343⟩,⟨Z3223,(R Z6827 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4308 u22 22) u86 86),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1481,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1481,Z1481⟩,⟨(R u49 Z2524 49),(R Z6223 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R Z6982 u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R Z7199 u116 116),(R u65 Z31 65)⟩,⟨Z758,Z4764,Z758,Z758⟩,⟨Z1894,Z5823,Z1894,Z1894⟩,⟨(R u127 Z2840 127),Z6503,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z269,Z3809,(R Z7589 u98 98),Z269⟩,⟨(R Z1072 u86 86),(R Z5028 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2141,(R Z6006 u68 68),Z2141,Z2141⟩,⟨(R Z3096 u44 44),(R Z6702 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z472,Z4108,(R Z7792 u99 99),Z472⟩,⟨Z1366,(R (R Z5326 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2360,Z6128,Z2360,Z2360⟩,⟨(R u127 Z3252 127),(R Z6857 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4436 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5432,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2541,Z6264,Z2541,Z2541⟩,⟨Z3418,Z7012,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,Z7244,(R u65 Z69 65)⟩,⟨(R u79 Z790 79),Z4832,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1933,Z5865,Z1933,Z1933⟩,⟨(R u104 Z2888 104),(R Z6555 u98 98),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z314 15),Z3860,(R Z7648 u98 98),(R u15 Z314 15)⟩,⟨Z1167,(R (R Z5077 u22 22) u86 86),Z1167,Z1167⟩,⟨(R u108 Z2225 108),Z6035,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3151 127),(R Z6737 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4254 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5357 u22 22) u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6158 u116 116),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3269 63),(R Z6892 u99 99),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z694,(R Z4527 u106 106),Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5625 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z6319,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3464,Z7051,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3710,Z7288,(R Z163 u36 36)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4937 u22 22) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2029 u99 99),(R Z5943 u116 116),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6586 u99 99),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z364,Z3885,(R Z7689 u98 98),Z364⟩,⟨(R Z1256 u26 26),(R Z5131 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2314,(R Z6066 u99 99),Z2314,Z2314⟩,⟨(R Z3200 u58 58),(R Z6781 u68 68),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z567,(R (R Z4284 u22 22) u86 86),Z567,Z567⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6194 u98 98),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3319,(R Z6922 u98 98),Z3319,Z3319⟩⟩,⟨⟨Z716,Z4640,Z716,Z716⟩,⟨(R u88 Z1650 88),(R Z5721 u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2732 113),(R Z6416 u99 99),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3519,(R Z7108 u98 98),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3586,(R Z7149 u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z744 79),Z4724,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1788 u36 36),(R Z5802 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2801 u86 86),Z6472,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,Z7423,(R u65 Z233 65)⟩,⟨Z1023,Z4987,Z1023,Z1023⟩,⟨Z2104,(R Z5986 u68 68),Z2104,Z2104⟩,⟨(R u127 Z3051 127),(R Z6662 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4057 u22 22) u86 86),(R Z7744 u98 98),(R u65 Z434 65)⟩,⟨(R u122 (R u90 Z1333 90) 122),Z5189,(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2348,Z6104,Z2348,Z2348⟩,⟨(R u63 Z3235 63),(R Z6833 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4312 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1495,(R (R Z5405 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2528 113),Z6228,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3373,(R Z6989 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z7225,(R u1 Z36 1)⟩,⟨(R u15 Z762 15),(R (R Z4788 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1912,Z5833,Z1912,Z1912⟩,⟨(R u127 Z2849 127),(R Z6524 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z284,Z3816,(R Z7595 u98 98),Z284⟩,⟨Z1141,Z5035,Z1141,Z1141⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z6015 u68 68),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u122 (R u108 Z3109 108) 122),(R Z6714 u68 68),(R u122 (R u108 Z3109 108) 122),(R u122 (R u108 Z3109 108) 122)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4127 u22 22) u86 86),Z7806,(R Z483 u26 26)⟩,⟨Z1387,(R (R Z5344 u22 22) u86 86),Z1387,Z1387⟩,⟨Z2364,(R Z6132 u98 98),Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R Z6870 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4452,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1530,(R Z5457 u106 106),Z1530,Z1530⟩,⟨(R u49 Z2547 49),(R Z6282 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3437,(R Z7024 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3670,(R Z7249 u98 98),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4874 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1943,Z5879,Z1943,Z1943⟩,⟨(R u88 Z2900 88),(R (R Z6559 u98 98) u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R Z7658 u99 99),(R u15 Z320 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5082 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 Z2275 108),Z6040,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3162 127),(R Z6746 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4264 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1423 90),(R (R Z5361 u22 22) u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6163,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3273 63),Z6901,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z702,(R Z4600 u102 102),Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5637 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2658,(R Z6338 u116 116),Z2658,Z2658⟩,⟨Z3489,(R Z7059 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3721,Z7341,(R (R Z167 u20 20) u36 36)⟩,⟨Z917,(R (R (R Z4943 u22 22) u86 86) u102 102),Z917,Z917⟩,⟨(R u104 Z2064 104),(R Z5956 u68 68),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2956 113),(R (R Z6591 u99 99) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3950,(R Z7695 u98 98),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1264 90),Z5144,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2319,Z6071,Z2319,Z2319⟩,⟨(R u122 Z3208 122),(R Z6807 u68 68),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z577,(R (R (R Z4288 u22 22) u86 86) u106 106),Z577,Z577⟩,⟨Z1439,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1439,Z1439⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6199 u99 99),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3324,(R Z6943 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z720,(R Z4656 u106 106),Z720,Z720⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5725 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),Z6434,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3536,(R Z7115 u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3598,(R Z7167 u116 116),(R u65 Z23 65)⟩,⟨(R u79 Z748 79),Z4738,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1874,(R Z5811 u102 102),Z1874,Z1874⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6483 u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z244,Z3769,(R (R Z7444 u98 98) u99 99),Z244⟩,⟨(R Z1044 u22 22),Z5001,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2109,(R (R Z5991 u68 68) u98 98),Z2109,Z2109⟩,⟨(R u127 Z3062 127),Z6668,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4064,(R Z7757 u98 98),(R u65 Z446 65)⟩,⟨Z1343,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1343,Z1343⟩,⟨Z2352,Z6112,Z2352,Z2352⟩,⟨(R u63 Z3241 63),(R (R Z6840 u68 68) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4344 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1500,(R (R Z5410 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2532 113),Z6246,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,(R (R Z6998 u98 98) u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,Z7230,(R u1 Z40 1)⟩,⟨(R u15 Z766 15),(R (R Z4793 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1919 u102 102),(R Z5843 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2859,(R (R Z6536 u98 98) u99 99),Z2859,Z2859⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3827,(R Z7633 u98 98),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1151 u24 24),Z5047,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2189,(R (R Z6020 u68 68) u116 116),Z2189,Z2189⟩,⟨Z3124,(R (R Z6721 u68 68) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u90 Z491 90),Z4146,(R Z7837 u116 116),(R u90 Z491 90)⟩,⟨Z1392,(R (R Z5348 u22 22) u86 86),Z1392,Z1392⟩,⟨Z2368,Z6138,Z2368,Z2368⟩,⟨(R u127 Z3260 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z679,Z4468,Z679,Z679⟩,⟨(R u90 Z1538 90),Z5504,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2574 113),Z6302,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3452,Z7037,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3682,(R Z7255 u98 98),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4894,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1977,Z5887,Z1977,Z1977⟩,⟨(R u49 Z2926 49),(R Z6563 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3875,Z7665,(R u79 Z340 79)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5086 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6052,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3166 127),(R (R Z6754 u68 68) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4268 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1427,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6174,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3293 127),(R Z6907 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z707,(R Z4612 u102 102),Z707,Z707⟩,⟨(R Z1628 u24 24),Z5655,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6344,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3496,Z7070,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3737,(R (R Z7353 u98 98) u99 99),(R u1 Z201 1)⟩,⟨(R Z941 u20 20),(R (R Z4947 u22 22) u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5962 u68 68),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u122 (R u90 Z3004 90) 122),(R Z6596 u99 99),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z3988 u22 22) u86 86),Z7710,(R u88 Z393 88)⟩,⟨Z1287,(R (R Z5158 u102 102) u106 106),Z1287,Z1287⟩,⟨Z2328,Z6080,Z2328,Z2328⟩,⟨Z3212,(R Z6816 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4296 u22 22) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1454,(R (R Z5392 u22 22) u86 86),Z1454,Z1454⟩,⟨(R u49 Z2509 49),Z6204,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,Z6965,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z726 15),(R Z4664 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5737 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2753,(R Z6440 u116 116),Z2753,Z2753⟩,⟨Z3542,Z7120,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3559,(R Z7129 u98 98),(R u1 Z6 1)⟩,⟨(R u15 Z732 15),Z4692,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1736 u36 36),(R Z5790 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2774,(R Z6454 u98 98),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z213 1),Z3746,(R Z7364 u99 99),(R u1 Z213 1)⟩,⟨(R u84 Z952 84),Z4953,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2084,(R Z5978 u68 68),Z2084,Z2084⟩,⟨(R u63 Z3019 63),(R Z6618 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4020,Z7728,(R u1 Z408 1)⟩,⟨(R u90 Z1322 90),Z5168,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2339,(R Z6091 u116 116),Z2339,Z2339⟩,⟨(R u122 Z3220 122),(R Z6823 u68 68),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4302 u22 22) u86 86),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1467,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1467,Z1467⟩,⟨(R u49 Z2515 49),Z6219,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3353,Z6978,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7179 u99 99),(R u65 Z28 65)⟩,⟨(R u79 Z753 79),Z4756,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1887,(R Z5818 u106 106),Z1887,Z1887⟩,⟨(R u63 Z2826 63),(R Z6496 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z262,Z3797,Z7570,Z262⟩,⟨Z1065,(R Z5024 u102 102),Z1065,Z1065⟩,⟨(R Z2133 u106 106),(R Z5998 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3089,Z6695,Z3089,Z3089⟩⟩,⟨⟨Z455,(R Z4096 u106 106),(R Z7774 u99 99),Z455⟩,⟨Z1362,(R (R Z5323 u22 22) u86 86),Z1362,Z1362⟩,⟨Z2357,Z6122,Z2357,Z2357⟩,⟨(R u127 Z3249 127),(R (R Z6850 u68 68) u99 99),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4368,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5415 u22 22) u86 86),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2537 113),(R Z6258 u99 99),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,(R (R Z7006 u99 99) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R Z7238 u98 98),(R u1 Z45 1)⟩,⟨(R u79 Z787 79),(R (R Z4798 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1930,Z5859,Z1930,Z1930⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6547 u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3832,(R (R Z7643 u98 98) u99 99),(R u15 Z305 15)⟩,⟨(R u88 Z1159 88),(R (R Z5073 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2214 u44 44),Z6031,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3137 63),(R Z6729 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z512,Z4176,Z512,Z512⟩,⟨Z1404,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1404,Z1404⟩,⟨Z2378,Z6154,Z2378,Z2378⟩,⟨(R u63 Z3266 63),Z6889,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z690,Z4506,Z690,Z690⟩,⟨Z1553,Z5607,Z1553,Z1553⟩,⟨(R u49 Z2598 49),(R Z6312 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,Z7047,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z146,Z3699,(R Z7269 u116 116),Z146⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4913,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z2006 104),Z5938,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6578 u99 99),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z349,Z3882,Z7683,Z349⟩,⟨Z1247,Z5116,Z1247,Z1247⟩,⟨Z2300,(R Z6062 u98 98),Z2300,Z2300⟩,⟨Z3192,(R Z6767 u68 68),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4279 u22 22) u86 86) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1432 90),(R (R Z5371 u22 22) u86 86),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6188,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3316,Z6915,Z3316,Z3316⟩⟩,⟨⟨Z713,Z4632,Z713,Z713⟩,⟨(R u88 Z1646 88),(R Z5691 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2724,(R Z6411 u98 98),Z2724,Z2724⟩,⟨Z3505,(R Z7104 u116 116),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R Z7141 u99 99),(R u1 Z11 1)⟩,⟨(R u15 Z741 15),Z4712,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1785,(R (R Z5797 u102 102) u106 106),Z1785,Z1785⟩,⟨Z2781,(R Z6460 u99 99),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R Z7385 u116 116),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4979,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2096,(R Z5982 u68 68),Z2096,Z2096⟩,⟨(R u63 Z3037 63),Z6623,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4036,(R (R (R Z7738 u98 98) u99 99) u116 116),(R u1 Z423 1)⟩,⟨(R u122 (R u90 Z1329 90) 122),Z5183,(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨Z2344,Z6096,Z2344,Z2344⟩,⟨Z3227,(R (R Z6829 u68 68) u98 98),Z3227,Z3227⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4309 u22 22) u86 86),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1482,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1482,Z1482⟩,⟨(R u113 Z2525 113),(R Z6224 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3366,Z6984,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,Z7216,(R u65 Z32 65)⟩,⟨(R u15 Z759 15),(R (R Z4784 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1896,Z5824,Z1896,Z1896⟩,⟨(R u127 Z2841 127),Z6510,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z270 u22 22),Z3810,(R Z7591 u98 98),(R Z270 u22 22)⟩,⟨(R Z1074 u86 86),(R Z5029 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2143,(R Z6007 u68 68),Z2143,Z2143⟩,⟨(R u122 (R u108 Z3100 108) 122),(R Z6703 u116 116),(R u122 (R u108 Z3100 108) 122),(R u122 (R u108 Z3100 108) 122)⟩⟩,⟨⟨(R Z480 u26 26),Z4112,(R (R Z7794 u99 99) u116 116),(R Z480 u26 26)⟩,⟨Z1381,(R (R Z5340 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2361,(R Z6129 u98 98),Z2361,Z2361⟩,⟨(R u127 Z3253 127),(R Z6859 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4440,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5447 u106 106),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2542 49),Z6270,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,(R Z7013 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3661,(R Z7245 u116 116),(R (R Z87 u68 68) u98 98)⟩,⟨(R u79 Z792 79),Z4836,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1934,Z5869,Z1934,Z1934⟩,⟨(R u88 Z2889 88),(R Z6556 u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z315 15),Z3861,(R (R Z7649 u98 98) u116 116),(R u15 Z315 15)⟩,⟨Z1168,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1168,Z1168⟩,⟨(R Z2241 u99 99),Z6036,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3152 127),(R (R Z6738 u68 68) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4256 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5358 u22 22) u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6159 u116 116),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3270 63),Z6893,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z695,(R Z4592 u102 102),Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5628,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z6326,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,Z7056,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3716,(R Z7290 u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4939 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5947,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u113 Z2952 113),(R Z6587 u99 99),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3886,(R Z7691 u98 98),(R Z375 u40 40)⟩,⟨(R Z1259 u26 26),(R Z5139 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2316,(R Z6067 u99 99),Z2316,Z2316⟩,⟨Z3201,(R (R Z6783 u68 68) u98 98),Z3201,Z3201⟩⟩,⟨⟨Z568,(R (R (R Z4285 u22 22) u86 86) u106 106),Z568,Z568⟩,⟨(R u90 Z1436 90),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2477 u44 44),(R Z6195 u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3320,Z6926,Z3320,Z3320⟩⟩,⟨⟨Z717,Z4648,Z717,Z717⟩,⟨Z1655,(R Z5722 u102 102),Z1655,Z1655⟩,⟨(R u113 Z2733 113),Z6418,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3521,(R Z7109 u99 99),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z7150,(R u65 Z20 65)⟩,⟨(R u79 Z745 79),Z4728,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1789 u36 36),(R Z5803 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6478,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,(R Z7424 u98 98),(R u65 Z237 65)⟩,⟨Z1037,Z4991,Z1037,Z1037⟩,⟨Z2105,(R Z5988 u68 68),Z2105,Z2105⟩,⟨(R u127 Z3056 127),(R Z6664 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4058 u22 22) u86 86),(R (R Z7745 u98 98) u116 116),(R u65 Z437 65)⟩,⟨(R u122 (R u90 Z1334 90) 122),(R (R Z5314 u22 22) u86 86),(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨Z2349,Z6106,Z2349,Z2349⟩,⟨(R u63 Z3237 63),(R Z6835 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4320,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,(R (R Z5407 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u113 Z2529 113),Z6234,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3375,Z6990,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,Z7227,(R u1 Z37 1)⟩,⟨(R u15 Z763 15),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1913,(R Z5838 u106 106),Z1913,Z1913⟩,⟨(R u127 Z2850 127),Z6526,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3817,Z7608,(R Z294 u86 86)⟩,⟨Z1142,(R Z5037 u106 106),Z1142,Z1142⟩,⟨(R Z2158 u44 44),(R Z6016 u68 68),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u122 Z3110 122),(R Z6715 u68 68),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4128 u22 22) u86 86),(R Z7812 u116 116),(R Z484 u26 26)⟩,⟨Z1388,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1388,Z1388⟩,⟨Z2365,(R Z6134 u99 99),Z2365,Z2365⟩,⟨(R u127 Z3257 127),(R (R Z6871 u68 68) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,Z4454,Z671,Z671⟩,⟨(R u90 Z1532 90),Z5463,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2548 49),Z6286,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3445,(R Z7031 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R Z7251 u98 98),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4875 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1944,Z5882,Z1944,Z1944⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6560 u98 98) u116 116),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3868,Z7661,(R u79 Z328 79)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5083 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6042,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3163 127),(R Z6749 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4265 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1424 90),(R (R Z5362 u22 22) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2401,Z6164,Z2401,Z2401⟩,⟨(R u63 Z3274 63),Z6904,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z704,(R Z4604 u102 102),Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5639,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6340 u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3491,Z7064,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z194,Z3722,(R Z7343 u98 98),Z194⟩,⟨Z934,(R (R Z4944 u22 22) u86 86),Z934,Z934⟩,⟨(R u104 Z2065 104),(R Z5958 u68 68),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2958 113),(R (R Z6592 u99 99) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3980,(R (R Z7702 u99 99) u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1265 90),Z5145,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2321,Z6072,Z2321,Z2321⟩,⟨(R u122 Z3209 122),(R (R Z6808 u68 68) u98 98),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z579,(R (R Z4290 u22 22) u86 86),Z579,Z579⟩,⟨Z1447,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1447,Z1447⟩,⟨(R u104 Z2495 104),(R Z6200 u99 99),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3325,Z6960,Z3325,Z3325⟩⟩,⟨⟨Z721,(R Z4657 u106 106),Z721,Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5726,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),Z6435,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3538,Z7116,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3601,Z7168,(R u65 Z24 65)⟩,⟨(R u79 Z749 79),Z4740,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1875,(R Z5812 u102 102),Z1875,Z1875⟩,⟨Z2806,(R Z6484 u116 116),Z2806,Z2806⟩⟩,⟨⟨Z247,Z3773,(R (R Z7450 u98 98) u116 116),Z247⟩,⟨(R Z1045 u22 22),(R Z5003 u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2121,(R (R Z5992 u68 68) u98 98),Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R Z6690 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4074,(R (R Z7763 u98 98) u116 116),(R u65 Z447 65)⟩,⟨Z1349,(R (R Z5319 u22 22) u86 86),Z1349,Z1349⟩,⟨Z2353,Z6118,Z2353,Z2353⟩,⟨(R u63 Z3242 63),(R (R Z6842 u68 68) u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4348,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1503,(R (R Z5411 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z6250,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3394,(R Z6999 u98 98),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,Z7232,(R u1 Z41 1)⟩,⟨(R u15 Z767 15),(R (R Z4794 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1920 u102 102),(R Z5847 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2860,(R Z6538 u98 98),Z2860,Z2860⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3828,Z7635,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1153 u24 24),Z5050,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2203,(R Z6022 u68 68),Z2203,Z2203⟩,⟨(R u63 Z3125 63),(R (R Z6722 u68 68) u99 99),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4160,(R Z7840 u116 116),(R u90 Z497 90)⟩,⟨Z1393,(R (R Z5349 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2369,Z6139,Z2369,Z2369⟩,⟨(R u127 Z3261 127),Z6884,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z683,Z4470,Z683,Z683⟩,⟨(R u90 Z1539 90),(R Z5591 u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6306,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3454,Z7041,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,(R Z7257 u99 99),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4899,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1989,Z5891,Z1989,Z1989⟩,⟨(R u49 Z2927 49),(R Z6564 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3878,Z7674,(R u79 Z341 79)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5087 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6054,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3175,(R Z6756 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4270 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1428 84),(R (R Z5367 u22 22) u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6176,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3294 127),(R Z6908 u99 99),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z708,(R Z4620 u102 102),Z708,Z708⟩,⟨Z1629,(R Z5656 u106 106),Z1629,Z1629⟩,⟨Z2700,Z6402,Z2700,Z2700⟩,⟨Z3498,(R Z7072 u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3738,(R Z7358 u98 98),(R u1 Z206 1)⟩,⟨(R u84 Z948 84),(R (R Z4948 u22 22) u86 86),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5963 u68 68),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6607,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u104 Z394 104),Z3992,Z7719,(R u104 Z394 104)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z5160 u102 102),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2329,Z6086,Z2329,Z2329⟩,⟨Z3213,(R Z6818 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4297 u22 22) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1455,(R (R Z5393 u22 22) u86 86),Z1455,Z1455⟩,⟨(R u49 Z2510 49),Z6210,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3335,Z6971,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z727 15),(R Z4672 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1729,Z5747,Z1729,Z1729⟩,⟨Z2755,Z6442,Z2755,Z2755⟩,⟨Z3543,Z7124,Z3543,Z3543⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32464 ok32464)
