import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s35264 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227987) (lf 945870280084570120) (lf 90117)) (node (lf 127005875298439) (lf 9150404794865009737744) (lf 1044932977333436466) (lf 127005875298439)) (node (lf 131405666967751) (lf 8265069185507607035956) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224480056519836713138) (lf 882810541465698342) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1138699) (lf 3391869) (lf 114362363183116) (lf 1138699)) (node (lf 64325524299797) (lf 9297969744653746339864) (lf 134148204101692) (lf 64325524299797)) (node (lf 2039961) (lf 8265060184905422045248) (lf 2039961) (lf 2039961)) (node (lf 9445854497302812360888) (lf 891817741928415288) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 29138736029701) (lf 918841538044854318) (lf 114359141892116) (lf 29138736029701)) (node (lf 1116998273120764056) (lf 98966516072500) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1925351) (lf 8855446074954330406990) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 945866978798223434) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 1008923977362178134) (lf 1044926379995136038) (lf 12550627475)) (node (lf 98530627489893313900199942) (lf 9150395804158429397038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8255266891) (lf 107758515421196) (lf 8255266891) (lf 8255266891)) (node (lf 3522857) (lf 666607518889443336) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597587) (lf 3318163) (lf 828743699054886924) (lf 1597587)) (node (lf 1433647) (lf 1116971880478736400) (lf 936857586492817464) (lf 1433647)) (node (lf 132505178579089) (lf 9297996782744185028662) (lf 132505178579089) (lf 132505178579089)) (node (lf 139104933028069) (lf 122607492284458) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973579) (lf 878301992559493136) (lf 134154378182668) (lf 1140973579)) (node (lf 93696104730989123407855638) (lf 864774696171208728) (lf 1044942872669552708) (lf 93696104730989123407855638)) (node (lf 1126021967331868874) (lf 9298167925027583557696) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9298289549712696230074) (lf 107758515421244) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 99516339626117) (lf 1116999922052169780) (lf 9002902902068126203924) (lf 99516339626117)) (node (lf 1423205656064114740) (lf 1008908581582143546) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1908965) (lf 105012487356424) (lf 1908965) (lf 1908965)) (node (lf 17249018097) (lf 127558315802728) (lf 17249018097) (lf 17249018097))) (node (node (lf 778273) (lf 6641512492847125954576) (lf 114362363183146) (lf 778273)) (node (lf 1477237857281687560) (lf 9298023799943902789678) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7584211023) (lf 7248535564) (lf 7584211023) (lf 7584211023)) (node (lf 3375413) (lf 114358336438280) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 1098969576328445964) (lf 2617319431)) (node (lf 16174817425) (lf 819740904289386520) (lf 101162318266424) (lf 16174817425)) (node (lf 16309215443) (lf 9150503894947532996662) (lf 16309215443) (lf 16309215443)) (node (lf 16712130803) (lf 12818677802) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143082815497) (lf 878301993096364056) (lf 828743699055067156) (lf 18143082815497)) (node (lf 31339772813337) (lf 8043699234030272217112) (lf 1044943972449714246) (lf 31339772813337)) (node (lf 794719) (lf 981902372551442504) (lf 794719) (lf 794719)) (node (lf 114852675792889672121417788) (lf 134155384815676) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429905047) (lf 1135014320964337722) (lf 1098959680724369428) (lf 14429905047)) (node (lf 11806492703664705601592) (lf 119857237147720) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 882810539452432392) (lf 16040911047) (lf 16040911047)) (node (lf 3326211) (lf 127558314950748) (lf 3326211) (lf 3326211))) (node (node (lf 1826967) (lf 864776900026302480) (lf 134148204101674) (lf 1826967)) (node (lf 129207314800843) (lf 8855446057362144362542) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 81370236289044) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473729) (lf 936849886690082824) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1677795335) (lf 3539315) (lf 909828284765110284) (lf 1677795335)) (node (lf 133603213615283) (lf 7600842268271616311320) (lf 111057922768956) (lf 133603213615283)) (node (lf 47834326425623) (lf 1080966172667084858) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259417144) (lf 114362028539954) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570224147) (lf 107214867234874) (lf 8560090972305744085012) (lf 5570224147)) (node (lf 66524816023577) (lf 9150666008041444212760) (lf 134154378182764) (lf 66524816023577)) (node (lf 15101206689) (lf 8043744298613848326220) (lf 15101206689) (lf 15101206689)) (node (lf 115457138689183988937637950) (lf 1098986069003329604) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715094446217) (lf 131954482479176) (lf 882796790993616934) (lf 101715094446217)) (node (lf 1613893) (lf 981902376980660310) (lf 1613893) (lf 1613893)) (node (lf 8121098345) (lf 1098983321566609416) (lf 8121098345) (lf 8121098345)) (node (lf 3178773) (lf 882780298318807048) (lf 3178773) (lf 3178773))) (node (node (lf 12953329809) (lf 9297942718657935556624) (lf 8560172053591711318066) (lf 12953329809)) (node (lf 59928551661581) (lf 7600923348458071916596) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 122605479362580) (lf 7852679219) (lf 7852679219)) (node (lf 3375433) (lf 7453367386077380771848) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 1098992667415445512) (lf 155659)) (node (lf 126456052375686) (lf 7600923328666862616592) (lf 891813885987225656) (lf 126456052375686)) (node (lf 8191291231262545068174) (lf 9298122882434240004148) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867061) (lf 122609506500646) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2885804043) (lf 3441023) (lf 1098986069003108364) (lf 2885804043)) (node (lf 12416622771) (lf 7527091320773662916632) (lf 891820484533469252) (lf 12416622771)) (node (lf 51133398278219) (lf 8265069192104676802624) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 114362028589112) (lf 8255332411) (lf 8255332411))) (node (node (lf 10182836929063844724740) (lf 1116999921649516590) (lf 81371108704276) (lf 10182836929063844724740)) (node (lf 94905178124558541550665754) (lf 1135006072613863476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 9150666042126304673878) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 1044946177043005514) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698373275) (lf 1008926176385433690) (lf 909824986230177834) (lf 14698373275)) (node (lf 118211393151111) (lf 8264961095818015064110) (lf 118211393151111) (lf 118211393151111)) (node (lf 137454927306954) (lf 111057050353676) (lf 137454927306954) (lf 137454927306954)) (node (lf 3309867) (lf 747672308961034248) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 114359141564428) (lf 1409359877)) (node (lf 11142328850567594819598) (lf 8265060158517142978576) (lf 909828285973217336) (lf 11142328850567594819598)) (node (lf 8855446076609906966672) (lf 7896071254737473241142) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 136905641205941) (lf 107764957872170) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5301985295) (lf 107212047974416) (lf 134148203970572) (lf 5301985295)) (node (lf 135802102669491) (lf 8265006119719660945432) (lf 9003056050843736145988) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 927853678659469384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019261) (lf 122609103093820) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1237015) (lf 107214598111286) (lf 9002920916466635718676) (lf 1237015)) (node (lf 516155) (lf 105563585839168) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 1004384089891045384) (lf 1892455) (lf 1892455)) (node (lf 17248952513) (lf 134154378182751) (lf 17248952513) (lf 17248952513))) (node (node (lf 86441664369572614215221262) (lf 7526956208386795044880) (lf 1098986069003108394) (lf 86441664369572614215221262)) (node (lf 58829979623499) (lf 1008901980485648430) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449731119) (lf 134155384815628) (lf 7449731119) (lf 7449731119)) (node (lf 3522871) (lf 1098953083654062088) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9597689991) (lf 3309933) (lf 127550328487948) (lf 9597689991)) (node (lf 63225878454323) (lf 918820096091717656) (lf 1098979471933669432) (lf 63225878454323)) (node (lf 1728709) (lf 8855401025763917086774) (lf 1728709) (lf 1728709)) (node (lf 16577880247) (lf 860288695843356722) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971768328) (lf 918841536568459288) (lf 114359141744660) (lf 1224996691971768328)) (node (lf 66524816023607) (lf 9298077831044803428376) (lf 114362766164042) (lf 66524816023607)) (node (lf 1843423) (lf 1080983764853276744) (lf 1843423) (lf 1843423)) (node (lf 17181942010) (lf 1004413780731969604) (lf 17181942010) (lf 17181942010))) (node (node (lf 18143619751945) (lf 918841539252813888) (lf 114360349704230) (lf 18143619751945)) (node (lf 12953526433) (lf 138548935098440) (lf 12953526433) (lf 12953526433)) (node (lf 15503777959) (lf 1004413776705437704) (lf 15503777959) (lf 15503777959)) (node (lf 3211529) (lf 134155384815708) (lf 3211529) (lf 3211529))) (node (node (lf 2214797329) (lf 981870490338148368) (lf 8560118010396182773810) (lf 2214797329)) (node (lf 8634004080183119200394) (lf 9298276001523035996206) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200723048) (lf 891817739512496148) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3178821) (lf 828737105475076104) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40133852274697) (lf 3309941) (lf 101162317971468) (lf 40133852274697)) (node (lf 1089973376486105234) (lf 8855220865286147522584) (lf 127557308317756) (lf 1089973376486105234)) (node (lf 12618104422856248573974) (lf 9150666026733141884986) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130793) (lf 105015306584114) (lf 16712130793) (lf 16712130793))) (node (node (lf 82814444134824463330082835) (lf 113262785167438) (lf 7231952420594004721684) (lf 82814444134824463330082835)) (node (lf 136901614297269) (lf 819750800162471982) (lf 127550597431388) (lf 136901614297269)) (node (lf 942181) (lf 9298122895628379537484) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 1004418178912763974) (lf 2105567) (lf 2105567))) (node (node (lf 12416458905) (lf 963882483530252364) (lf 91266713354278) (lf 12416458905)) (node (lf 97926681079912863791333380) (lf 1117012564825276506) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803303) (lf 81370235961356) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326229) (lf 74772964802568) (lf 3326229) (lf 3326229))) (node (node (lf 319523) (lf 810727102596153360) (lf 891810588928819250) (lf 319523)) (node (lf 114362968260804) (lf 9150449850652492824628) (lf 114362968260804) (lf 114362968260804)) (node (lf 8255332403) (lf 105013293449236) (lf 8255332403) (lf 8255332403)) (node (lf 3539273) (lf 8560172030501967134728) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 74774039199752) (lf 1138821)) (node (lf 7046750217) (lf 8855301925681393827856) (lf 101162318004280) (lf 7046750217)) (node (lf 123709085573325) (lf 9150593965840568942644) (lf 123709085573325) (lf 123709085573325)) (node (lf 13724918087124272316468) (lf 1044940128051331110) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 111061010333835) (lf 13086818339) (lf 111056849027084) (lf 111061010333835)) (node (lf 16443154611) (lf 9297978751853001097240) (lf 909834883042984004) (lf 16443154611)) (node (lf 50033349713947) (lf 8265105220901695832128) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599019) (lf 105015709237304) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268876947) (lf 918841538447507508) (lf 936856484565254164) (lf 10268876947)) (node (lf 137451705688242) (lf 918834390011314230) (lf 137451705688242) (lf 137451705688242)) (node (lf 7315726437) (lf 9298276037806919712880) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 1098989367538212938) (lf 8658034753) (lf 8658034753))) (node (node (lf 87971467575444) (lf 1080987068958376032) (lf 114361557778474) (lf 87971467575444)) (node (lf 1035945575395639430) (lf 837765193034842158) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408036) (lf 115461539381260) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440943) (lf 747672311108517896) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 828753594659684364) (lf 4630683653)) (node (lf 1433745) (lf 8855401004873196158992) (lf 945870283305795640) (lf 1433745)) (node (lf 63228026216531) (lf 9298023804341949300790) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549813) (lf 122608834625578) (lf 16980549813) (lf 16980549813))) (node (node (lf 11745222795) (lf 981891930814890000) (lf 6567788569145960087572) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 918817891968155672) (lf 909835983628353606) (lf 7010591510958326464662)) (node (lf 68725987057741) (lf 1080976068271767624) (lf 68725987057741) (lf 68725987057741)) (node (lf 70926889492541) (lf 122609640030268) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 5838659603) (lf 981891933365026870) (lf 1098992668220751892) (lf 5838659603)) (node (lf 1564859) (lf 981890282352754752) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 122604673646600) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 1044957723190165586) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 8264825971336519286800) (lf 111057922768938) (lf 1564833)) (node (lf 99739700883462732043010058) (lf 7600977388355065577518) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194287) (lf 105013292908564) (lf 16175194287) (lf 16175194287)) (node (lf 3178813) (lf 7748434226463977652232) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11208351879) (lf 3408241) (lf 945853783786012684) (lf 11208351879)) (node (lf 92484965266054652776169490) (lf 1080949682677350424) (lf 107758314094652) (lf 92484965266054652776169490)) (node (lf 14161584277) (lf 9150666024534118629430) (lf 14161584277) (lf 14161584277)) (node (lf 66528440393833) (lf 97862910705714) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14026940553) (lf 1008913529116033048) (lf 1098959680723828756) (lf 14026940553)) (node (lf 4362543157) (lf 9298086838244058185752) (lf 9003056054142271029322) (lf 4362543157)) (node (lf 1843297) (lf 1135030259721961544) (lf 1843297) (lf 1843297)) (node (lf 1056887) (lf 107758515617860) (lf 1056887) (lf 1056887))) (node (node (lf 10330428900450345598996) (lf 1080971125838446656) (lf 828753594928267302) (lf 10330428900450345598996)) (node (lf 565315) (lf 1008918477186793548) (lf 565315) (lf 565315)) (node (lf 7584161895) (lf 1004418174752014344) (lf 7584161895) (lf 7584161895)) (node (lf 3293453) (lf 1099005860212703327) (lf 3293453) (lf 3293453))) (node (node (lf 6509830161) (lf 1134992877669023760) (lf 114361155158066) (lf 6509830161)) (node (lf 51132458688581) (lf 7527091336166825705524) (lf 51132458688581) (lf 51132458688581)) (node (lf 17248952553) (lf 909808494965243924) (lf 17248952553) (lf 17248952553)) (node (lf 3293509) (lf 909801896486076424) (lf 3293509) (lf 3293509)))) (node (node (node (lf 84122371432583) (lf 3424633) (lf 13959135244) (lf 84122371432583)) (node (lf 31339638579221) (lf 7084360455804573614104) (lf 1044950569250865212) (lf 31339638579221)) (node (lf 1843415) (lf 981890277923422272) (lf 1843415) (lf 1843415)) (node (lf 17249018101) (lf 105015306715186) (lf 17249018101) (lf 17249018101))) (node (node (lf 12013723795) (lf 123158389817440) (lf 7748461254658811691028) (lf 12013723795)) (node (lf 106115288703129) (lf 918829991964803118) (lf 106115288703129) (lf 106115288703129)) (node (lf 942187) (lf 9150593979034708475980) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 1044957722384859206) (lf 2056415) (lf 2056415))) (node (node (lf 3959644179) (lf 1135019269370642508) (lf 8560172046994641551398) (lf 3959644179)) (node (lf 13758931077) (lf 1117024659453182064) (lf 13758931077) (lf 13758931077)) (node (lf 131957033582820) (lf 14965620748) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490073) (lf 6567707497755597504520) (lf 3490073) (lf 3490073))) (node (node (lf 1876149) (lf 8264952072126085890064) (lf 945870282903142450) (lf 1876149)) (node (lf 1695823) (lf 1080962874132201524) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 105014500868134) (lf 16846332147) (lf 16846332147)) (node (lf 3293515) (lf 936857583271591944) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 1098953083654602760) (lf 1204359)) (node (lf 1333122668064718856) (lf 927820693310603280) (lf 936856486981173304) (lf 1333122668064718856)) (node (lf 123709085573265) (lf 9298276004821570879540) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905641320629) (lf 1098983323579875366) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1207006482650996746) (lf 878297594512916496) (lf 115462680231948) (lf 1207006482650996746)) (node (lf 16443154581) (lf 8264979098121896673304) (lf 114362363379780) (lf 16443154581)) (node (lf 104576584825607806998102042) (lf 9150566950839874437184) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846315707) (lf 1098983324787834936) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537345173) (lf 1008913530995081268) (lf 9002893894868871446548) (lf 10537345173)) (node (lf 68723839311931) (lf 1135007172125491254) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 122608700391487) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 122609641062482) (lf 17249050873) (lf 17249050873))) (node (node (lf 270363) (lf 1135039060579942512) (lf 127550328635434) (lf 270363)) (node (lf 57729259986953) (lf 7527136368864564609070) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314358860) (lf 14966030348) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3227955) (lf 74770817564680) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1220741) (lf 3309923) (lf 114360349671436) (lf 1220741)) (node (lf 16174669969) (lf 9150666003643397701648) (lf 1098992670636671032) (lf 16174669969)) (node (lf 12470404365078690807826) (lf 1116992771199664182) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147479) (lf 12818546730) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892968591) (lf 1135014318145765392) (lf 936839991890591764) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 1116976278525247512) (lf 8560235114981610897478) (lf 9076653868811560468630)) (node (lf 12839492374438441861196) (lf 981897974504865864) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 68726792364093) (lf 12818677820) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282175639) (lf 1135014320695902262) (lf 81371108966420) (lf 12282175639)) (node (lf 35738222010401) (lf 1135012669683630144) (lf 35738222010401) (lf 35738222010401)) (node (lf 16040927463) (lf 1004403881100640264) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 1098993765584724050) (lf 3260675) (lf 3260675))) (node (node (lf 1564827) (lf 783712106733486096) (lf 134154378182698) (lf 1564827)) (node (lf 129206509478091) (lf 9298077843139431333934) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 860288693830090772) (lf 16040911023) (lf 16040911023)) (node (lf 3350935) (lf 828737102253850632) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3506545) (lf 1098976173398310924) (lf 13356032135)) (node (lf 102816619602099) (lf 6715398552731947221016) (lf 114362497417276) (lf 102816619602099)) (node (lf 16443285653) (lf 9298023806540972556346) (lf 16443285653) (lf 16443285653)) (node (lf 13872528070710259515496) (lf 891817741525762098) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1812111379) (lf 107214061928494) (lf 7305712375291212873748) (lf 1812111379)) (node (lf 8120639541) (lf 8855419023669752184856) (lf 13959528540) (lf 8120639541)) (node (lf 12987084341976450695200) (lf 8265069198701746569292) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 107764958199876) (lf 1007735) (lf 1007735))) (node (node (lf 10268893333) (lf 113262784528456) (lf 7748461264554416341030) (lf 10268893333)) (node (lf 1614019) (lf 963883580424634446) (lf 1614019) (lf 1614019)) (node (lf 7584161893) (lf 1044940126038065160) (lf 7584161893) (lf 7584161893)) (node (lf 3457297) (lf 747672307484426248) (lf 3457297) (lf 3457297))) (node (node (lf 12953329821) (lf 8043564121643404345360) (lf 1098976173398392882) (lf 12953329821)) (node (lf 51132458688525) (lf 7527109350565335220276) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 1004418175557320724) (lf 1990771) (lf 1990771)) (node (lf 3227975) (lf 1044909887320457224) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79174032212100) (lf 3539321) (lf 7248248844) (lf 79174032212100)) (node (lf 64324987412501) (lf 8043591147639215128600) (lf 7248511036) (lf 64324987412501)) (node (lf 15101255833) (lf 1135012667535720512) (lf 15101255833) (lf 15101255833)) (node (lf 17249018089) (lf 105015708975160) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161436819) (lf 878300895061114926) (lf 9002839851673342902292) (lf 14161436819)) (node (lf 864792845495992472) (lf 1116988375569465390) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1892581) (lf 9298276018015710412876) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 1098987173548294214) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 1080977173353726030) (lf 1044949473900167206) (lf 10537361555)) (node (lf 56630687899719) (lf 7084360467899201519662) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 122607894986764) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 7305577260705321746440) (lf 3522847) (lf 3522847))) (node (node (lf 6912598055) (lf 7084369458605781860368) (lf 9002956961756329164850) (lf 6912598055)) (node (lf 12322920488879339945998) (lf 8265060178308352278580) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 860288695038050342) (lf 16577880243) (lf 16577880243)) (node (lf 3457359) (lf 9002902895471056437256) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155653) (lf 3277139) (lf 114358336847880) (lf 155653)) (node (lf 100067236438150) (lf 837748700360425488) (lf 9003056040948131495986) (lf 100067236438150)) (node (lf 114912858267791) (lf 9150512901047276126260) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 1004410480183771174) (lf 2007157) (lf 2007157))) (node (node (lf 1812045835) (lf 3416479) (lf 107758314094604) (lf 1812045835)) (node (lf 11363464596172608782356) (lf 6863008534118911098904) (lf 7453376426261984362564) (lf 11363464596172608782356)) (node (lf 16711950489) (lf 8855355995265201438784) (lf 16711950489) (lf 16711950489)) (node (lf 2056315) (lf 1004411580903374904) (lf 2056315) (lf 2056315))) (node (node (lf 10182836929063844724740) (lf 927848737299611694) (lf 945837291111677972) (lf 10182836929063844724740)) (node (lf 1531963) (lf 918833290499686452) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 9150593980134220103758) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 1004418179181199434) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 1080981571400237142) (lf 1044926380263669798) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 6863008546213539004462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 122608700391436) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 9002677715489687502856) (lf 3162411) (lf 3162411)))) (node (node (node (lf 873778601320824964) (lf 3375457) (lf 81367887151116) (lf 873778601320824964)) (node (lf 25841409253391) (lf 1134986279256653840) (lf 891813887463702584) (lf 25841409253391)) (node (lf 132506252353681) (lf 864791188845625398) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980582645) (lf 105015708942378) (lf 16980582645) (lf 16980582645))) (node (node (lf 1140973575) (lf 864770297587589136) (lf 1044950569250865164) (lf 1140973575)) (node (lf 93696104730989123407757334) (lf 7527136356769936703512) (lf 107759388033092) (lf 93696104730989123407757334)) (node (lf 999919527894007962) (lf 9150666030031676768320) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2072701) (lf 122608700391484) (lf 2072701) (lf 2072701))) (node (node (lf 10537312389) (lf 1135014320561684532) (lf 909808494763917332) (lf 10537312389)) (node (lf 1423205656265465908) (lf 1080966175620202554) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 16443547845) (lf 122604673400840) (lf 16443547845) (lf 16443547845)) (node (lf 17249018081) (lf 13960208492) (lf 17249018081) (lf 17249018081))) (node (node (lf 221199) (lf 6715299469142098378768) (lf 107758314094634) (lf 221199)) (node (lf 1477237857281671176) (lf 918829986596061230) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7584210991) (lf 14966161420) (lf 7584210991) (lf 7584210991)) (node (lf 3359031) (lf 74772965048328) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 107756703268876) (lf 4764803079)) (node (lf 131954281660560) (lf 837755302798901272) (lf 1098979471933538360) (lf 131954281660560)) (node (lf 14430134419) (lf 9298077847537477845046) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 14966161450) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224988445433233416) (lf 878304192119652376) (lf 81367887331348) (lf 1224988445433233416)) (node (lf 66524279136309) (lf 8265060162915189489688) (lf 9003056051943247773766) (lf 66524279136309)) (node (lf 778331) (lf 1080981565829988424) (lf 778331) (lf 778331)) (node (lf 140754468946164) (lf 891820491177246788) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 7896026202252887867526) (lf 105557948629027) (lf 828753594659717158) (lf 7896026202252887867526)) (node (lf 96718788228421268288241696) (lf 123155772080200) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 1004410478170505224) (lf 16040911015) (lf 16040911015)) (node (lf 3482023) (lf 7248535644) (lf 3482023) (lf 3482023))) (node (node (lf 1564815) (lf 85771571232784) (lf 828760191998033970) (lf 1564815)) (node (lf 120410416439435) (lf 9298167915131978907694) (lf 120410416439435) (lf 120410416439435)) (node (lf 70926084186217) (lf 122605479100436) (lf 70926084186217) (lf 70926084186217)) (node (lf 3506497) (lf 7748461248061741924360) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133852209159) (lf 3178869) (lf 114361557778444) (lf 40133852209159)) (node (lf 837769598330101906) (lf 7895990173451506008088) (lf 1098989367538040892) (lf 837769598330101906)) (node (lf 12618104422856248672326) (lf 1135009369000837178) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872528070710125199416) (lf 122609506598962) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3422773267) (lf 107215269888064) (lf 801722104780570644) (lf 3422773267)) (node (lf 8120639513) (lf 9298239960631389061144) (lf 1044950569250947154) (lf 8120639513)) (node (lf 1153045214564843680) (lf 8265105227498765598796) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105595) (lf 1099000917779185732) (lf 2105595) (lf 2105595))) (node (node (lf 10268876937) (lf 136352529055816) (lf 114360349851686) (lf 10268876937)) (node (lf 55530505183301) (lf 1008923974744932438) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584161865) (lf 1098953083654496264) (lf 7584161865) (lf 7584161865)) (node (lf 3227925) (lf 891787497707765768) (lf 3227925) (lf 3227925))) (node (node (lf 15100813457) (lf 6715425569931664982032) (lf 882803390747803698) (lf 15100813457)) (node (lf 59929625468941) (lf 7896071253637961613364) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986896979) (lf 1044940126843371540) (lf 7986896979) (lf 7986896979)) (node (lf 3424585) (lf 936856483759947784) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 286739) (lf 3473751) (lf 945830694713180168) (lf 286739)) (node (lf 1035927981531652230) (lf 7896071233846752313360) (lf 114361557811256) (lf 1035927981531652230)) (node (lf 8781650092566125297806) (lf 8265123228703135580212) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724936103172250681444) (lf 1004418176765280294) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5033517067) (lf 3473791) (lf 114362497417228) (lf 5033517067)) (node (lf 101716973740181) (lf 8264961083723387158552) (lf 891820485607211076) (lf 101716973740181)) (node (lf 51133398278171) (lf 8855365002464456196160) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255266907) (lf 122609506648120) (lf 8255266907) (lf 8255266907))) (node (node (lf 1243022085866012676) (lf 1135014320159031342) (lf 1098959680723976212) (lf 1243022085866012676)) (node (lf 94905178124558541550600218) (lf 837769596718497846) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 8855446081551400173658) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 1044957722653294666) (lf 8658067521) (lf 8658067521))) (node (node (lf 8043618171440365453450) (lf 1080983770423492698) (lf 1098976173398310954) (lf 8043618171440365453450)) (node (lf 1035945575865442498) (lf 8855256906177794457646) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930667) (lf 122609103093772) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326251) (lf 7231871349203642138632) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 1044916484389896204) (lf 4630585349)) (node (lf 16040452263) (lf 8855355968876922372112) (lf 8560199078488010473528) (lf 16040452263)) (node (lf 1080987069898670224) (lf 8265006136212335362102) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712114357) (lf 107758515421226) (lf 16712114357) (lf 16712114357))) (node (node (lf 9731956875) (lf 918841536031588368) (lf 127550597431308) (lf 9731956875)) (node (lf 101717107859607) (lf 8855301930079440338968) (lf 1098986069003436100) (lf 101717107859607)) (node (lf 53332555817037) (lf 963882476215304264) (lf 53332555817037) (lf 53332555817037)) (node (lf 70926889558125) (lf 13960208444) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677910035) (lf 918841538581725238) (lf 114359142154260) (lf 1677910035)) (node (lf 516151) (lf 918839887569453120) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 860278797419986952) (lf 7449944167) (lf 7449944167)) (node (lf 17248821441) (lf 134155385569396) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319067) (lf 7600743184681767469072) (lf 1044943972181000234) (lf 1319067)) (node (lf 50032947060747) (lf 1080959575597318190) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194347) (lf 860278798225293332) (lf 16175194347) (lf 16175194347)) (node (lf 3359035) (lf 801715504489578504) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3342701) (lf 97860561813516) (lf 10134560903)) (node (lf 63225878470707) (lf 963856092365504536) (lf 891820483057057852) (lf 63225878470707)) (node (lf 2007251) (lf 9298122883533751631926) (lf 2007251) (lf 2007251)) (node (lf 16577781943) (lf 1004403883919212594) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956873) (lf 927848735823216664) (lf 81370034814996) (lf 9731956873)) (node (lf 3825655833) (lf 8043708241229526974488) (lf 1044946171204436042) (lf 3825655833)) (node (lf 1827035) (lf 1135026961187029064) (lf 1827035) (lf 1827035)) (node (lf 16980590836) (lf 114362363404356) (lf 16980590836) (lf 16980590836))) (node (node (lf 31337759285257) (lf 927848738507571264) (lf 1044926379994726438) (lf 31337759285257)) (node (lf 17248559289) (lf 927853683893977164) (lf 17248559289) (lf 17248559289)) (node (lf 9076870068535266164902) (lf 114362028195848) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178765) (lf 127556167499880) (lf 3178765) (lf 3178765))) (node (node (lf 4362346521) (lf 1008892088102420496) (lf 9002839868166017318962) (lf 4362346521)) (node (lf 8634058123378647646346) (lf 6863008549512073887796) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200706664) (lf 891794096455729172) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3195205) (lf 9002839845076273135624) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4899086345) (lf 3342709) (lf 1098979471933243404) (lf 4899086345)) (node (lf 1089973376620322962) (lf 9297942723055982067736) (lf 13959528508) (lf 1089973376620322962)) (node (lf 14430134471) (lf 918839882200711232) (lf 14430134471) (lf 14430134471)) (node (lf 136905775456441) (lf 122607492628530) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10134659219) (lf 117660831678550) (lf 7305739396888977145876) (lf 10134659219)) (node (lf 106115288719513) (lf 837765198671986734) (lf 1099005860212703324) (lf 106115288719513)) (node (lf 942183) (lf 8265123241897275113548) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 108858027245638) (lf 2105535) (lf 2105535))) (node (node (lf 12416393353) (lf 1008918479804039244) (lf 7305793449980110340134) (lf 12416393353)) (node (lf 11953940559313576148996) (lf 1080987066341130336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803301) (lf 122605478772748) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375385) (lf 1044909887320064008) (lf 3375385) (lf 3375385))) (node (node (lf 352291) (lf 7527082309176361648144) (lf 8560181060790966075442) (lf 352291)) (node (lf 13960323274) (lf 9298023803242437673012) (lf 13960323274) (lf 13960323274)) (node (lf 7718199347) (lf 122605479493652) (lf 7718199347) (lf 7718199347)) (node (lf 3162443) (lf 882780301003620360) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1098953083654471688) (lf 1204357)) (node (lf 7046897673) (lf 9150449830861283524624) (lf 1098979471933276216) (lf 7046897673)) (node (lf 132505178595533) (lf 9298167918430513791028) (lf 132505178595533) (lf 132505178595533)) (node (lf 13724936101522781798452) (lf 1044957720237375526) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1206973497100812292) (lf 113262784528419) (lf 1044946171204288524) (lf 1206973497100812292)) (node (lf 134702322573461) (lf 7084387477402337886232) (lf 8560199085085080240196) (lf 134702322573461)) (node (lf 104576584825608357357961290) (lf 8855401031261475225664) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599003) (lf 1044940129259290680) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516339626131) (lf 927848737702264884) (lf 882786896999645204) (lf 99516339626131)) (node (lf 1126004372998078618) (lf 1008906382558887990) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852597349) (lf 12818571276) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 1099000918181838922) (lf 8657969249) (lf 8657969249))) (node (node (lf 10738704538) (lf 1117015865977405536) (lf 1044936275599491114) (lf 10738704538)) (node (lf 8486466157489704943750) (lf 8264979110216524578862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144652) (lf 115455096930316) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3506479) (lf 8560036922513145774088) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000343173) (lf 3195235) (lf 91263491948556) (lf 10000343173)) (node (lf 1974447) (lf 8265123208911926280208) (lf 114361558073400) (lf 1974447)) (node (lf 50033618214931) (lf 918834384642572342) (lf 50033618214931) (lf 50033618214931)) (node (lf 9298276040563618513076) (lf 111063492804650) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13892706443) (lf 1008913528579162128) (lf 6789149498030877360148) (lf 13892706443)) (node (lf 9076653869361651925158) (lf 927825091357114392) (lf 1044949476047650886) (lf 9076653869361651925158)) (node (lf 12839492374438441861196) (lf 1117004865827602504) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 68727329366109) (lf 14966030396) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 1008913531129298998) (lf 945837291782946836) (lf 5838921751)) (node (lf 1564855) (lf 1008911880117026880) (lf 1564855) (lf 1564855)) (node (lf 7449927751) (lf 860285394489851912) (lf 7449927751) (lf 7449927751)) (node (lf 3219847) (lf 115455969452114) (lf 3219847) (lf 3219847))) (node (node (lf 1826977) (lf 8855121781696298680336) (lf 1098989367538040874) (lf 1826977)) (node (lf 99740291179273090748661770) (lf 8265060175009817395246) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 122605478952980) (lf 16040943823) (lf 16040943823)) (node (lf 3277117) (lf 8560090965708674318344) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355835527) (lf 3441009) (lf 97862709297164) (lf 13355835527)) (node (lf 92487031319406406334308386) (lf 1116978479696379928) (lf 1044942872669356092) (lf 92487031319406406334308386)) (node (lf 2007237) (lf 9298239977124063477814) (lf 2007237) (lf 2007237)) (node (lf 70926621122665) (lf 122607492366386) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14027071633) (lf 1080971123154092056) (lf 6789203541226405904404) (lf 14027071633)) (node (lf 35737953542169) (lf 8265105198911463276568) (lf 1098989367538319434) (lf 35737953542169)) (node (lf 70925010313249) (lf 1117024657037197384) (lf 70925010313249) (lf 70925010313249)) (node (lf 1056879) (lf 122608700588100) (lf 1056879) (lf 1056879))) (node (node (lf 10330428896601853558792) (lf 1116999922857476160) (lf 7231952430489609371686) (lf 10330428896601853558792)) (node (lf 581699) (lf 1080976071224852556) (lf 581699) (lf 581699)) (node (lf 8121032807) (lf 105012488011784) (lf 8121032807) (lf 8121032807)) (node (lf 3326221) (lf 1099005867393450088) (lf 3326221) (lf 3326221))) (node (node (lf 6510092321) (lf 6641611572038928285712) (lf 97862709379122) (lf 6510092321)) (node (lf 59928551710789) (lf 9150404814656219037748) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145169) (lf 1004413777510744084) (lf 16175145169) (lf 16175145169)) (node (lf 3342661) (lf 114358336585736) (lf 3342661) (lf 3342661)))) (node (node (node (lf 84122371432581) (lf 3449251) (lf 115454224334860) (lf 84122371432581)) (node (lf 64325255864371) (lf 810731500642664472) (lf 115455969345596) (lf 64325255864371)) (node (lf 2040023) (lf 1008911876090298432) (lf 2040023) (lf 2040023)) (node (lf 16712114409) (lf 122607492759602) (lf 16712114409) (lf 16712114409))) (node (node (lf 14161207443) (lf 131954482839664) (lf 828743701471100948) (lf 14161207443)) (node (lf 136902151184565) (lf 927837191219560494) (lf 136902151184565) (lf 136902151184565)) (node (lf 876579) (lf 9298167931624653324364) (lf 876579) (lf 876579)) (node (lf 2056383) (lf 108864469827654) (lf 2056383) (lf 2056383))) (node (node (lf 6107127827) (lf 963883583041880142) (lf 882796793678037030) (lf 6107127827)) (node (lf 1026932878448541828) (lf 1135039057962696816) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136355080093924) (lf 105015306240012) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522841) (lf 6789068426640514777096) (lf 3522841) (lf 3522841))) (node (node (lf 15302295684) (lf 8855247882485865283600) (lf 114361155551282) (lf 15302295684)) (node (lf 61028197556295) (lf 1116991671688036404) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 122606686912550) (lf 16443662547) (lf 16443662547)) (node (lf 3342667) (lf 7748524298456525225992) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597575) (lf 3277149) (lf 747678904554258444) (lf 1597575)) (node (lf 162734700691464) (lf 963849490866438160) (lf 882806688208945208) (lf 162734700691464)) (node (lf 132505178595473) (lf 7084387493895012302902) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980549875) (lf 1098969576328912934) (lf 16980549875) (lf 16980549875))) (node (node (lf 1207006482449645572) (lf 810727101253836816) (lf 13959397388) (lf 1207006482449645572)) (node (lf 1098979476296319124) (lf 8855274908481676066840) (lf 1044949475913433156) (lf 1098979476296319124)) (node (lf 138003407855819) (lf 9298140903429819285568) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 1098979471933562936) (lf 16846250203) (lf 16846250203))) (node (node (lf 99516071190661) (lf 1080971125033140276) (lf 936857584076898324) (lf 99516071190661)) (node (lf 68723570860085) (lf 864793393506025530) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 107764958093380) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 13960208476) (lf 17249050865) (lf 17249050865))) (node (node (lf 270359) (lf 1135043458626453624) (lf 134148203708458) (lf 270359)) (node (lf 57729259970569) (lf 8265006131814288850990) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 127556167467020) (lf 1957999) (lf 1957999)) (node (lf 3277107) (lf 882780298319052808) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1613957) (lf 3342691) (lf 945847186716147724) (lf 1613957)) (node (lf 1581201) (lf 9298275985030361579536) (lf 8560235107285029503032) (lf 1581201)) (node (lf 12470512451469747699730) (lf 1135007169977581622) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147447) (lf 14966030378) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842263877932630150) (lf 107212853936152) (lf 747678909252026388) (lf 7600842263877932630150)) (node (lf 1515577) (lf 1134990677303164952) (lf 1044943972181180486) (lf 1515577)) (node (lf 1567320846287716428) (lf 1008919572671742024) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 114852675792889672658419804) (lf 14966161468) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429659287) (lf 981891933633462330) (lf 1098959680724238356) (lf 14429659287)) (node (lf 70922862567481) (lf 112160655638600) (lf 70922862567481) (lf 70922862567481)) (node (lf 16577798375) (lf 74771019038728) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 1099000918718709842) (lf 3285391) (lf 3285391))) (node (node (lf 1826971) (lf 810733704497758224) (lf 134148203970602) (lf 1826971)) (node (lf 113813212455051) (lf 8265069182209072152622) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040714415) (lf 1004403881905946644) (lf 16040714415) (lf 16040714415)) (node (lf 3375425) (lf 7231952413996934955016) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3539313) (lf 101159096745996) (lf 7305658333200028598407)) (node (lf 100617462112403) (lf 7084333434206809341976) (lf 1044943972181000252) (lf 100617462112403)) (node (lf 134154513055892) (lf 918836583665827898) (lf 134154513055892) (lf 134154513055892)) (node (lf 113643749955258445950943288) (lf 1004411580500721714) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3422724115) (lf 98966516031540) (lf 7453286327881157722132) (lf 3422724115)) (node (lf 66524279119897) (lf 9298140881439586730008) (lf 134154378182748) (lf 66524279119897)) (node (lf 12987084341976450695200) (lf 8855365009061525962828) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007727) (lf 107759388057668) (lf 1007727) (lf 1007727))) (node (node (lf 10268893321) (lf 117660831105096) (lf 828753597075750950) (lf 10268893321)) (node (lf 1630403) (lf 981897978934149198) (lf 1630403) (lf 1630403)) (node (lf 66527500738633) (lf 1044957718224109576) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490065) (lf 801715503818178568) (lf 3490065) (lf 3490065))) (node (node (lf 15100813469) (lf 8264925050528321617936) (lf 7305793456577180106802) (lf 15100813469)) (node (lf 59928551710733) (lf 9150422829054728552500) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986913395) (lf 81370034987028) (lf 7986913395) (lf 7986913395)) (node (lf 3260743) (lf 74774038937608) (lf 3260743) (lf 3260743)))) (node (node (node (lf 83572078723204) (lf 3187075) (lf 134148203708428) (lf 83572078723204)) (node (lf 33538930286613) (lf 8264952076524132401176) (lf 134148203970620) (lf 33538930286613)) (node (lf 16711868569) (lf 7600977398250670227520) (lf 16711868569) (lf 16711868569)) (node (lf 141303956185273) (lf 122607895019576) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7748434236364146507923) (lf 878301994572759086) (lf 882786895388966932) (lf 7748434236364146507923)) (node (lf 1116998273120780468) (lf 1135002774078980142) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1925349) (lf 8265105228598277226574) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 1098987168514957382) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 1117005970372755534) (lf 114360350244902) (lf 10537361547)) (node (lf 47833655336967) (lf 7527082325669036064814) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315742795) (lf 12818284556) (lf 7315742795) (lf 7315742795)) (node (lf 3424553) (lf 936830095480487944) (lf 3424553) (lf 3424553))) (node (node (lf 6912663591) (lf 819734301850910736) (lf 1044932977064902706) (lf 6912663591)) (node (lf 12322920488879339913230) (lf 8855355988668131672116) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 1004403883113906214) (lf 16846315731) (lf 16846315731)) (node (lf 3490127) (lf 909801897694150664) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 286725) (lf 3293523) (lf 1044949471886901256) (lf 286725)) (node (lf 126456052433063) (lf 864770298124697616) (lf 1098976173398786098) (lf 126456052433063)) (node (lf 131405666967695) (lf 8855401024664405458996) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727597867123) (lf 1004411579695415334) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2885787659) (lf 3359103) (lf 1044942872669356044) (lf 2885787659)) (node (lf 11363716799950966136882) (lf 7084369463003828371480) (lf 936857587298123844) (lf 11363716799950966136882)) (node (lf 136354475983000) (lf 9150503900445091135552) (lf 136354475983000) (lf 136354475983000)) (node (lf 8389615707) (lf 909832140437930040) (lf 8389615707) (lf 8389615707))) (node (node (lf 1243006692703223812) (lf 963877534318641198) (lf 81370034962452) (lf 1243006692703223812)) (node (lf 33539064487979) (lf 1008905283047260212) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 8265123247394833252438) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 111057050501194) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627467) (lf 1117010368419266646) (lf 1098969576329019430) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 7084369475098456277038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 108864469516300) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 747672307753074696) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3408225) (lf 882786895388639244) (lf 1089541)) (node (lf 61026049810471) (lf 7600977371862391160848) (lf 8560181064089500958776) (lf 61026049810471)) (node (lf 1080987069898670284) (lf 7527136373262611120182) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 139104933028021) (lf 12818284586) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3154255887) (lf 864770297789153296) (lf 127550328897548) (lf 3154255887)) (node (lf 101717107957927) (lf 7600923333064909127704) (lf 1098986069003305028) (lf 101717107957927)) (node (lf 1126021967331868826) (lf 9298239982621621616704) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727732084845) (lf 108864469516348) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12147990677) (lf 878304194132918326) (lf 8560199058696801173524) (lf 12147990677)) (node (lf 1564735) (lf 1116994972639232058) (lf 1564735) (lf 1564735)) (node (lf 2007269) (lf 860268901815189512) (lf 2007269) (lf 2007269)) (node (lf 17249018049) (lf 13959528543) (lf 17249018049) (lf 17249018049))) (node (node (lf 188431) (lf 7084234350616960499728) (lf 1044942872669356074) (lf 188431)) (node (lf 1663051) (lf 927837185985019950) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 134153237331980) (lf 7449960527) (lf 7449960527)) (node (lf 3424567) (lf 1044909887320309768) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764917767) (lf 3244397) (lf 111055640805388) (lf 4764917767)) (node (lf 1466419) (lf 864776900563173400) (lf 1044936275868319800) (lf 1466419)) (node (lf 14698569875) (lf 9150512902146787754038) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 134153237332010) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224996691971784716) (lf 878307490654584856) (lf 882786895388819476) (lf 1224996691971784716)) (node (lf 4362543159) (lf 8855355973274968883224) (lf 1098987168515063878) (lf 4362543159)) (node (lf 778327) (lf 1135024762163740744) (lf 778327) (lf 778327)) (node (lf 140754468946164) (lf 1004411581708681284) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1253401) (lf 105557948653632) (lf 91263491981350) (lf 1253401)) (node (lf 11806492703664705601568) (lf 131951865233480) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 891817738707189768) (lf 16577781959) (lf 16577781959)) (node (lf 3383707) (lf 14966161500) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627507527822) (lf 918820095554846736) (lf 936849889508655154) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 9150666020136072118318) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657386792662171752) (lf 882810540257738772) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3522881) (lf 828737104401334280) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1140924421) (lf 3228021) (lf 101161244229644) (lf 1140924421)) (node (lf 1089973376620331187) (lf 8043564126041450856472) (lf 115462680231996) (lf 1089973376620331187)) (node (lf 12617996332616565440534) (lf 8265060181606887161914) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775554793) (lf 945860937054306354) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5570256915) (lf 13087506504) (lf 9002812830075578630164) (lf 5570256915)) (node (lf 106115288719541) (lf 9298275989428408090648) (lf 115455969427538) (lf 106115288719541)) (node (lf 843877) (lf 8855401037858544992332) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 1004413780866187334) (lf 2105591) (lf 2105591))) (node (node (lf 12416393365) (lf 138551552344136) (lf 91265639612454) (lf 12416393365)) (node (lf 11953940561512800755778) (lf 1135024764311535702) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 8121032777) (lf 1099000913752653832) (lf 8121032777) (lf 8121032777)) (node (lf 3277077) (lf 909801896485683208) (lf 3277077) (lf 3277077))) (node (node (lf 15101075617) (lf 6862999522521609830416) (lf 9002893911361545863218) (lf 15101075617)) (node (lf 114912724082885) (lf 8265006135112823734324) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986896947) (lf 1044916484390510612) (lf 7986896947) (lf 7986896947)) (node (lf 3457353) (lf 7748515291257270468616) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 8560235080896750436360) (lf 77978150488493595035746308)) (node (lf 3825524745) (lf 8043645186436697161744) (lf 101161244262456) (lf 3825524745)) (node (lf 8781650092566125265038) (lf 9150566944242804670516) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 112434676557187077582389300) (lf 91265841201190) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13624270987) (lf 3506559) (lf 1044943972181000204) (lf 13624270987)) (node (lf 134702591025331) (lf 8855256894083166552088) (lf 9002902928456405270596) (lf 134702591025331)) (node (lf 67626206978123) (lf 9150512907644345892928) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255135803) (lf 945860937456959544) (lf 8255135803) (lf 8255135803))) (node (node (lf 1243022086067363844) (lf 878307492533633076) (lf 7305793440084505690132) (lf 1243022086067363844)) (node (lf 138001260109979) (lf 864791194482769974) (lf 138001260109979) (lf 138001260109979)) (node (lf 1089999768121016514) (lf 9150666047623862812768) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8658034801) (lf 111057922941002) (lf 8658034801) (lf 8658034801))) (node (node (lf 87971467575444) (lf 1117012567442522202) (lf 101159096746026) (lf 87971467575444)) (node (lf 963883583311200390) (lf 9297978763947629002798) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727060930661) (lf 13960208396) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359023) (lf 7305658325498614562824) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 81371108376588) (lf 1409392645)) (node (lf 1071961176664227982) (lf 9150503874056812068880) (lf 909828287046959160) (lf 1071961176664227982)) (node (lf 1080987069898653840) (lf 8855301946572114755638) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16980549861) (lf 122608700391466) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956871) (lf 927848735286345744) (lf 1099005860212703244) (lf 9731956871)) (node (lf 135802102669479) (lf 9150449835259330035736) (lf 909835982554611782) (lf 135802102669479)) (node (lf 68725987057755) (lf 981896874993221704) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558109) (lf 13959422012) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3691192343) (lf 927848737836482614) (lf 1044949472692207636) (lf 3691192343)) (node (lf 516143) (lf 927847086824210496) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 1004393985495842824) (lf 7986815079) (lf 7986815079)) (node (lf 9482761497348356702400) (lf 115455097012306) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1319063) (lf 7895891089861657165840) (lf 114362765885482) (lf 1319063)) (node (lf 58829979639883) (lf 1116988373153153070) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194343) (lf 747678908379611156) (lf 16175194343) (lf 16175194343)) (node (lf 3391803) (lf 7231925392399170682888) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 882803388063301644) (lf 11208302727)) (node (lf 63225610002451) (lf 981870490875019288) (lf 909834881834975292) (lf 63225610002451)) (node (lf 1728661) (lf 8855446061760190873654) (lf 1728661) (lf 1728661)) (node (lf 16577650871) (lf 97860763222066) (lf 16577650871) (lf 16577650871))) (node (node (lf 14026940559) (lf 963877532842246168) (lf 1044916484390076436) (lf 14026940559)) (node (lf 8120639543) (lf 8265069170114444247064) (lf 111057922916426) (lf 8120639543)) (node (lf 1827031) (lf 1080987063388209224) (lf 1827031) (lf 1827031)) (node (lf 17181942004) (lf 945863686705791044) (lf 17181942004) (lf 17181942004))) (node (node (lf 84626873552489231146975240) (lf 981891934036115520) (lf 91266713206822) (lf 84626873552489231146975240)) (node (lf 1153027620231119008) (lf 963882480913006668) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 122609506254856) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 127558314983528) (lf 3244301) (lf 3244301))) (node (node (lf 6509830169) (lf 1080949682140479504) (lf 882803388063383602) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 7084369478396991160372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194345) (lf 1004411578487455764) (lf 16175194345) (lf 16175194345)) (node (lf 3227973) (lf 882780298319200264) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899151881) (lf 3252619) (lf 107756703416332) (lf 4899151881)) (node (lf 1482805) (lf 6715425574329711493144) (lf 134154378182716) (lf 1482805)) (node (lf 14430036119) (lf 927847081589669952) (lf 14430036119) (lf 14430036119)) (node (lf 16712130745) (lf 1044940128856637490) (lf 16712130745) (lf 16712130745))) (node (node (lf 10403094675) (lf 119857237147683) (lf 7453313349478921994260) (lf 10403094675)) (node (lf 136902151184567) (lf 864786796436258862) (lf 134148204101724) (lf 136902151184567)) (node (lf 843843) (lf 8855419052257054507084) (lf 843843) (lf 843843)) (node (lf 2056439) (lf 122608834805830) (lf 2056439) (lf 2056439))) (node (node (lf 6789122479188201341064) (lf 1080976073842098252) (lf 936856485773213734) (lf 6789122479188201341064)) (node (lf 11953940561512599404548) (lf 1117015863360159840) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117024664621465828) (lf 122606686879756) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424537) (lf 74774038544392) (lf 3424537) (lf 3424537))) (node (node (lf 417827) (lf 7600869285471334072336) (lf 891810590002561074) (lf 417827)) (node (lf 13758972100) (lf 918833285130944564) (lf 13758972100) (lf 13758972100)) (node (lf 111830139851395719213236274) (lf 1098983322371915796) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3244363) (lf 9002893888271801679880) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1044909887589253128) (lf 1597573)) (node (lf 162734700691494) (lf 9298023783451228373008) (lf 7305793459875714990136) (lf 162734700691494)) (node (lf 114912858316945) (lf 9150666023434607001652) (lf 114912858316945) (lf 114912858316945)) (node (lf 13724936103172250566708) (lf 105014501408806) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9887797105876965343236) (lf 878285499884830736) (lf 111057922768908) (lf 9887797105876965343236)) (node (lf 12416622741) (lf 837753098406936600) (lf 909834884116725828) (lf 12416622741)) (node (lf 104576584825608357357961242) (lf 9298122889031309770816) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 105015709368376) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312403) (lf 963877534721294388) (lf 8560172037099036901396) (lf 10537312403)) (node (lf 137451705688218) (lf 1080963976596946998) (lf 137451705688218) (lf 137451705688218)) (node (lf 7047258181) (lf 122605479125012) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 115462681124946) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537353364) (lf 1135030264486920288) (lf 1098979471933243434) (lf 10537353364)) (node (lf 57729259987013) (lf 9297996778346138517550) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314408012) (lf 122609640030220) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3522863) (lf 747672312182259720) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122437) (lf 3228003) (lf 882796790993436684) (lf 1122437)) (node (lf 12953444497) (lf 8855446040869469945872) (lf 1044949475108126776) (lf 12953444497)) (node (lf 63227757748243) (lf 963870381587365942) (lf 63227757748243) (lf 63227757748243)) (node (lf 2023543) (lf 122609103093802) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 1080971122617221136) (lf 747678906030800916) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 1008889885857742872) (lf 114362497728582) (lf 9076653869361651925142)) (node (lf 1567305453124927564) (lf 1135019264605519944) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 68727329366077) (lf 127556167467068) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268893331) (lf 1080971125167358006) (lf 945837292856688660) (lf 10268893331)) (node (lf 1564847) (lf 1080969474155085888) (lf 1564847) (lf 1564847)) (node (lf 7986798663) (lf 1004400582565707784) (lf 7986798663) (lf 7986798663)) (node (lf 3227907) (lf 122609640243282) (lf 3227907) (lf 3227907))) (node (node (lf 1269911) (lf 9150269686876188377104) (lf 127557308317738) (lf 1269911)) (node (lf 99740291233316286277107722) (lf 8855355985369596788782) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943791) (lf 860285395295158292) (lf 16040943791) (lf 16040943791)) (node (lf 3309885) (lf 801715507710803976) (lf 3309885) (lf 3309885)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 1044932977064558604) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 1134992878205894680) (lf 107759387836476) (lf 92487031301390908245950482)) (node (lf 1613973) (lf 864793387868880954) (lf 1613973) (lf 1613973)) (node (lf 66528306077753) (lf 882810542271004722) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 936836693155233928) (lf 1116999920173121560) (lf 801722101559345172) (lf 936836693155233928)) (node (lf 66524816023605) (lf 8855401009271242670104) (lf 1044950576230367314) (lf 66524816023605)) (node (lf 1585337444088922204) (lf 1135039055815114824) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1056863) (lf 1044942878508122180) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345598984) (lf 1135014321366990912) (lf 7453313359374526644262) (lf 10330428900450345598984)) (node (lf 614467) (lf 1117004868243882060) (lf 614467) (lf 614467)) (node (lf 7047274569) (lf 74773166784520) (lf 7047274569) (lf 7047274569)) (node (lf 3375377) (lf 134148204101727) (lf 3375377) (lf 3375377))) (node (node (lf 10805813401) (lf 783705504831881232) (lf 1044932977064640562) (lf 10805813401)) (node (lf 42336231399437) (lf 9297978767246163886132) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952529) (lf 114359142178836) (lf 17248952529) (lf 17248952529)) (node (lf 3162439) (lf 945830694041911304) (lf 3162439) (lf 3162439)))) (node (node (node (lf 684626317392527492) (lf 3473785) (lf 6174507020) (lf 684626317392527492)) (node (lf 33538661834773) (lf 7527082313574408159256) (lf 1098993765584617532) (lf 33538661834773)) (node (lf 1761433) (lf 1080969471201968192) (lf 1761433) (lf 1761433)) (node (lf 136905641238713) (lf 1098983324385181746) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013756563) (lf 136352529350776) (lf 8560117993903508357140) (lf 12013756563)) (node (lf 136901614280857) (lf 1008901984512376878) (lf 136901614280857) (lf 136901614280857)) (node (lf 942115) (lf 9150666036628746534988) (lf 942115) (lf 942115)) (node (lf 2023663) (lf 108858899685446) (lf 2023663) (lf 2023663))) (node (node (lf 6107127819) (lf 981897981551394894) (lf 8560181054193896308774) (lf 6107127819)) (node (lf 1630279) (lf 1135043456009207928) (lf 1630279) (lf 1630279)) (node (lf 136355549880550) (lf 122607492284428) (lf 136355549880550) (lf 136355549880550)) (node (lf 3359007) (lf 666607515668217864) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 9150395787665754980368) (lf 1098992670234017842) (lf 1368103)) (node (lf 43435743043599) (lf 1135006070465953844) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662515) (lf 860285396503117862) (lf 16443662515) (lf 16443662515)) (node (lf 3359055) (lf 891787499184635912) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204363) (lf 3293533) (lf 81366679191564) (lf 1204363)) (node (lf 10994736874783047434250) (lf 1008885487811231760) (lf 8560172056890246201400) (lf 10994736874783047434250)) (node (lf 132506252353741) (lf 837769591081353270) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104664576181) (lf 1099000915765919782) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1207006482650996740) (lf 810727102260609040) (lf 127557308317708) (lf 1207006482650996740)) (node (lf 1499191) (lf 9150422813661565763608) (lf 114362363510852) (lf 1499191)) (node (lf 120410684874907) (lf 8855446067257749012544) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 1099000916973879352) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876933) (lf 1116991671687872547) (lf 891794096254402580) (lf 10268876933)) (node (lf 68723839311925) (lf 102265050955834) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443580645) (lf 122608834625599) (lf 16443580645) (lf 16443580645)) (node (lf 17249050849) (lf 13959422044) (lf 17249050849) (lf 17249050849))) (node (node (lf 270351) (lf 702645114417381392) (lf 891820483057057834) (lf 270351)) (node (lf 1477237857281687620) (lf 8855301942174068244526) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7584211051) (lf 127558314950668) (lf 7584211051) (lf 7584211051)) (node (lf 3309875) (lf 891787497708011528) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1105927) (lf 3178857) (lf 91265639432204) (lf 1105927)) (node (lf 1974465) (lf 783712107270357016) (lf 9002956965054864048184) (lf 1974465)) (node (lf 12470512453668770955282) (lf 8265060179407863906358) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986896983) (lf 127556167467050) (lf 7986896983) (lf 7986896983))) (node (node (lf 1187857) (lf 878297595049787416) (lf 9002758786880050085908) (lf 1187857)) (node (lf 35737953558581) (lf 7600977376260437671960) (lf 108858899660870) (lf 35737953558581)) (node (lf 1567320846489067596) (lf 1117005965339246664) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 114852675792889672658419772) (lf 134153237332028) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159251) (lf 1008913531397734458) (lf 1044916484659019796) (lf 12282159251)) (node (lf 70922862567457) (lf 113260167282760) (lf 70922862567457) (lf 70922862567457)) (node (lf 15638257863) (lf 105012487749640) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 127556167467100) (lf 3293443) (lf 3293443))) (node (node (lf 1237135) (lf 819740903752515600) (lf 127550597431338) (lf 1237135)) (node (lf 129207314784459) (lf 8265105211006091182126) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855513644349823500462) (lf 81368088805396) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408193) (lf 7305739390291907379208) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3424627) (lf 882806686598234124) (lf 1122313)) (node (lf 133602945179827) (lf 783709902878392344) (lf 111056849027132) (lf 133602945179827)) (node (lf 1761367) (lf 927843783054786618) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 909832140035276850) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570207763) (lf 107214464581684) (lf 7748434233061047418900) (lf 5570207763)) (node (lf 4362543129) (lf 9150593950447406153752) (lf 127557308350568) (lf 4362543129)) (node (lf 1585337444088922144) (lf 9150512914241415659596) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 974959) (lf 122608700719172) (lf 974959) (lf 974959))) (node (node (lf 12416393367) (lf 119859854393416) (lf 8560118003799113007142) (lf 12416393367)) (node (lf 1663171) (lf 1008919576698421326) (lf 1663171) (lf 1663171)) (node (lf 7047258185) (lf 105012488142856) (lf 7047258185) (lf 7047258185)) (node (lf 3522833) (lf 828737101985054728) (lf 3522833) (lf 3522833))) (node (node (lf 10805780625) (lf 8855220860888101011472) (lf 936856486578520114) (lf 10805780625)) (node (lf 59929625468997) (lf 864790089333997620) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255348851) (lf 105013293318164) (lf 8255348851) (lf 8255348851)) (node (lf 3293511) (lf 1098953083654209544) (lf 3293511) (lf 3293511)))) (node (node (node (lf 83572548509830) (lf 3219847) (lf 891820483057057804) (lf 83572548509830)) (node (lf 64325524332597) (lf 8855247886883911794712) (lf 127550597431356) (lf 64325524332597)) (node (lf 2040033) (lf 7896125303430559924288) (lf 2040033) (lf 2040033)) (node (lf 17249018041) (lf 882810542673657912) (lf 17249018041) (lf 17249018041))) (node (node (lf 1220629) (lf 878304193596047406) (lf 891794094777925652) (lf 1220629)) (node (lf 1116994424628740248) (lf 837768497206870068) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990885) (lf 8265123242996786741326) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 1099000917913403462) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 1135020368882270286) (lf 1098992669428711462) (lf 12550643867)) (node (lf 47834057990151) (lf 8264952088618760306734) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 14965768204) (lf 7315742763) (lf 7315742763)) (node (lf 3457321) (lf 666607517815701512) (lf 3457321) (lf 3457321))) (node (node (lf 100617059360903) (lf 8264961079325340647440) (lf 97863783383090) (lf 100617059360903)) (node (lf 114912858300615) (lf 9150503893848021368884) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315699) (lf 105014501015590) (lf 16846315699) (lf 16846315699)) (node (lf 3539279) (lf 8560199052099731406856) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 114358336978952) (lf 90119)) (node (lf 126455515504774) (lf 7527136352371890192400) (lf 882806686598266936) (lf 126455515504774)) (node (lf 8781650092566125297862) (lf 9150548929844295155764) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528306159669) (lf 1004413778718703654) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5033271307) (lf 3383707) (lf 107759387836428) (lf 5033271307)) (node (lf 11363716797751741530132) (lf 819738699897421848) (lf 7748524331441874059332) (lf 11363716797751741530132)) (node (lf 1794139) (lf 9298077853035035983936) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 1004413779926663224) (lf 8389615675) (lf 8389615675))) (node (node (lf 1243022086067363858) (lf 1008913530592428078) (lf 1044916484390223892) (lf 1243022086067363858)) (node (lf 33539064422427) (lf 1116991674104348724) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990891) (lf 9298140915524447191126) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 122609103241290) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111115) (lf 1135024766928781398) (lf 882803388063301674) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 7896026214343152943150) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 122608834625548) (lf 16846250187) (lf 16846250187)) (node (lf 3260715) (lf 6789149491433807593480) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3440993) (lf 909808493555515404) (lf 872488965)) (node (lf 11142328850567594852366) (lf 7896125277042280857616) (lf 7748542339243313807416) (lf 11142328850567594852366)) (node (lf 1008921229322190992) (lf 7600923349557583544374) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712114405) (lf 14965768234) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301739535) (lf 878307490117713936) (lf 7248510988) (lf 5301739535)) (node (lf 101717107957911) (lf 7896071238244798824472) (lf 1044942872938086468) (lf 101717107957911)) (node (lf 1126021967331803290) (lf 9298276011418640646208) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727732084829) (lf 122608834625596) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6641530511650192507012) (lf 878307492667850806) (lf 909808495837659156) (lf 6641530511650192507012)) (node (lf 532543) (lf 1135009371148746810) (lf 532543) (lf 532543)) (node (lf 1876165) (lf 666607518017028104) (lf 1876165) (lf 1876165)) (node (lf 17248952545) (lf 134154378797172) (lf 17248952545) (lf 17248952545))) (node (node (lf 778255) (lf 684626313029550096) (lf 107759387836458) (lf 778255)) (node (lf 50033081294923) (lf 963865983540854830) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449927759) (lf 134148203995148) (lf 7449927759) (lf 7449927759)) (node (lf 3506487) (lf 74774038790152) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3260781) (lf 13958987788) (lf 4765048839)) (node (lf 32439284441139) (lf 85772108103704) (lf 9003056044246666379320) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 8265105215404137693238) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 134155384815658) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224996691971784712) (lf 107212584845336) (lf 909808493555695636) (lf 1224996691971784712)) (node (lf 35737953558553) (lf 9150503878454858579992) (lf 1044949476316086346) (lf 35737953558553)) (node (lf 778319) (lf 1008926169741606984) (lf 778319) (lf 778319)) (node (lf 140754468946164) (lf 909834889686761540) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 13745439023113) (lf 107215269199936) (lf 909818389160345638) (lf 13745439023113)) (node (lf 11806492703664705568800) (lf 136349911810120) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 1004411577682149384) (lf 16577781927) (lf 16577781927)) (node (lf 3178761) (lf 134148203995228) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 963856091828633616) (lf 7748461271151486107698) (lf 1318945)) (node (lf 8043708269824413548682) (lf 9298239972726016966702) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657395039200723052) (lf 1004410478975811604) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3547567) (lf 8560117987306438590472) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1677860873) (lf 3277173) (lf 1044936275599491084) (lf 1677860873)) (node (lf 1089971177462849682) (lf 8264925054926368129048) (lf 13959397436) (lf 1089971177462849682)) (node (lf 12618104422856248672278) (lf 9298077849736501100602) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130805) (lf 1004418177570586674) (lf 16712130805) (lf 16712130805))) (node (node (lf 5570453523) (lf 112163273539660) (lf 828743699323617300) (lf 5570453523)) (node (lf 101717107974297) (lf 810743600907714606) (lf 9003056058540317540434) (lf 101717107974297)) (node (lf 876645) (lf 9150548943038434689100) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 122609506762822) (lf 2105583) (lf 2105583))) (node (node (lf 10805780617) (lf 927853686511222860) (lf 1044926379994873894) (lf 10805780617)) (node (lf 11953832472922519257092) (lf 1080983767806247002) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807751488355205487820872) (lf 105013292728332) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293461) (lf 114358336192520) (lf 3293461) (lf 3293461))) (node (node (lf 8265006124671490523280) (lf 7084360451406527102992) (lf 936857586090164274) (lf 8265006124671490523280)) (node (lf 114362968260804) (lf 8855301945472603127860) (lf 114362968260804) (lf 114362968260804)) (node (lf 8255332435) (lf 1044957719029415956) (lf 8255332435) (lf 8255332435)) (node (lf 3490121) (lf 882780299929878536) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 1044909887320719368) (lf 1106053)) (node (lf 7046897703) (lf 8265006115321614434320) (lf 1044936275599523896) (lf 7046897703)) (node (lf 8781650092016033906830) (lf 8855446060660679245876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681396) (lf 122606687322150) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13624369291) (lf 3539327) (lf 114362765885452) (lf 13624369291)) (node (lf 12148170901) (lf 9150404799263056248856) (lf 936859786321412164) (lf 12148170901)) (node (lf 67626072694859) (lf 9298086860234290741312) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599027) (lf 1004418177973239864) (lf 16980599027) (lf 16980599027))) (node (node (lf 99516071190675) (lf 107214463893556) (lf 7453367392674450538516) (lf 99516071190675)) (node (lf 104466155454618) (lf 100066027700278) (lf 104466155454618) (lf 104466155454618)) (node (lf 1876069) (lf 9298240000213807661152) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 122609103372362) (lf 8658034785) (lf 8658034785))) (node (node (lf 87971467575444) (lf 1135026965952036954) (lf 909828284765110314) (lf 87971467575444)) (node (lf 1035941177349128326) (lf 7084387489496965791790) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930637) (lf 13959421964) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408175) (lf 936839991085285384) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 1098959680723648524) (lf 4630618117)) (node (lf 1581231) (lf 9298077826646756917264) (lf 9002920936257845018680) (lf 1581231)) (node (lf 1728595) (lf 9150449851752004452406) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 108864469516330) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892722831) (lf 963877532305375248) (lf 134148204101644) (lf 13892722831)) (node (lf 135801968418983) (lf 9298023787849274884120) (lf 8560199086184591867974) (lf 135801968418983)) (node (lf 68725718605901) (lf 1008918473160097864) (lf 68725718605901) (lf 68725718605901)) (node (lf 70926889558077) (lf 14966980668) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5838675991) (lf 963877534855512118) (lf 114359142285332) (lf 5838675991)) (node (lf 1581247) (lf 963875883843240000) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 105012487602184) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 122609640112210) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 8043465042451602014224) (lf 1044946171204288554) (lf 1319055)) (node (lf 99740291233317385855918146) (lf 1135002771931070510) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194319) (lf 1004393986301149204) (lf 16175194319) (lf 16175194319)) (node (lf 3440955) (lf 7305712368694143107080) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 114361155076108) (lf 13355786375)) (node (lf 63225878437907) (lf 1008892088639291416) (lf 114362363183164) (lf 63225878437907)) (node (lf 16443400389) (lf 9150593966940080570422) (lf 16443400389) (lf 16443400389)) (node (lf 2039929) (lf 105015306321970) (lf 2039929) (lf 2039929))) (node (node (lf 10805715081) (lf 981891931351760920) (lf 81371108556820) (lf 10805715081)) (node (lf 66524279136281) (lf 8855364980474223640600) (lf 1044946171472969802) (lf 66524279136281)) (node (lf 1827023) (lf 1117015860944044104) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 1004418178778546244) (lf 1056891) (lf 1056891))) (node (node (lf 10330320810210796666888) (lf 1008913531800387648) (lf 9002812839971183280166) (lf 10330320810210796666888)) (node (lf 1597507) (lf 981896879422521420) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 945860934235734024) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260685) (lf 1099005865245966440) (lf 3260685) (lf 3260685))) (node (node (lf 4362346513) (lf 1116978479159509008) (lf 891810587452342322) (lf 4362346513)) (node (lf 1679437) (lf 819754093060210740) (lf 1679437) (lf 1679437)) (node (lf 16175194321) (lf 909832138022010900) (lf 16175194321) (lf 16175194321)) (node (lf 3260741) (lf 891787497708158984) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 108856349261836) (lf 79791760533807327459983364)) (node (lf 33538930286643) (lf 6862999526919656341528) (lf 115454895603772) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 963875879145504832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 1044957721042681906) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013707411) (lf 119859854934106) (lf 936849887495389204) (lf 12013707411)) (node (lf 136901614297241) (lf 95667981189166) (lf 1099005860212736104) (lf 136901614297241)) (node (lf 843811) (lf 8855446073854818779212) (lf 843811) (lf 843811)) (node (lf 2056431) (lf 1044943978019749958) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 1117004870861127756) (lf 882796792604295206) (lf 1269787)) (node (lf 15369609413) (lf 1135030261869674592) (lf 15369609413) (lf 15369609413)) (node (lf 1117024664621465828) (lf 12818137100) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473689) (lf 1098953083653816328) (lf 3473689) (lf 3473689))) (node (node (lf 1482885) (lf 8043591143241168617488) (lf 9002902918560800620594) (lf 1482885)) (node (lf 13960323268) (lf 1008905279020531764) (lf 13960323268) (lf 13960323268)) (node (lf 16577896691) (lf 1099000914557960212) (lf 16577896691) (lf 16577896691)) (node (lf 3260747) (lf 7453376393276635529224) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138823) (lf 3178845) (lf 9003056017858387312648) (lf 1138823)) (node (lf 162734700544008) (lf 918813493921644560) (lf 7453367412465659838520) (lf 162734700544008)) (node (lf 132506252353743) (lf 9298239976024551850036) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104933028083) (lf 122606687453222) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887797105876965343236) (lf 107212853870608) (lf 1098989367538040844) (lf 9887797105876965343236)) (node (lf 16443187381) (lf 7527109335172172431384) (lf 9002920942854914785348) (lf 16443187381)) (node (lf 104576584825608357357895706) (lf 8855419045659984740416) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 122607895412792) (lf 16846315739) (lf 16846315739))) (node (node (lf 99516339658901) (lf 981891933230809140) (lf 882786898073387028) (lf 99516339658901)) (node (lf 35738222026805) (lf 1116992773615976502) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852630117) (lf 122606687084582) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 115462680338514) (lf 8657838145) (lf 8657838145))) (node (node (lf 10738704532) (lf 1117024662070427760) (lf 13959135274) (lf 10738704532)) (node (lf 40136939708425) (lf 864786790799114286) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788191944845590604) (lf 6376095756) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162419) (lf 828737101985300488) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221568645) (lf 3260771) (lf 891803990382395404) (lf 13221568645)) (node (lf 16174817455) (lf 9150593946049359642640) (lf 114361558204472) (lf 16174817455)) (node (lf 12470512453668972421186) (lf 1080963973643829302) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147507) (lf 122609640030250) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892706439) (lf 1116999919636250640) (lf 7231871355800711905300) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 1080947480969412632) (lf 1098992671576195142) (lf 9076653869361651826838)) (node (lf 1567320846489067610) (lf 963883575726948424) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329235005) (lf 127558314950716) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268893319) (lf 1116999922186387510) (lf 9002956945263654748180) (lf 10268893319)) (node (lf 1581121) (lf 1116998271174115392) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 860288693024784392) (lf 6912794663) (lf 6912794663)) (node (lf 3252619) (lf 1098993770618060882) (lf 3252619) (lf 3252619))) (node (node (lf 1269903) (lf 9297843639466133225488) (lf 13959528490) (lf 1269903)) (node (lf 120410416455883) (lf 9150503890549486485550) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 1004400583371014164) (lf 16040911055) (lf 16040911055)) (node (lf 3326269) (lf 9002812823478508863496) (lf 3326269) (lf 3326269)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 97863783038988) (lf 13355901063)) (node (lf 92487031319405306755432466) (lf 6641611576436974796824) (lf 1098986069003108412) (lf 92487031319405306755432466)) (node (lf 2007189) (lf 7527136375461634375738) (lf 2007189) (lf 2007189)) (node (lf 70926621024313) (lf 1004410480989077554) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1204243) (lf 1135014318682636312) (lf 7231925398996240449556) (lf 1204243)) (node (lf 3825639449) (lf 9298122867041077215256) (lf 127557308317788) (lf 3825639449)) (node (lf 1585320401457348640) (lf 1135043453861691464) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1056831) (lf 1044957722250641476) (lf 1056831) (lf 1056831))) (node (node (lf 10330428900450345582600) (lf 112163272884296) (lf 936849888703348774) (lf 10330428900450345582600)) (node (lf 680003) (lf 1135019266753396812) (lf 680003) (lf 680003)) (node (lf 66528037642341) (lf 122604674056200) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440913) (lf 134155384815724) (lf 3440913) (lf 3440913))) (node (node (lf 10805813393) (lf 7527055287578597376016) (lf 97863783120946) (lf 10805813393)) (node (lf 59929625469003) (lf 837768491569725492) (lf 59929625469003) (lf 59929625469003)) (node (lf 1153054011731804368) (lf 122609506353172) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3211591) (lf 74772965195784) (lf 3211591) (lf 3211591)))) (node (node (node (lf 684626317392527492) (lf 3506553) (lf 127550328635404) (lf 684626317392527492)) (node (lf 64325524299827) (lf 7600869289869380583448) (lf 127550328897596) (lf 64325524299827)) (node (lf 16711950551) (lf 1116998268757803072) (lf 16711950551) (lf 16711950551)) (node (lf 16712114361) (lf 1099000916571226162) (lf 16712114361) (lf 16712114361))) (node (node (lf 14161240211) (lf 138551552606332) (lf 828743702544842772) (lf 14161240211)) (node (lf 136902151184537) (lf 1080959578550435886) (lf 136902151184537) (lf 136902151184537)) (node (lf 106994141370981130044981282) (lf 9298239989218691383372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 122608834936902) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 1008919579315667022) (lf 945870282097836070) (lf 6107389979)) (node (lf 47834058006599) (lf 6715425586424339398702) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355549880548) (lf 105015708942348) (lf 136355549880548) (lf 136355549880548)) (node (lf 3490079) (lf 7231790284410349322248) (lf 3490079) (lf 3490079))) (node (node (lf 3691372583) (lf 9297969740255699828752) (lf 8560235103986494619698) (lf 3691372583)) (node (lf 61028197523471) (lf 8043699249423435006004) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880275) (lf 1004400584578973734) (lf 16577880275) (lf 16577880275)) (node (lf 3440975) (lf 891787500258377736) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597579) (lf 3342685) (lf 801722100888010764) (lf 1597579)) (node (lf 10994736881380117200906) (lf 1080943082922901520) (lf 882806689282687032) (lf 10994736881380117200906)) (node (lf 123709085556881) (lf 7527109351664846848054) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662517) (lf 105015306240042) (lf 16443662517) (lf 16443662517))) (node (node (lf 1171471) (lf 878300893047848976) (lf 13959528460) (lf 1171471)) (node (lf 31339772796967) (lf 9297996766251510611992) (lf 1098992671441977412) (lf 31339772796967)) (node (lf 138003407790235) (lf 9150593972437638709312) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 107764957872188) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147957909) (lf 1116991671687995444) (lf 8560181044298291658772) (lf 12147957909)) (node (lf 1423172670715281460) (lf 918836589034569786) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 15638241477) (lf 122609103093823) (lf 15638241477) (lf 15638241477)) (node (lf 17249050817) (lf 14966980700) (lf 17249050817) (lf 17249050817))) (node (node (lf 516129) (lf 6420151563962208682000) (lf 909834881834975274) (lf 516129)) (node (lf 1477220814650114056) (lf 9150449847353957941294) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584211047) (lf 12818677772) (lf 7584211047) (lf 7584211047)) (node (lf 3326259) (lf 909801896485928968) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1044926379994693644) (lf 1006706695)) (node (lf 1974417) (lf 810733705034629144) (lf 1044936275599786040) (lf 1974417)) (node (lf 14698602707) (lf 8855355989767643299894) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 127558314950698) (lf 7986667575) (lf 7986667575))) (node (node (lf 9346855575561) (lf 878300893584719896) (lf 801722100888190996) (lf 9346855575561)) (node (lf 3825655861) (lf 7896125281440327368728) (lf 1098987168514932806) (lf 3825655861)) (node (lf 1826911) (lf 1135020364117164104) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658288700) (lf 134148203995196) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159239) (lf 1116999922454822970) (lf 9003056024455457079316) (lf 12282159239)) (node (lf 11806208975238779568160) (lf 117658213859400) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257831) (lf 122604673794056) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 127550328922204) (lf 3318163) (lf 3318163))) (node (node (lf 1564823) (lf 837755302262030352) (lf 1099005860212703274) (lf 1564823)) (node (lf 120410282221707) (lf 8265123225404600696878) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974385) (lf 105013293056020) (lf 1974385) (lf 1974385)) (node (lf 3440961) (lf 7453313342881852227592) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1140924423) (lf 3506547) (lf 891813885987192844) (lf 1140924423)) (node (lf 102816485367955) (lf 7527055291976643887128) (lf 1044946171204288572) (lf 102816485367955)) (node (lf 65426781003847) (lf 1008908577555415098) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872496543863466164280) (lf 1004413779524010034) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3422740499) (lf 107214598799414) (lf 801722103706828820) (lf 3422740499)) (node (lf 8120705081) (lf 9298167903037351002136) (lf 1099005866386817128) (lf 8120705081)) (node (lf 17248821457) (lf 9298086866831360507980) (lf 17248821457) (lf 17248821457)) (node (lf 909407) (lf 1098986074036666436) (lf 909407) (lf 909407))) (node (node (lf 10805780629) (lf 123158389325896) (lf 828753598149492774) (lf 10805780629)) (node (lf 1728707) (lf 1135020366265024590) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 122604674187272) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490067) (lf 74770817318920) (lf 3490067) (lf 3490067))) (node (node (lf 12953329817) (lf 9150368766067990708240) (lf 882803389674061874) (lf 12953329817)) (node (lf 51132458639373) (lf 7527136372163099492404) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679251) (lf 81370236551188) (lf 7852679251) (lf 7852679251)) (node (lf 3342663) (lf 7305793433487435923464) (lf 3342663) (lf 3342663)))) (node (node (node (lf 83572548509828) (lf 3375485) (lf 909834881834975244) (lf 83572548509828)) (node (lf 64325255864341) (lf 9150395792063801491480) (lf 1099005860212703292) (lf 64325255864341)) (node (lf 1843353) (lf 8043699256020504772672) (lf 1843353) (lf 1843353)) (node (lf 16712016057) (lf 1004410481391730744) (lf 16712016057) (lf 16712016057))) (node (node (lf 29138736029715) (lf 107214061240366) (lf 909808493555843092) (lf 29138736029715)) (node (lf 1116998273120780440) (lf 864790094971142196) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1876163) (lf 9298140911126400680014) (lf 1876163) (lf 1876163)) (node (lf 1827007) (lf 122609506795594) (lf 1827007) (lf 1827007))) (node (node (lf 14698127515) (lf 981902379597906006) (lf 945847188461338662) (lf 14698127515)) (node (lf 98531217821735768226848834) (lf 8855247898978539700270) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960523) (lf 107764957872140) (lf 7449960523) (lf 7449960523)) (node (lf 3506473) (lf 8559955857719852957704) (lf 3506473) (lf 3506473))) (node (node (lf 127005875364007) (lf 8855256889685120040976) (lf 1098976173398655026) (lf 127005875364007)) (node (lf 131405666967755) (lf 9298077846437966217268) (lf 131405666967755) (lf 131405666967755)) (node (lf 16309182643) (lf 122606687060006) (lf 16309182643) (lf 16309182643)) (node (lf 3162451) (lf 909801898767892488) (lf 3162451) (lf 3162451)))))))
set_option maxRecDepth 524288 in
private def p35264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20b440647a590e61e92a14c17d0319509e1018205284b003ca11c4f903e55086308941f86d650763e88868a837036c61754198ece21a2a0bc051016a081aa0ac5470a7e1a02a09c0590a920e4a05ac0b50162008a1b5c35106d55046282801b040d503e199864702720ad2a04c4c10e2e136297ac18525e94f8ea0482dd27c5503616e82c51481502e34986c6a8132a841658c22a80f061c05581c4a7eb074c9fa540583ba05b226ec4c109b9500e29f8572a80316b42d5850ca7ff0ccc09c82b0a7fb209c438c87310e14fee17182cd05be2a122b7c53f0add425e1e983e1212d30be1a8803102124eec1b54a8f985e2a3a9fccab927ef019c51053f589821c5c26c937d06890c4e1988312a7e706ac0da816c8f171ee43c54c2f85ba0b2c61753f1836607040b64a8f951e0b1455653efa7ce07540da8190a7db005400d8074a7d7013410453e98a8e150c380425583da09529f3c1d502d94f9634a8312a6e31c6c9b8434d8e3e0d329f1ca87058a2a829f0c03302c601ea9efc2b7027204fc03d53dd8a7e08129edc32f03be0d3298ec0a50656168c38993850b921e3698e878ca7b30294114431586620c529ebc3310d2a0c529eac17d0325024e042857d01264f3e9e79094a7a716e42da850ca12b07ac042821e90a330546068851183141fe83f909521060f4c8535095a0fe42541e89086a7a30e6c28a836aa12b0f5c83f509187960f341ff83eea0ff425484883dd20fd4f3e98d874a85830b049e793d1179a0b845e953d1858e0b3c5f453cf858229fc53682c914e14f3601c812699db33b467b84ad19dd4c4e1aa858326264f129e5c3d907aa4a8a9e4c02f06d94f1e19885f10bea0c429e2c1eb0116087a1b6c51906d91cc61f085190afa0d440f58085005e1cc23e8c8210fa14f0e293803b03e54f0629286328ecf20843b353bf8ba2173438053bd86a20f7c99d936b27771f4c3b4c7b90ed14ee61ee83df1ed94ede28085030d414ed627d84fd0d414c0e2a49302a7670cbc39581e506994ec638f86c890a31c1c342858f095e1b042e38881110621429d7c70b0685136e260871309b54eb614c93a2a6b7145c9ad53ab8f2e1d829d4c68f0e321c0233dc35b099e13341c9466b8cd619ec38053a7811608723cbc87b0f2d4e9614a93a3807207ca9d0c1dd273f02bc06a539da73a4a7428d92e0a73b145c28c929ea73703e422342a186560a823a4c02b06d201bc3a487caa73300ac0139080a6f30c9c9bc539780560da29cac3270e264dec9c293938f764e46443878ca71f06c40e180d4a6ef18ec9bb53898e2613042d083fb0b924b2698e87f48d1f1a44347850ca51f4b2494e9389251d4b2696483d507a6427a964d2c907c2423a9c6c32f06994e2e34986c8a7130f6c1e99080a70f168c2e453858b4607dc114440b899e02e420553839fc6401c1f08f66a7034e0494e83df213d4e061ee83e321014a6684d92d907c24a629bfc4c103a64de426d937d8f8620ae416882aa6f70cac162937983a60d1a9bbc32b03ee168c11481a505454dd6346817706114dce198869d26e316ac380536f89960cc434f8700a6db188c36341978bfe03e41334195832a06ac0cb535789ee4d5c2cb536b84f24da606d810aa6cf0b741658c2490fb14dc02383848e9321f43a453658f920daa9b1c6950e014d8638d86c2a6bf201c443876aa6bb1acc1f1859686cb0d441b2535b8d6a165a9acc4f726af210c43d8830a6ab1acc30953538af6164a9a8c35106d94d3e2be8592a69b1ad4273534b828a04229a4c369268f165c9a2c7cd108b21b4422533d8d6a184a3c1d33d0f054d0e42185928e771cec43386128e63087c3c187310f920db29a0c64d02820ad299fc0d100f11fae3f5933d90f61f2299dc51b00620db299cc5fd0d3e09a299bc0dd02154cd61ab85df01ba10f23b2c84d0ec919be3f5887b0e951996332866f0e014cce1f1809ca66304bc31c8155265f198403fc771105a21da03ec07f001e01f22ccc6690cf21c022cac53f0556015410444e78b32139c2ca532d8af60f5c2cb532ba2160a5c87353298d3a0c42993c0ed01d60712992c79710f6218a205c5bb08151b3626785bb081d1b2e36586e30d994c8e09c82e702d94c86267840a8fbb20843ee530da61a1e0a98fc6e10b92221498ec887109d4c5e43d87ea8fab1cc43ea4005800a000c13b9316a63721ec3c153198d72165a401c73b100520fe29783828e671ccc41f5317860a178412b479b8e761e6a3ebc7330fad4c563f6886d10014c4e1d9873f0f114c462cb930f8fd64c3643d88428fe31c1c2e447998ba615c239fc73f0fe11cde422873710ca184a3c2c79910da1e12985c0c9261320a43acc8570eb104de09f813d004504d609b813500454c1e349817f09494c1605280c6a607016410447458996104c1db840a868b0c9c1a247438b461c4c26180a503a2136c41188290e8a1d0c408875910aa125c06283db0b8d4c06077826685870b4416c82bf185d0b0698082c105b60b0c54242c1a60230bc1608aaca6030b5415e82d3151d4bfe0d681b503254bf637486e706b60d7420752fba5f64bf48e2827724714bf613e826f23e94bee8e8920b04e649b297cc1af036e064a97bd2f720f20f7c93c52f787c20f7483a52f58dd61b8c18a52f385a60b5446a436786a20d9a978c1d30685) (ReplayFast.packedGroup 6 0x4f52a76c02f01354dc638a8b0703b627d49b8834529d74f5418c8bdaa9d312b49e5d3cb0325539e38e938aa9cb1a5436454e38d2a4ec29c0c0a52701538641387e30741537e41488550eb2208c9c880a50b464e1c4418211018d537639384e28d830d1436094db90c21ef2a6cc7e51051535e41d94d5901211a2a69c41917e651d460154bd80d2031a9b8c7c110aa1f0c3fd875b082252f49b854d1a8d6171aa67c1d100d2533626e943502a9532e38e9496a8df01a4a3754c9837a05b2a63c68d074e125aa62d46902a9530e09b82b6a98302a41fd44a98d3e12a2a5fc139056952162d09484a97b10445f98c030b4252ee05383fb07321722a5cd4730b8d52de0358bf2a96b104c5f98c0300d64db2a59c217043607d415d82dd058a29fc5e994b182720adaa57c04d040d52b61db84a2a95714fc10354a982d601f2a53c12f02a952960ed84e2a94716841fc54a180d6031aa4fc549072152760db80d4a9371a1424b549988fe29faa4bc1e3083e138aa4ac34529271f0ca48c82b09b9523e0ea8119031d1b4e1dd80908b970edc20545c58b961b4c2e2548d8e2a0d12a30c41528c22fcaa45c75b0f85522623c8c06a90f00d40f95485814e0fe2a41c0a7290351b4063547f8eb2031aa3ec45307dd51ee28e8572a8f321542e45477882210746018c15014e51d62d0837707f551ce3e2885aa8e300d49e8546f819251b63ac882909b951aea2d84dca8d31dc43e1546786ee0e82a32d3c900f1518e2118419182a5186601945f8ac616842e4545d89b2516e4158858a8b301ac117823d1702305405287070ac64e1c9d380c6a8af08ec03e545581a201f2a29c23f046230545c094518ac64e1aa27c5a90451513629f93eaa897031c9d385c8a893200c3e754478d0a1252a22c155025e301aa21c10b0012026aa20c4d90d822184412543fa8724c240635365825e4d92a03c7d10ee94f7e3c58776a7b300e49e8c52103e54f2e0bf8c0ca793012402581c4a77b1cf43ba530ba61650e29d7c1a910b94e9e3ae885aa72f16bc2065381845e2e029bfc51b28414dee42684f6a6ef16bc2eb537198064db605380c6a6d703e42ff8268a6cb1db40aa535d8a364d92848c35d21214d261a893488e8712ac3a1535586664f7a3a4c3510e914cce1669376a62700b499953058a2e4d52978c51726b94a66193937e951f4e0494c488f8996501a446c3db2795222e1f093c8911300ac9e848878d224dc2442c08b2625220e19693d891034fec547487b864e4eba1b6c35106d921ce1a8939690db00c49de48678b064e9a41fc353107d215e38b937a905b00c49b548218e324db2128c1ed04a10d1e1938346844f0cb4113421f83d6087a10ec1eb043920560e7930486ff0d4c1bf438586a60e12151c32b054508a6196822887670d541d9425783da095a129c1ed04a51f1e19392f086870c9c1a14341864e0d0219fc327067d0da61a8836888770d5c21d438186a60e021c1c35307050e1e1a98386886f0d5c21b443986ae10e224bc4c3092d0fe626383f88927130c249475f8f8e1d7a3e2c7c70f891ea63e387a88f2b1f1c3ca47818f8e1e023b9c7c70ee51d763e3875c835320b40d440e9905a03a23fdc82d0ff51f9e41688148eb720b43ad47b9905a1f9a3b8c82d0ee100363dc800c8f6f1ee43db47538f721d4a3cfc7b90f3d1cf6410873c903b208440e475190421d42402c8211009215642b88548ff3215c3fc47e590ae1f923bec8570ef920de4398836901321cc40447e390e61f8a430c8831101204e44188128f5b220c3d64839910e20e23a0c8870e8120464438810900f221c40347f5910e1fd23d5c8870f551e8e44387a2909b2134433481b909a206a3d9c84d0f65206643688188fdb21b43f6474d90da1d323bcc87b0ef11cbe43d872e8fff21ec3ff46e191161b8242fc88f0dc1217644686e0907722243704839910a1b822f6c8610bd920de42e85ec906b217c2f644f7906e13da419c83509ed20c641984f68ef320c427b4777907613da3bac83909ed06a63bb81a88ebf1de40d447418eea06a2074c75f01d100363a0800c8e7b1cf400647398e72003239ac73500191cbe397800ca87b0ff41f7430986520c22185c329061512662618498892b130c24a4463898a118a233c4c508cd1196262846488d3131423443fb898e0fea1d8c35507610ed61aa83b4875f0d541d7443d86ae10f226cc4c109b1135626084d489af130426b540983a650221a6c32f06994f9619893e4a8770bc49ed543983a2136a9bcc71726f14f162c193c4a73717fc9cd533b86a24cea9bac32926e921f61a9887ca6530cc4994422d866a08b2207c4cf081d0dce1ac83728943132c25043cd86ba0f321e3c35d078d0f161ae83c48813133c2044407899e101a206c4cf08190ace19982b2856f0ccc15b42b986660ae2188c33106210c3e198830e888f0d7c223439186b60e42237c4cd08dd0ac619982b0856b0ccc15a439386b60e4a1c7c35b071d0e2e1ad838a871b0d6c1c643c986ba0f221e5c35d07951d162d787448953132c25444a589961292251c4cb0945129e26584a689c71324271541386b6504aa07c2ef281d4eb629293aca6830ccc9a054378c9a301aa1ac8270edb21cc3b6543380620daaa18c10b285f4eec1b5542d81ba30baa15c5030c651dee439877a901b)) (q (ReplayFast.packedGroup 6 0x18e423347af8f4a1eba370c8550dc1548609b802304b60ad2a8ac2cf2a29547e167812d0c760a8aa8ec14108dd546e2568a54a7031a149c05519839a0552a8bc6390cb9545609694fea52341fc446929107c24b32079c0f701e60712a88c56307415406092818ca9ff1c3ca66c1cd299953f6178816ca9ef072c18e870b05a60d0aa75c33102fa0712a74c17d062950de0349436a9bb16ec05c840ca9ab507430546d381661b4a60ac13318294dc60be93e48aef146c1b287cf0f9a2134422860b09e2176c2ee859710724dc22bac57509f215daa69c3cd07d90446088811d004552de0e89480a96b01a40aa54b38b420fe43fcc7f9105152660fa824505715226158864904d151f61239374a88304cca20547781de098aa20c4c5065218fc12382a127c31ea442f538b888e116a9c0c70928814a661af835d094530660d280c6982b18fc1504c118032049a603c3b7180d1fdea6a87f6981b1d7c3fe4c078dc61b9c601c4a7036e4c825fec2130b912fce3b3878897d307d410c4bdb812e2e063a987d2960f12b4a044a7f809e4f824fac70b123b53141a3485180664f2401147bd8eda0c2e3df834682f30794a3b413b86162c1c0eb813b047608c411f8be9170230540bc86d71822074c3de9381032a24745fe4179861608fc60a82311702168c11d8be9160e075c60c817917fa4b24a75885082f32f6c60889f5061608fc60a823b17d22c1c0bc81950396058c53f4bdb861608fc60a8231170208ec5f48b0703ae074ca7487bc93eb0c2c58381d702764be406a492183c6247e38e84e28f7b1c5c26c882910aa4e1c2b18bf28817027c3a0430b93ea51f45f481cf160e04ec18586d718221c5c48f8bfd08163054119938b170213644148759296e2052205c13b160e0c2c48f8bfd28fa2fa436b8c110e2e0654490929908161ef2490c13b0dae30445f49381095606cc0ea8c0d14fe0c0498382dd08a2418c1ef9218881704ec4fa8b070616247c5fe947d17d21b5c60887172532102c16e8c0d14fe1d0e0bf948e881750e441188110d1a05dca638743092e300c2058b80923f065448ec6cb08b20fba409c81310490c2e1858c188f7b0b745ed8a7f0d7b05f4a47430b86163054583813b0d7a3044360c1db29b91af61858c1504662e04a3e8be90e1627d40e78b07292a0c645ed817d0326075453f806705ba2054a459378861751f45f489f5039e2c1c2df94ff1822076c0bc8bfd0d824f545ed417983b61c2c09d8921123e24740ca819327aa05bc0bf817902f62f6c60683190d0e0d1483887bb0f7a1f043d5886110aa4dd41858123180e1154226808500461af42e3924f24ca00f428d85e10b3a167c01780e7277951f65839501047a08bc58381d9027653f460894778e56138aa31c1c928c3019c06354538e3a1b229e5c71b0d914e26a3e86ca980f499c35983ef08b249b236bc71d2949102e1d2840a82771b5c11f813a97a714842b9413b8dae305409d8bf327122fa438a8bd327961fd4427946297a730549c48be90e2a0c9c36b813b0832300c2d08bf304622e04054856328c6214c42c884f10b61dec3fd93910f8a534c1149385068e301c1068bd30c9a52ca9e5d38917d2072c53f819d182a1b5c09d94d3291104ee60886d70276074c11d8be8827704ec5fe8c1518221c4c36b8b0703ae4e0426c882910aa4f2c36b544582f205ec01153cba8a62fca9c4c23b0dad4e0625593ca8277304460a9381033a067c0e981cd17d229fc36b8415180616845f98713046a2e042b194612712213c1bb9391180e4e14114813b17a607d41759514a7034e046085437825a05529c0cc150dae1c4ca3594608daf27d458394370dae107420b8bfd17e6300c053823d04662fa45c0806b102a1d543fa94f6a59305fc0c946d7a86e27d436b81c929311b5e60a89f525921c545f49381286e4b2460a871517d24ecc15d86d713ea08bc5c08bf300d6031c3ab87550eda4e449c28bd305d611c4a228a7ea6cb019c9b252c9a5922ff460a8b07286e076ca3b8b81045e2fa45f98563296a5406a828c18a96b163c2e2885b0f8a53aca465477982a168c4fa80a528b22fca9b8c84f0b8d4b26a1b8c1525922c1c2088707296a3062964cc15286e104460185a117e627d49b881c914fe11e42b18c070b924b24a3b5371a6e23052a2cc56300d6512a9b8d43717e6104458389f5296a30649b8945917d152d60ed819302f605fc38e86cb0d921a441e69510a86f54044fa8c1103a208f41198be917021c5c052943717fa4e2c26c88290eb252dc063543793ea54041198b81014a08f45f48c1103a2104ca5a8bf318061d5c3aa875900d616a43bd93910fea1f0444183fb26f2215c107837717a650dca5955158c9a0adaa89c179022a0642a88c19508b20fb2a87d3ad03295436a498346aa171b9437686c8aa13165ca83c75310955406a808c19160e54160ca9503a75a1b2aa80cc1129ff305438989f503a22c1ca7e822f17d20654a4a831917b605f49ea830f03aa03bc18a8a7f26720b7460684ad253153f660a89f51702090c38981d103b253a4a6f9438a9f71c74a7254f988fe01f2a7bc1db0b5253d41fc8c0d074a05fc251844d03211b0638a858f0d0e0c6436084af27954e2e25884ab1832303438d938aa9eb0e9ca79c5a907f153c62fc8700844f16a411354ef83b2) (q (ReplayFast.packedGroup 6 0x193ca13957b0f924c6c3ce82131cea3574690955d1a791e7658583350666081427c957b049a0f3c1b487c926361e743eb8831274a392473c955d1d2920c66f48dbf2aba36d23ebcd67274a35da3cec1eb16160cd41998203007a55ec12683cf06d21f4c3a983510f3a036c00680851aee0cd4199942704da0cbc3eb82fe8f3b557c6b94783860a38a2126cb0b2ad255b45858783049a562caa2820b06660cd41018205284e55ec01e801709f21404294826d0f3a350469b8d331a8a4e94ac68d251ac200c406d8db10faf0514617479d866a0ccc10285010406005ca13826d0a5213e401e957b0f060934ac5820b0fae3b0c73e8e551c520d4c1cc93a52b1a07b46e28edf1d3e036c2f083051cca095c76395790f391f5e19a8333040a140410180170a52140c00c803d2af6509c3c1824d2b1655141058d45005639743eb883f1b6237242f58dcf1d0220c47464dcf866a0ccc10285010406005c2948503003200f4105958d1df23cdc418c8310de606e41c1838507e211741e48ed49b9307b41a88335066608142808203002e509c1368529007a082c1b587c90faa1e5c3bc8dc92b1a37b47228ebd01b655526e4ce811c460e0c2c183f107923a126d8c83f04da0ccc19785e11b620bfc32794209b63180c14d483f83da0d4414a93ad1d02388c74c8e790bc20c147328e8507920fc441f88318faa1f6e3e4836a8faf07b410595451a8a0d4419a8333040a140410180170a5200f40df81b10fb63a04711816d275a3a6473c85e1060a399474283c907e220fc3eb88310afa3a523edc145041655146a283350666509c136820509f2080c00b803d274a56343ed941b1b911f6e0f683510a0214a4abf8db11b7e37b418285e11cca373c1e483f11bba20fc35b873b0fb539962c193df27893976015820b2a8a09346a28351066a0ccc10285010406005c2948503003200f4abd958b0de606e472c8e1f03d60dac3e487d507060e141f8845d079239742c1808b0ef21cbc21a8e651dab129c2234783849a562caa2820b1e1255ec3c182131a6539d615d81bf03620ccc197865527f63b5473a47839a8a084c6978d21005e357469e83e12aba1e0c1b44f09849a55141098d409dab0a640b64d45872a0e6c6a2424d9e96562c76a8e3d04163bbcaa28d59072e010c0158333066a080c102957b002e14042948e6d049a3c241e483f107061f543e483691e7b0f7479e558bab163b5428c8f4aab1b0ccc19a8297284d2a0e54982c51505562e28885151db1562609795172b0f01fc0a855858bc21adc30955838dd61be4ac0c62b0d0155fe0a2941aaafb141c319555186660cbcaa855798fba55e41e4557b86620ccc19a8203003209ac2818204aaf30fc41c14c1f810a025a126c57d06a207b4198833307a6022c1b487c90ef21cbc127824d183d55b6585956d066a0ccc27c8204aaef15f43bc5575aad22c2aab9c583076555c628083c8a923547ca4887a6aadb2c2cab68372aadf131c05481a8aadb0ccc19a800f040555ae37981b908921292105c333066a152402c820aaad30ccc19a93dc86ff14bc1bf5567809e0e42ab2c08b0b060ed2ab0c087013538660b282fe9c2b0cc41998dfd81f217fc1354df9806e0dca6fac0010006087c3c282569be3213c2e44c598f2a217a5e5c10928321842585cc5917961bcc19886eb036206e470a8dfd031a37c4ab08b0b1bf20a5c1448e190d8a37d435a9563860a2c9aab0cdfd1c2a2f2c37983310dd60cbc58d83051bea0a4470c86c50d6a2ce2585c2c51bfa2f2c37983310dd60ccc5858305063237d458c82910d8931665e586f306621bac199832f05320a541478e191bf237d46fe8e150d8a37c435a830518420b1462c555f810a026aaaec3052ab315f484a5555860a095aaa7caff15fa0c645844e11873214bc700c043070936ae2f580e7087529e653c84ad150134ae4268610979734ac19883332a8e37d46d5954f179637f41828df09b57551c6fa93c31c0255646958333065e38647088dab2aaa00c4aae8bcd0bc209543ce87970ece218c0848611028a0b8417c8df8aabb551c13c8df49c2338641988333065e51dc01c8e111bea07cc13985211bf25546aa882faaab34f0c70085191c29555e2f08610aaab0cc419980d701b6098c6fa5553866a0cbc06885d3048534aeaaa9553037e06c41979559275a14946d581f3006a34ac33b95571bf15566aaa8333065e5564aadc48105f15566aa98e111b5655540df86eb03621be41978df90d0214840f980351a56555e0b6814b058a29c2aaad55306660cbc09d82fb059a37e2708ce1906660cbc01c81f30a423844aa8813b05f619546fc55518dd60ccc37c832f2aa21a02aa9d5471bea0ccc197954f1c3209e41398dab1bf255460b282f8aa9f551c6fa8333065e4eb46d582711bf2553633b82faaa9700d4aa4c52503e5551e198833304ca098c27e801303e5551619983352a87013410155418b46171a9cbc41b272d21ee18e887aaa7f0ca4343883897af54fc5ee831917ad54fe18d831d18a954f63e2885ea9e317f4a78553b8e4e078c21184e2aa7318e432c54f3815253caa9bc1d7032554d60e6953382a21db441384dcaa6302ac0568022aa5f01cc0388022a917522c1a3552d8c960ae2a95c709095a1362a94c7172a4f074426e55258c7e04cc1515523825e) (ReplayFast.packedGroup 6 0x292e75b8a4b08963cc2525c45308ae3d04ad88f0b091256bc0dd948f1dae00bc04383551496133426584cf1bce03744768b5b020a2d043b083770e5e3bc401e838c9d6f3adc7a055b587aa4d4275bcf532b623c2c04383d92b6a56ec6f3809b0e9e1d9475b55bbab6a56c478583d91ea6021c22a8ed70a365694adbc7d30ea6026aadac02d005e56d46f34eb7805a04341408eb6ab6356c479895bb2b6e56f62268de6ab77133426584cf078e0f1400e95b98a0e111aadbc3cf1b3a00b471f8085099a132c1ae95b11e624e6c73780db01361d3c3b281049d033a043e955b19b3a56bcad88de71e9a3d04ad08e3f0de21ba40d981bb023e046475b83150d722c9c5848305062e39bc59c947705d64e32adac4551dad56ce2fa8268ab633d3407e845f1dae114c7a986f10dd206cc0dd8f41031e1b0c1f186b316ae0f94790445f805a03741ab959b11150fce230845f07ea0fcc9d755af9e82568426484cb149a06cc0dd8192ab5b1334265957eab57133426584cf07160e3428095a9802e0f32ad3c525274956961ef9350ab470424a0cd4190c25568637886e90d91567e35b8eb6844f02a41134ce1899a132c67084ad19d1567637886e916c718c43634b61ab261362525cb6314963d040dd948f16c21ba437884cd0d922d925b0c4cd099612b45b04b6396c6292aacdd3bb02092d8e26484cd0376523c5b155998df61ba42eb55978e2e54360e9950cab2b1c542d081cf28f351e41a35593a8b6172239ac74d0e69564638a8340949713340d981bb0326292aa3cd4790f81563e07793ccab1b1f4cac5c769105955fe1af939aaaf308ec18055759b0e504c6b6556d809e0e32ab4c69f03120c52aaac57b183b146460e551b883a1b02a4fc059293d2936526951b149d4d8e38d9362aa8b036c2f0827902124eae9d58256a93b06aca4e53fb8cfe15ca2bbc08707b215da3c2c2570f0a55629cac4f108794cf62f385eb06114c460858f378eca1d3a784c5df01ba4bc44218849108e1ffc3b3881d109a10ec082812f0a2e177c06e86b3260a041425e860b04fe53fa77cc6f50bad3bbe34984a09dab021c1ed80969d7b021c2bd8ebc9d8f14bc1cc804307050ece2bd83b29b630a046d84ec3854a082275ec3db07653a6615282669d031da40844e7587c20da2738c62f0d8939a604783149ccb1934a8e4e5d89f613e41fe838f1c9f005c1e44e41810e15ec1ed9311076538e60c2830e9c6737a432e4e1f81ce17ac21e4df5aade21726f6c00904ad37a63e288788f3f2134423477784ae1e7c3bb4ddd83960d1a6e7c8790f8a0d1a6e4c711068d36fe1ee836c9b6b122421e4d9181b600c408493ab04a9359e0b1807c9a671cbc3b0460d90c61832689d5471a26367c6a98d331c2a35fc6b3826d1b2200c46bd8db1961621a43b393369a83052c6a04c5f86620ccc62f4d858512551a6a9c33106660a3ca3b4d41873630ba699cd130a3635fa689c3310666369462fc5f50522099262ec50309fa15ca60ed351268a164a5c8c333065e05ac33f82fe9617177c99e483f847e15c2418c6550c211f2e2be92f08aef12241da424d810e0eca125c57d1c79082eaba8b0b0496082c6cd9545004e3562105cb0b2a8a092c2bb8527041600a40138d67274a084c6bb420b849615dc2938361049a00945858d21005a3494abd81f304164eb4699826d0afa35842f08d3d060a37d2126c24b1616551412645778aee00ac0138d7e8aef35040178d20849b367c0138d5c849715dc3e5820b9c520cc419a8b0b06660814712957b1c3e07b41058e2f06a655d471e85292a8a09341e786f30dd606c40dc8e410a2220c41f28e390d92064c71986b90af62c9c58c824b26ad20c637e86eb066a0cbc9c785d704851f2e585957b2a8a082c41887cb107e39641cc8d32907f2c2caa2883f060a0cd41999427049a0f3c10581b1037254045c88ef30f3a36125c8c6f306621bac1cc8d5d1aa61b2435c8b26907f55d4585820b1d6a34f41cc8ea4906307ac5858335066608142948203007a55ecaba824d079e082c37e86eb0f9620c42df823f0bae10742098d1317220c1475c8ea51af614442be8353010a164c41f884297230cc41998335065e280c62a8c1d1722317c62e85a911064e4c42b4d138de61bac0d881b91b6120c6585957b2a8a093437986eb036206e419a832f048602f49c78415083e20c46898db19c9e39c436481931cd2351635c8b489a2707ac19a8b0b066608142948203007a09341e7820b060a3ae47528d7b0a2215f41a98085183e1d2c41fc72f049e1de2418c33106660cd41978c55183a2e4462f8c6118ba1f5e05493948f9755d46cd8b0b2af655d4736824d079e3d2c75a879daaba1cce3c487512abd15deaba824d079e2c2c10583612a8a15dc7778d59072e562c439957b0f9238f47368f4b1d6a366c98d955c8aef2c2caa2824d079e082c19a832f0a2a35141b487d30ea61ccc2df8243017a1f2c60f8d9f0b82170c6908213066a09341e783690fa61d4c19785bf048602f460f8d7b1b3e1e743278d771a262c2c12683cf064a56346d286b50aed1f2e28a83690fa61d4c04e8d6e8e672c2c28a824d079e082caa28d4506d21f3442287331a5e3904712821309ce388c35a958d1c891cce19a8b0b06660814294820b2a8a351428a824d079e0da43e587330ace)))) (q (q (ReplayFast.packedGroup 6 0x1134328868b08ae3b8a345c06308aa113432887390a221a2c2ec84571e7617ac3988e77060603bc14782688e73018c298852f08ae3cc2345c3510afa07ac34546518afa07ac288865106a2134c7788f2f0bbe1a2ea03888a8ca315f40f585111d9e34643288ed28b0311540318511089a115c2c08e2d1d9e34647698ee303d615f4328c35707c61acc2d2c5df26ad16063278511005e0f842d283690fa61f343a988450b0238ec72384cb099e4bc42bc83cd0102026a2d2c4c9099a0e541cd95ab090a058c6a3458187c200bc28884f38b4a0da2269c3510f964d14445429380c637ac14985150a261a2c76e429380c600cc6f5844d1e6a390c27985810996133c26983c50af21ce476e802f0fb607ac14944d39bd6194401784d28ca30f3c03180331bd613cc328836909a51ce67a28e430de21ba40d981bb275a4f0c7ab86c3051e0c5475d81931ce61ab618286b7164d1a2e22c8f568ca30f3c72185a58fa61d4caaf4581899a133c298852f06f915fe00e812685270d5c98d8779212a17ac2ef83031ce60a4c7ab44f3ab563bdc1ca84d388aa3b72246c3e51bad011602283951b99118e3e98753183d0fd60778126875b0e6c4394383860a1e121becef72826385a072c1d30e2e0d1c9be940881832e041b44095899213340b58484808b1334267839b071a013c694403380c613342678739006637846e98095008a3734a098b5b1b5e084469440459bde37846e38513005e56943e4931707b2021c0d981bb031e01141da85810afe13cc27883b106aa1334265839507ea03946608513005e56943e4837d01821cba072c42f08b503060988513005e56943e7881b109a345426684bf099637641af939b1b6e038c072863901810396233880f10121d7c41d84d3096901162958513005e56943e7884d0f921f541aa8d15099a12fc2658489091a37641af939b1b6e07b42f080e50ca2194c3bc857f075a217440685a508c6119c1ca80450705169626684cf16b114ae26684cf0a6214bc6d794131b9903962f080c18c1602fe35b8dc2812b37bc0318513089237642ef80bf1b9a14bc04a40bf899a133c1c58529012b002c2bd8dea80671154784873900c6113429583510a2a00bc1ef8033012a3c0c78985df26a21f2405f877903d638d205fc4cd099e14c42978e0728263b9204ac3df005e018c28a8351017e025444487d30ea6558205fc3df005e15dc3f59350812b11346a8816328aa3c62019c44d00663c0c2bd8f34806713c478487390a560f7c01780630a2a12fc9a887c90fa61ffc3a980331a3e3c4c3568d4907361a2c21e800901c2039456585a5012a030405f8096818330341fc409587be00bc06080949597132c2678cb88d170f7c017851526a21f243ea84cd099e1a2c7638ee528260844703468b8736347c1ef84bf0d1613241f68cae8d17169434583df005e14549a887cf109a13c4256860b0ca2194c41c885d10463b240ce84dc8d5b1ce40198f131e1214ac1ef802f00c614549a887cf109a13c426484cd02c61ab45ad8ee5072a0fb456584ad1d6e182a764c7fb07f12b2e2648cae8d5b058c02e83df005e14549a887cf103621343e987530f921ffc26484cb099e10dc21e800902621ab467e8acb039a053c3b5876d1972201c413839509ba1b4423440338e7215ec0198f568eeb133424246ad8992133402e81631d6e182c3568095096a1cfe05394b6806713c439c8f090a560f7c01780630a2a4d443e487ff091210f406b87cf109a06cc0dd873f0066058c3ba861104da3d323bac1630992133475b473f8e723c2429583df00c612242c184cb1a620e6c1f68cac8a57018c26484cd1d923b8c295864f0caa3c2c73f400b89120d542bb87ef0e7e200c3ba800b0879346626684cf0a6214bc353ce0328263b12295cee3089a3b3c03185130912177c1aa8d19097e3d4c21b843d001604c4ad885770fde1cfc42687750c1614ac296852f0d4e1ab4a6b55b18af63b727a9c7ff10c6182c35b8ea29e9b064c0934f41809a01ea798c4cd099e3874a098efc9e4303bc1344f099e0e1ce404380631e923c2422a8ed307aa144c9a887d30ea60fb426484cf1e3e109c05e80969e1705942424f09805e11547694ef1899a133c298852f1daf383ca098eec9c7f00f426684cf07191ce622b8de11ba61ce46f54e1f8912387a39cc08707b2018c28887391bb2113c6e38d9d805e56dc9a847398af60d542bb93170f92222c2298dc6852717d4077829304d1018e0318ed71b3a0d4439c888b1e991ce63e987531c7e1ce46ce80631dae39be017955e9bcf557c5c0836c9ab71964525c8711075018e229806291db177ca0c933680c7018c39ccd9d1e9a0f8c7a040639cde3b5c7a980631b3a11546f384491e623d0402e802d1c7e3d342be8f0880c739bc76b80631e1606cc0dd8455031e3c8426684cf07ca2d2c5a695ab16760ddc77840639b3a356c0138e6f1dae3d4c52581b30376132c1aa80871e82112422a8f311bce063c2ef848901ba23b45a0843d00c6200c39c4e6f9cde00bc6ce559fa7fa1982737ce6f09921334525958b828a3ada737cf531cde177c28d93510f9e2134305959f1e8139be7a9851b26a21f4c26684cb1e620d7c9cd8e6f2b1656f2ad7c2e326613ade32784848cf7013c33d4b5b899a133cab64a4b9496367239dc73b0f9d) (ReplayFast.packedGroup 6 0x387470785130bbe38246b6818f09da0f947038e17001715ec00544ed9c1e387437886e91c2e1b0c1f186b316ad0e0e044854d0892380c28a837d072a112470184cd09960d7c9cd8df7070613242258e1d04f21784617958b28410e0e26684cb01ba036c705957f1bed0df60188650828f351caa58ea31cae09b42f58e2d1b060e0c76e4089811214441be4089828e347c2a6865100521334267808909da3cc42248acb0a5a504c70784ef0a5514b67768ea709df0a046fd44ed88a60226266852d06a2051c68f88890fa61da42a6865109de00a42648089020a05142a9848481131334044835b0a5a051c68f839b0a9a194401484c91e6213b433d81450d163adca10468b8a9a1a2c328467b8a5a051c68f839b0a9a194427786a6811314b41a881471a3e22243e9854d0ca219ec04446a7985e1a2e140852a81133cc43b4852d01fa1334265845b06be4e6c41680888cf738142968351028e347c44487d30ed21f242a68651005200fc292844b1596154c776867b02962d6414b81f300221a2c0a282fd054a0222345c7ff0996133c0f685eb1c3e1de47728579079919ee27781048aa7051c68f86771a390df626684cf06f914b626684cf0d4d13be06e80db09de2b2c2ff80888a5713342678d40828f2d6c77380d116b63b9c702804d028e140426484cb099e10ac21385bf079e01e477b8011004a00dc1e68ec52aaa3b92277c4cd0996035c06e8447159513b626684cb0bbe1784565939b0111051e37486f70a9a19ec702804d09da0224ad6814715962d64328803527d652bc1108d471e621a0413f86550bbe04ec12d825d09de144c3088ec510c60d64293931b004614340408579043a38c2277c5df01ba1454018861110d201ec3b3934a89db19ec702804d03821bdc12284ed056a0822276c67b1c0a122e01a804d02d601ea07fc2972a9500fe2a685290a6214bc01f8d1f0cf603fc32841478cf635c207fc5310a5e00fc68f855304da14a4a43954b09fa3cc413f827916b202247028061854a099c00c8ec2807f1534328852f0a62122c79888311a320e6c015855309ca09e41b587d30ed20224ad68acb007e0374082403f8a6214bc2458f310aa609e404495ad159620c468c839b005613941b587c90ffe13ac07f843d029214bc29888311a32122c7988553050203fc01f8d17028e12fc29684eb073600ac272836b0f921ffc13c80892b5a2b2c21d8469101e1d7c27684ef02ea01843974089899a133c68a403f873600ac272836b0f9213b4277803f0e5e0224713448b8a5e14c44188d19073600ac68b852d09ca13ac27684ef099a12fc26784570a56112c1b58ef115961f2406e87ff087610f42458e350292051c234880f0ebe00fc39780890d1538d6298852f08962b2c22b852b01ba20c468c839b005613946d7d59b06d534761098b589063153471a85291b5e14bc298883108a63cc2418c5530a5e0a0475345538a5e14c4294854d1062154c68c8daf1c0a37fc68f8d1d1c6b11541494dff82d600dc7a04d1d805214bc29885531a32112456585310a5e14a46d78ea71a3a3cc42728ef11bf71adc4764d1d8aa6114c68c4555852e4f0a2a9c555006214bc2988831057614b427284eb099a133c2a98f310cee34741b587d30ed237eca098b5b1a3e37fc6fb95ad266e2b2a6fdc55500621394418852f0a62154c79886771a3a0dac3e48797057614b427585291c0a37ec9f58d1f1bfe396c2fa828d04ce00641044dff80620dac3e487ff0f2e036c6178255028e0a8c3d3844b101a2b2c234843a9bf70a741528e5b01b6095268ec52f0a6220c41cd80951a3d154e2aa80310aa5345e26684cf1a3a504c68b455389ca13ac2a945558a9a19422a9c5550aa650826b8ce05009a3b0a6a0cea7282637fa68ace5b282637da565c4cd099e382ca098ee8906314c42978b591062084c68f48318dd2132426686f70a9a20c460688311a82345429584531a3256b42978b5b1dd22b2c06e84c9099a1214311862b1de2042c27284eb0ec21d943ff87cf087a4d4425584af182520c66a095ad0a5e2d6c7748d150a562b2c06e853116b213940a281090eca1d9c3e7886910623cc42298d190aaa0daa6a3c5250522521a418c4e509d620c268ac1631a292b2e298852f0a9a19440168aca9a8314c4297852903821bdc15a8d710a5637ec7028d4100524fac6a34d418a6214bc6fd8e0503821bdc15a852927d635c4295852f0a622d646fd8e5b01b6347c0a5852f0a6213942758d41021234643b3845310d220c47984dfb8a5236be26684cf071535c62a68d2d81fa194268fc4cd099e351ca098d2c9a2b115c2a68cc18dd2132426686f7181b1a042424b59899a133c74194131bf52b2e26684cf2ae91f6e0e8930a8eef07ac28895768ca31bc437486c9006619446cc8da30d7235f239ccf571e921ae47604651852600cc01c86f1036606ec18a8d71032635f459383051aea1696077828f04d213f40f9458185a60544a348342852700cc6b5404581ce17ac3bb4033806636cc14980631bc20f8c2be852b0a2216046f784531b8e00bc02293490d72370a2c0c3e30afa07ac26986b31b8e11246ec83570b4900ce149803308aa018c28885810ca238ec7168351089a38dc44587cf109a1ce42ef860a8e734eb4723468b9c62504c6f9460b8d66182a328c45500c6)) (q (ReplayFast.packedGroup 6 0x18e41bb932708d158c61238c14ac5f516caeb4a6386ee298ab16c41d02f12fde25884ad17ed58ae9ca865e888311042374927918a0b3c49356299bd21f1ab13c1f72a491fe61bb87f909b9589629c85708ff31fe4a60561385ce584ab11c5030a0e16f2b10c12d0c76561ab0fc2d30275587615a82b3027e081a719c2e129ee1824719561b863250ca2dbc259062516ce2db85b2a86b50d40a75393a4c24e4c92a56198266524ab08d6112bc5585e2af961585920272b09c25d297d125634681770929584631c8663900e21bc330465f8cc61b4432f52af9fde4abc1cd9282ac1b1c24b06560f82fe063ab06c4b109a91fde054813306ee18fc3fb55ffabfe1212b05cdf722e1582638494ccac0f48d491083952431581618e9432ac07112423756018aca0e8aaffc43f1cc91cd639a809aab0f561c32e55fd8e1e1372afdc01d003202eaafcc259268157de8da839b234157d60a082b8abe70bb434055f1a13a195485055ef9ece42741cd9080abdb013c20453e1865618fc9f095248fef1fdc1fd55eb83ae35c29afd35f02a957a609682cf2b9e0272af3c0fd08b5381e703929eabcb04b4a6655e3825e5772af0c25927c9577e09682a0abbb0ddcaedc63908d152460e69490abb31c4c26e55d78e261352993c1a507f5050e9938142abab18ec1678660aba71c5ca6655c38f4e04b4ae155d181ea0712ae7c07f02a9573638994ccab971ae435a9242ab9340547fe83db1ed5571e29b8386ab8b0f4c1b655c38ee20552ae0c141056d4b0680a92a7072e4b02adfd2191f820e5c91055bd8f460a8aaddd2cf21560f549534e718cfe15d20abc6ef0dce39c20a9c1570336054aadbc2e3155556d69228fc90736487a567cad506ee2b3aad8c04b08dd56ae387939aab4b0164103559f8cee0c02997c63b265e4a12acdcde90cc1562e097812d18913fe67fc9017072a3fb2abbc1cd0c7604b438784dd104e1db43d288710542054413c865caaeb1c14304865caadf004400b807aaaab013402582b8aaa31c3ca8ec1cd09b953f69a2836ca9eb0ddca338469100e1f82a6cd4d909b9535e3f28874a98f074c9cd54bb8c7e524e1bb8468a867074ca19546fa64e049aa1dc39907364a2aa1bd40926fa1f1aa19c71729261f1aa10c47d08554fae0798446a737567c26e409d8c76198204cc09d000202629cbd3fd09b9292e5258660a72b21c4429539387aa41e2699cd3302154e1695592d307aa42ba9c0c5e126fd4da609794cc84af178406d8256a6c700bc95b535d8d6e40429a5c0db0ebd4d261a8935c808b0d5c022530b839251ba848c58521214c1e28c93489c0b073c702460b8a2e182a585c281161536c628b8db0a56f0f4caaa52b3895a4e02942c1c9286d36d607a8db4a49b00bcada468b8a2a1a2a8bac33126c53d4e01795a49e9b0cb4ab74f4183be53f2798c0a929e93c260bb94c69e070cb49c24df3852a37ca6a0c64d1a813bc60ed92c891170d44445488986a22222433c1eb10cd1f1e38b87c6894f10442534ee7815e4e5a767c71f2875384e265930687070e0c70943ad8a2a0eb2764c0850afa087275bc3bb0166102271bc51d0ce6500a71ac5390a761c02718c51f1bf10a8631d82a0894b05fc2524e2d8dea1bbc30094008adb141427f856c9c4f015c1c64e21836a06b40c74e1d8a820e3a705c0530389381619f9393110537ee7058dfb1c0a0e6494d4dfb9bf63f8a705ce0b1bf63f7a705ce052509382617482049c0f4adc1ca92de9c0b0e6c1cb92b29bf740141ca8ff09bef0e6c1cb91749be74eb49d285212aa136d60dd81b91b2b53c41344d71899e02bc0e24d6d839605426a0c44b2a392336466850c9a3f073c0e5899c9a3b20644004d199a320f741e9925c9a3349441eb924c9a2f168405387c30f821d6c3fd88552976031a2d9c5b30a19129e1db8c0709c606ac0d784a70dde4c8268ac1d927192d660e8952a95971c3ca8b4831905e203e3e293788ebf178412a46a789962d02345c395286517ce2568ac88a5703746da443b8ffe10ea276c0dd01b6399a149c4cd099617cc22341478bea18ca019c03308960e0c37881b30376153432893ad08a63b3c06e81471a86084c73f82970a56063472b83131d4609d4716830515f900ce2768293006519ee9dd810a8527084c04483950a2a1534328803101ba0dac3e987690526552c136810a852734fc13d810a806715340198457052600c404483950a2a0dac3e987530ed21f24276838306a614ac01f867b1ca63aec71385eb0eed19ee06e80310cf609d4085467b806235d47398e2107c2557a019c4ed01120e5428a86f1037615346bc8033005a03741b587d30ed2149473d810b04da09d40f98e4b002617d418a826889db02241ca851508960e0c2a68d95006600b41b587c9263619ec747844b052e13b47338f351d62557471b467b8a9a00cc0168089072a14541b587d30ed2084c6a8954b1a8e09b49b48e668aa7149414b81f28a570a34276c6f1037617d4152831504c90e0e2a68383006635b21c1ce0f011213b470183950a9a0df428a836b0fa61d4c1c18e0b0996133c29585531c0e0f1c0408e171ada0f8c04d4553899612241e88cac8a5702242768e03072a15341be851506d61f4c3a983cf0a5635b2296c489272a15da295d55f1be513b61c18e0b01fa00fc0d981bb08a6) (q (ReplayFast.packedGroup 6 0x27410a878110f156be19986470e0115260e480672b5d016602c8548ae6b15ac2b4850cae67191434057318e4e16bc27181af081946768ce91a507323e6ab97ca7300ce27a22a4c549071d5cb6036806b13415cae28084fb0ae55ca6a788264ae4f019c52354a1a272445c1e891268bf70ddc5af45f78bf617dc38045f19562019c50b45ef8be217bc3804121839e5282089c113024202d2a27c0a9289d5c962af972392a61b7433057218e2a5432b8fc6430c821432b8ec347034a1efc3b694b4ae371ef40a8571986ea5372a45c1cf29154e569ca8952ae2f0bd42ba571585de52c276aced50cde3af2b89c1cf00ce522ea4580c6abb704bcaed546ba8d64e1aa5ac1c9296951a6a34966aae231c4ca934dcf8e1e0b546e78aca9e071c64361478d8ac21c3405293870f1a3c0ab87c70d2a4e209c414887110aa1964b86c6dd0b915c2e21083eaa883139ca838098857b0af4a2044bba6765b1c25d57098a3620b42f09418ae0f0f846f357058b460294a2c56478716591c2a28700adfb2f5cb7e57038abe58ac4a957018b46254ab7fc11703295bce2af85a32de654e2b7ecc79062e318a973c5a304521e344a952d1a5a24bac24492e692a71c344a9410d8b5253cc086822898b3131c19685a918b208a2993c5a10e1a157c2e4885310b2202499356fb827205b288dd11b22594c9e3fd9326adf3157c33056f7ad8e12f2acac5612b295bd603c8049009e1032b79d3950b915bc60278078ab37566c1a356ef8b0e0f12b76c2f11a295bae31186caad371c34b4d56e983be0d32b73c6310d955b9631286caadc71c44a8656e18ad615a434754b982720c02086c7fb0f2500ce0198062820f1c54a5c8340800704340018106adbf14f42b8511ba2220e5488d56dd85ba0b1454556db86322dca590cb2116655b663898709194959fe2b185c49617145c5854db1805a36c2b34c70f2cd1593e0e4967eac670a44b1956138e1a593aac7c28f2b1d577e16795dea98316a4a6055c18c92584aad8c64d2b8156962a495a487e7131c1f9505fa0ce417c1ca905c9883013cad84c25988230946424c41858a0b7c6204c25859a3092b4fd69f2bb130e661c82cd05be308a61ccc39058a31da70ec4011c395b46b6c96d119095b6616f82e315455b5e91b96d5a0c60f8490c56d383c6138a231c46306d150d60e69434ada30b7456356cf8026006403d56cd84321dec3df5545860a5512b65c15528d20cfab64c4b32d8f20643e656c5811e12740c5541f8a3600c4a0f8614ad770b7c56e539f83c610649cf4c4fad760b1416f8c4e8a87150c1024c29825e30a2a2ecc2b05962aa2616cc2d05962aaa2e3c71328ba171ab4cd6992cd55b0e29c96c18a4215c28c1c57b0afa463a7c2cfa5041e3e127accf6b041e3d627cad183202a083c7ca5183842608348c156bf87c2025ab5ecf5d07364172b5dcc9f059a30aab5cc06d02a95ade7b183951ed54b0e1cd839725855ad62b2856315c15ace2af870d2c215a66a399698aae7022cab956b183c20d32b57c04727795ab609a9404ad57150c103422b8a8608ac10356a9909a45e62ef861296c31c4c5b05157a2ae084c1069178a2af48d41089156ad4f31ac16e8ab0ad4b48d48ab82111f815a8e90c8fc1073648d2b50c5650ac633d2afbd5f71f415a4e7e992690736493a6c8c29f1b214dfe018937ea74310549d055098a3230ba04bc57d010a542404b5649ad265922b4fc7132b255a7608f93f2ac07580c2425649ac922ccab4dd5d90abe564a4a9c55f0b91249e4938952acd71c541a34927acd60b8449356998e2a171aa2dd5d728b61712846c3972119534638994d0a92b074c38b9494ad2f18943405695835a06f406a5693ac92072c5274b2196de0c64590444388861212b48c4fd04d1254e4a988d4964b2dd418c8b24a72f1c3c9cb8acaa52b5a1450a507f836a06f40488134911b41fc948888d07c60f7c94a4c578636315ab47c41d07dd5a360348152ab9f04bcae79516ad1704940ca568980d2157c31c812f29e95a1e07e8150ad0b26fc4e0568386362ce2b34c7112cd126fe18c89bead03182438281cf05aa21ec6f49516acff072c4e0567d882205e2b3dc4ad166118760e984dc82af1bbc30e8157280159e63878639273559beb378aa0acef59dcb3c8a1305b62692b3cc2d305aa26d2b3bc13b13ce0b844d05675822e4f9aae3c0472b8d59ce0e895aaa98f1c44a63567193a20c744dd566f85b62f72b36c31b163959ae49382c9118159a63828ca092a7254c1638936accf0f7c849566584b238e2b30d6612489598e1bb8c7cacc3419c1f0921ca9b353641d0565f848e30f2b2ec7110685596e5ab965986322c7ab2bc6ef0dce2d8ab2ac31916390e4e2a08392aca70f5488b52b38b1e4aca2fac5f504cd59460578408ac9f1c3c3888c9c8cc7198ca91564d815a016ab25cc7519a60b8455b4c498c7218ec624564983a6073452256478a820e2ab22c0ad027e016ab1cc4f92c71590e13a91caa387484c87382792385110637a846f08820d7c2d94c35825e04b461a461d8c3a4d82486c90d25e604ec17088be921b24344a982db1189590618b831d164d58fe17082d514e558f637786e70d9158ee388871519a558e627d85bca78f4f1c9e05637863a2dcab1ac55f201e4aee95d8397254158ce2fa93c0a64f) (ReplayFast.packedGroup 6 0x528c3fe875d018e23160e4847f11895e0e4a884ff0a0a0d7c4a385710ac6403cbc0c48920195dfe00d801500f15dd60e880c72ee71d6441497109ddf0d741af8eee96b316ecbb948e3814e0744063875910522d644a6976911c55dce1ad835d0172103abb8c35b06ba16bc207571b81fa5c6abb5c5af080d5da60bf9298aec74a847f3928987324a22b8ac31927e91b3605c86ccae1b075408b8190adf30964112422b85da191c19982b50566070409f822b0e01505632382b3282a5872b6dc58f0b8d583e0ea960ead0719c439654d7a9ae0e82b20c2590601587e2a2864d2acd027631d809cabfb0bacad855f58e26157ca6c4f3d9e7a3d2aaedc56529b1574604783cc9cbb0f9472e449b8936116aabec12d059e5462591cb352db62c8a310c4fb2af9185e30b86210a192a4e557831b152556f6322864d05f90cee19d909c97b7222c0178bdaab6f00c41b4535f806a01d26f6c3051bda087a33dc03107be19ec1b45321825e4d7caed43938b5e0e4a20dc0af0b5e106c9905593859a2f32a70d4e12bb15446aec88270fc65442a35c5630e2651aaab8c1d12bf950bea178002a8fb1934afa47338e66556260ac1df2df51ebe18d824728fa1ebc60a554f80860d5c3ea872f086a38429edc52127494e6e00b801100f14c361fe8e269e93109c11f84249e8b0f8476f83e323bd3cbe1fe80589e3f3a7c1214f078ba615d272ece5d07fa0dcc00780112ae20e3a776c3fd071d3b7e1e7977c9db3191cb8a4ed38c725be2766c597261a4f1274fc72527b52c6eaa796412d062c6a73ec08707b2026a72ac3050e612f2ea78826a8193177c06e8bca8187030c0ce80c89c7f1c343df87c110e22154b868660892f136440984969c53083410886609b8b1c94bb14d858ef6086a6bfc2df26f1346e2d18b8f8e26564cb884b838a02141c134961c8f071e0c8504afd85ae0b8c09d48c99192008a575caeb2c3e2b1a575c2d505c229d23dec1530f37072c3de4785921e04ec48995e3122909561ac888c81cf039c12a4783a53e0f84970433ba5360f8496e41438286071219cc5190a2a146c977432585be56da129cae105ba328a128c333027a5744112c6470569038ea22818c81bf2e3c72a8aeb1a36082c198832506660cbc3c28e7d053e35fc3c18e9f1db238a460d826f2aba0ce419d822504461e1c3cd825104a6038c06f85e90bca4eba3c2cb8f1caa37cc6e280db15fa09b414b8edf0bc22e3c72a87831db238a43c28d7e95fb37cc6e28b8f1caa0cc40d881b90f063a7c0c6827515f92bae5c18aeb1b0a3952575cb831be60cc40d881b9066a1e0c5754b8397062e3c72a87838f063a7a5c7cd131db238fc74f4b839cfa0cc41998335065e2e0c1628b8e9cd700b404d4e3f86620ccc6fe8c5f1aa63b3476f8db11b892bae0c68aea9c770d845474e0f8ce651ea6f0c1cb039e26c26dac13906661c04a5882b905ce0c346da47f78b521fda04ec70f0aca0b340fb809d273621bc0cd95bc9b3315f42cb4d57aa0e557a023cf1f1c1e3b4c6f08063008e5dacbba8d56808f3c7c7078ed31bc219440188063007e14541a8836b1c7e1f2402380331e925da471d87771e89011e1e78e0f1da6132c267804701020f1c78383d51b3138fe78f8e0f1da6378403185150ca200c41b487d30ea63cba023ce0f1da6378432880311cd60d440f4872f1c7e011c7764f2f9c1e3b4c6f08651006238ecaaf8d989daf07ac042872e9d6708440194de19c1e3b4c75994711aae00acbb58ed70a420d4471d8d991e8a07ac04283e10a3221cc3e4872f1cd64e8c6f04eb39c1e3b4c7978e3b1b3202147a283e10a32222c2be97710f9a378442282990b2e3d2435a8eb2aee339ac136810b0ec65abe3a6809a9e5f383c769802f1b31383ebbe83cf07ca36647838f4506aa021c2bd8f2f00c6383c01697709c1f5dccbbb8eed0a2e5da4bbf8e0f0a6e5abc7359770aeff145c293853f28064f0c2b8864f04da16fc308879f0b255abe0f496ae9e5f36642a686511e8a114c2248f491e5e36c4759577d8a4e5dee01d8372aef309b49e15777899a133c0c35775872a2d6c776577388a63d22bb8c4551bc15dbe0088372aedb2f6c4394ed7899a133c02080431dad5dae26684cf07360e5c03181871dd939ae06e80db1cd55da62f085df1cd739acad68f2e887b177c21e576783b206429bed71126fa59aabb2c17f2cbb076c0c841878a7a0e2a0c1c1870305536e35f94db2cb95d8e1768d14aec3062434f8312a7b70bdc9ed575f8a7a559a0c1c18300455d761188bbaaeb716bcb12532f859e4cbabacc40708121bd434dc1bd08dd12a60c484a88d2f1a5c34d850caeaf146c7a95755815e1032ba9c2312b495d462248d92ae9f00bc1d887eb06d120164028868ae9b1c842eb574b809e01ea9a4c0372de10dfe1bf87d526910ec626384c307615d266c9844d1ad15d1e01a807aa68715ec9a144378bbe130c26284369a3b130c26285df0966347421b44b3898613042595449898613142ef944906d912ce35984b2a893512421b43af898e130c2bd83ae86ff131c262837e8763021c1d85315a62a5d0aba2d7431a3a12d2ba1c4c3098a037421c574187624c5c40b573f8faa384212ac5eb04a90ed62bd83b4ae7b1ad428b8590821b02a4086573ba90e13e4a575739806a013403c573783ee))))) (q (q (q (ReplayFast.packedGroup 6 0x23f41a7835906b60d741af9769024a116c449911d2852180c49d896707a2258c448895b12ba255c257858f29424ba495e92a325ca4b342a785570d1610c41d4940687a31244480858f06b20f4495392a30abe12bc4c643d186b60f444b6490192de25a4480855f0c72356a1e8c35d095e0f444c6855f259d25b697483952579259e88e978f12d9202e45c836300360d6400a835b06ba15b403b847112ce5a2c45d88e5112e23cc475880b1bf6157c03488e9201e3fa47fe841107a2239a4b3d68b11e923f63838705132d22b645b897b014a5e72449c32706520cb43fe89490a6623f2248c4c5098625fa219c55f265d0fe600d801500ee15b4263837b118e258c4b0895b1152257409787050c72168405381c90d0a10cc42e93af101a1feca91849107f110ce193832d2f4d0dee1ac835b06be0dec1d583770866224c4b38069116a22b445b496786b20d6c1af88d511a622b62af963509124ae2449c35b06be3fd42448ff2886722c44c588cf2d1226321d5c50b09fe14241ac850506b60d7c4668985115e260c4bf80690abe5e04b1a437b8a1613fc284850506ba0de41bb88cd130a22bc4c180690abe3ff21bcc35906b60d74957436386b60d7420383632a76225c45488ad2ed2546c23888b111560de44574363880e142c010801b09fe007c2848505002a0d6c1ae83631176231c46584712ed2546c46688cf11920de61bb83a7095e4ab21b1c0bd080e006c1a78359002a0d6c1ae835f00ee11c44b888e912e6224c4ac88c52ed20494034896712ea12bc7fd900b1fea3df47f383ab075210cc218837906f600c41b193bc92e30d744b888e52ed2546c4ae8957074e12bc0338ffa92e30d641ad835d00d225c41bb880b1fe23f7c7f7841d1fea0f444b7497188e20d7447597692a3625fc4b483a7095e3fea405c069014e072409795dd28fe202a45cc01b06b200541ad835d06be235c4cd88f72ed204944c7845b0c0611c44b2898722462664203953b2a3625f445c807712e20ddc03483a71fdd448e31c870d0abe196443b8875101a2154af1897d16b24e1c485511d883e229a889c35b06ba5942881c4132ed5432e05380a52f79230e1ae835f1185249619b87fd11fa0b9449281f72a3d2546172825905350116022835906be254447188ba92a301141ac835f12a2238c47a495192a237d63b688272aa12546022835906b60d7c4a88e6505c6238c0e6835906be23ac0978ddbabce05424a8c2e3039a0d641af845b01fa04940a8812d11bd21861ad835f025e04b4bcb4045808a266c46b860312a221dc171886092a320acaa848618e1e0d6c1af865d15961aa631d9796808b180c38480450d521ff447a88bb104a0b8432e887710561872354c04509a20d741af86a9094221824a3c35b06be23ec73289048d531344354929910c35e2c45d86030e12073426c882710e223d441282e30cb920961ad835f0c7218ec4a846a98dde1a0c376870909820d6c1ae835f02de06d40db846f081e22ec47a88d911d623a40e6832d025e18e435446bb861e0c440d586e327191aa62d48df4808b12a4022453382fa5d9a254c0fd03290116b45804487e70d6c1af95892c4225fc7328930808b115c38484d106b60d741af804521fe43f46de9103220a251c45d9299094207340b781b5036e1bb434186ef08de103c47583f311d10116384860309a213041ac835b06ba0d7c254978b2266444c891911d21960c0c45d88ef039a1a1426c8823104a218435d8ddb04da1aa42bd85190522437c0f680450a6614d441c50cb91c21344bc590cb060a58cc86f44a98e120d6c1ae835f09524a6425081ab036a1bb4371846f11c20c6445d88f511d6252409781cd0c724e3415d9586afa31ff445e5627857e589abe7c23b12915f36212842d2f9702bc20757c98ac24c7abe3c70b291524ee343868512755f16193832d0ffa241abe1c989095224f2be0c7150b915efe2d085a32f7b25dc5ac8906af7723c448c893d03aa045ca1457b98ffa252474f8908af5f0aecbd757b7847201e2bdac1bb0e015ece32382b2a49b4c5c3e4924cad535aa442357b182fa0c3abd7d38d124d5eb63a593170aed5eae4ca84af13115ea611e8948af4f1ff447f57a58af60f4c2c957a383961c4448e57a1847e2582b9fd73f0f9124062d185a112022d644b3579f8b4616844bd979d96b22422bcdc5190b264d14439494f89fe00544a781f2af33072c16e966aaf2f24e47328986af0712b4bc15795917a545447d579386560cb447d469b8d36103abc8c1d101895dae1ad835d2ed5594620a9650af1f0d641ae888c880f0d6c1ae85af082e101abc6c4192ca15e2e4a388f68ffb08c43fe578986b20d741f6494986b20d741f6888d1291512e38680a70b421584a25434d83be0bac1a648c3919e12a4461578786b60d7c096812f2f0b24cc7328980af07225cbb488b0aeff5dfc4c98713132d5dfe386870f132125560ec834c8ffb08bc3fe495191be3994475494f85e64eca4a6c35b06be399447582eb05da22ec47a894b8e1a15842a4494791e212b447747fd84661ff2471c12508b5231620e88a786b20d741f347fd96b2252c4a885a1114e029c3fe89550e0e2534471894f118a51644a3494daf06229a3fec7fd1dde25323fed77f114e1ff4bc1c06b128d1ff64a88b591296029cbba894f2f06) (ReplayFast.packedGroup 6 0x9562ab825504420d8c23a847f07e6196431a868b130a18fc49b86d9131a12b43e38949063a4fd2345c63508ea18e431d892f0dc220bc3e2868b12921f1e175941129611a2e18e82d50f8d19662ab825506c611d423f83f30d16196443b882b0dc31c2430e84d52ae2252411d97828d1701141b1850b09fe18cc34546d9aed223d2345c35906be067c47a43f99252157c49a43f3865a264c4c083d10e0a13141fc83f310de196616c957487f3264c1ad97bf0b5226444bb8ee711665a04bd443f386ba0d7c41c953f0d0a5f0a1b1c255065a155c022850b09fe1424282836307e6235421d87052aea21bc1fc88d108e223342628659107254fc37046598b4616a4469840711950fe621d957510ee20ac38288bb2ed2233c25684d487e701142ab836304aa142c27f863306b20d6c1af865912920fe438286090db20734345976908b603f41f99589095a136495f92a5104e1db443881530cbe5cfc444468b80420d6400a835f0d151b66022850b09fe18cc0108359002a0d7c345855704aa19644a483f90c12011428584ff0c66202c36c81c9047a5da41ae835f047615b445488b10abe4b42405c23d00360d6400a835b047615b44b08077116a01a47fc46d98cb225242ab825507f21824382804506c6142c27f86330b460d641af845b01fa562436c83d12f0e561a36cc4712e06256a1fcc8f52ed2076411e88fd132e168c36c899308e208ec4b183f9116e22b40e494588db3073436c831b27aa24fa36cd769131a0d641ae92b307da25ba32cc0450aae0d8c28584ff0c660c74a7b87bf0eda1b6432c88f48db353dc3df88710e161824a8b86d88ff301ec6fd46e18d0a230a12ac5570ff2095497987fd117a0b6c48442558ff2155c28584ff008a18cc12a88d512121b843fe4659aed219644c68993095a50da12ac7f90aae142c27f80450c660d74382860910160c744078b59104a18e4b4095171c66225443b8879119620343e2887b0f8e066c4689493223a095455848258a1613fc28485050db22334238960511a11b6618e86090e0a0d641ad835d06be38cc0e586350db22094a6d976908b603f42c083f3025212bc23783ed12d1203e38288bd1c6618e431d894690171ff445e86090e0a0d6c1ae88ff1016241c2388905025e545c43b880d0ee2578ca5a89032f1a2262405c7fd117a1344242845d2aee251a3fcc5570a1613fc022863306b20d7c23a847f0ff2202c40787fd033e2362407c6090e0a0c744078b59120a241cb149516901f58141e8898112be25dcaba887710f220343e295dd033621ea405c909132658143fe47f985b2242416887fc8aaf142c27f80450c66155c46e87b986b20d7c0cf4557808a04ec38288bf0aae1ff44a488f9117e243c11d823d113e246c0e497048aaf011409d82e10aae246441887b88aaf011409d82e10e0a142c27f863308e2243c48a85570ed61dc440388770f0a3b4c203891a8aaf0d641af845b08e203f42ab89148f73502425689172ed22372370d4f70f7e1f0c3b6882b11ea1964bb48993160e2632345c12708b519661ac835f08b611c407e89850aaf04bc6b6443b8a1613fc284850506b60d7c31c863b119a3994460436395fa235416c88be833f046422d4045808a11fc0cf8965033e266c022836309fe14142b9843b11ed153e2d487f88877159423a89870c721c3c21d86590cc22524407887888770aec16f82cd0ffa252449c94112dda1b94a58419f86c6153cbb4804508ea047c0cf8985131a12b44b1870908762524a04882310521fd442a8557132e03940ea801b002a0d6c15d82c5126e5bec03c8ee712f60ddca6097b71211155e2b1979f0b9110ee19b96ed0e52155cb178996833f5da438484c1008a11d427f8505033e15942b9843b05760b7c16687fd12925044b7686e50e5252c4bc9893511f624bc49893870b4618e434286e0887711d408f814504da19644a4843b05ce074ca6396790c7624ba21dc1d306be48ec87a80dd0006531cb3c87610c6e10ea32cc01b06b200541ad82f12c0e48749128397267e3f1a0cfd769008a1c2426084750d1619640cf81d30ffa2524b76872912b6257447f89610c721a142d197c88d170aec16f82cd0ffa2524a0896ed0dca52c44944659808a11d44ad97690e1218e44ae84ad09b2209c41788710f8a19842b08961047a35fc4a4454f86c6011447288f5104a11d44758709023e159434589490cb2214c43895390cc2180c16688df12a2153a345c56503a60b7cb3c46598ffa252446c9387047a23ca2abc9632f7251444cb454f8a1600843fe89492822077c178938d05361b94a58826a87531594a9c436391e2264c022811f06b20d7cbb4845b08ea180c4c0895f0aca2654382898909861a141b1899103aa50a449e83d10cb221dc40687b9075225ac88189772c3224cc991805d28cd0ea643b87e713125eac78489772ee206dcb86436387a25f14bdf855f1ab50116022836313260ea44c897a911a208fc478854f132a1c1445990cb2e25153e15d82e1129212463948d14875316fc1d443d186b60d7c31c863b2f090ea6022836311e204944c897bf132a264c38297c506b20d6c1af895f0abe5da422d84851312180c73284c30d0a356c31d893286c722e41b1880b0ada11c41d488f511ca23cc2af88f306b20d7488e88e70b1e56ea1d4c56d03c6)) (q (ReplayFast.packedGroup 6 0x231c1bcc565059a59ca00fc35d0836108400f85650655008627f85050ae60de200fc70f0042006c00f8015119e230446588c909561354413882310e21fd4b0a8f312fa10de603b835b05420d7c732824500360d6400a835b0ff20cae46383792aa10c2e1ad835f0542399403b8245008a0d742b6830b2eb21c3c77780210036007c00a832b2aa2135446784ab114e2322195c70f09823bbc1ac835b06ba0d7c41388230eda0de46fd805d06f6233c460843b11a6232c195855f0b424b54963848f10710dee777835d06be55f449883f925aa4b1c24492d686f3209c438870f118e24a431d94911c525452185c35b06be0a847328077048a1c3c022837b12921c7c185842b07520eac1e8882710e20de430186c706b60d741af86ed0dde1a6a1e8d5512ae222521d5c71f2f5d0ea627f835b06ba06b40d78441081d0dee1ad835f0542399403b8245066e249c1ad835f1cca1c3c1ac861d104e21c41bc860308b603f41bd88c111a6585c463437b83a60d6c1af8e650e1e54cc094812d08de0fe431a94c686f3197432f863b07f10c2e1ad835f0542399403b82450e1e08ec4a489272a190a86242807782860114777850b003613fc28483590a0a00541ae847f08e225fc4ad88cd054254ec20388af00ee23144b9806912d20e9c7fd8fe107ba3ffa150c5090a0a050c022847f09fe142c23888cd12b63bbc4bf89830ada157c150891f0616006c1ac801506ba01dca65841912d225cc1d392cb2cce4a4a185c04508fe11c44ad856d0542247c777897f06b20d7418594cb083225a44b983a706f23ff41cb929286170d7445783ab00d23ff2150c01b06b200541ad81e309c20fca122c143008a0d6c1af89811cca11d449988d1048a0a84bbf89912f7e23c44998eef1312130cbe283d10a160084319891904ce4dc449e868d048e217c3d495de854304b41e88659127a23c431982411232252418b8556848b11d4468835b06be399449982cf025a3bbc4c488b3039209143b5928512bd091645990cb09865f143d1874111e20a840bb824526e224f20a1c143061611fc1ac835d07da22344b5430b86b20d741f683a90616011477788b106b20d7445584ab25210c2ebc481d1008a050c185835906ba2234488837b05aa0aecb74894887530ea40a1847f11e2102c0a143a982860114387830b07ee5f3c30e882710e2117446e87b90c060ea222ec70f0c3a20bc3e281d305aa0d1a205c11903290fde472830b121e0d641af811908b6180cbe781d31b9d0c2e1ac835f0c62047c22d425586b60d74be5414388ba050c242414f846222f20a1c45d02860114010801b003e0d6400a835d0616223446441438d16011477788ef008a0954318812f0d1618e4262835b06ba1aa420586d9024e050c193871105c20554990876b0eda1e8c478871d2cae1b1c341883b0dae1d0404f83f7081e23a20a1c1270c6204bc1ac835f02861dacaf3814e8287252438f832f0ffa049c318812f098a117477780210036007c1ac835f0f46050c47846d98816011436c97cf025e5e8a205c6a904aa1a2c02286e10ed61db43df840b0db25f3c3888ddc8817049c205871105c20d1a205c1270f4618c409784c508ba3bbc010801b003e0d641af87fd12920cbc38f87c7028713240f293b308b61b1c17286952f26062c492814302ee102a370c6a9008a0954318812f0d160d641af8785024e1b844a487c72766116c15d96868dc318c41ac835f05c21b823e3c06711651e1602282550c6204bc1ac835f0db25f3c370d5e71ad91aa602282550c6204bc1ac835f039a1aa46fa8ddb0db30aec17096b112911aa612a868b008a073409784c52aa2209c3d28823112e1aa436b8741014e02944748b5911b11b5e0b7817711c24f94af082452bbe237a354c327065a1ff446c425584aa2374345c255008a18cc45f868b025e0114319845d0d52246436b890f0db252d444f953b0832246cb5989128db3243c3b5876f0ee2201c42a88770f0a101c48d870d2e491aa6097835906be1c3c0e693972a66180caf3463386b20d7c31888e284ab5e2412a437b8d524e5a12ac04504da0dec34582550c6623443878eef119e008400d801f002a232425584d5104e21c456586a98c061b2a345c2bb12aa2432319c37b04aa117402280210036007c00a830b1192231c0ed8eef119e0d641ad835d2c7a1b2c22b8191036e103c4658377074e4a0c95683dd25610dee12a88ba8617231c777801b06b200541ad94cb118a01dc2b6837b1bf610444654255825e0b6c31c825512921c440e585570c660c2a32cc71b29c918ce16d876d10e20544140865c8aaf072c38882db06b20d7c1a185810f7e03f4438819f833e19721f9c0771bf5095612a81952a0601121b1c70d2de50956136823b112e095447893b3047a0bf44a688f284ab1c3c09782db00ce53320cfc60308b5049e0e48896808b142c27f80450c6609544cd819f06c6248c46b8557130e0cdc3fe802106b200541af845b024e076411e83f28aaf0b6c1ad835f1cca11c449c957713290fce4cc870d2ed2263c16d83f310de3b4c4b243f3921626642d1870d09860fcc19688390d1a4f544a043f386b60d7c31c86a886c7095402289231336067c46b82db10c2142c27f863306b20d7c4a4871103965c6c22d419f808a095428584ff0c660d641af819f11ed) (q (ReplayFast.packedGroup 6 0x5e1cb3587bf0eda5ae2083c107002a25dc12089190a0a13fc0e38127003e0d641ad847b05ea26041bb9221242a20fc06884071f79041e0e3801b002a09040a7812706f6095488989192f7e595c4b589950b1e5a6408381cb06320a820fdcd172cd5071e0a7801b0e2a0054093801f07ee257c45990cb291601a424088d080375f3c4a48015003e08e41798e9f276610cc468978706bd0056268814f0e2616fc093801f003613fc1ac8505002a0d6c1ae81fb0a121ff44a487250ae201e4a08842305e65a9474f938d085610cc0e383f11f923d747df8fbb1f7a3f1caec802f1daa0e541a744238a121ff40fd8241029e243c44f88f90ac6346a20dc51b06d50d7e0a7812706be5734459435f829e049c0e481550ede1db43ac8827018e5764865434fa9be23fa120c26d047313fc00a81f284130e6490a41fb8a125f3a0a7c34f03f611040a7801f0412090411c8509091d08e61ad8ee70472106c1af850912650d7e21181f706bd108e284890686bf14244838127003e0d6c1af8977289e1e443b687a52a4a260423d864508de234409481cb02a9106e00f801b002a120c211807b0aad0906093801f06b624a44548ee70472256447f80a90b5207dc114879127221e943dd952510ae256c23b895e841325241048241115108264a487fd00361414104801f06b200541ad8241114201e444c850b03ee19fc7c68f93072a3e2a1a7c1fb116a0d3cbe7801f0a12120c4c8434f92c207ec45a814f126a1104093801f11a604b41a7894908ba072c4c8815508ee0dec3b5898312f2201ca5d434f83f608ec45a41fb817a110400d814f003e13fc00a807903f624a449a850b0466106c47d80a5024e007c19b8509291624cc385848312725b9417c41fb802a006c05e80790882053c2828209024e07ec2ad8f8703ee23fc1a787fc8ab7005400f84ff069e106e4a482f303e50d3e05e801f08360f420fdc015003602f403c8441003e13fc1ac835b06be156c33b867f1ff20d3c0fd8ff303e60a547b18fcf1fee36c47bc434f89fe0d6400a835f1fca07cc14a8f611f9a3fac6d88f7683f7110400d814f0a0a08241ca8f9303d207ec80a835f201a177c1ae8ffd0a36007c327834f0af61de4431860b201d156e2208015003602f403c85570a0a049c27f835906b63eec7de83950f323f1a2abc127003e0d641ad8dfb0cfe3f02220c01f09021102284c1272b2d11062198509047e1102284c4332f42007c33f801b029e1414104835906b6142411c855700da22f40fb88c08aaf582c6fb839922d5142603688d2886715b42ab88c6829f007c0a784ff002a0ba40f9414f8866053c220c8d3024e006c27f83590a0a00541ad896100f615c4036843b1f75053e0a78433047e007c220832b28222d649f6835b06be3994284850b00da155e03588948a17049c1ac835b1f76155c7de4509918e256c097855a88834fb41ad835f1cca049c28584ff0a12141409481bd2ee2156c46688951196231c03584408ab7072c2ad856d80da019c454455b824e0d641ad8fbb1f7a05543b787590aae25649b688a88aaf0e547e085d31f8d153e03695d2891f11f4459445d824e574a220c3771f7910ee7de83951f8d101e093835b069b0e5c1cd9224829f007c4a487250ffa0d32093c01f0902110421d81270576007c00d84ff06b2141400a835b00f60b4416288bf1182191c1fb862b08ba15c4203814f0d0237ec06692fc88bb110409383f711a21c5c0e985090a0a13fc285835b06be0b144608e65119a10ec22e976b119608cc2a788bc88bb007c0938441058a230432382d1117e18ac15d87210ba61a02220d7a91292007c219823b129e101a21dc127118e10ce240801e883722a40e7871709ba520c41489590eb22d6440a88fe880f049c468889511a65c440e887131052537c42a88bd16b2232ca4185a117f9053e09388d11196234c38b81d30b4257644118829272221542e4820f289e053a093c1270576106c19b840688370b744a44407803e25240f0c72503c24e321fcc7192d2d049e1fc94110576007c16e89490e4a08f4165894f1a2a4e3409381ad065623ec494893328d624d21fcc2dd0ff90fde23e801e87e70e6c8d543d188fa257a1d5c7251a290ea6984881486f70d6c1ae978c869b4e340d694110657191c15b430b8abe346a150d7bb11a109169c29097252e0f6c84441439a324e4a03bc70d086501160e5966a80433f9c7fa8395201d007e00f80452a0a23d200fc01f08ea01dc1228143008a008415088af2ae220bc3e28d7f069a2522150c077048a5f3c0cfc2df2dc500860a18077048a007c23a895b125e18ec2b2809d059a2414a6387fc803f01dc1228143008a3bbc351835b06ba0d7c1508e650616008400f955110461fd41bd819f0836108419583a92aa2209c43887a50e1e0d641ad835f059e18ecabb95d52bbe19742ad839907361784309928710c61ffc6d5419faaa2209c438835b06be39943878359075604b4167953501fa18ec0cf43ab925201a4450437b808a050c03b824506b60d7c1508e650616008400f955110521d64a8a837b11420eac5ac9795102a5ea21d5c35906ba0fb4213437b9dde5454498955110461fd41ae841b08420dea1d4c93106f724b44958f310462251a00fc0451dde01dc122835b06be0a84732830b0042007c44a843b1182) (ReplayFast.packedGroup 6 0x1ab47338d750a5a397a356c6ad1c3e3c4c5858f0e8d5b3cec79a85e126091a3611583cf1d82394c69f80db005216040848ea30ec211241f293170ffe3ac4754852d1af9188633f86f70382188414482b90de206ec18981b327b60644ace829704da12fc17f81450aea16fc3d586ad0d661a345938dc31b6e0c146d946ad8de206ec1898ebb1ce61ab472147ab8de206ec1898e771d821ce4ab18e468df71da4425468d84560f3c3e388490ece000a2c0d33b00623a0225fc4c9099a12fc2c086218a4208ac26584cf278607cc008867f2e56534a25fc3830992133425f858185e60bc424244bf9a5a4f0c25f845b099a132c2c0816b290e5b3c27e84468b03018c26484cf047a08ec21582111a9912fe9e1822b0de2132c26785250cee07cc9d880110c42534a214d57f1d1d0d0e0e58580857b1acc35b8eba8457568411586fb099206cc0dd84cb119633840c880fd023217cc0e6812f057a05443b688272bb233b411e861d119d0af626586fb0456232c0d981bb032204642f988d3116e1ba415d82d31a2a233a115c6fb099206cc0dd822b18ca0af40c988cc857b06ec9eb422b89921bec4698bf9099e336415e8a29085233c41158bb3045e08cc6408cef05b25652115c4cd0df6132467188d317f20af4514842919e218e42658ceb0d1a0ca42678cd9097e16a4115823d19020c5c0e782d50e2254f41a142bd8992132c675868d099e33642668ce303821bdc11f8231047633bc5d98c810b4202a418b871505a20af4ac88c3d0f764e443d5822929324dd2214c4c909961bec675868d11a62fe42678cd9099a338c05e80a711a22ecc1178233190233bc21482d10e2a168474583f7057a2b0c1778c3c91a31bec26484cf19b2029c2658ceb02ee0ca44698bf9099a338c25f85a9045608f46408317039e0b4419f8e050f8607d40fb81a9187a04bc76c8ac2845702f4181822b09921bec4698bf9099633ac2678cd903821bdc2148f1909123bfc08683c5078e07d4283801d04d22344731422b89921bec4698bf9099633ac26784cd19c61bc425f95ad11ae319434688d506523204117823b047a2ecc2148cef0b4623647318cf1048e08ac61e48d98c721c34be448d589921becad688d718ca234c5fc84cd19c60c9c46a831711b233c431c871111be1eec1a048df8992132c675868d099e336425f88390b4216a467788dd84662eca46cd5ad11aa1bec26488d718ca234c5fc86f111b2208467948d9864e13242658ceb02ee133c66c84cd19c612fc3d78c3d281e2b0c09781cb29ee1f0c0d48f4d014e2ecc1188a2891af1bc40dd831291ab1bec0e084c90dee0aec46a82b519e230f41638481158523560e084c90dee0aec16482b51879234e0d981bb2b3a540446648d18572597a16dcaeb190a2a8c16d8bde919f31fc2568c868be717cc56048cd8df613242658b5111972d5c2568b4e916f1bec26484cb116e2ffa37dc4cf09961bec1e288cc8df71bec37888cb0b1123364668da307b23c3a466c3e307ae362a465c4fb0996133c1e3976f11963b741f18d8291970f741ef8da291930adc15c82e704d1231e25880e4918b1c24a6748c3acaa2ca2314ca430632291230cc6290c321432460c583117f5eb473e48bd8bc2145c35a857d0c26218c98d87971bd922ee05980b7022122e628d83dd0d661cec1b641478a3a19d40a348b797ee2fe42578c0a916b52e415c48b38e96557a2c0c12f0b0122c638985c89157029445545b78b46007a02bc0571c1506260c4869f0b6d203e407818e915f07d49f4853f006522b605b802291570744a1f48a9828e1a3c9e548a78a7e14f402d8022914332245cd8c2b0fee324244fcaed161a2cb43fb8b2e91331bd43738680912f12c4b6d46178a7e15c200ac0150c2d1a5e00a8696830700540c140e3802a038a44ac0152889224e00a96e091230054b8f4113802a044a43dc0152985218600a96ac90bf005483f4157802a055a2d9c0150b65215e00a8e2c90a30054a97483b802a54c2418c0152a41044600a8110904b00549e9480f802a2142405c015282d1ff600a94008ff300549d4468f802a1a3a09bc015026d04d600a813480470054011450d802a14323e3c6b309cd1ee698986b30e9e1d4c426884b0c261ea627892f08c171f2c3cf860a8f4b04bc36c47858ac238fa3a4c5190e911b8624e845a8db3072cb6546d783725ed21a7c2df069d1aa62d197c086f318ec1bc422b8e4a08aa34ec70d1da51a6e0e6946a8d170f54ba7467183a64df2090c0a70241197617496f88c3b1c5c30e465985d63052322c1d31bc118ce20b97308adb1c5cb6c40b5802a02d22adc4c527c1155e7a2904c8a17174c360450982fe54da282c1d109ff1c4ca6f9710891f0764964445d814e522a220c5630867072c16e801e83f7073c38a81fa8847029c1af4407839e59aa1fdc1bd04590fde16e971287a31f0c4159526829b0724033814c87530edc601437b8b6a08b21afc71129150d3e2b0834e86bb0ddc3fa880707f61b74a49435b875254a21acc46b293d0d3e0e982a18b42007a12ac6670ce21c02120d49f2c3e52c211cc6430a95071e01880dd1b5d053e01b8078824f0c745ab4107802a1a6434e9734803f1c54a3c401b80363f341cc925280370e5c1ca8fd8802b005400f83d1003e11f40a7801b002a049c08388d10396)))) (q (q (ReplayFast.packedGroup 6 0x3a743af8dee89db37ac0a58e96899f02fc22986e90de21b0c0d981c108aa002c160816d099206ec265818f149910860d981c1017e115400582c102da112422997770de21ba426684cf1dd237647478d51029610843618ad115ae0ddc55d4421817e11242298f3b0d663cd2160c0bf0892114c2108f3b1e6a1acc05f8449084211540ca97771dd2114c37886e90d860b02210c2bd084213b4295c0bf08a61ba437886c308aa5ddc00584cd0996133c2448cff1996341c1bb8e831dfa373413f85df0a56201498244ed817e114c37486f10d860af422a822b2eee13b40ca83e50d4e0f9c77244ed845602fc1b784cb099e0fac276823f107e15d428084812ade0f32276c4cb099e01f40a78481002e2342210c2bd017e1154bbb8ef708a61ba437886c3032a0b061f386a6857b02fc22982bc83234c5c3ff852c817f0b0405f812508ae0644771800b1cfe1bc40e086e90dee108414782b71c06395c3638ea3053e1adc58c4191817e064408f93d883231324266848509da064405f84570dfe5ddc00581c10dd206cc37b84cb0a4210849d182b7024a5b9452686a7271a0b2c16e839711a630c435b8d6489db02fc0b1822b06270c4c03e44218a7e002c0e086f70a424f6414782b527ba08cc2b8431381a20fba0c8c19104da0b069ec80be832302fc22b800b1d3a146c2268e8f0dfe08ac1e781911a720e5c43987cf109a45e435b8e7a8323115c0058e9d0a36113474785df099213340b184850c9e184443487d12eae35e205fc19108b602fc00595ad062502fe210800b0322116cad686ff04560f3c16084ed1b7637bc6db851b0bc209cc9a887cf109a02fc30944edab5a002c2768d391d3a392c1cb851b115d13b6ad684ed04fe09c473b44edab5a13b406d8d351cee0e5c0a5851b285d13b611583cf0e721eac3cb84ed1aca3d5c1cb814b2a111eae11583cf0ec21f24084933b0ebf052c6b2473984560f3c69a8e7702961602276c5e12696146c99d85810f9e0b3c69544218382002c37b819108b656b415a8e7f1b8e3b8c72b827f01b6178421087391a86052c084876710d213b239cc5e101b6002c73f827f289a380c14f875f0f2e218c276d3051db910861608313853651c20c8c1910626371c0168d82862700bc0188d6a85830b04018802b1a510b066e380291a8506461608ea3036606ec0c886e900164e3473f86730dfe070426484cd0dee12149f88e3728e20adc3188c3907ce1ae476e42c18ce6002c11583cf0992133445482c126a20db42748485028a4fc471b947105223a5c6f58e731b22385a160c7d30ed21f243ff86730896002c11584c9099a132c26782c105220c4c242814527e200d42ba972b084201e400b83cd0e7213b408447399bb236dc70f8dd286271f4c3b48dd70ce6112c26484cd09da1ce408442c18dd206cc005938d0ce6112c0e094710f5605b41608313118636ea454c6730016070437481b304da51c40b6938d0f560b041898dbb1cf609d472547ab8ce6147400581c10dee0ad415b853f115215ba37fd77700163a0c76286ff08ae112c3398dcd1dd200c406e87ab11ae1f4c3b4810904f63a9a46bd7771b9a00c411583cf06da3bda3d5c4c9099a1ce60a284848dff5ddc762800b1d0608ac1e78efd0a361bfc22d8dcd2b5a4cec13f8e5b0f921f3c06d85e10f2e21342c0934b059e184237fc51b2eee08ac1e7844d1dd21bfc39c93510f9e21348bc86b71d4d1ce6bbb802f1b0d1bfe0058e8304fa3a9a2fdc23f00f9122e16b82d115410f9e26684cf0bf62d9215ec2bd0e710256adc83cc807f1404a57400b812a122c04a81f507ce018c04486ff0f561154224800b0732235a005c03f045635946a885130bbe348c6a683e51abe002c6a447ab812a07d41f3806301121eac1f380950dfe194407e88d78de21ba40d981bb0d86064435348af84560f3cac683648f570e641ca8d4287cf025437f822b099a132c267867f1ce21eaca018c5d2e56147c22d8447003a0f341f346ff83ea1bfc37886e9115e383c01943e78ba60f9a46ac23f029d234e69f83971d4d2346b9583cc919b1454465c031285d230e276810a86cf00c408593bb06cd1a9e2648b430d4e12b45a448b78cfe386221ec3b5001210f23d5c4c9099a19fc78547658c2613c49ad462181a252a225fc2792e110e0e4e889c9095a272a189c6f10dd20c4a04ac6f103821ba437b84bf012a0a5c346867705720c4e3649632812b12fc3108d2d07061bc40dd83130dd21b1c0d9819100c60254acc8eaf1646158c356c8c316911a36aad82fa87071334265957f05124f0c22d40958de21ba436381b30376188469681910ca20e0c03184bf057608ac1e781c109921bdc26582b906260254327848105f2293413687650d5a145401888b70fa61f3c3b4884d0f562c84346810b0d6e036c73b47ab9d82555c72947658de206ec18986f703820ae40f4803f04560f3c22483e50eca3b047298eb11d763aa42f083570d6615ec28993568ecb1bc437486c709922c8434686b70e711ab637886e90d8e13247518ee316421adc346cb191672084438b95e4812b1bdc0e082b90c42194403184bf04560f3c26484cd05f6121404a826d028a1a3400187610eca1d9c98b87ff0f9e21a435687ab116e3b8c2899584916f145401893508f5734d41d68e568d5b08ac22483e509da) (q (ReplayFast.packedGroup 6 0x24ce7e0923507324882498c64b0c921432497c58707cd24b6a1a951c925719b433e83e692531a3c3124927ab621212492d24f24d20e5492c4923a832042a488d2c128763fac1ca8ff687e7467448883f31f3924461ca83971f492246448868082bf05640af81c48037006c488924a923757c48314919ad7a419a48bc54b0d1d0fe631286ed07f118963128f02922b11cca4f49138dda1b8c3404911a4b60e6c7e7490fa4b23f4c1cb924e921b2244246490b80821d22236c46d0719242600988d4920f056c0b381c4920b0124af64903a79e307a480c1b7037a03ea47fc69711dd128634b84a091fb00b43b3875128851d3e35c86b725c110e63d9874e876b4c5c3ff83b5001210e247dcc1f1dae1d2a47cc2e70ff123de06e88f1805a4c4404c48d58a56099a3fcd4b11db214ec2b940e791aa005c71880e7019e1fe426788f12e5615d4b85956b079923c6073823f11e2235407380cf0ff2133c19883330a3e00642b8850304d651c473888f588aa0a6a478c62b28e120ce24f88ee8ff306e428f88e110661bb429d85990ff123862e69624906706e441986e30ba216642ba48338372235441980171c620f9c47083eb11df161c1e648e183720f9c24f83ea81cf01f40b580e68d3f08f417d40e791de235428f88e90ae65cac47085d11066005c71880e70c1623c434f83cd07d523ce2be8ecc91e323544748c5d009a00dc28f85730a764d5400c826b11de20cc03e845308fe4bec365829f027627dc6098bd506f22fd214fc11f0535039e11e88d5009a00dc28f85730a764d5462e85bf1066006471883cf0662082c7918e8904d6139c1618e6110860a7c3cb80e71e2a113c228829b278523be41988ef1e463c6c35984531e4d23be47085d10a3e23a42b9860b11aa00dcb95807d1066005c71881670ca20fac24f83cc91d748cc90586b9246d23a6240807c91cf5b341a348e191c201f2419ce3128aa03442e9883308552396043802d01363cdc00148e38a2e1accb5487c6845715ec1aa85170bbe08aa419c41d090615d2083c331020e0f9a27bc0dd005a06443b0810a891300b4476443d8a2e15ec1aa84890bbe20cc27b87ed100610f246ac03700f62354470c4810ae9237e1f2885e91b312b45a04185830a235e0c0802291a7147cbad8e31006e203c1f28415081e02dc03c48d1827a03ea41dc83b01a9230e0d794c8915f0ccc09c81c4915307340369510910f1c3c0e8806b2bb5203ebaa96f4900b0b9cb3a47f98a3e15ca3d5c8250eeb02d4116405580aa01440e2475f84760bfa39cc27926951c0641693bb083501fe38795d500fe55f237fc6472be5015e05385a128b1002e00580568def002c407425580160952378c00b2e511ba6005946e8b33002c2cc46c780162f2a353c00b1b69094600582508cd7002c6ca45f7801617da2f7c00b0bdd199600596468ca3002ca324611801656ba305c00b1c6917d600593be8a5b002c8ba452b801653c2276c00b29d503ce00580f2899f002c9e444cd8016221a265c00b27d11326005866a891b002c3fc442980161992210c00b26e50f9e0058700838b002c0e2437d801617dc9f542c185c2565a15ec63d08cd0a4e02694aa84571de49a141c18a0613f42b841bb8a6e1de20d9c51b0581032616f8b24817f28144df8a22811352ac119856e80c708f42ba4033806607ca023c00f182100ce00782068017011c0448145099202fc37b800b0dd200cc3408774806702fc0648063041e00ca064c089028a13242668485017e018c00586e90dee1a04315862700660844a438d3881130af405f800b03821ba426484cd03661bdc0448d2d0192350c0b684531819032605f80c90066018c005808908a6083c73f40c9817e1944696808900c6002c37486f70d02032473f845b1dc656b432a827f053604ea064c0c906fa0a4c6d480bf0ca2018c289865504fe185435b8d7c81930df414980bf0dee002c37486810ca234b403184c9036606ec265818f01923cac289865504fe2da45b684ad0c2903260dd80bf1a5a06cc0c78651005a0df437b800b0dd21a04031822b0de20f94361844907ce19540648b7487cf00b47898f571e7615ec06e8577020a1da43f940c9817e018c289865504fe1acc0648f3486fb2d6c05f8d2d00161bc437481b303763a74741818f0d863a5c35386b307cd0a4e05f8651001621a43b3837d052635e400584cd099600b4082842101ba10a4725437d90d21d9c05f8651099a132c6d4802d020a108406e8e772afe3cea149c8690ece02fc328827f0005022605f837d017e018c28a822b079e4d443e9876906c2002c37484c9099a06ec37b8d2d0ca20a4c01980890d02116c2108395090a56b473b8e4b0caa523c5a34293817e194469680630a2a08ac1e793510fa61da41b0800b03ea0a4c22d95ad0842083c72544218016036c084827104f23a72149c00b0dee070415b80bf0ca2018c28a822b079e4d443e98769020a000c06b80db01ba09b414985f51ccd0b0613c941a857b02fc32880bf00c603f40d981c100ba002c0b68eb3017e002c66040bf858202fc22a800b099e0af42768d5e857b108400580bf08a6115416084cf0a5a0af4115852b0c1618442468dd28c1710842ef84c9017e13340d981c108aa002c160816d090a193c698860b1a451846005822b02963a1c1f28e8a8a5b) (ReplayFast.packedGroup 6 0xd418982f9290e5cecab796cf2e8e04dc58384cf1bee31fcab49639212224123ebccff16510c4e336867f1b9a01f411880d1019e032c11f80ff05760ba414a81f12a8624a4ba384cf06261f5c23e84088faf55bc07f85870dc31b841e5440988124a3c4b5898d124a381c35a8c4319e6337c67b8c870fae2ee2314d4cd0c51373e39f8aa49b6f31dc2b08c7499ff0c745a44c35994a12b464b497f98f231cc2568c708f4b08fc6e78dd3292a1e9455a496d92fe2b346db87a512d925fe4bf8db7186a33fa63fc67d18fe24aa5ebcbd72dfa2fd2566cacd1141385e469818a9c1703945664e05904a08b20abc1570bad225644a81929c072c8ca688b209bfb168c2d08af287270e4c2eb41279606049c5954b25964a2cda568c2bb0cda0ba40aa892915a137de32382b905d25a44a43495b8dea256a6f0c4f9285534c6018943081e303c469849398b5a152a37cc6f90dd61a0249bc93712720f6c1f0910e92e737844b94df597de565c5ee48ef8d2623bc1f6497394ea0b745ef40f581ea03c44b982649bdf04ec2b2856117e136aeb508daa9bd70b5c16882bf1509378616b82d1154524be2c2892e8b0f16142c3892a9a9315f44814b9383ae50a24cdc99b01cd122e2458d4917b91ebe3d78b929bbb35dc1f08e949bb715942b18ca295230b741628a908c97192ca574dd98d725102129c32504a5375e28084fb0ae1374e63c8c7318462a8438395e49253595c2a589289b9f31d4acb8ccc9b9b013cba34dc791fa370a47fc92b04725d5447f4dc390d2555a6ddc8990b7218626dbd433159936d65a19597165118a63148aae9b67158c2b28b709b5f16cc2064dab996615846584da9a412483c1ca92069b475d1c242864d2aa936565a9856116a936469db84ca9b1724c443d4d878ac228b26c1c70b08b9041e3908106919304e446448bd84ee22f26b2c3e11ac935f601887009a5b1c54a2f4961805e5c1a2d2c0390b49234e34c8d2c900b1c344b040e791a6039a146c1391009051e1468146965f17f459744cb83ea132a6bcc54707cd35d6015976c9ad70b34b9b4d658afa5e6a27ac4f52a9d357e1718a129ab755a4abf4a89a6ce2a22583d555160d35465b78b33063a2c126a6cd4d15520b5c5f24d4d85a20b7453d4d4985ba29ca4b2c9650ae5350e6a18cc105b232126a1ccc117bd34fe1e283c70a02005c103498193020b741718c9e9a731c3c6534443890a110c73242d385a62ae22c8d3450b2134d690d9223072e3f12698c0f5038934b6130831095132a8c1628a88921324240f94d2b8e421a02694cb37059a2c32691cfbb07c23f2268cc3db2451345eb2d8b2a95a72b4c5574d0f85ba25c2683c25f061d33fe4b68ab499db2bd40548b5c92cf1ff44b34ce3839a2a8a62cc0a918b1312e6258f6507a63db2625c3e107aa3ffa2adcc6f172e308c63687090b52156a614d59709622ce2568c12d025e312a3fbcad115762b5c53587f715212b365658acd0e125824af28c288993224c2644ce1884209aa66cc485089a399262cc68718b127d609689f499830b4416f813a992b0b74acb4c8f8c8e560248ec12f123931960978c6498ff0c343354c6582aa0d743b54c47a4d641c41f0924e86830d047ec820d22cd0d06109820f1f11046e3888340821f046c0878022986322bc0478850830b0cc40c24c15890a1934b014c11a0d60f8c9214c0d8b5616b430c8898981707d410284cb8416132a5fece2717f9300ea3e95a51cc92ff6ad2952d07152fde37186ef0bad261e4c38aa105be2ae25ead253220e49fc0d991d49797494c5b3cfcd042245821b3c00906cd2d968a982111f752d6e5a188d916912d66103801711fd061603d8185120d2d3e0c184a2812306d40488136965f0c3407a826a960f0ccc09b8023038a03d415c4aeb81523162569c2cb18612b2e63c8c8f186232543fb8ba08f4b2b2c3d24acd92ba2a823d2ca8b0f4a311a565c12d0db1290e0fb944e939309644a349bf87be3c6a4c2c9851745266657e899905a20b645564999933204ea4cdc0372e95266617182df14e125ce19881c491a3096c46842c3858625ca4cbc0150d89265637586fd0bad264e3728ef893230adcb2082b8931f08448a2474980861d224c6d2b5253a0e5496e498b87d60dca4c4c2e305ba2cda4c3c2e305ba31da4c2c1f71865260e199850d126214acb0e4981ad762aa24bfc97f154231ccb048c7892ff1b64acb8ab488db002c23681c492fb244cb99866492f719340a082b7051251f24bcd2551fb60e6c93e4977a2d23f6c108927c92eb484482d83e1240d25ce09d82df2b2525c63148a5492df11ac223496d95162b3453387f715a525ae6359597195d25a649882b486ef53d41bb819b29b117de2f785f692cf16242864965a80654b24b1c70d0cc1258638787051a1d257e7da91ed072e478a49fcb73095a2d9a210c33107ce108449f495b8dda256a4aeca85154e296c3fb8aa481e703cc223495b8b1224c24accdfd08b5255e153826692a34d04a4f494f8bde4f0237fc7250dfd253602a820292832504b5b839b21192526005838c928f0b9ca5f4941a0fa42141cc8f60927f1a64286493d839a26922fbc5f708b524ee834906107ae419249cd653224d24de812902d07a6409a49ac935222a3dfc1cb911e926b24d41cd83951ef124d67bb83992219))) (q (ReplayFast.packedGroup 6 0x249e1398cde8877424c1e9908487830f0449842738ba610ea138c27104fe09cc86a4271a21609c48ec490f81b6160245dc13500b51ac618a8311051e4fca335c931296110ee03f847f0875045e08b93ee8c870324694443b8a4208f403f85730ff214f41f7843b0a172a3c612443badae391a211c8bb11850fe6a7e84e6827b23ac6e7409181de19aa03fc07f08fa024409e807f0e4e108cb47823d2da22204ad883f9082e0e4a211c23d130d0fe65fb9377132a19946fd43939b460d36488894107c60f84bb142398a02393a09ec07f08fa37dc048807f04725a8c20b8209188208cc09e8643172108e603f813d047e0d3420b823d1bee08e21a6c0912d490826104834d087508e650b85f1196632a42118c6a827b024403f841d2d490246048847d00fd02462e98091047a266409e807f2e561c9c11f85bf2dae14849e893d90ae60044119853b0a7a138c31981ad07920adc4938985246e243c69a8e5700d6376209ed68f00fd024603f850b0ba608f411f83ef0a4215cc04889871abe5b440359382812314f4b6b96e7167648dc4878d350d722d5a03fc07f01221ac432397b30e421a041fc832b027a56cc0d6938d027e56c46f983930b9e149421082391b460ff4209888d12e50e4e1c98dfb09151ac66f983f9047a24a21fcc09100fe1c84647809100fe560c1fc4643847e16fc4c295b51bfe24621fcc07f012208f411f83f91be608cc54886b115124f8c4d196dd05ba190c03582c514b1268e54289a300d207245c180a5018e1d64414960d28b92e0e1658b84950b296c4d28a8512da3e5403581f707c23e2a4d1c2cb13f11ac611e8df3012201fc1fc8a91170608cc60687210bae104c9f1897d1222006c35889a29be7024466fc5bf19be25b26e7cc872b2e33ca60dd5cb24921adc9204a8395060b741658c1a934708fc20993e313460b74165806d13f230ac39f8c269347190c03589a3058a5b7452cc35b14b1268e6e78aa88c87269416289a28c83190c3204b838c5601fa2fbc721020e19aa048c07f0ad615a439085cd0cd2041c11985f706660cac4c1813d170624bc0de81ef012117de11e85d31be624a4744807f1be6173433486730ad615a439083e70d2e4e8c9e880130bed398679386b51d5534f669e8d610d6a35726f9c23d0ba637cc1f78a8f151137ceb45807f0b9a19a408385d32dae15a42b586731be608f41f78d17241517de23985f72715394e1f08fe685a7394cb1f82d3027530761f08c1c924f417456889269cbf59c44e047d78fae2c0272bcfbb1eba4d8c7df4d239a463d72493d069256e418203fc23d124e01fa729d66f18ed082690e82091f7501fe03f85bf1ca6337c48c4dff9cbe395a60ec02f1839337e66f8dff14db2e445368e5f805e396e2be8c1c9caf464c1cd8f969ca701fc1b2c5bf06c901fe2a685d32e56317429084850a1a56c429e95bf00fd392e04683ca80ff5b5c11f83ef0be230cc6598ab100fe32ba493c9271101391eadf896a9c0f18c49b08e071be5390e28c802f269e38d69a2836882af1c6c0ab4e33837a0242718cf85042608348a54e2d8a5617bc14d4df79bee38b41ef83e1248138b683483dd20c938a69b0940b2ddd387e97b906d24aa0f8c9284e198e1e1cfa705c2770502434a703c6ed0a95380e11995a486cb2e445368cdf160e0d943e68845269e37fe7e4915f042249126fbd21f24360f8c82e4df38d1e4d826afcdf305ba357a6f9c9a505be26d26f5cb2505c625c26e9c0c92529164628c859106d526162f889851f0d2b4e91b923307c6418a548ca9115a5368e02c8c4092cf077c394938c8c831bb4320896699ff330463b82d917b9337eb30896d16ca348c1f0821122bd31fe2068c67816e52aa62bc931056d3106ad8838b1c4e151415b4c298b7602e4116496d92da2f3e7ac8213041a40fa5e6c06714512ee62e9928e97232d9490e4055802e062c02a42b392620aca583c5150a324912568c02b00623dca566cfb90422454255ccab70ac22ae2565d0f5243a491c0d991c894db464c7cb8211228525b68338f5d042240c230ac0670392512a307c61509d2183a494cdeb125229c41628a6c92530b741658bcc924b04f41954409a95600645c142bf88120afc16b8a8691ff2bf455c82d914e51e9603685631f8d18962d194d088132f3c1658a72863f03c4134413791fa1ed418f40f381e6116a067c0cf06660be417f86f30c4a06c46f981b9031a03fc15d8dcd172224a423e81c30dfa01f4068840d047e0cc4199833500ba5df420483a5026e249423987a4826f23fc09b4929819e0ccc17f847d1b9a033c0e186fd06660bfc03e80d1081a0be43798625036237cc0dc818d057611cc1988333066a01744b68b211c160fbcab58b5b2b2e2b32482cb230ac22c9247fcb211852345a3fbd66b068e584c6864629a49e465c935896120e1180662b8c86899f0c5c18e8c66819f01f4067830105120bfc06897471b46555437296d28627599446b830e826f2c8c590813701ca575c0d294b3165904de02e8b210ada039431440cf9b9a01f411880d1019608fc07f80350576017433f867d0cda033c29393c31bfe1124494828905d255bcba38df913163104a4b968b11fe59242cd86ef062218046d7896d16462c847018e0b0d721fdc56894691595033e336807d0462034406780cb047e) (q (ReplayFast.packedGroup 6 0xdc648c929281f71ad4488409581ee023c24e809481c70dc408c80fb03ba2144038807301c5214608c8e21124d0dc6bbe837101a211fc22980fb06de521c08f80730536032c11d823f10a212044c5825b0c862096300923484b7096c412403fa7fe00fc4b4437183ba03ec49383712d29249e22a816c86e35df422a80fb06e2501246fd23f1f8a0e6491140fb8816059407d48a1924e2d0a07dc0fb2785180646f959711c912862af8e3e81f707740ae816b08921284a4e803b051203ea250c23f2e2e0b9c178826d02d60574240847f08ea0aec2298361028a08c401d82892efa1b2c9d083e509421804acb88ad11ca22845cb8c771ad6308a450d597113d180611f88df16862c84450831111ae1a0c300893d10a61f8c3bd839d042a0dd40fa964c927b1c549c38d2d1775128649e9277220e41dc250925e91a7234c286493d91be50cc472cddb1b6d237e44788e517bd223e2b2856119991ee628b87b886e30dc446f48518a3e24f2222ce152afe0774222888f10a124f6b6f80e691cb158c66746458c8a24f231fc6451d6207245074313861e06dc0da932903e20c4c472805a8c0318fc5e044cf899e1802759c23d060130762be8c1c9d63191449e8aa89d5f1c2426e4ea9941a283c2568a149d4f59ec59c4b679d2e25dc1f08b669d2f3a5c83b4ea3a34e02148434b6796ce3a0a74ed0bb07c2406a741ce8324a53a6645e8f9a9d074aa48f091a5117a4a9a723cfeb1fc20f6c7b049bf937e3632467c8cf09623a0a49ec1d11279235672388d49d2f3d7c10890329a3f347c5224cfb898213142638cfa90771b9441d4201840220c2741c8cf0956326a6bcce8317c9235e1878e3911ad150e1028543276e35e254cc3191531355e1998d57058639e2747c3e70a961a5a745d6dd28b9240611689010ee930c60468dae887b0f5c21e4b698e265142456c4d11159265e2e98e709067023c4194909aa8e2422412c1dd18611c6638c89968b3f16742cf87788aff213430743fb96da2dd42568b6884bf097449882b7104a0fea0c9c26104bd05ee008857e822b05ec0c94023824604540114e898dce4e322fec0ef260217f41314e879c660ad2460c02d11812ffe28186492c392f7e686959719452b6e2558ada97b32ffc5ef831917b13a0e0e889e69d0307444e0427184e2470a73fc0b5048539ee16f82cd13f139de07882629ce75a144e8414f809a053a028d3030d9a0142472c8d30626080428644a187b223920c1c4a1094608040c148b5916a0bea733c0131cc73a642818ec29caf55a41e54e4f81661032723c33104c50d3e6578cb1196631ac1a78ca8929335c44a44e35872a3eba718cfef1ffa0e547f04bfda8fa2ff2713d111225a0e6c7bd4e178ed2000a6ffd2f925fe016a089c1131bf922ee45d8022988300440f948b5926222d202ac055188137f60db81af03190c36ab48e390795014e199838b17fa1994713838d0a06014c1864df3881e569415c4dd3854e0aa418686d703893646580966d1691355e1978331163534d623e8574953f29340724a9395260c5c18e8a9e88df19dc0ab4051ab4a080c2a18051081d0e26242844d071211ba680c5a310b931366fe94d08c7f34346808c4d0c7e20140fb8aea915b201438487131a2116f62de83e6816702cc4564c5185e6090a58ec3171639312696f929f0736402241dc6e70a9503ee07d883a916b22d417d463f9892314431f8d089a53106c28d94d499bf019c9b445bd899616f2647c0851ae917f62fe94e8861b0714186831e98833644103440584c61bc413280f1080a588a610cc2904852f3e3ba824295f73f5c928839b24ed2a1e35b8b7315f627445ba878d163127ee543806713f502fe4b8806d00ce02fa596cb2d2cd529be5378a81063229c25cac5610b892e462b09386970b55ec5c2425f84be1eaa5c2c205129a2cbc2654b8381ee5b12596d4730b892c5e0b58ad1a8ae033a542ce17088d29b65ca81f7184103d607a826693470b9c17280ce92fb04649f3491987aa0f84967491785be294a37cc25913921bb4188462f9c6a164a213d3b91fd60f8c7b0436586325252139c6f907fa25f20abcff925864a341cc92a88103083c1098f9080ff0204240807e810301fc040811900fe4fbc04040c982324fba040c07f08fe09cc064836500fe08f40ab871b0d4608fc2df8081084e16bc48c86c92a161b2ca588c2505862234317891692330fc448c82092b6a37dc1fe84e71086212498b87d11d7a3efc91583ad242d020613980c906ca01fc11e815708260204a8594b12dce0b0a040c3cf0e361a8c2df89192b6a139c4248751079e1b2436588ef275a0204735809b15a243a20abc71b2d4637ec9bb81571b460b0a1b2c0c900fe0d9411e8c392a1652c248bc3fd122d249ea4a8b288d6352c416146439a520b7c1628b168193249c0648273047a3e54139896d0c861ac24c2c06b1fd11ac65aa82df1655190e1f183e11fce08348b7436584e60d92064c27300fe08f44d18a6d130a5a3c1e7823f0b7e3e541a08e310afa190c20986b1269e210c98d909506062c945908dd3019259a4035873f16591ac628c85111fd208348b84643868208f45fb899329620b0c358864294db09cc4d183cf0b7e25b453695b494b3355c9a749a384e601fc11e8927187233fc9ff82590d5a0d024c2c273179d) (ReplayFast.packedGroup 6 0x34411d8231052600d4b619355101e0f249478a8908fa04f24b4c23f0aea19cc36540c1805e0304a76495985ba293a4a7c03f0476033a4a4c2d72a3124f6068803f13360fba487c90f1902072c561490f83a6338a481c53d1dd9095e13c82568f3f05ac06743138026006403c42f185e201f2156c47d08fe0bfa0dec6b30c1e1e7c99640558d960154189841f05120b9411880cd01a606f44bd890e837b1054481823f083e1cb415581bd07da00fc60a41bd85560ab40e2883303792466036901480ab065402a475fa0aa42b482488bd2155110e1f08e96862700fc3af4055847608c401f823f05fe07bc14480d31232243ca3e95a508861b2c18995ff0e5a015248cd77d04620a2406980cd03de00fc17f939f12060c4c01f82ff273e240c48c81c5047e116c5c1888d1b5624f459d4919807e0bfc9cf8903055608fc36589190d5a241449ec94107e624444b08e829233006c5b38b3a8efb38cc3be490f807e1212485c5631a21240ead28bfc915f3f7492b839b24fd223e1fe801a910b11541f648618b465c0a3bec95b05711b5e36e95aa83af075ca4e818c8c973d6c7a28fb487830f044ad45bd97ea2fc42c78bec8b030ac432594be8af32c0424fcb1d165111166258e4688774ff44b1442587fe038e04780e30dad0f0eacb8c12869f0e34a12838a863f36cc5a38561168909962be805284b74aac80c8397258909062af865e83bb401c10992dc837b24bc2de4185a92a33320afc08f07910446339857481c7127c1e540818102403c1069180807f102c01f40d585d6032ea5886e5271902b619c80ad2552145c95340ad8a22144c955407380e6445a055c3d311e501ce14092aa80a7145c2cb9345267500fe029803f037a02ac056811101965012038c8f7247500fe02981dd047609b411f848101aa15d40398071030a056c0b1847f08ea038c05e80d1046207c40af82412b8200fc6d7844504b60fa4947834f1b56446c84e88f725a9057e11f84810aea058c02980e302be18c41f78a8f1b56309468b920e82bf014c071815e83bb03540398071030a058c240847500a6038c0ee8145047e0344118823b2a965ceca4384f909fa559c1328333063e4ffa132c57505860994b6b960715960fbc6d540d5847603520afc959053505761a08acc81ab077406a848108fe11d402980e3028a08fc2bc88af0462057c08f9405087605741e186310c8615d4442896b1b9e1804ada86b9247d0f0e0a29405047e1094136829b03de218442f83c32afe1604321888482bb08fc2ba815d261a050c6d58c25241d10ee0ee88af0c861df20afc05303ba08c42bc88af01aa120423f847501c60b0c3be843b02be115c3658d56887708fc21283f10aea02f4a0288851b5610ec7e3921d20ce4914986802b1daa48aa442c5750c0259823bec23f0aea07744578145017a0f3c9d086011d263f1c90e9245129a11b48ae82091215057611f8575017a057400d8c390c0116062ba8dab184a16022bcc1dd01aa120423f805301c608fc9f9811f08ae15d43be8cff110a10946a1888d07fa055c4a0801b0af209f46f7488599fe0b0c11f85750d964e846d181571222006c35a827d19822faa3bec23f0aea1b2c05e86011bee419c922923f241e572c6ec8d512e422ce2353c88f199d160690e9247247643d406e85808877350c104896a80a705ac0b28052836749dc7eb821122c9024e4c78f9880a70aec0718145047e02f423f848100a60bc414b82892e2e024c30086a703663a0c10a843b11161d265c0809883672504842902b215a06cc82a473b8a361cea353c01b17a910ee741821507c20dc20aec01b1775024e11f80532e2e0a2414b82f104da120423f84750576038c0a280bd293e024c741815d042a0dc444587d30ea60f8404c4371a09242b445e9054842b46f4855913d25de4804016954482bb3a0c883927f23aa2d9c4874093847e1802029c23b0576024c029823f090215d423f80e3042a0dc4300815d08761f5c83b83e124a510ee21d8940842b08fc240857508fe038c0a280bd079e085430087d702ba496c92987491fb1085600d896906062c6a0aec9110fae49f2029c481047e11fc396868d066615d40ee823101c6057423a82bb017a527c4a48053293a0fc41fe8401129e1a9c37682a906222c6c4bb86010efa3a0c0158fd8812708fc240857503ba08c4071815d08fe11d415d8093042a0dc4300861b8af2421485583dd214915e621d92a707be4ba221dc3e307c24a821b8c23f0aea02f44b5801b12d22c0c18b8b2a842b1a34199823f0aea0aec05e8949293a10941f883fd042a24dc30095c9005256ec21d8ed506e10856a4e823f084a0ff41f881b70d461a342ba80bd1b561b2c30d8553127a004c0128269060608542bc9049110a424a2bcced50af21464949477d9d2e3b5492f45799c82025c8d74215a37a221496740938d461a34071848108fe11d415d83cf27421b2c1f686030c36154ca85800f0022004c012838d047e15d405e89190c02024c46481f5042a1df443a865f199e565c63b4093817a0c0cab483cd0af2240c98391a501264212481d1bd120642aa48cc3f3003624444b4891906060c1428c851104d247825ddd07724fa494c7ec925b07c21d224b4c941126a00b41f989411a92244249ec61b0c5a542c2d98df2923324444a0809707e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34070824f0d120e6402184e90a5e05240cd812b026201bc7088211110603143ec8791272239f43f6884f092a55941ed819915d620dc357865306461c542b3419989d21b4431b95410acd05263b08171049e0ca426380e90352052400140e182e21a24194839909d2022c29784c709ea038421a85e30f6220f470887df0f16219c108815103522bac19e83230e0a1c1c2b341518f26513a006c399008613a4045852f03d60d4c263873d001a1cbc3c487b510821f7c3b093c510ce3844344863d1d861dac3aa87a10f760844575944f0f261e540a88307060a0a142b382130ca61c1438885ed06460ca40cc428586a6022c0f580430e7a1e249e28305060e219ca2787930f22202400687df1c2218f43448aeb06060ca439787610e961d1c3da83990bb2131c38387150b86084c191826d033220dc140828300de119c0cd80c51cfa47f49b58f2122690a0e09784668333177c230828703520524082415186a6022c0f580430e7a1e2443384e9289e1e3c3d68791101200343ef8e110c7a4f143448aeb0e5e1d8442083990a5e05442b387130e0e170c1098ec506a6022c0f580430e7a084c3c493c50e5e1d84141835303d6022c021872f001a1f7c3b0881f02060664939844d221106667088431096e49e20a8c353011607ac021873d0f12219ca27878f0f5a1e44404800d0fbe384431e93c50d122bac39787610e8e0e6414286070236194c184806f2a464cf40cc815086130d4c04581eb00861cf4404863d0f124f14397874b00ce0c242f5846703360314387870d074a557c1d386571d9a08f459446578e0a195c4028ef119952016b34823d1009195e6ab814286131c14387870d0c7a1a2441b830926ea10bc0b786570e0a2ca4a8296691de2326a32bc6571c2608f4766ca5108fe2daa709c23d1c26332232bcb49047a0764a808c168c0f195c57542858492181c10982848507092408282829d8b384431e812f1d8a17ac2334ec59c221a2418481991d8a0546097810b02a13b16097863d050a177c2334ec3a7220844a274ebb8062042c9dd93508bfb05f42fe830e8a57146c30940f58a5603d268bc57d26b24d3a5ffd23720c6482c91c90ef1b6248c246acea71665225612e8bfe85531b9415488d4824707640918894862f345c5ab8631062d2c7e38882df2b3524864908ebb16a924865958b1f138a08fc5a98715007e292468b8b5705820b845a8892108e22d32490c03f1492248420c8b3b1696157cb084ec180d6086a741c2df05ba2d542408a48963f2cac18b8d1716ae5b945aa8b1f1d062d425b3c06d03961c542b196cd16cd3aee68b8b572dca0c5a758c47d16a13a0e59d899b08fe292258fc19f16a90c5e5958b1f062e2c0a727c2331731391e0528e158e1e01aca404d17acb22caa2bfd33b04fe15fc3e748cd9c66256c15b456f8ade38547cf456f919a463c2b791471a2e08448d74d17847e39c2466c56f041a451a2b7cd17233e00ac2b7918f1c8e09b472791af0736233413693ad051e46cc8c486552701393e11f8e4703e2185a723ce4f235e4f440078e469c9f15bc109918e8adf411468b919f017a46c41f0856f235e1d241d648cda18e052c4664d179a2e149c9d290c7278609b4144918901b602f4bbe83cf11e2411268bc23f231e345c10991ae9c8f08c4a554e1581a246b22b7c23f046214fc103800f0a424f44704856e9baf15d4a01807e9acf0f7498c48f58ba61734727429fa0b20a7c47a8fb728e2480c01a83672396083c8a7807b809a01e603c803f00f5254601a933e91eb23d47a2920491eb462c01391f5240a23d48f285191bae1f341d68369240614842e98d6691eb4f0c14fc29f23ca0d9c47a429f92a247bc82c829f1f6e009c9028f450a320e5c4398e830f9937ce29096de8f3314f43cc4951853e3edc1b391cb12a208348a7495186ce25449814d67872e15c429e91ee853f0a7ca2a91f4853f0d9c14f4d45827a359a1b3cdf31f6e0d9c6a28e4724064f0c8f283971c29391e6a283671be63edc1cd93c323c9351690290591e8a35148f28519018202148c54d45a7860d9e6f98fb7052a0d9c8f28e4723b248148ff81950d963512741cdd72315391e8729059240a09b47a2844923f201ac47b4367852a4164902826d1be63edc1b3839b072e480c70ace0b23dd0d9e28c8f4521ca0d9c0604e0b8a4214f49fd4df3a40a37cc8f2918b20b23d140178de69be7376c901851123b24f0c14a90e520b2462c7a2802d17fa1ae48ff40e7a692039a6edc13d2951376610189a32e75375e04296ae9ba7557418287870f660c826e7c031005e40ba6dbd057097e40b26b5ce0b2c8643e24aad6e712aa1b2c31189989aaf114c36545d78e36175a6a4cf7b1ece40246d890068cb71c4432d4d43847e500c03e807e9a2f147c30b4ce38b425c0a625d6c726a1308e6d18e6497fb557ca838d9881eb374c07a406189fa13e40304bdf806a5bc25ead2610d66498a5e0c4a1080d2eee1d39484918b1c245c088c4970720a40d2947e9247178406d892297030694a5b48a986ea22a25b3c2dd068d2c7620b9376959b04bcb5c499b839201a438882e12e3a522a1aec0a726da0d743aa498fa846081a09ec23f027a5d7c239857492f708ec54449698476220249ec32f0666220209ec23f1bae24f44b485750cd239c401f956f1336) (ReplayFast.packedGroup 6 0xc1447e878927891e5628c8d9c8f27361c515478781b634c239dc73b083510e6b9389c283770a5458b81bb1f0240b401391090512438c14b806f04da433c182878722721adcaaf843906411e1e1e7910921c6433c182902d00de44e436581950d6e0f64593830d224d1cde290977a8b53265c0dd8295225d06ee14b829500de09b40dd86b50b52003439b87778a2e184ca0e888a8e6f0a5439b400d852a003439bc29700de06ec144901f117a4072006c00d0e6e12dc2d48297052a01bc0dd86b50a2e09b415d861310d221ac4328751103a1edc42286b522560f8c3e38099097a19c41914737852a444414a8737222a0a2486b85a9001a0a5c03781bb0a2e2c5c7bb8777221a0d4c29790c503da15f49ef955c8eef0ff402c8211216d1cde14a89972221194e1f283088b530a5c14a806f03761ad428b828909e217842ef901f1e8a43742cb88490fa2222c22490d6801b0a5c14a806f03761ad428b8289001a24dc2d484f10bc2165c80f90db21ae212401787d12b8916a614a800d126e0a5c03781bb0d6a145c136861310d221943e888450b2e15ec813888b221d003614b829500de06ec35a851704da00342f088bd0b5215ec80e83db0e6e165a2d4c297052a01bc0dd800d117a431a006c295051206ec80f90db1e8a0a5c03785170d6a15ec2cb88490ea21e4c421931b1c820d5413690bf11e63b2411085a901521e1c3ca90b10ca656947b890d9004e14bc00687768f2b06ec14a8289203e3d1414b806f0a2e1ad42cb884326363b244248751032a1b2caaf802703ee3dc44d18b188f27039c7b880271cfa437a3c8c6b50a2e15f46cc88430c434c6c3cb86208f0f438489290cd060a23ca310c5e11bd906ee14a81bb0c4244022cac04f00f106ee14a9023052e01bc14490d50bc207b428b90c30afa1e1c87d8595017a44043ca857d26363b241108793220e1e4485a853103761de487e83551cba43fa3c9c5d318a23c1a2cac2950f0e43ec81190c30afa3dd414b806f051243542f081ed0a2e1e4c88387a126363b241108595216a06ec70590fc83770d4c0dd45958a4e0a2429f859527ba38244b247a18afa1e5642192f122091e4e01385e1042242d43c8874b1dbe307a3c8d31b1d920884ad290fd06a614bc3bb4787852a408c8618f75052e01bc880879107361e1a3c8c0850a2e1e3e1f080c08f0f265c88342ab855625323a3d3910f464cca3a0c01b02ae0a0449a468f8d1e1b2239ec3e325ad1b4622490a287af0f5c368472f81b61784ad143d787ae0f6c85246d1a1260f8c96546af8b9e10b2344c5192f4903560ef80d48caf1c74a0542a98dea0aa2329c04d1bb1191615d895483030604683463f8c7e18de26886448c5f04f403e460783a61344b24803f1d0117ce44f86ac81ef03dc54245eda6f21fda204c40927b9160e28c862e89af1c6c71444cf866e343a186d3290619124e34284ad09250ca62678bd882ef05dc63c8709047e28142398d2b18de120415d8cdf154105de311872102ee502c63841778c463c0c0bb869518a905de0bb83290c4608fc50281d109823c0c449891317ee11cc15d848118de2a8409780672a321dac3b68741104e029c26b8c6d0956104c6354571aae22e0ca7f4567879630c41e244618e1a1c1c66b44358c561bfa1d6c0c7274e22c21d3c3a70e1e1c4463943a7999e1c5c63b433d867a1c543858cf6867b320c3838c86860f0754428406fa26201bc88c9141060e0f7489d4307874e3e0c03791192282146419e90d1060e42f4108913f0a4215c4817853d22420e5c2304307874e3e0c0379119067a13d489f83ad0f924c5c0fa843522420164183902e89eb148430b443580de44648a08519072e21cc3e688450f921f5498d857d06a214bc7638e110eee18f481784351d9242542e18c591b310c1e037911907e20ff489483d52ae501bebbe913122820f94894857b00de0c1c7c1902f004e44ec22488bf226d01be03783a71f0501be8a0913f205e01bc10990f880df009c15d93c300de4cac868955d0f121d4489d83e32abd12de1f2977c867b13d48a083a71f0616fc10982110a2243e485e8e03205e43448908399067a446425b95592636210c76f934e89eb44fc2e9913089e700fcabc44b780de0c1488544619b9e0f8427943a7874e0c1c89f913128aa12040ca831e886b15f46e7862e874f08fc2df8307227e45042889739217a10d41e783a7223240bc88590d1269e210c98d955d00de083c87c43a7860e44fc01a823f2de244842df91410a220e9a21ac035047e5bc489085bf060e44fc8a085112efa44641d3c395067b43448178dcf0afa0f8431743098a4e37e2183c2bd2261039e09e80e6857b174c143c575050b04f44744283952629ba127c503126254b42968268843b43d40169066833352ac03f4171927e2daa0a8c13f0561052635c92e0826317cc2588ada8257475c35991d281d309bc13e829e81c3082c0fa8333065e351422a88b700fd031660d9213241a1acc908406fa7861554144829e801b00342c1808b098e0ca4344824f01c201bc062821d0f121e1c3ee884d1c2218f441a885d0d5e194c30740c584220542037c00d01c2203403787d51c2204c415e406f901a00340708171049e160c045876100de08743c487dd1c2204c431e80e90506000a037c83d0f621d2c3a387e70eb6)) (q (ReplayFast.packedGroup 6 0x10c8fe851b06d61f4c3db87c90faa1adc277941f0e76232c19184eb0bb61c443318384826f1ad47ad864b0eed04ce35a8517209a155c5fe918682570a2414b829f000a1b2c09b91d723aa04ac8e98149239a0f740994149800a5df209bc289052e0a7c09b86b70d6a47f209bc26d051206ec1788005052e0a7c09b8149052a5df412b91fd23c60f7c6db4257aefa095c1ee855684af3d148294149852e1b2c144829f000a05248fe86b5026505261448297053e1b2c00282950d6e0522099ccb50576159467c82f305d20bd423e8473190e310c5648cf319d204cc2a74137a3f648047d986b70a2e00a427791f70892478409b88b907ba3aec1cb85d90976035c8f5848712dd05260ca8b56826f0f74adb87cf109a1f34422876480ab15ec043935b2a0e39aa002c3cf05e20a5c00280551ede0a5c17890191fba06ec144829f005a1e747d4405583760a2414b8005053e01541e7802924da4b8406cd0a10f3a46e2002c05503760a2413681370a2600140a4802901b2095c35a88ed124611248f842578292001409b805503760a24136825706e31acc93342578052144c49191d081b3036412b8055249d095e0dd81490052001409b851301b20154144826d0d6a248c8ee414981b201541788fe3000a0bc40a486b30d6a3f5a0a4c1370a260bc40dd828904da05247d58923005a3d7a0a4c00500aa112417881bb051205247d88db11eb5052617888bd1f4100160028055052e49ac3a792d8800b04dc289805505e206ec144826d000a00a449191f2800b3ed47ed8fa70bc2248c3099325000904de0a482f103760a241368137240249f480a80db0052042c3b0879704ae0c148de413782920bc414481371f663f6445e8fa4826f06ec014851701b20524144829704da04dc49186b3042904de014851723c2475435a88ed089247da06cc055051206ec06c83cf26761f4c3b4882d23e604dc0dd80d9079e4cec3e688450f9e21341368764826f06ec06c83cf26761f4c3b4882d00aa0a248e840d982920a5c19c81bb06c20154178828904da0a7c624878680ab0bc40dd805501b204dc1b880291fcd0dc602a80d9026e4a8c144805501b204dc8ef9251079e420c3ce91a2826f0a5c0dd80d9026e0a2414f92ed00620f3c93d90a906cf1e748dd42ad873634c209bc1bb01b20a2413683cf26761f3442287cf109a1f4c3b4882d23fa1d948e940d9852e052402a80ad079e0bc40dd8289052a09b4365822b032a0fb41d2813726a23aec3e987cf01b6037406c8769109a206c14f8003055a1acc98284bb0c1e12f42ee849910265542156d1d724023ed435b839b169104de11586cb015a09b409b817724aa478c35b892282ef08ac13686b312462d248268fad00d61ee209bc29f24ae4224955879d235101560bb80552d160a5c3658149079e0bc40dd828904da04dc10a831f0c9e0ab41b3927b25da42a43d691ba855b144c15683eb0d6a23f46e191fc855b41d46e391d2842b49dc97586b525d104de09b900f25d647ec97480290a2e248a02ac1772d160a5c36583e502920f3c17881bb05120a541368055055a2d2409b821506e215141b38dd3237d085648c82148a8b0dc43dc8517005a01ac5fe8fa4855b06ec144829704da1adc35c87a106cd04de5a4856316e501561368297051206ec17881490be601540bb968b07ca0f3c15d831f055a11f42b18db480ab05dcb4582970d96052417881bb05120a54136832f066e0bcc1728055089208bc18f8545026e17ce7ec927d24fe475401485170d66248a09bc14905120a5c3af8149079e06ec144829704da2a1c09b8367060a46fa2a2d2e324ee4bac8528db125d105de11e8177083a104c11f968b052e1b2c1f282330a8a17cc59982bb13962dbc676806b2f8d17ce119823f2d16149c01d82bb0be6565c3be82ff12b638ccb01477d85d211cc44f45f385760bd417395970fbd1516b4582bb1b6914a60338ab4855b112415687b482ef104c1f2841d047a0a5c29382890892215c0bb805906ea08fcb45852700760d841448295057624043be82ff08ea36d444f85292b2e01ac4e5417780b20dd42df968b052e1b2c1b08149079e0bc40dd828904da0aec17982e905ea11cc119838b0a8a11240bb8e9703660ab647e8849107905de239823f055a5d842f98b4316b603940bb45f38a5201ac03689b1153e2692294c39f113e1f84acb87f516ba530457a42ad9642565c2f9422b805a20d20a4c52105120524738847d083a1c9cb1684e3055a06b44b241498fce14841e781bb05120a5c1368e710b7e05243e3927b24f2474c33f844903da15cc93792670a5208ac1f2925c8f8f0f3c3da88fd1092112441e83e524da1f1c935483d907a49cc27b9260907b139c3e38bd509ee49d23dad07b20f21124471907287d7429c35a90a8829339c42df87e72d160a5c36583cf03760a2413682bb07d60f940a490a1107a427a0a4c8fd0f6a2104427814925b5213e41e86b725b10fae2e983ea90832dbcacb8322907b1ad428b84e71092211c47e884d0c262c2c2f0844920a120de28b81bc906b00a40188f60900b08b412147f78a2e146c92a47e7932e0fba178c79f04760bc23efcb3313822cdc1bc8b0c8ecb1ad428b87648eef1ddc27880528fbb00b406d85e1060a4eac08547ad81b600b4aae8bf302151e868e090af25a6) (q (ReplayFast.packedGroup 6 0x38f46cd8eb51e9639b4017879c821700d428a8149005e042c0b48eb9028e03447554169841605a41078e4882d305843ce8e9482c3083c10541498416083c6bb410b8416083c71140e182c2033a04bc0971a261bac37986c504160cc419983351af635cc6cf8da51ade1ad41828a6c812f010406f83390dd61bcc362820b01c2025c7a5810b041e3a5204bc03507c2025c71e824b1e9e3ad49ad86b51086099498d8de32aba354c736409787c200bc19a832f012e389472286b50292090c2df84e710921f441b483952de238ba0a4c333065e00fc4a78a911c45025e1f0802f028e02f40688e61012d051e2be820b0a620f84017835103d20cc41998335065e090c2df85931a2e160c42185d9072a4c6c18996f1028d038606f804106720d4410581e901c20f840a48d591a5e358469e85310afa09949ab8d250bbe11346a7414987c200bc0818e3d1e9e3ad435a8bfc8207084410540e184163d2c1088d5c8083037c10581f50de61bf40e186eb06660cbc095813701c2174caa98f07100a19ccb6081c1017a00fc362853d020605240208e251c46391435a8a9082930ccc1978e951de60e5c9f1404187c214641058041005e0d441988333010a307c47d8d750e96035c1cb931b028f09ac752955d1cb1040e0178d2f1aba34f428c96be81c304dc10581f5066a0cbc081824300fe18bc2408103041607d409b832f066a090c03f8313036206e4070818d28e20cc41998c5d04d60a6c06f8333065e0fbc4df8c2506620cbc73c8ddd062d04de199832f026d04ae199832f025604de002867f05f504ae1058d77041a3484aa98d8c82170cbc3cf4103827a4e3a06cc005278502260028553002656ca039c005278603649ed819501124a8c92a92ab0d9601cc35b8b08811300149e180d9234e4f6c0ca9255210e51c47f5810b27a2009400785210cea0224279812b22e6478c02080db04ea236c4dd8ed700ce1d84081410586ae037469940d981b208f473840d9800a19fc1808169028a036417d82a7132e551c9e8800f0026398c09585211c16042c01293c327b651c42ba88e12e562f4c2e880f5049e38ec6fe81370a364cec3e98769020a000c00482811b3a41e209bc25b0fae4a0206cc67f000a4f440078521011215d4b9580d8825700149e88013055219d4ad9814709e658f4a7193d70a5a06dc402410ba7b6265c89740d9847a22d2031c5f100d601b44d4400581b2018c09980050292042a002c133000a1cdc12b804306a6036403181bb005204ac06d81ed04da3a8c699410b9c164a2a06cc0d902661484031826d037604ac12b80290e020e5c28d80db02161d9c43495570c9e15cc29e89972569018e09980630b7e39c2031c0d902ee04ac13680630afa188414a406384da06ec095825701b2145c0bb86b5026617840148149026e14ac3978863028a1e5c39c829d0cfe018c17f413784da06ec095817701b2145c1789042826704ac06c81770376095c14b826d029202b40998137055a1f748d342ad826e036c69887dd073646f209bc0db21560ab4843413382ee036435a8297029202b409581bb04da04dc09986b5097e421209bc17701b21ad414b8149015a04ac2f08257037609b41788137117a410a09bc39b026d0bc635a813280ab0f6c02a429590865cf206cc1bb04ae04ac06d8005052e09b406c82f12efa4bbc14a92aa85e30a5c06c899725c10a5605682ac81b300140a481770376095c014812b052e0a5413680d9132e02b417840d9852e05243c181770376095c01480d902550bc606d86cb032a0bd435c82f116ae0f8c84442f5a54a42a41f0836685e30f7475d42898a421e620bbc177052e41ec14b81770292495c144928105e222bc28c81bb0256036c136867b24f50a2614b8177132e49b20bbc26d03760bc409582f502921fdc191836b05120a5c14a87f70d9605dc928436b81b60f8475d432382920bd409581bb24aa21b493c42f5a0f206ec09582f5000a5df412b8e0b20da41bc1cb8d7c85eb052409585e10376095c01482f104da41b445c8afb1af9095e17880052efa0bd47e682971fba06ec136812b0fee036c75d825705ea0bc4002977d1f9a0f847af42f584ae0014bbe81bb02560bc414b82f51fda0c8c1f08f6e86470bc414b81bb000a04ac12b82f504da5df47f680db0a323aea055c51901550bd6bbe826d0bc23a6401888b9117a3e8a0bbc19502ed095e1788fa7052e0bc480c81bb02563f6c13687dd1ed904de018873a826700b4491412b85e20a2409582971f56095c14f8005037609b4bbe81371f5904ae099812b05120014bbe899723ba0e5c70591e6826704ac002873705ea06ec014825705120a5c14f813323990bd60dd8289052e0a7c12b812b04da0aec17a83231c16393472880290a2e0dac3e487d50a9a473c02183811c02169c275853526fe1cec35586a514950c8e0dd8289052e0a7c01482570a2e0dac3e482f50f9a21143ea826d0d6a1cec27884eb064638046b391e88647382c09542f5837600a412b812b0a9a0a2414b829f04da0aec17a8289052e0a7c0dd82570a2e09b4698800900520a7c28b836b0fa61d4c82583e101350bd628b88cb06d61f4c3b493370d6a507c39d86392a4613c4403886f12c6164212bc289057609b40dd8297053e04ac2a691d705e23ed401480050e6e478c705895f23da) (ReplayFast.packedGroup 6 0x14dc1c387d50265010e0218d6307021f543e4804d01ce3b846d384eb805e13da026c0431ac6013470d8f51041e13aa026c0431ac600d4794804d267d0e0601a84c7098a0e0401e80788087369c26384c500860e043ea87c90fb21fb479480271d7a3c4427b84b71dc113de28c8e7489df131c2628043072e0e021e9c3d3075d13ae58b8e9a899b08bca134225925208944cc44c997ee264c6958c0d04a912fe04280870add12ee55d82dd18f112ae01f823f185a00fc11f82dd058a2a3224ed3b304851266005838c891b1044a52448780d2072441388290eda1d640aa81a5049504ae0e7812a8557542c2a5868e837b456481890b322aa13dc8ad40f7879e2c5c1848df7079e0c2415580f706760416107903907c245ea07bc3cf061200d40689455037a4e6c0b180f709f61494370888c81ef254401e945502c60514068939b006a5bc40de82ab079e0c240f9826d01ee186c10781051d3903de0ca888d093a11d407b41058a2a041481d9037072a50b2082c03107c245348bf81eb010a0412155c3cf06120aac107861a855745cc81a83e322dd010602082aa88db0104af540f5808203d2233c0411ced10a60208e8e880b01042a143eb80821012048c04101210f9e0208e2c81e7010407940f1808203c21d4c0410b0d0e16020892e86fb01042644377808211b21b5c041120d0d9e020892a86af01044a643538082243219cc04106f9002e020800a84ab010412a433580821bc2199c0410dd10cc60208598865f01043634323808217ba18bc0410cc90bee020865085eb01046b842f18082182a156c0410be90aa602084cc853f0104246429d808210a214ac04107cd071602081c484cb27145aa8b4b1c322d4212bc07d0902095a12dc3b70d99095e03e815b0a9a284c2ba8c5d2e56096c301851d1c1e095c3fe853d13f20b3432f887710560a54132429780821c6c349860a852b1d0c4e0426580fa059c02e8a0d04ca18cc14a8a0f140e1c3c25584d4852b0104189939b082610340db86f71381096e6a280e708b601f423a8a0b08fe283c2ba82950b5e096c62e8a130626039c6ed854d085e111c14b82cd13f252c43768f0707522a3c50342978c721c3c3308877101a119c0cd95aa852b284c03e854d00ba099212dca1300fa153402e825b04cb2824502847f08ea283c505870f0c720dda12dc53f0aea01f423a95671e0e043212bcddb0a3a38dc62b4199a7a24f0c0078198849f079448f84110e564e3436586c908a6154c00888ee84970724a5e40fb82ae03ec00d42018a8e0802114c229053e0a0486b8f7107364382114c27504ee01ba10fc0671545082e02085cd0bed07e60e68b5083db5a6c2af86d683873b5c45941bf806e16520dec041007e059c32841bb814e029457941b9831606c61db840e831b0a041f086b50eed0006000821e80c3001403081f282d3001414d4137800a521a086c5af29ba31fa006c10d21f65df4884810d21f600348738169220e4f0c136910107ca43fc88281370a2219540de4169821a43ec88493c304da44041f28f0721fe4414327862b02d105de327862b04da05a641b806e826f114c037410d821a3dd409b9739021a3dd40b48521006a04dc317831311c244043ba8f070ba63c7a0b4c10d1eea00d409b910702d20e54b7890fc82d3408c884851902d200bc1b487d30ea639bc8614169a2120f84811416188fe10aa099c7c9111504361b0805d021a0e5c1cd90fd220e4404705814900fe04ca0a4c5d309e90436884851920460f8408690ff010e0302086d1090a32408c1f088730f9a21143e987530f921f5498d802b074a052485a90c31d924d3c60f8d99044202942d1810d0e0e569411490fd27223b1c6f84149a202442428c902307c221cc3e688450f921f5498d83511b7a37040f48211220e083487385a927a2430c007857d1d924d3caac8d99120607e42d186870e0e43f43bc931f0c7a21f209bc1370292441a09bc13721f608fc09e8f750266442409b90fb0a3202f481190c307c2323a0a4c1491eea408c884813721f60f8428c80bd073635d404290c2829303448804137847e04dc883803b27a209b42ba977d0c9e18ac03791090a2e440488283e5037a43fa0a3c51f2dbd04de88080d11eea4f0c002821321cd003600693c282670e6c1cb91071be643f2095c565163d040e1968d0081af1044271409783aa076417c4041808200ec06b820b03ea1bcc37e86eb06660cbc9e1968b16c604cc08180790032025c01f811f179e265422484b70c8604ac6bb8e231b723a3474888c11d09025e09580d700fa24f411f8e93012e39e2081c12b01ae01040df81b1124e24f40818e92826704ac06b95828207040c095c0d90081042e3cd8d6c81af04cc11f8e7101ae114c02040d78266010428f883f026e04ac09980bd00820cc4199850300765df49e883cf04da0a6c13580d7021623c46dc410b8dd61bcc3618133007e042c1058333065e2a441068d3c826f11540204133821601040df86f306621bac0d881b9066a0cbc01d813704864f4449385d32a023aac5b180bf1a95042e073804081bf593c68f409786620cbc48240418082037c04b810b1d6a3d2c62f8d9b1c7a3954736410b8216025c0208333065e051c099954c828f0584081c1031a6d042e04b804101be317c07f810b1bba058479e410b8216)))) (q (q (ReplayFast.packedGroup 6 0x2d4a03bcb3b03f201dc524803f138a0de423c8b5080ef07e431d8b3b059e0f7c5a9855f00ee258c4e288790f8a01145958235167607e416783df16a618ec2af89630e8e21ba1efc1f907be1c4425343df83f208fc4e28565265d0d6e11d8b2a85ab00fc5244235846a2bc20fcc35b07be11ec25984d1149207e416a43df86b629242598c9516550d6e259835b16a600fc4e284b516560f7c58882c50ce10f7e5aa84b3096a2cac09c84b905a22c0c32e83de89730d6c5a984b3096a2cac01f8671138912d6259803f138a074416ac35b16a61c4c16a8b3a86b708f459d8b2b047e2714259823315e201ac1ad44b39d622d52253c23d165511ee11d89c485ab5c1416a446d80ce5792235c43716762d4c01f822f138a2bc4052970125ce214c0fa88710d3a2d34afe878d162110de59d82bb27662d44200840985c62922200c03f138a08dc2008b52846f074411b8e4715e11006387803f138a549c41488550abe4e1c16ac22f15e10b2619b847b16aa11e416482d516a22c44581864d13920f7e4909494876b0daca2a43af83a2293a1cac3e5081d0b1e01f823f162a29441638b34871714e411f96c0870f103c3668c6687030814204898286ff1a04489864718150dce07c845a86471ff467043078092103a156c6c1060e12120c8c1910e965582132c0350a3a19cc22984571c1e0c8c1568ddb1a8611fc29e823f062601742e988f5151e0fbc13242ad9bb6350c0b3853b0e8650a49db82ac864718c4a3842898e1e019c1718b8129fd03c606980cd01e1081e26582068353114c03f410388020e2a003c0070205069e00381a88343001c41c41338e8a2cf2021cbd72f621f5a005c51d06461432003c2890266130c260804307be001c0d084b5102e206c3ff87cf2e86222c0d383731dea002c79941a183420dcc0d383811b960ff4797837f1b5a349c1088de508e2061a003c28902660f7c26384c3098a130425a8817103e206c3ea87530f9e3d4c2728387000e53b21bfc3730342069c1fe84712ad9010e1c08ddf02660a24021844b1e5a5d0c40187cf11163d0a0d3c46b0702010c0d3844b0769069e1448133005e0dfc1d741a18986130421b8cc7098e33f41b986df0342069c36a8395082a104c25343958986130421b8cc702660a2467583df08da0dcc26184c1098e10dc67e83fd0266130c26084c51a0a3bac1ca83971e7e355423a862e88db130c260843708d633aa21bc46d098210dc259846d06e6131c260841316b912ce23684c1096610de21b8b50896712cc2368373098e130420a8b5c896712cc099836106e610ac1db83ec896710b41b944a79a165164519446d87020652235c13305120f541ef8f04886f04cc14483e107be3d0a1b9c373070237521b9c04306e6112c78b437382665d0c400881906c2130c2608373096a3c721dac4c309823c146e897451e0104ce021845302650ebe78683b51e8504ce09982891da21b7c0d081a70daa3a8476d83e3075e1ae440f881b0ea6211c04c945909cd0f4e1788572826704cc14484371da20f4c2368b3a886f04cc768843707020a2426384c308d6076c0c7817f19721044656846d87c63b6a235c3811c42131c26181a70daa13046638cbb02fe583c236818f156a28740ec83f718e510de02184531d950f4e26384c309822cf45a184a716810ec635c8bfc875f130c26086b909710e069d680428513010c14484571ad10a2602182890f921ffcba1844b1b250a260998d810062365c6df8da08267114c021c13307025d4402184c302660ec46b4933510021fb4144977d07010a260998da107020a241e783e5075e36221d8c455070304cc6c08043026636846cb83dd1a3a0e0401897488703010c28d81331b42365c1ee8c4b09650dfe1e987eb2b890a266c781338266010c79282891e2e3c7435983b11d960e041bf82811d590dfe35983e3098212f440d8847103a21a43d4930485133c741f18d1c8267010c1448517086e00bc1f0944926a21f3c40d84f71e5a10dc0218289005e145c1f093510f9e206c27b87c90faa0dfc782800b1dd604cc277846b1e7e3554706813d2e7110de29a84490a260a2402185371e0210dc400881909ee3c1229bc4b70a6b0a240218ed107c612cc40d88470f9638aa289c0430512131c1ed8ebd0fde206c2598ed107b6131c75e87ef103612cc401843708923cb2235c4c7098a571a1dac087098e130c1da428985123b6c26384c31e8612dc7868087076b0f64ba083b4801711ac1fe838d19f60254270800a85133d0c02184c309825d5c1ef82890f9d13de1f184b2876b130c26083d909690ec626184c12eae0f7cb64438188a237521bfc3d5249a0ec21b9cd8f1e3a0f7c7654133872a0dfa021cf551e52010c1b98f1107fa04cc26384c3098232e465d8657197e3d1c35c8ebe86e704cc1b98ee10a321a2c6d3437389861304293803b06e60f3c1d78f470fde0a2640d84b48267010c79482891ea23ca42638da70266358c1cd8ee1096e5df42248f111e72221475e931500dd04ce0218f29009e2542026cebd261e1a22021cf29098613142608efb008601347a8839507323b846b1865302660c22026cda71df6010c79484c3098a13040268d63072e3b84bbe84b7026711241e78f471e223ce41da88170969013677d84c7098a00d4073813d00f23b84b9c803d1c36) (ReplayFast.packedGroup 6 0xb745b343e987d235aa071c38501c5040e2a08102829f08fc0a7417b9a8615d208ac11502f50f4619b85ec868b0e1421243278272160217ac99911020a7e12c82b08433074470a41e3847e23a20cdd6b515710486b96972e815f1c24a93400780ee001c0578aa3158652540988ac9015e2a8c18e968b14e9041e18e9494815f08ec0038ac31352041c562822f0a0a297a003cab1015e001c08dc47d2da1001e23e80071352041c56280af15462f0456340af820e2b149d982bb08fa11c45638abf0d3a21d442a97010241001e003823b1545001e0838ac5000e106455e85a1066e086423e8ac712a6216c3e296d10235001e03b8107158a11f4563823b154608640f184712da62afc37186e7264e2af4057840d06ea527c0cd8006843304c4564831d063229d454b8077024a2e4a0cdc17f094a0bd42268e20800f2b1c31c8327020e2b140988ac90e0e2b04614868514be001c2d1880d034211a43dd819b068904c6a828076824308bc52f4107847a04845618aa3020e2b1cb6896e2820f04840838aa302620aec4b98a890c8e18ac6954131ab2e2b0a090c107047e26a455181cf08fa2b1cb688dc90f861d6c558812106b62af2083c10708fa0862083caa3158617340988669020d04c65518ac30e2e08fc4d48ac707a235fa083c5690ad61c8414f8295020e2b2434b8a9702625c5210ccaa32da208fc4d481cf158e37243e1875b0a9a018c10c881514bd08663e1875b0f7e1dec11f89a91562018c0908219157a10f60fa8c28886f073c0e48aaa87bf4ffc3248f20868b0d14a4683de860f0ee4216426191020822059c42b016610b20dfc64710f5053e2d885af2bf500de243952680072c5c13088e904c253e422a81bf00063d240ca836f04c200640f48307029e00dc204c8cd0c8506fe224845308aa06fa183c26108aa11242298003276601f44b3842b037d0986224845508a603440dfc00d24da41c4935920b24ca499c359851704fe122200cc3e51e91000ebbe8037000600641f28306803300640018df9082a16ec2d786e700fa090c0ef94a927190066001836f01a201f423f86ae800700dc2938003037e07cc407861f0b65000e01b85272efa036403d84551316065400183bb07720edc6c5801908fa11fc0bc88808033115401b80e70a4e03640df807903e6203c00c804b00920a6c37a85b31132580c130818b06d510164ad8e86860f01e4027c04f060d0e56215842d0776103a059c0b3072901ee01a807a8803181c59943e984fa09ec03743d38a3e500a12dc42b04b610b2198c33107a50f7e388870b1a210ec611989d4875b0cc42b943819fae49dc109920c86f30d2c396437188aa06521aec19500ed0d6e3938b1c85e322b426e42e1805a00a47af42a39cf60a8a16ac37124d50b3e00293d085930d5c0bf8404856b29f42c78a80855b07441d642a394260b14500421d87d24a3c03b400381ce07a491b8195079e07a491993c304da07a400180bd047e0a8c156821d23250ab69e181e9063e18ac2248bfe843b087483383b1241d0a8e9e1826d02ee144428b9247043a419c9079193089e351c3ce88f7238d000e0bb807d028a000c3b1874d108a0a8c288821d20ce557c8c942a391d636648c841e982ee039c06881e920d2419c288977d0ca60f3c8c193c300fa419482d826d028a1ae400186fb0b2d07a676f81e90a4637e41f28177005a0344aa5807d04da051400187630e9a5584aaf918e83d303440a780372efa0f94293807d119a1b2c0ca80c5090211fc58c8b7513a22dbc1bc8b48832300b40c8409b82ee026c7e580c52492039c923851120d630440168bfd2329026e0bb80292efa0f3c1f2906b245e021c04d977d07ca48bc921906b249215ec3a593170aee112491e417782ee43a487b8519204200bc1514177a1ee05dc87a8511204243bc0f48f73004e0a8e81090f307c6439c35c8bfd218105de87990ef2efa0f9478393c302ee43b20f4d0f7061243cc1f290ed21ea03440df814f21d642cc29781e908a61124037843d21e109e60fb88830dba0a8a11bc42d0a7a0bc40d893b6840f178413c937e827f133ca4a895880eb01d42d2819480eb0aec248820700ea04fcb458224840f0aec01c81ef1c42089203ac12b057601d429382ac80eb08fc03a82bb2682081c3768236855b08dc4c984b712b508de97f82b4840f08cc03f82070e421c9c2424235a5b2082e35a92da83f31c5c3848d3882570aec2e885d30256345444081f92b6218bc156807e83f304ac29f8bd2825717342e882bb0ad215ac09581072d1608cc0fc83810b9a041c2e88335124a082a0fcc2bb047a08ccb0e89288257191c11e968b1251033e09781c900d20d7203bc0cf03f201dc5a68639047e271411a8b2b02562cea11ac23d019f07e43278d9516a6033c03b8b4d0c72258c43c87c5046a2cac11b89c5129611ac524423796a6033c0fc8077169a18e43278d9512c621e43e2835b046b033c203804505aa2712067c1f908122cec7418b2b03f2100423f8b5080ef07e411a8b2b00ee0b841648a4880ef07e403b8b51046a5b8c595407783f208d45958b3b08f2292403b823f1336271203bc47903f22cec5a9855f046a2cac52482e100ee2c4432681410c9e15d40368b6703ea56c44c880cf12423f6211ac47b03f210dc59d81f908e22d440e881ed046e)) (q (ReplayFast.packedGroup 6 0x25e07782a507ea202c04b8488805b078410593c30a4e00ec06c804b005a0c24088829b098217fc07c87aa805b114c0164299a0c6084c7b3425d85324642016c23309ea097406c804b005a4b7212ec0d90096153401692370426401a105c20b03c20a74229825c853346d41098fa084bb00ec29393c305360a6491b90070426083496e917b0a7e4f74157825d058d0a6601682f527ba0a6217ac02d05ea0a6622484c0805b00b414c85110426482c0bb91912472418c01486b515a62ff214cd12d24d246d496f82990052145c35a873d17f900b68028f7b1fa63e848048f670a2200b435a8bfd07c6400a184d1572d4a3e3c107900485eb4f0c14d825d0a4e00ec29f82af058f14341e98679070a262a14ec0d903c108de2b190048417012c0f0d081253a493c8d081e1222200b4105929f273a1ad45478bfc8417082c8ee811105224a6caa58fe3046e0184108916c846f082c8ee82912a963f8c088929b04264862105c1e1222242048d0924f053a4a720f0d3ad253e4a748d0857d249e420445e91dd0b4a0c0caac931b10862a3c9ad41938c421832073d59719a101c63658b33149e2dbc16e80c48097149c01d80e7026e114c224845500f6002423e84811132244c6e6945700fa55bc0ca8f030006203cb248231037e2ffc54882c71d161d3c1058c4c80131154224845301ce0654001804b047a002418f829925ba44b46d892d48097114c293845500f6112409b80e70076012c4c9935517fe0654321404b807601e402593c304da000c22986cb0a4e11540ca8309079e01ec224813701ce064c05e81e102ee0c7c0388298832700ec03c80492786114c293845502d2000c365819500f601f4402824308fe166c0c98e73164224145c78b2283c300fc11d82f51bd506ae1f08bda83170c4c17d939b0315051e11e867f0e4a4e340d6814709ea0caa0a3c67f047a4ecc0f084e9085a10ac74f862f0e4a4e340d781ad035613240888147046e0a6cb6081ef0da60dcc4534237822219fc0f084e9047a4ecc21581c10e4a4e340d785212d825b0c48486bb046d13a6264814709cb0fbc14b44cb97a22dec5fd89eb263a2fe2264c4c902223a7c392852127b64ecc0f083ab271a563c0d785d30d765084b6096c3038208de365823689934f6c1d58147098f0fbc5478076828f147c392823b01ce115406c938d047a06bc08881470c2e589422484c1284212dc20744c5856a001a261cd49200113065ff84c1041a401c7e990091ef63d9c6d890008983458c81c917b217245dc6d8917c86a72ca45a38353161d0f3600b801100f108de29e82371b5d0ab62d180a505590df662282c519190d4e31d865b1bd2372214ec2750f5906a60028300832310541e641119c1e19cc0d48de1022200140c84297951e0d720d4c673001615d2087c10f11850646707853f0351005606e81908017002c29f86cb002a51ec2d5829684cb11d4223400b80161b2c0d4c26503510a5e449829c80171b2c26085cd06fa5cac1a985d30e36147400582970a7a159c229845717720d72260c4c10aaa1b2a260c5d307dd005600a947a86a7140c28384fd06a6317225ec0a528c112e60e8951d170624b225ac6cf0db61722145c24329565aac2eb4091851602421bcc67d06f1119e5cb959717510cd62b185b6864f500c9ee8721112a1ff43084305860a38d47d94305872e0e6c8f54197832e4dacad88d5a8563245c522427b869203d20a7c14f066907f6007801703fa21ea0adcdfb04f601f40ad94a92c0e087401a807b00f20124182954b1a8e0ac423384c9064d119e12188050b6a16e430c8326860b37ec01a8079009209ec03e807b2952581c10e8305100a1bd444c8466860b0c1413d8dfb00fa01eca549607043a13244c98467a9620c9e1f7850a860b37ec03d803504f652a4b03831300fa08741828bcf2e9a264c35843058dea2264358421d860a09ec6fd807d131a058c88d8967064e059c9c686e7006a01e4024840d1d3e0bec0a28467213a117c96a840b043a11d404a4467881636ca193ce9f2536102c18f4321806a01f40b38e892de90c1658b8dfa84f70fbc6fd894f060a09ecb03803f064201ec01a81bf151e25ea190c03f2ade37ea182cdfb129e11f411d960707de2a3c01f96d084f700fcb038dfb090a01ecad88968829f098c0a7846681675694086406f864e550a004d45700f63a7c20581df028a08bc11d830502c605ac037849d271a1b9c19080b30a32373c25a83e1111625846ce87d3232a00243b4827b021112d68359041050e083c85640b3806a0a1c18996f1063e12d405992de896b0a1c18f92a886430c14001907b24ae25848cd4305860a05ac190807b230a4bbc107924886430af49704305a8aa4b8214cd049215641dc2be8edf060a42b49ad8847109a4f0c14c902b16161b42182d3c321563b7c824857d20ee09b41489055060a429435c83210f621ecc98d8797108e37b42748596853341dc82490ab1dbe0a6414790ad08f641521f4c5e104ee1ad42954061800a01840078e6684e30fa413844b381fa5d92253c9990411129615d93b285530aa434a852d0b5a1c62248c90b19ad109e213849085ab0b5493644919ed2394c808448989da119a1efd48929610ade1ef82b683a7074c0e88a1288f709dc3c8447987fa0fb2235c70d172101060da8040884b) (q (ReplayFast.packedGroup 6 0x34e00f8f671f42258480340d186c200b2066c01f017a427c60f91b6812b0d849ce85190a2a044496e408f82224282045c02f08c501c6b53896a808302140d5401f807e08fc0458071047605ec047819101e60aec020859b08e63d241ff80950286243c003833d031225ac2b1801e812b0104047808b03223d241ff8473020603cc336867f007e08ec08d959f05f20aec03880cd054e0a941a9809512d637d4122828102e10336020808f01163d241ff86ef02f608ec08d807101a200fc188804306520a0c03684448083010407181b501a6046c066817b047e022c079837901ea08ec18795371635010606980cd02f608fc04580f306f2064433f82bb011e08c411d807101a202f40af80e3008225dc5e58e9703563d244b5888f097d038e069811b019a05ec11f808b01e60de407a81910cda00fc11d82f9011e071415c80e32ea65f320afc66d0cfe050c1d4815f038a01044bb812988862f2a079c071007e08ec047811b025225cc446811b047600fc094808f01163d240c8807101a20ff40798679068903ce047808b1e920ffc1fe8191023608ec01f81291252191c03880d101c60d1401f811b047604a449480d3019a07140a081910c2209441188071047e04440e0941526724f64079412980e237dc047808b044e3d241f8838b032219a433c823101a6033411d807101a200fc11f80bd121e001c0c4896b00da3f247ae8fbb005e3b547df80e3038a04a4ae68c81066a2eca113c08f0476022c068803f047e089c00381890f4a25aa0c8c11b047600fc4cc8f0709e6023c11880710116034411f86012cc20a747e380f180da001a047c23b023601c404580d1007e08fc05e83cf011e03c40c884f31e0e1804833921d1f8e2c1c015874926a10646239808e81e311cc4cc408f811600fc2428373011e01c41f680f1082a05ec11d811b01a20d3cab48b1b072503c608d8071022219e4334838b052a4f6424d408f807e022c24280d3019a046c038808f022219e41c5833927b2116a04ac07101a2055c488801b0e821ad417a408f811600fc2428415023601c41f680f1011e57444198095212213ec12a40f180e20fb4045803f090a05ec11d811b047e03c433396830c4e0e14620819081e3034c06681c5082a0ddc0388373011600fc242817b0476046c068839316360c541878699122603c44ab4393803622821b9c08b007e1214069811b00e2544c1f6850906e60e74223839309f6161412ac2552746116a1c9c41500e20fb42848392873b105403883ed0a12141c1c9d5d12a6d0dce20a807107da20cca9b435381a6033401f82b92b1e13b42d242f5846205ec11d811b011600fc11f8a8118260bd460b434589160d344b9419183220f2a0bdc11b02f65bac279417b8d9618b408d823b007e5bac4cc822701165414b2486cb0c0601c4068823f08ae05dc03b8415090a05ec300844b248a419c90e923b1f8e308c22f806d06a508d61e283c709f631020b8c071126d057e1a2815e8237046c3188170844f01c46fb418999de565c64141718d96046e118968b007e08d411382dd147a08d411381710b460b74b45803f011608ecb24811b03122d842b18a4683130b745269495099e0624a064227847605c408d968b007e089a11ac171046a046a195d59718f10bd634d9721174108d6b45803f0476565c113ca4515da1a6c594417182365a2c11d803f047e2cd4acb82dd14a1046e11d968b01162ccc118808b023605c401f8adf2d16592416e8bc3066a334208dc1712d1600fc0459649023625640459699165a168c2b182311751046e0b8968b007e022cb24858f044e0b7408d8415195e0cd41188bb282375a2c11381712f321f0442a808b046a046c65d423582e25a2c0458d2d1685089e045803f149d05c611f968b01162daa09fca9106322a0a054c0051f8d01c622a823b00e2036422982f5011600fcbbe8449082a03641138c23090a03446d183e50076149c054807108a60d8411f81950462592436593c31c6623342b6865d0c2e137441388290fc621540b8813f1d4e08d4356838082e305c45918380844f01c4bbe8453082a0d84045803f047e0cac16381950462592436588810ada11cc113856309550cae03880d908a60bd6acb81950d96031459c4071832a0364229808b007e08ec03842358ac60e8c5b4806d14b5046e08d8440844f00fc26e882710521f8c42a839d074601b44ae803f047e2b3c3548a6314c1046e2d085a32eb902a65a781832c89022e11d841f007e02a408d823f1a6a107cbbe80a9011608d411d841901a200fc23e8393110102a60548235083e061ebbe8df68153022c11a82310476106420f80d1007e08fc00380a9190631ec03685631f8e15d40c38fbd08ee598a054c1cb044e2ed466d806d0152319467282f527221eec6e4847719e90bd6a278a4303ea56c461f4227839601143e08855066a34b45d8408b846a08c411d8419083e034401f823f05ea001c5d18ca918d632c4054829d2d4e5e642a685590f861eecbbe87fb2722528ca27822703ea022c5b280c112d90bd617a847d046a08ec01f89871bed0bd620f977c858f00fc9f142af87ae56ea00fc5c9003e214c63e876d15990a7601f823f000e2e8c6358cb10b4610ca11ac47d047600fc0d4418788ee061a105c069097103e63a78234805b00b4077c45503c1) (ReplayFast.packedGroup 6 0x8fc5ef807b006a24e4210842901c1002611f8bdf047a01ec00493c3290e13f40f185fb02c602ac9ff819708b502ae11f831300e60b0c133817704e204ec6fa856520be36a4923921d031a4912004c5fb090207c42fd823d02c601ec01a80cd001212dc055840b081103360f885fb02c60a6c11f8bdf062601ec06680f91272003c2ea85cf07ce0c8a07cc23f062617ec37286f50bf20cbcab4826502c6116a066c1f10bf6058c11f816700f600d403994b10df2233433580cd01c306540c540cd87820ef404440b388264dda055c1e9009502267a4800e80e708fca7c4053801e2092021c6b507f1004e07c82d4801f16fc0008013001e010c039804b03c202541f0805309d61f34422934f00f646d48c8820f2291014e025823f00a501ce0008043001e004c11985bf005a09741848361005e0f842be95a502b6160a021c00f002648dc0ee800f002648dc96e807b041e45ea007c23d0f3e00040078013236e021496e80d903c20254803839b01820364547400f802603640f08095000200bc119823f0b7e0f8403993ad0aa603fc11e800f008602149a7857d1092160c3a88e6b1c4d010e00291b52bee3e848cb821122920184145804280e7000406c81e107c2004c04a802f0b7e01cc11e80e1183a57dc8dc919706d24d149a64073800203640f083e1005e16fc0444013822208fc2908013046601cc0cc80d100fe375c05580b30a7e0c9c1478b5907de1a5c947848108e655fc3148063098502ae03f8dd727ba1c84a0a4073822216fc000807301b207841f082cf004a4f6c044ce5b219246e40c691968063262415840138466148409b9471047a0a140258111047e0a4c009828f00624d7c0a88881246e47148c892392daa11ec90540318026047ca3840138ba2173414994710a4204dc01a8111047e0a6c317813d02ce0cc459782fa800300c484f90470afa41c40209063002600b404480ab20524eb4850891b117a1ad413e860f209e218c43485a526361f441818001083502ae07e814c8113004c01683612bde014e5ef815a8063004c84e904720e200c41818089211e023c186805300c213ec81c813704223d9a047c02d06c20fba044d09f0026427401680ab278a1ad43c490a10fa203fc4448f6680a755a40208005061a018411a83cb1c9630a497a8e6926ee1bbc13d8242806300b4009909d0a2a03341b08031214203fc9d680892bde40a482780db04ea30ba018d09f0afa07ac002802d0026427428a8351117a413c030936b0b4a40e484c90290a62177c9bd8b0a802700b41b08031000a4f6c167811100e640a400880132142023c8389047117a1ad42be904f00a6099c13183cf251e141c72b408f8062044485093db2052050c016803127b640a408890a100e600141b0808f09e2057c177813b0c0a05ba0afc02d00624f6c81481110a4204dc7b3804106c24e7400280cd2e5a232a047c02d0062044485082cf004a057c03940318062023a09ec5210ff218ba018d063027a40a401884f120e200b41b0909f0d6a05be5478052806309fc0168031213e057e45c909a827b0444850802d1a8a3d9c015813d27b241c4147904f02be21a43e8841b072e13d4701908a82bf00b41f4909e827b418c6a28f67041a40e2066c0cd0c9e05140168361029a04f400295a727b6427c850909d0602010484d8a8f07de05e4359823d0d961e4c1448cf2827b04f4066414d805a0d84272413d85c6418a066c0cd028a18bc0668b17213a0334831807b041e40e2066c02d1ece00ac1b0813d2142033484f814d213a57bc0af9029089a42642ef8d290d66426a0afc02d040e413c1088061207105360668005027a42849ed867f205204ec0a1c28120e1033609e8f6720c6052c81480cd005a428428d93d904da0a3c838904f0bc2427c82386b50afa064a09ecf67027a418c0a58457205104f6016811106c257bc7b381450cee0014acf823b27ed03c60788cd5025b54145a240f199a608ec50f8705168a11fc11793b3156e2eac15d81c900ce03c461b82e517e21824ae7810f88e2330a078c0a5065a072409681f72a3e1e9c3b881a7029a03f40b7965c816b038cb25403f930e30e409c82bb007e25f409e8b28807f01ec61c8987007e038c15d94b10dea0c4c01a80b51009038e08782df01e2333c0a1823f00ba043c071861d10521d6440a82331759050e0878c39130e04e415d897d027b0b7c5a3410f930e11fc087411baefa01fa087c23f140a31cc0e883a709ba20a43ac8c39130e33fc594828d00ba031c081c0a502050416a27810384662e5a079c1b9076902de20985af1d6e103405b810e81e311fc4c340e385be2882069c73f1979008601092bb07364a22066c299213902f62388cc4811727dc4f884ad13dd0106020854d01a608c411d801f005a0d8401f8a8f07de03c414e4041803e034400f80d3017a078404a8041019a311c838808b232d033600f80d304762a3c05e801f00ba078404a804127320da43e987cd0ea6211406680e301e6411c2be8d9926b61a8c85093ad03ae1f5c002829881e702f404c40e3a13a022c8da404183c201741cd95f72bde010496e40d3803e00b406980e3027a0d8400f803f15a201ec19d81052dad038e069803f2ade2b4411d813d06c2007c05e807b1b9a00d404a815b01c6418c045919081c700fc16381bf130d))))) (q (q (q (ReplayFast.packedGroup 6 0x56c61c40db806a01e4024803d02d601ec02080091d3e090c402837b1b7501862808507072236bc183840e807b0a1c15e800e803f4c341ca400d9fb600f47e68f5f003e000c7e985111fae0f8c03083e51fa215ec00680db1fba1acc2cb884308a24c5c2bb8fd481b700f47e68459001b00341708fd3007a3f3403083e51fa215ec7af8fd707c655843a58753262e212c2bb92f11faa113c7ee40619ebe3f5c1f1803d1f9a11541ae403d9ebe00bc00f80031fb63e641f0803d1cb5007e7e9801f0ba601847838147048630a4a10406182923f4a01ec5110afa07ac2b185510ac23f4c01e80ff1f9a1534081403d8b8617042b185110afa34ec01e85e10bd617942f48fdd1faa068443f93ad001a0b8406d8061020a113c7e6410587c24c1c33d86be80c309b412493c30e623f3201ecfab0ac614442a68085007a03640308fcd0252030201ecfd30ac2158c288854d010a3ee41a0803d0f1e3f3201ed3c304da00f2081c0d927863ee41368341007b12dc01e40ff86a2501c275403da786149c01d8f5f1fa20f6c7cc8fd701fe088401e88371fb900f67e883551ebe3e649d68291001a3eac20282e101b6080c01e81c281ff0f6c2be8ec90f124c6c42192f11fba23f49d6800c815b0c148f091db07323eb2053c5bf015a24d448883f3128208ac52c406f847a010403780ff001e107423f841718da28145508067014e042406387570eaa040c15d87f50eda31ac1198b971e6231c459484b302a5040e020806f140a003c07f841718da029c084847f1542019c0638755272201f420e811b03ea041207fc23d024a01bc0208a0518e603fc550863f2a0a019c0814125824a08f4099c48101c504960378125047a04cc2058aa0826701bc11e8041140a042463980670ae231dcb75810398f21c24a40804102062812092c23d01ff2ca4037c06f02662d0c19b8041026604f406f80ff0576003c20b8143029a057c3ac87c1067e37243eb82e90249057e020843926da2cf20a6c143001e105c099813d01fe0aec0a6864705d20cdc02080df08722cf4580936d0eb21f0419f82a9093d053607f813d066e5b9c1804143808204cc4e1413d88fe04cc0378b428267102c03781330082287455a806701fe0aec19b813d06025bac66881432f8d04f603781330082287455a806701fe0aec1748ccf02860d7a099d505001e105c0a6864f01fe0cdc0d440ff80de0cdc00780410266193c38880e302be04ac0b4841d082e03fc4d38a171432072c6e485d307621eec9c887bf0eda0104a27813d03ea529cad88a1a81ff0104388800f082e107419b864f01c603fca4580630e220cdc32780e3039e372400785d30466522c1fb8ab3027a297207fc3370c9e038c0e78dc90f7e1db420b80a71566019ca5385d301fd05a60208a1d156a0fdc0a1c0a50285057e037800f02be2d0c20e84170259057e19b81330c9e038c037804101be37243e1875b02be287455a8067102a050a0afc133066e193c071804101be37243e1875b001e107420b815f00c6285c9b68ca882bf010403e81511f923f141f18f5c82a3010421c413d8f764e443e187fb289e53cc10883a507ae4912099c06f008204cc510847d143904ce03781cf026604ac0a88ccf156a5bac16e806719a25f1c385813c82a304cc095800f082e54140a6c47d024b0cdc071812482672d1c03781328297174c007413388fa2d0a095c139025504b623f8088824b01045108cd727f2360c65e406fab2e01bc19b96eb01c501be03781250272565c15d812b819a25f2092c337024a01bc19b87210c8e565c15d848b02565602037c0410e2e039c4e1812d00de10e452382dd07ee0394463845d013e23640998b3a80df565c19b806f02960b44a078b0104b21ab4a4a406f8576046403793ee82970b1458740e781ce288a0a1c2331751039e0e7833701ce2aec25d806707ee04f61a381a52989039e24080e6825b0cdc092c0e32b2d043e20e800e81cf2d2419b80e301ce1b0423f841715760fdc0538cbe821307440e48c7308fe2a8207fc35b08e232da05acb4501fe076405a8ccd02123324205819527aa08ec55b812518c2287c5f8950519aa12b418d945700ce3f5a07fc0b5199a0424664812d19aa12b463a8b45027a4fd2078c01f085902d607f847d19a603c463a847f156e02d408781cb1b924d943df40f188fa03c2084cb451de22d14084848f18e904260c2810919aa2d1409ec31d2d162fc2084cccd0d26208466982c1156e1d0c5a240ff8082287a07cc315061e0a4448940e18bc6179c0d04073956a0b8c6674029810a0f8428c80c0800749f4001925320ee25848cc4003a4fa000c7ec8073001a114c224927f005249c206ec833062d01ce83b927d275a1154929927f11161f3442291990f9649da014c073005203742ef827f029604243b38869260a49da039c0d9241d01be0f1806f0d7a17ea037c5fb00e608fc070823300de52bc281831304d103862fd8073047e038409c831307bd038611e82c2819b102c2fd40ab86fa0b3416f8c2680e701ec11f85fb062604640ea942903e2002447c81e3022231741358168801317ec240807b0bf600246a393ff2a96114c292823f17be058c0b3800f0baa173c05586ed062218d403985fb1c0e08f411f96ff019a190c6d48e7316422c942b29672819b038c6da40ab8a4a) (ReplayFast.packedGroup 6 0x81606480748407081411c8202830f00240a59569047a061cbbe811b1c0608241a989212a0a5a2c1944353a40e16fc8c6905b242225d47214351801606841a880a511b90d46678835f0341028e05180c6856301b4035816885532d6c03582b084c34c0c130421fab2e0aa205dc0070d72565c10f4043873600bc021800c811b023405d4331807a24ec1ec922c85332aa42058b32843f002c0d08cf32dd6266c6784177859e1d0c15240ef806a0052068c47f0069015600480159f923d740778177043e3efc1ed80551f8600547e2405581a23eec02a844f1f95015610f8fbf01de05dc02a800c843f03447dd84b71f8103be06884551f7503467e4836101a1035679782090a7e14841d640d19f2e3d747dd802f1a46379a04dc455096e11240bb809b00aa36c491340cba766035406880cb052d03469d980d501a1032e9d980cb08e6032cad8822f2b4a11d466c40cb847a4ecc0658457028e1bfa065c0f101de0d842ba80cb02b6121408f8a8f1b5632cc5f682d92469032e242949f03be032a06ac23d01e102be00d834d1241002e005800708fe02ba005cc6b0016321423e80ae8017035410f8c7d019e31ec057856512961524641870506b6002c643421f88e202be10f8481015d087e64080d518d632140358219043e0294727421f81aa3204635957110521d640e880c7014a2e64387873f18f6320c07897192be902be00380d51902074410f80af190a5b442b840af843e001c06a8c8103a25bac6438709015e1cfc4148c7b0eb2031c0528b99046631ac6408c8301e222a4a6e425185320cc45ee832f17ce158c1288bdd14e201a41978be72dd62fac38383510fca215423e8be526165dd42e283a3014216342c78d9c86a309441978be72dd62fac38388292a4e11f45f2429985320cc44cc4345971e576436e843a853304ec1978be704a22f741a0829914e10d062af870d066a216c43c9722866b1d743b9824b034a52d214cc13b17ba11fc1978be705322f92197c331066a0cba19dc413001d0ce62e7800e865f0cbc5ee433584a20cc45388bdd001e105c5f080cf08e22f8a198c40b15fd0cbe5f2832f04a229c4a9388290eb2092c12880a504662de2197c70f0e1204ecb758bea864f082403742b384d603c41f286cc8213073c08441bb83760a1212fc25f0565053e0a783ea844b0aec112421f843e0352191c06911890a6614c81ec8643312471382812d250c5e05683f30036244445e8156862b163c5554313aee65e42188c62b0e4a051c44842cf8c0e0b3c200416d83be4fcc0b686d302690c3642f816c860f047c32c4305a84e4f0c03f412b85ce04aa17dcabb05eb019c0eb42e18d9618b4a73871d0d921a441708c4107950b8636584532a0a0b564468076859f073c0a142abac7a0aaa030c06f0d3d01060208060803f010400f42c780823082073c04101cd022e020808a8243010409041d38082074a161c0411cfd0af6020849c84b7010412d42b180820e0a154c0411799095e020825681bf010406f42a780821aba152c0410c7d0a8e0208ea8853b010431b4299808235e2149c04113f502fe02080be85230104151428d8082397a031c04100c50a2e02093f8850f01046af4285808239ca13fc0412ced09ee02094208177010405d42438082090a13ac041113909c6020889a84d7010421541e78082079a133c0411365099602088a484c70104451425d8082279212ac04113ed094602089e6849301044f442458082278a11fc04113e108ee02089a084630104501422b80822762113c0411371087602089d2841f01044f0420d8082275a103c04113b507ae02089aa83d3010450441e3808226da0f0c041146d07760208a0483af010451141d58082269a0e2c04113a9070e0208a1c837f010451841b9808228d20d5c0411421069e0208a24834301045144199808228b20cbc04113d9064e02089f2832301044fe418d8082289a0c5c04114410626020899e830b01044ef417b808227aa0b8c041137505be02089b082d701044d64169808226d20b3c0411475058602089c082bf01044e64153808226720a6c0411379052602089ce828701044e5413d8082270a094c0411471049602089fe820b01044ee41038082269207fc041141503de0208a0e81e7010450940db8082271a06ac041140d034e0208a1480fb0104517407b808227ba03cc041135d014e0208a0c809f08448b4404b8c560dfa024c0030426003201ec93b07c63462004c009006b010403e4009809600d40f984fd00820c4c03d80790092002406a82670816058c0b5847f047a4f0caa5939b17be00f40b380f7045e3a7c9c682710d761b9c6f784cb07de03cc2154009806a012c0f984fd2786552c03c804900820c4c01e816b02c6051403d8009100a1bd444c94b10586099c02782711bde2b2a027c04b278601045ef803d02b605ac03d800918420582025c03d02d6002406d826d00822f7c01e8163028a01ec0298ecf08fe03dc027804b043a02d423080ff03c20254069912d2b6e385c3e940d3816a010402e86a70ac2034c51040ff808205ac190404f80a6059c020803506264e6c03c8bdf007a05ac0b1807b085610b4744804902ce05ac02783b9271a065441d80f303e2234a029c47f01b600d403c804900822f7c01e816b00f6090c61081f106f610ac335804b00a6)) (q (ReplayFast.packedGroup 6 0x5e00781e315c62b9456f830b14d5004628c934706d9003e0a580110032007400b803b001e104c11e96e72d160b3c01e80e3189e0a440fc84dd00d6013a01ec03d08a61154224804300225a2c00b96e7001e0f9402c801d00aa01449f984a305524194920809b0701014602c803d00aa1154008845305361124b458017046608f400783e50baa00ec1368019003a079c0258b8508ce0a4c0fb81bc808708f400e80112d160b3c00b96e7001e104c01d8019008500f6007803b0022006400e8017082608f4b73968b059e00f4021c05d0086313c0fc84dd009f0a44414875926da02aa021c059008500f6008968b0466175400b84130076016403f805103ea4c0c60582090d060044b73801900b208f401e801d002a08cc01d815108ea013cacb8b4280a300ec02c8011047a006444081170c8500ee02c803b00a211d401a80152b620044afc81410032007411e8e032dce5a2c60a95ff017e08245ad838080a300ec02c804300760164028844900fe0d6419340518032007402c848500225a7408f81392b82005c46880511b46527c209829f13262322028c06f0076007400c8059090a0044b4e80150256005c104893311be0f9425196e7055100ee028803b2d16004201dc00900b2004400c801d002e01d4038800f00ee0f94293803b119a11240c1407780b201dc6d180110032007400b807f07da0efc1de95ff2b8207bc0f882010a1901de00b8413180e02ca03ac0811c06006402c823d01c6004400e801700421154224845305363994024823304b212145908285164a02dc0dd821880e30fec16f82e311aa0c1c5264059800a0042028d6e70021013629481c2809701b403582b102de5b8c081404380ba0152008c14b278600240218017079e01bc008804d004a00e402589111282006c0ca823d16360fcc1818732809b07cc27e9549008601bc9e18009002e0f3c2df804b122225040ab801b01f6139c1f988431092021423d931b0ea202b4aac8e6b06063c8449a404b8086003c00b841300320d3c6d184751d650046365800f002e104c9e19549002223bc9e5404380321a7c00482330609006611e814b0e420064066804306e201fc119804a8087006406696eb02960ce4390801d002e0f3c2df82bb01b2001420582f900de013400d846f12222504301934d0d6a010c3a0884304ee0fcc98d80ad2ab20c0c048404d800a0134239834e8097543c1bf404387860cba00cc14b003200240268059002e0f3c2df96eb0466010c9e1942700de24441f9801b128215f40428b1b060655643c4931b0ea2210c7358593126a143c9d14043829608cc3908019000a012a00cc04300de002400c93c30d1a01fa00cc0090031010e00480430033001400c807e8087052c00493c300fe19dc39083392dd619b49e18017001201fc15d801d079e16fc0288b1b051a35449b7806b2b2e23548098fe720223da4021900e80a325e44578bcb000606cc74b84d30125013e2ad8c72803318ac00e814b06725d340268019002e34ac1b78640809b0cec00b403d99ae31e438880e6803b043c00bc017007a223406c801c807b013c11e803d08fa08f4003801d0576002c10f800b054a001c00e82bb009a0c04acb80af17f20c74b758cf2809b002c003801d05760134174959719e206844cd806e809b007400582a500ee001c15d82ff2dd6013438b84a90f79013661e89f519e500f6031803d003a0bfc180879f02960aec037804d03321594054404d87e2007417f806f0112002c00380cf133611c4673403d847a0074005800702960aec01e835b014e01c201ecca9034e266c66e401d802e002400e811b007a0224028977d001e0a9c03780751c060fc42df83871c6225044888ebd262e01344218fe90a224d4a03ac00f002e002400e803d01120a9c03180750846103a03ac0091c06046a01ec009003a08f401e801508fe018a01ec47f00160b74003401d802e0074198803d2481007600b8edf003a2ee4157401d8426002400b977d0889005e004801d0236380c03a80170ba6043203ad77d003a002403f8e030176045403a834d00ed01d600b8009003a0d6c03f8e03047a08cc10480c900fe543c1bf826113321214afc8074822b08f400b806f003a0d6c08a8df700de04cc9f14115801630cc162896a8177007400b800900fe380c2d787210e521754206815b036e038c00a96d700c6523c59d401d800a005c0a585af003a5d341fe835b0576002411e811505de01bcbbe834d0042006c48880bb0015045600e823d2ab502be19f87c30eb6565c36c8c190341029e0059597034201ac1a8406180da040a019c4872ae1007600780050066005c0a5823d0352154cbbe800907fa01840b2801c8067003c002869f002e5df40a5835b00120ff4030803308960d347328485009f102c03b40338296005c00483fd2efa00140308039003b0d340534017815e001400e823300660f240088017131d00ce28084fb0065007611e80af000a007400883c9025a0ea4180401d815e00140968137046a03642df855327a207cc27c84fb09fa0f2400b801d047a55a426b830105f209a432382b9071e06b408a8e2116360034001801b009e08448a290331aca458209bc13709f60f341e440af815e0f1c1e680af046634fc08d40afaefa08f4ab4814b0012061c03f8e030466080c10280af00dd) (q (ReplayFast.packedGroup 6 0x22e23e802e808b00ac0e7802f008a330416e8723031e1c540458483091a28fa045c18f005600bc2418a7300ae29da022c02f08fa0cdc022808b06010116017847f024203ba015c02f08fa00ac09d8115005e004412a804500f715840bc93b3132e0aec00186b90d6e58ac5ca402b814601ec09d81150ac200ac00140a3805e01ec09d8115002209542b082490056028c0bd858f25d1035e20180f4814704542af802f27660aec0f2872b0022095406b92e9032e1ad4671408b88fe00ba03dc02f008b11fc13f823b04a204ec08a804509420922017c0a302e208fc07080a302e204c401796eb01ca095410e807b0116123c12894950d72189203dc07b01c3028c0b8802f039a102c11d407b805e04c426d88231022090c051817101ca08742d196eb04aa225c04c874b0b8e162c2c68b61065a09d413887130aa2061c3bc94ef091e038412e849500f509162b0969e8487028c0b8823f01ca090ca7781868487028c11f80e5043a5bac12e824304a207643928dc50592123c122808b03ee40f2121c0a32dd609541b2802e81cb028cb75822f04a2120411d80e504860972072c0a3005e55a404582dd01c9090e16e80a3005e08bc12896eb2c36095211fc40b0276028c017823b047e08bc09d80a3026200bc10e840b04765544414885508d508fe16082508147028c0c380a3005e08fc121813b0512295c2058ae6849f01ac10b4243847e028c57380a3047e00bc098871308160eac6e28a57057611b45bb423f805e074427f8130814708bc11f96eb0486028c128823f005e565c16e848114f1090e128823f048612040178c95147d090e0bf956904a2523c121824f05ba0a0a127c251292a00ba121d597005d08fe09d8251005e3304b7140a3826200bca1c882f0f8a08bc1288407198208bc0518131005e50e441787c504a2101c41488550eb2209c3f181d10902048424580c70186028409897990ac659fc5408243074616346ce40a3805e04c4a1c882f0f8a08bc12884072dd6330202fc05f014504de31d82cd0ac2258a098c02f047e04ec08a813104a208bc09b80a5043202d211fc13104a2045411f80a5045e04da11fc02f02620944b7580a91d3e041408a81d128c21d644148eae826304c409d819f005d04c6098818f89020412098cc95005d039e0c784a308a20fb2017c02f01ce3534073802f04a2120466040e7805e0aec073823f02620a44b74824e852329ec098802f01ce08fc57e96eb049f304c383822f16fa5c145f74131847e0724582840b14f500be0048bef01ce158c11f8131005e09440c38715039e1174473843d180100be0988bef01ce158c117802b16fa405480285a300ea0f3c12793c304363fa47d2877b0a3200bc42987f117f9093e0738bef0ac63daa098cbef00d608fa088d3950d3900ae0a3819280231b2c008863105c1004636586230c6211fc12783010d9653ec6ab824f079e188c318847f2a0a1a8c088857905a600d400a9207242246340158010822311fc01a86cb022204c42088d57049e188c318847f09c211c414886cb022204c42088d570c5a1c741f69453055620cc24c4291a826129a098d3890262355c547406f9b9259ac03742679de22cda123c0bd0aca099a0ebc221030d02f613d8cd1017a11fc55d40bd817a051425d827b19a2129405ec0bd18c60a4c5a4827b19a207949ea40bd85ea0a4414980bd016a0bcc230829a817b0a4414982f503ae072405e8c3b2b86091a05ec27b19a2075c05a82ed19ae252c05e424797ea09ec6688c3b048e58c4aef8cc508ee335a14dc1d7039202d417982e519ae30ec2b095e885270bd40eb81c904f6334414980b485230bd40eb81c904f6334405a801505220a4e63c8715123a02f2148c14528ad09ee13d82fb03ae02d4bba80a5175e08bc13d84bb065509ee240827a850b0fb41db818284f7075c05a8cd72ae220bc3e2871303a2537c6bf8baf045e31e2007c00f0565007e007801e8083003c02040b5801e02d2135c00f058d09a600784c484cf003c2484261801e0b0a12dc00f086d094e00782bc8487003c15a423d801e16f211cc00f05e108d6007825a8467003cb1d421f801e13d2109c00f067908460078600840b003c18f4203801e2392100c00f1159066e007819a83f3003c1e841f3801e30d20f3c00f1bdd070600781c0837f003cb1b41bd801e094a0ddc00f064906e60078e708367003c2b641ab801e5b0a0d3c00f2c250686007958a8333003c13d4193801e15d20c3c00f0485060e007826a82bf003c133414b801e2a6a0a0c00f18d104e60078b9c826f003c5bf4133801e29a2096c00f191504ae0078ae08253003c5b54125801e06fa08dc00f0371045e00781aa822b003c0c9410f801e057a086c00f166904160078a7c81f7003c60240f1801e328a073c00f181d038e0078c9c819f003c56a40cd801e2a3205fc00f14a102ee0078c96816f003c5e240b3801e04a2057c00f024902ae00781048153003c60b40a7801e342204dc00f15ed024e0078ad88123003c5c54089801e3432042c00f155501fe0078c9280ef003c5b84075801e03c2038c00f176901be0078cf480bb003c5714059801e329202ac00f19ed01460078c52809f003c5e340438c5a1c7c155403da87a0fb201dc00f028e090a008c57d0021007636596e72a9100660078315155d) (ReplayFast.packedGroup 6 0x233c01684d5104620a4408875910aa014c08b805901760744035805f018e0f540d1949a80a759fc2c783e100be034a019c0010032008402b83cf006607cc15197110ac601ac41388292eea1f8c3ac885501420e8c02f87952cfd00ce1e780010042015c0d984d5104e20a43f1875910aa00cc05d8c9b00a6158c043806b00be5dd41d180a11b3900ce02b800f0066120414e403380ae06cc26a88290eb20f3c000800f004a017c01981170ac63da412b90a480bf01ac061402580ae06cc26a88290eb2209c3f18025022e0164035868526da031c096809f03460294050849702720e942dd840f06ea0e841cf855d1b39009602b81b309aa20a442a88231022003c2b1967f2d3e1684012826504c6034c04c80870e964c5c2cf8ebd092610c423980fe804b158cb4f859d0b4213544148855096a209c3f1806b2eea0e8c0d180a1092e53b4337824c8003006401080570366003c0ee80b512862514084827b12fe31c4b8886851046537c3fa8b9700c20f3c000818307e2020c047858b004a077405a80850fb500961f883cf2e2220a43ac805f29be025424b83a5049a1b343f9878b0ea63b24ab0802500ca16547d14095834605d40b9977500ca1cd2047c19508aa4a8a043c5590b1a1712041c1dd016a5c4441488550106145428c85c48107077405a971110462044342810901060c4c3ed81a30142019c4398497288e2a843e481c702324c5c1d9902c800300b40008095010703040418087092d018663880b503ba002c03a8bbb18da537448a8c288043003c010806100d60216033848115410186010800f03ba00ce24080608043015c0d980b903a2137441388290fc621540198b29021a158c1d18021014500ce05c80570366074426e88290eb2031c0d2809f104e1db40bf8033011e1d0c042894901c75a2c01540338032002c03a8033200e0dac01a408f8032038c0c1808e81c702e402b81b303a213744148759030e05fc06381a5013e209c40485bb295a06c421783752a22119421f8c6e81a30294bba40b980ae06cc06981870032015c08b81dd0ac602e4005858f0962516a05cc1dd022e05dca6c969f06ea168411a85cb03d1028e005801906c201fe14283ee80af0064071800f16665bac65080f70532051463980572d16353202bc563028a00d40338015066a1fa442d83a1074659fc1ba83610372403c359846e806700b41f08000804317142c78b38801f015c00c800f022e038c05a80f1037600cc042400f8032015c15280350406064c03f8c9f01e631dc55695d90e26346c03594e10416121c5cf9005202a0dd407e82bb110201d42428d41001e0f3c365802080ff015c00c807f01ee26046398341155101fe00c81a700ae0a9410184dd2d3e209c36e887112c6261c4408287110e028c1ba8cd90329015e00c8145053202e406881d100ae00ac16c820300fe0d1405a407f83a20b64b3c81ed08ea01fa05cc40b166d015e2058b370032102c16780d10406015c63980b5068a346c01f8b9680af006420582cf01a2080c035810700ae0dd405c82e701c601ac1d087e10fd21f8c40387810eba214c0638953034a1b742348c912b6207d410b40b986ea006407182031856535c09b40578032041c20582cf01a2069c071805719125c145cd80b90b76080c366840d00ea0ee407c8c2b189e01ac09b88790f02086a07cd5c101f1041e068840b01460432082c0a50431028e00c8193110e0dd40359571104e1f8cb00836102b6060c16782032eea5a6cb87809f0b36180c20780a30d963a9c004900e81a3102c0b0401988fe006403081dd00ce2a82030c06b00c1006623e80110326080c00c8ca704ce3264068800b095e11fc07dc035201d034600c8c7701f603cc0088ca70e0e080c0c9847f006a2ab480281c90822015c646401981a200640a282e3020706a400a401988fe080c0c980fb00222a8480290150032002c2088aa508e24c9c55340fb88fe11f4042811704b602d4035801100b203c40de82030e0a4cc4238807e81f307c428681ff1c0903d6004830881cf060c23c807481cb244c2c4889081c3060c0ad40a988fa01d2010c1930042082449a81570d66091c0b3857f1309028e0c183b700e9022e22b853280f32b940088adc80d35b9c015404582a6057c0ea808b00d2078c32296eb02d21b2c3018861008901a605181d52d1600ac0af885310e201a40b4860905b20902034c8590ff620ac054819d0116076403481d502be05bc389960d09aa001c256807902fe11cc0b5947503d60edc07340a980d205bc757882910aa028e04581d500d205bc0af822f16d20622045c06902060a94051808b03c5028e0ea806902de057c32296eb03da05a2045c06902de5a2c083802a80d35a2c015801103c601a423e81690c12057c23881d502d608bc1b1818880d300440f1968b0056057c081831d08fa05a413f86092b221efc438824103a901161178188805f05f407c402b805e11fc01580a3020a00bc0e480b500d20114128847d02764ecc568800d0576022c382847101f6573c35a935c814700bc022825108fe022c23e813b0ac2064c01a812100f701ec807408b805e0044054847d027600ac23f84711502252c6044045805e011405a847d005600bc09d899b08fe0412022c045005600bc00881cf011604ec0f38cc1165a08f44cd847f04d1)))) (q (q (ReplayFast.packedGroup 6 0x19c52e403380ae0712018c64f001e0712003c02d000e193c0078030800f001c00ec64f001e02d2003c47f003a193c0c38561006a064c80a800f0b1e29740e280070c2a59f45d2401d8022007405e403194ba2eb40e28289175100b60c38e9f001e102c577402183a20734022400780422ecc106802d000e0a245db8187028e0834016800700ce01c40108075174600d411b402d830e3a7c0078ba280432e8c00ec47d001d005e0d5821f0459004e2b0828a8017005c22a800b01ce004c22a84c68027002c22a83ef151e046400380fd08ae541400980bd00fa015467987130415002e22a80170016137c2708471003a221401e80dd09310076005801d0232004400b847d08aa29fc015800f005a008a00ec01708aa11fc2388047071a10441fe82d48017004423e8455005603f40bc801d07de2a3c23f800b000e049c10982db01be01bc1a184710f7e32ac0c6876d2d19007622a8a8f08aa0fbc0ed84e30e0604640bc847d01fa002c00382db039601bc08587bf025e1db42388cab2d1a063200dc8ff0756122a00bd3ad27864f64004801d002e006c9e6958f01d60c5c11288ff0dfe0afa00dd3c327b20024010801b11fe0afc6e2848a80434eb49e193d9001200ac074827d0b4a055ca77848a802f4eb4365801d27864f64004802b002e0084011802d02b602a4007402d817a0c7418d802d29de0002016c231152a00b462d4023801a387c0314017803a00249ec93c3275a008c36593a30072011cac788d7062e36440068e1f00c60fb41f78017033219f433683b707fe4ed414a40238d960054062820905f500869e183ef003a00e400b819907da0eec1ff83b7275a1b2c9d184fd09f613e49ec800900464bfc6ff802112261a8404b97b080431b2c004836701aa031405e4017a7860fbc1f693ad0d964e8c27d801d0072005c05e80c503520d2417e822f19b210440108047011a0cca010c123091e56a200ec455006604640b280210062115c23f8481023a007405e80c519fe1334065807f16b6081410a40318902003a010c16302ca00ac010803127b20824056826f003500c60108031001e061c025848318520382018ce9f001d008601080310097064c0e08ed9260100c60b281590062058c08c845708fe55a43658b5b017a02040624031856e51da010c033006205940b18119030e5ba435d8d91004100ce240819280634f640b18165045e046401c8031061e38e40db80ed117500c6015849f00430574001400f801e11fc02b800f00660aec9d98021006100ce00b8035000a005200bc035001e13440c9802b002e015c00a8301001a00cc0258565202a017c80b806500b1017e006828104ee3dfc7d9958f29de169202cd0150056115c2298f7f1fd2403c0808dbf07ba5bda025c03300ae00d400b80150602003c008804b048e059c1178bc9014a518c6c28756809700d4006830100560c6c0258563040a53bc0a0404b806a064c03290148067015c01a8017002a0c04006800f005613440c9819b202a00cc03c86b50636405c529808b153900ce0cd8057006a005c00a8301001a00ac0078011032600cc02e86090636405c05f808b029500ce0c9800f006a015c00b80150602066c008807b045e29ac2d1811108e22b5a00bc00f05764ecc4cc400f80c2012c007803300b208bc02f81930aca000c0228035002e1b2c3018a4f2e1e02fa030c04b001e00cc02c8061045e00ac01a81930aca017c802807515fa0054242834b06920bf4001806b1efe0a0480b93c300db00646a0406b85fa12140c18047089a33646018e1d01ad01860258193001e159402c803500be5b9c117800300c2005e80a801700cb1ae48074061801e159402c805f000a064c01a82e31f8d017e02c80568097016401a800f0aca064c02f8981009606a47e3405f833e000202cc00f00b2000416f96e3001e016401982cf00020b7c6e4805f0f0a046a02fc001059e0b7c6e487bf0ef61594760405980120164019800f00be08bc030809b020a043a030c1ed033a074411385a3013a4b9c088814d03ea57f406d405f801e0164019814300d600541758b13025208bc3c68af480b3003c16c802b023e003c16c802b00120aec0ef81930cb24fcc1178357061207bc03a816d0305014e08f802a8067102c00780530065015e035806d0089014eb4582d9005500ce01a8033001e15940c9805300da0054242900503060654b4581232b7a4bfc1c440538066003c2b2804500d601140c98003045e00d480a9505201e1ae45358adf055a0172019c021081600d40258102801f003c01285630066052457c8d1b16d900ce00780250ac6064c20580350562401480a81952a1e3dac22a900f01ce405c7f484d307e5009604480b70166029403581d1018e1d6441482392a0a01da007c00f011208bc0009597004201da007c0250326003c15d822f006630a40c180f4806700845b681f50ac65764413877b049e0522012c22f0002074c0e781e0801f158c012822f001d009638a83472b2e0a843df81e11a061dec0358be91851008600082d101c5006607383ee80030004b75800e800300840008b310032000408640198066015c0d9801900020b3c0108ea709b220a442a8759104e1f8c594805f2cfe158c03583a307c20092019c00102c100b603384268003008402b81b300320004019800b00ea) (q (ReplayFast.packedGroup 5 0xd24002826d045e00f433b82ed04da002c190814f045100660088041000a09b415d800f05ee11f417680570026158c10d84cd0efe1dec7c9875b10a6158c11780071f4a07dc5b482230322092c5454013825208bc00e4011800a09b4008800b03290046002826d00265bac00c82fd0022036424286cb00da00ca00cc00504da010417584cd0026036400886cb00860064019401380820aec05e801305ee11f417680b50e0e05445878b432bca291a009c0bd016a0014025804f0006004c006404f816a09b46c88b4702a218242b093c7202d012e002847f0576011e05e8475168e182409e8b43167e07449cb4041800a09b40058195000a09b415d8041008e5bac000804b00ae0034146831d037e29540fd842516be07d4135404b808e5bac020800504da1f5c0a8800c808f0014136830100830aec000848108fe003c11982cf016a0d1c1088e3f168d0016002802a807f0b44000402582960c6402e4021830e003c01f401d830e0094003804705760074b7582f305da00ac02580b50342008402b81550ed64e443d180412c4e09e4092401d808e0aec012801d000e0084059812b014e019ca53876f0eb212f2023c01d000e008402780b3008e04aa027c04f01de015c05a404f8756051c018802b05ae02fa025d6eb00ba033c17680cd2c4e1e9c41580bf0042123ca958092808f01dca82820128da12f2020c0af06460142012c473003a134401280b4803b007401dc021000e168c122403984b219740da830e805f00bc0c0818703de098400b4037845e001a01ac035156a070c03382dd002900ce9d68075052d008e019956900fe36440114033816a2d6c0a88b43115604f2018c1f1276608bc0048725271a06bc0d683110c5611cc1bf889900620c24139819900b60102018c89901c900b61d78044800f00b400396eb006200cc53580392dd611f45e1804f0e2600dc05e4039800e5bac0188a6b05960b5c5c68047005500c6003818708fa00ec025813314ce00c401c803514ba158c80740398072012e0c380070066019c02580ef05e60bb41a4847d08e6015402c870906464da45d340598056061c5de8af5091e4f543d78bbe80ab02445c48b870e0e4da2025c187000e0aec16582d7075600ac5748047830e001c01d8434807b17f42994007800e003c5d6403b8076064a019c007030e061423e82072dd6083c01e8147006500f62568227091e08aa019c007030a11f41038021015600cc5b08563038900ce003818508fa081c0108033007a02ac2e080fa807b02ac003818508fa081c38984d910522154b3f81c48073015c52e4031895a28f42478a64800f001c01680570062) (ReplayFast.packedGroup 4 0x3b243c487510fa213ac90e977d079e557a006c009000a001c00a805701c60542003c009000a001c064800d0026003c16c8b4680273a7c01f400d80120014003800b001a064c0108011a76600dc0ef938d0dca1b9c00881df00a611d401993f311860c3409a801f00820c22008c0090cb20074021400d8902001e002800d000e0b5c00d8a46800f003400380690179001e005800d0012001400993b300a200044c393e305ba191c01c8a9500aa0c6401e80490022001a009c00d000a004c01b801700e602d401d828b01a2062a009c001130e4f8c16e803500720d9454a400d800a003c006803f05ae0eac23e803700260114527802d0e265c12006c00f002e11f40064017800a051c00b400d8012015c006800f2dd6001400081d7058a0b74017802b009604fc00c81f500621874413877b042e158c012403195322b7a00cc019000a0164027402fadd625c401c8a40800b06e4002402b805e00aa00bc0310055001e00b8006804709b40114039807200aa00dc26d003500ee110803a80b30dec003405583fa001a028c22104a5013e003825f0055012e00381130055010e4a3802a808308841ab403d906200aa019cf4100550076147802a803307c401540118162001a005c1ef0055001658b80410022003c17b8057001a0bb406c80190696))) (q (ReplayFast.packedGroup 2 0x32400382cf03f21f0c41580030d5a2d0cab4813d11b250e2001c0b5000615845a34015890200360048005000e005402b80172dd6003405e9779003211f401b83ab00450066bbc8001063a416c908918d0052481a00bc009002a015c05a81930516158492290672326004c028803b0099004e0048015004e) (q (ReplayFast.packedGroup 1 0x3c0c981d7040a000a000c01503260024002800d001600440004003a48a419c0099192800301a4006847f002a003c05e8001016a064c0048005001a) (ReplayFast.packedGroup 0 0xa0024003800d01920054007800100065ba49d980468007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35264 : (runProg 6 (evenMask 217) (s35264,get4 s35264 0) p35264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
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
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h20 h40 h82 h84 h86 h88 h94 h100 h106 h108 h110
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35264 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3701,(R Z6863 u40 40),(R u1 Z4 1)⟩,⟨Z963,Z4836,(R Z7630 u118 118),Z963⟩,⟨Z2009,Z5562,Z2009,Z2009⟩,⟨Z2961,Z6254,Z2961,Z2961⟩⟩,⟨⟨Z194,Z3874,(R (R Z6994 u40 40) u70 70),Z194⟩,⟨Z1307,Z4978,(R (R Z7732 u94 94) u118 118),Z1307⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5721,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3119,Z6458,Z3119,Z3119⟩⟩,⟨⟨Z473,Z4336,(R (R Z7121 u40 40) u94 94),Z473⟩,⟨(R Z1446 u84 84),(R (R Z5105 u14 14) u100 100),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2530 113),Z5832,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),Z6607,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4680,(R Z7392 u110 110),(R u79 Z656 79)⟩,⟨Z1787,Z5429,Z1787,Z1787⟩,⟨(R u49 Z2717 49),(R Z6063 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3515,(R Z6746 u118 118),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R Z6889 u70 70),(R u65 Z32 65)⟩,⟨Z1129,(R Z4866 u100 100),(R Z7653 u40 40),Z1129⟩,⟨Z2072,Z5597,Z2072,Z2072⟩,⟨Z3002,(R Z6300 u85 85),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z302 15),Z4000,(R (R Z7021 u40 40) u70 70),(R u15 Z302 15)⟩,⟨Z1364,(R Z5002 u100 100),(R Z7763 u110 110),Z1364⟩,⟨(R Z2342 u110 110),Z5749,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3175,(R Z6495 u94 94),Z3175,Z3175⟩⟩,⟨⟨Z502,Z4416,Z7144,Z502⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5134 u14 14),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z5954 u70 70),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3295 127),(R Z6644 u40 40),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4737,(R (R Z7446 u40 40) u85 85),(R u15 Z730 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5463,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z2814 63),(R (R Z6095 u70 70) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3563,(R (R Z6786 u40 40) u85 85),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R Z6931 u70 70),(R u1 Z91 1)⟩,⟨(R u88 Z1228 88),(R Z4908 u14 14),(R (R Z7683 u110 110) u118 118),(R u88 Z1228 88)⟩,⟨(R u106 Z2112 106),Z5623,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3045 127),(R (R Z6342 u85 85) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z364,Z4072,(R Z7070 u85 85),Z364⟩,⟨Z1397,Z5024,(R Z7794 u118 118),Z1397⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5774 u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3201,(R Z6532 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z557 79),Z4512,(R Z7172 u118 118),(R u79 Z557 79)⟩,⟨(R Z1628 u24 24),(R (R Z5152 u14 14) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2632 113),Z5990,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3327,(R Z6692 u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z753 79),(R Z4757 u14 14),(R (R Z7488 u85 85) u118 118),(R u79 Z753 79)⟩,⟨Z1911,Z5503,Z1911,Z1911⟩,⟨Z2860,(R Z6127 u94 94),Z2860,Z2860⟩,⟨Z3617,(R Z6822 u40 40),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3841,(R Z6974 u70 70),(R u20 Z149 20)⟩,⟨Z1268,Z4958,(R (R Z7710 u94 94) u118 118),Z1268⟩,⟨Z2204,(R Z5669 u100 100),Z2204,Z2204⟩,⟨(R Z3096 u44 44),(R Z6422 u40 40),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4144 u14 14),Z7104,(R u1 Z421 1)⟩,⟨Z1413,Z5054,(R (R Z7832 u40 40) u118 118),Z1413⟩,⟨(R u108 Z2498 108),Z5802,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3247 63),Z6567,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z605,(R Z4580 u100 100),(R Z7343 u94 94),Z605⟩,⟨Z1712,(R Z5178 u14 14),Z1712,Z1712⟩,⟨(R u20 Z2665 20),Z6026,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3412,(R Z6721 u70 70),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z792 79),Z4812,Z7594,(R u79 Z792 79)⟩,⟨Z1943,Z5534,Z1943,Z1943⟩,⟨(R u49 Z2921 49),(R Z6156 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3652,Z6840,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R Z6868 u40 40),(R u1 Z12 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z4851,(R Z7634 u94 94),(R (R Z967 u81 81) u84 84)⟩,⟨Z2025,Z5576,Z2025,Z2025⟩,⟨Z2978,(R Z6268 u40 40),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z206 1),Z3883,(R Z7000 u70 70),(R u1 Z206 1)⟩,⟨(R u82 Z1316 82),Z4982,(R Z7737 u110 110),(R u82 Z1316 82)⟩,⟨Z2300,Z5728,Z2300,Z2300⟩,⟨(R u63 Z3137 63),(R Z6466 u40 40),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4364,(R (R Z7126 u94 94) u118 118),(R Z483 u42 42)⟩,⟨Z1470,(R Z5114 u14 14),Z1470,Z1470⟩,⟨(R u113 Z2535 113),Z5860,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),Z6618,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4696,(R Z7415 u85 85),(R u79 Z660 79)⟩,⟨Z1809,Z5439,Z1809,Z1809⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6071 u70 70),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3524,(R Z6768 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R (R Z6894 u40 40) u70 70),(R u1 Z37 1)⟩,⟨(R Z1154 u24 24),Z4872,(R Z7663 u110 110),(R Z1154 u24 24)⟩,⟨Z2080,Z5602,Z2080,Z2080⟩,⟨Z3006,(R Z6310 u85 85),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z320 15),(R Z4012 u100 100),(R (R Z7033 u70 70) u110 110),(R u15 Z320 15)⟩,⟨Z1371,Z5008,Z7767,Z1371⟩,⟨Z2347,(R Z5753 u100 100),Z2347,Z2347⟩,⟨Z3186,(R Z6504 u94 94),Z3186,Z3186⟩⟩,⟨⟨Z512,(R Z4432 u100 100),Z7151,Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5138 u14 14) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z5960,Z2594,Z2594⟩,⟨(R u127 Z3299 127),(R Z6651 u40 40),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4742,(R Z7452 u85 85),(R u15 Z741 15)⟩,⟨Z1879,(R Z5469 u100 100),Z1879,Z1879⟩,⟨(R u63 Z2826 63),(R Z6100 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3579,(R Z6792 u85 85),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R (R Z6943 u70 70) u85 85),(R u65 Z115 65)⟩,⟨Z1242,(R Z4912 u14 14),(R Z7687 u118 118),Z1242⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5640,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3057 127),Z6402,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4088,(R (R Z7075 u40 40) u85 85),(R (R Z379 u24 24) u40 40)⟩,⟨Z1401,Z5028,(R (R Z7801 u40 40) u118 118),Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5780 u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),Z6540,(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z576,Z4520,(R (R Z7300 u40 40) u85 85),Z576⟩,⟨(R u88 Z1649 88),(R (R Z5156 u14 14) u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2636 113),Z6000,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3352,(R Z6700 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z763 15),(R Z4763 u14 14),Z7575,(R u15 Z763 15)⟩,⟨Z1920,Z5508,Z1920,Z1920⟩,⟨(R (R Z2884 u24 24) u40 40),Z6134,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3632,(R Z6827 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z159,Z3848,(R (R Z6980 u70 70) u118 118),Z159⟩,⟨(R Z1286 u81 81),Z4963,(R (R Z7715 u40 40) u94 94),(R Z1286 u81 81)⟩,⟨(R Z2214 u44 44),Z5705,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3105 108),(R Z6434 u110 110),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z429,(R Z4160 u14 14),Z7108,Z429⟩,⟨Z1424,(R Z5089 u14 14),(R (R Z7849 u110 110) u118 118),Z1424⟩,⟨(R u49 Z2511 49),Z5806,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),Z6580,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4600,(R (R Z7351 u94 94) u118 118),(R u108 Z610 108)⟩,⟨Z1735,(R Z5185 u14 14),Z1735,Z1735⟩,⟨Z2678,(R Z6031 u70 70),Z2678,Z2678⟩,⟨Z3420,(R (R Z6727 u70 70) u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4816 u100 100),(R Z7601 u110 110),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1973 u70 70) u118 118),Z5540,(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨(R u49 Z2930 49),(R Z6162 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3660,Z6845,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R (R Z6879 u110 110) u118 118),(R u65 Z20 65)⟩,⟨(R u20 Z980 20),Z4856,(R (R Z7641 u94 94) u118 118),(R u20 Z980 20)⟩,⟨Z2058,Z5582,Z2058,Z2058⟩,⟨(R Z2989 u42 42),Z6282,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z3934 u100 100),(R (R Z7012 u70 70) u110 110),(R (R Z244 u70 70) u85 85)⟩,⟨(R u82 Z1323 82),Z4990,(R Z7744 u110 110),(R u82 Z1323 82)⟩,⟨Z2313,Z5739,Z2313,Z2313⟩,⟨(R u127 Z3152 127),(R Z6478 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4388,(R Z7130 u40 40),(R u106 Z489 106)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5118 u14 14),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2542 49),Z5872,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),Z6627,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4712,(R (R Z7427 u40 40) u85 85),(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1815 u100 100),(R Z5444 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2775 u22 22),(R Z6078 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3539,(R Z6775 u110 110),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R Z6920 u70 70),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4891,(R Z7667 u40 40),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2095,Z5607,Z2095,Z2095⟩,⟨(R u106 Z3010 106),(R Z6316 u85 85),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4032,Z7055,(R u79 Z340 79)⟩,⟨Z1388,(R Z5012 u100 100),(R Z7774 u118 118),Z1388⟩,⟨Z2362,(R Z5758 u100 100),Z2362,Z2362⟩,⟨Z3192,(R Z6512 u94 94),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z525 15),Z4452,(R Z7157 u40 40),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5143 u14 14),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R Z5972 u85 85),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,Z6664,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z745 79),Z4747,(R (R Z7466 u85 85) u118 118),(R u79 Z745 79)⟩,⟨Z1893,Z5473,Z1893,Z1893⟩,⟨(R u127 Z2841 127),(R Z6110 u85 85),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3598,Z6812,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R Z6965 u70 70),(R u65 Z126 65)⟩,⟨Z1256,(R Z4918 u14 14),(R (R Z7693 u94 94) u110 110),Z1256⟩,⟨(R u106 Z2171 106),Z5650,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3073,(R Z6407 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u88 Z398 88),Z4108,(R Z7081 u85 85),(R u88 Z398 88)⟩,⟨(R u20 Z1405 20),Z5035,Z7816,(R u20 Z1405 20)⟩,⟨Z2454,(R Z5785 u100 100),Z2454,Z2454⟩,⟨(R u63 Z3233 63),(R Z6555 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4544,(R Z7332 u94 94),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5161 u14 14),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u20 Z2654 20),Z6008,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3378,Z6707,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z767 15),(R Z4767 u14 14),(R (R Z7581 u40 40) u94 94),(R u15 Z767 15)⟩,⟨Z1929,Z5512,Z1929,Z1929⟩,⟨(R u88 Z2903 88),Z6139,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3639,(R Z6831 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z172,Z3860,(R (R (R Z6985 u40 40) u70 70) u94 94),Z172⟩,⟨Z1291,Z4968,(R Z7720 u94 94),Z1291⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5712 u100 100),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3109 108),(R Z6442 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4176 u14 14),Z7112,(R u65 Z446 65)⟩,⟨Z1432,(R Z5093 u14 14),Z1432,Z1432⟩,⟨(R u49 Z2518 49),Z5812,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),Z6592,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4620,Z7359,(R u15 Z630 15)⟩,⟨(R u106 Z1756 106),(R Z5190 u14 14),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z6044 u70 70) u85 85),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3437,Z6735,Z3437,Z3437⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),Z4822,(R Z7612 u40 40),(R u86 (R u82 Z908 82) 86)⟩,⟨Z1977,(R Z5548 u100 100),Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R Z6234 u85 85),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3668,(R Z6849 u40 40),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R Z6883 u118 118),(R u65 Z25 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4860 u100 100),(R Z7645 u40 40),(R (R u20 Z995 20) u24 24)⟩,⟨Z2065,Z5586,Z2065,Z2065⟩,⟨Z2995,Z6290,Z2995,Z2995⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3992,(R (R Z7016 u40 40) u70 70),(R (R Z271 u14 14) u22 22)⟩,⟨(R u82 Z1334 82),Z4998,(R (R Z7750 u40 40) u110 110),(R u82 Z1334 82)⟩,⟨Z2321,Z5745,Z2321,Z2321⟩,⟨(R u127 Z3163 127),Z6490,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z498 106),Z4408,Z7136,(R u106 Z498 106)⟩,⟨Z1504,(R Z5126 u14 14),Z1504,Z1504⟩,⟨(R u49 Z2547 49),Z5914,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),(R Z6632 u40 40),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4728,(R (R Z7441 u85 85) u94 94),(R u15 Z726 15)⟩,⟨Z1828,Z5455,Z1828,Z1828⟩,⟨(R Z2779 u22 22),(R (R Z6088 u70 70) u110 110),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3557,(R (R Z6782 u85 85) u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3773,(R (R Z6925 u40 40) u70 70),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u88 Z1218 88),Z4901,(R Z7672 u40 40),(R u88 Z1218 88)⟩,⟨(R Z2105 u42 42),(R Z5615 u100 100),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3024 63),(R (R Z6334 u85 85) u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4048,(R Z7061 u40 40),(R u79 Z346 79)⟩,⟨Z1393,(R Z5019 u100 100),Z7784,Z1393⟩,⟨(R Z2372 u14 14),(R Z5763 u100 100),(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨Z3197,(R (R Z6526 u94 94) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z544 79),Z4468,(R (R Z7168 u110 110) u118 118),(R u79 Z544 79)⟩,⟨Z1618,(R Z5147 u14 14),Z1618,Z1618⟩,⟨(R u113 Z2621 113),Z5984,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3323,Z6671,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z749 79),(R Z4753 u14 14),(R (R Z7473 u40 40) u85 85),(R u79 Z749 79)⟩,⟨Z1900,Z5480,Z1900,Z1900⟩,⟨(R u127 Z2850 127),Z6122,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3613,(R Z6818 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R Z6970 u70 70),(R u65 Z130 65)⟩,⟨Z1262,Z4953,(R (R Z7698 u40 40) u94 94),Z1262⟩,⟨(R u106 Z2182 106),Z5662,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3092 u44 44),Z6414,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4132 u14 14),Z7098,(R u1 Z411 1)⟩,⟨(R u20 Z1409 20),Z5048,(R (R (R Z7828 u40 40) u110 110) u118 118),(R u20 Z1409 20)⟩,⟨(R Z2477 u44 44),Z5792,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3237 63),(R Z6562 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4560 u100 100),Z7337,(R u108 Z595 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5166 u14 14),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u20 Z2660 20),Z6018,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3395,(R Z6715 u70 70),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z787 79),Z4808,(R Z7587 u94 94),(R u79 Z787 79)⟩,⟨Z1933,Z5523,Z1933,Z1933⟩,⟨Z2912,Z6148,Z2912,Z2912⟩,⟨Z3645,(R Z6836 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3864,(R (R (R Z6990 u70 70) u94 94) u118 118),(R (R Z190 u84 84) u100 100)⟩,⟨Z1298,Z4974,(R (R (R Z7728 u94 94) u110 110) u118 118),Z1298⟩,⟨(R u108 Z2275 108),(R Z5716 u100 100),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3114 108),(R Z6450 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4316,Z7117,(R u65 Z452 65)⟩,⟨(R Z1441 u84 84),(R Z5100 u14 14),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2525 113),Z5816,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),Z6598,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4640,(R Z7380 u40 40),(R u79 Z645 79)⟩,⟨Z1773,Z5420,Z1773,Z1773⟩,⟨Z2700,(R Z6056 u70 70),Z2700,Z2700⟩,⟨Z3467,Z6739,Z3467,Z3467⟩⟩,⟨⟨(R u20 Z924 20),Z4827,Z7622,(R u20 Z924 20)⟩,⟨(R Z2001 u40 40),Z5555,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),Z6246,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3684,Z6855,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3703,(R (R Z6865 u40 40) u110 110),(R u1 Z5 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z4839 u100 100),Z7631,(R (R Z964 u81 81) u84 84)⟩,⟨Z2010,Z5564,Z2010,Z2010⟩,⟨Z2965,Z6256,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z199 1),Z3875,(R (R Z6997 u70 70) u110 110),(R u1 Z199 1)⟩,⟨(R Z1309 u18 18),Z4979,Z7733,(R Z1309 u18 18)⟩,⟨(R u108 Z2287 108),Z5722,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3124,Z6460,Z3124,Z3124⟩⟩,⟨⟨(R Z480 u14 14),Z4340,(R Z7122 u94 94),(R Z480 u14 14)⟩,⟨Z1447,(R Z5106 u14 14),Z1447,Z1447⟩,⟨(R u113 Z2531 113),Z5833,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,Z6608,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),Z4684,(R Z7395 u118 118),(R u79 Z657 79)⟩,⟨Z1788,Z5431,Z1788,Z1788⟩,⟨(R u49 Z2719 49),(R Z6064 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,Z6747,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3758,(R (R Z6890 u70 70) u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨Z1141,(R Z4867 u100 100),(R Z7656 u110 110),Z1141⟩,⟨Z2076,(R Z5598 u100 100),Z2076,Z2076⟩,⟨(R u106 Z3003 106),(R Z6302 u85 85),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z305 15),Z4005,(R Z7024 u70 70),(R u15 Z305 15)⟩,⟨Z1366,Z5003,(R (R Z7764 u110 110) u118 118),Z1366⟩,⟨(R Z2343 u110 110),Z5750,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3177,(R Z6496 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u106 Z503 106),Z4420,(R Z7148 u110 110),(R u106 Z503 106)⟩,⟨(R (R Z1526 u14 14) u22 22),(R Z5135 u14 14),(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨(R u113 Z2575 113),(R Z5956 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3296 127),(R (R Z6646 u40 40) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4738,(R (R Z7449 u85 85) u110 110),(R u15 Z732 15)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5464 u100 100),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u63 Z2815 63),(R (R Z6096 u70 70) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3572,(R (R Z6789 u85 85) u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R (R Z6936 u70 70) u85 85),(R u1 Z92 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4909 u14 14),(R Z7684 u110 110),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2113 106),Z5624,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3049 127),(R (R Z6344 u85 85) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4076,(R (R Z7071 u85 85) u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1398,Z5025,Z7795,Z1398⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5776 u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3224 u110 110) u118 118),Z6534,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z562,(R Z4513 u100 100),(R Z7295 u85 85),Z562⟩,⟨Z1629,(R (R Z5153 u14 14) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2633 113),Z5992,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3335,(R (R Z6695 u110 110) u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4758 u14 14) u100 100),(R Z7567 u94 94),(R u79 Z754 79)⟩,⟨Z1912,Z5505,Z1912,Z1912⟩,⟨Z2870,(R Z6128 u94 94),Z2870,Z2870⟩,⟨Z3618,Z6823,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z150,Z3842,(R (R Z6975 u40 40) u70 70),Z150⟩,⟨(R Z1282 u81 81),Z4960,(R Z7711 u94 94),(R Z1282 u81 81)⟩,⟨(R Z2210 u44 44),(R Z5671 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3097 u44 44),(R Z6424 u40 40),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4148 u14 14),(R Z7105 u118 118),(R u1 Z423 1)⟩,⟨(R u20 Z1414 20),Z5055,(R Z7837 u110 110),(R u20 Z1414 20)⟩,⟨(R Z2504 u110 110),Z5803,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3248 127),Z6568,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4584 u100 100),(R (R Z7346 u40 40) u94 94),(R u108 Z606 108)⟩,⟨Z1724,(R Z5179 u14 14),Z1724,Z1724⟩,⟨(R u20 Z2666 20),Z6027,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3415,(R Z6722 u70 70),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z793 79),Z4813,(R Z7595 u118 118),(R u79 Z793 79)⟩,⟨Z1944,Z5536,Z1944,Z1944⟩,⟨(R u49 Z2926 49),Z6158,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3654,(R Z6841 u40 40),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3721,(R Z6870 u110 110),(R u1 Z15 1)⟩,⟨(R Z969 u81 81),Z4853,(R (R Z7636 u40 40) u94 94),(R Z969 u81 81)⟩,⟨Z2027,Z5577,Z2027,Z2027⟩,⟨(R Z2986 u42 42),Z6272,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z213 1),Z3884,(R (R Z7002 u40 40) u70 70),(R u1 Z213 1)⟩,⟨Z1317,Z4987,(R Z7739 u118 118),Z1317⟩,⟨Z2302,Z5729,Z2302,Z2302⟩,⟨(R u63 Z3138 63),(R Z6468 u40 40),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4368,(R Z7127 u94 94),(R (R Z484 u14 14) u42 42)⟩,⟨Z1471,(R Z5115 u14 14),Z1471,Z1471⟩,⟨(R u113 Z2537 113),Z5863,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),Z6620,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z669,Z4700,(R Z7422 u85 85),Z669⟩,⟨(R Z1812 u100 100),Z5440,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2755,(R Z6072 u70 70),Z2755,Z2755⟩,⟨Z3525,Z6769,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R Z6898 u70 70),(R u1 Z39 1)⟩,⟨(R u88 Z1162 88),Z4873,Z7664,(R u88 Z1162 88)⟩,⟨(R Z2081 u100 100),Z5604,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u106 Z3007 106),(R Z6311 u85 85),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z328 79),Z4016,(R (R Z7034 u70 70) u118 118),(R u79 Z328 79)⟩,⟨Z1375,Z5009,(R Z7768 u118 118),Z1375⟩,⟨Z2350,(R Z5755 u100 100),Z2350,Z2350⟩,⟨Z3188,(R (R Z6506 u40 40) u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z513 15),Z4436,(R (R Z7154 u40 40) u110 110),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5139 u14 14),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),Z5966,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3300 127),(R Z6652 u40 40),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4743,(R Z7458 u85 85),(R u79 Z742 79)⟩,⟨Z1880,(R Z5470 u100 100),Z1880,Z1880⟩,⟨(R u127 Z2834 127),Z6106,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3589,(R Z6807 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R (R Z6960 u70 70) u94 94),(R u65 Z116 65)⟩,⟨Z1248,(R Z4915 u14 14),(R Z7688 u94 94),Z1248⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5642,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3062 127),Z6404,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4092,(R (R Z7078 u85 85) u110 110),(R u88 Z385 88)⟩,⟨(R u20 Z1402 20),Z5031,(R Z7812 u110 110),(R u20 Z1402 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5782 u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),(R Z6543 u40 40),(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z579,Z4524,(R Z7304 u85 85),Z579⟩,⟨(R u88 Z1650 88),(R Z5157 u14 14),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2645,(R Z6002 u40 40),Z2645,Z2645⟩,⟨Z3372,(R Z6702 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z764 15),(R Z4764 u14 14),Z7577,(R u15 Z764 15)⟩,⟨Z1922,Z5509,Z1922,Z1922⟩,⟨(R (R Z2885 u24 24) u40 40),Z6135,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3633,Z6828,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3849,(R Z6981 u70 70),(R u20 Z160 20)⟩,⟨(R Z1287 u81 81),Z4965,(R (R (R Z7716 u40 40) u94 94) u118 118),(R Z1287 u81 81)⟩,⟨(R u108 Z2217 108),(R Z5708 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3106,(R Z6436 u110 110),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z434 65),(R Z4168 u14 14),Z7109,(R u65 Z434 65)⟩,⟨Z1426,(R Z5090 u14 14),(R Z7850 u110 110),Z1426⟩,⟨(R u49 Z2515 49),Z5807,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R Z6587 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4608,Z7353,(R u108 Z611 108)⟩,⟨(R Z1736 u42 42),(R Z5187 u14 14),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2684,(R Z6032 u70 70),Z2684,Z2684⟩,⟨Z3432,(R Z6728 u70 70),Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4817,Z7602,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1974 u70 70) u110 110) u118 118),Z5541,(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R (R Z1974 u70 70) u110 110) u118 118)⟩,⟨(R u49 Z2932 49),(R Z6164 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3661,(R Z6846 u118 118),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R Z6880 u110 110),(R u65 Z21 65)⟩,⟨(R u20 Z990 20),Z4857,(R Z7642 u94 94),(R u20 Z990 20)⟩,⟨Z2059,Z5583,Z2059,Z2059⟩,⟨(R Z2990 u42 42),Z6284,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3942,(R Z7013 u70 70),(R (R Z268 u14 14) u22 22)⟩,⟨Z1324,Z4991,Z7745,Z1324⟩,⟨Z2316,Z5740,Z2316,Z2316⟩,⟨(R u127 Z3153 127),Z6482,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z491,Z4392,(R Z7133 u110 110),Z491⟩,⟨(R Z1496 u94 94),(R Z5123 u14 14),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2543 49),(R Z5879 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),Z6628,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),Z4716,(R Z7431 u85 85),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨Z1817,Z5450,Z1817,Z1817⟩,⟨(R Z2776 u22 22),(R Z6079 u70 70),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3542,Z6776,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,(R (R Z6921 u70 70) u94 94),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4894,(R (R Z7669 u40 40) u110 110),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2096,(R Z5608 u100 100),Z2096,Z2096⟩,⟨Z3013,(R Z6318 u85 85),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z341 79),Z4036,Z7056,(R u79 Z341 79)⟩,⟨Z1389,(R Z5013 u100 100),(R Z7779 u40 40),Z1389⟩,⟨(R Z2369 u42 42),(R Z5759 u100 100),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3194,(R (R Z6520 u94 94) u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),Z4456,(R Z7159 u110 110),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5144 u14 14),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2606 49),Z5978,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3320,(R Z6667 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z746 79),Z4748,(R Z7467 u85 85),(R u79 Z746 79)⟩,⟨Z1894,Z5477,Z1894,Z1894⟩,⟨(R u127 Z2846 127),(R Z6112 u85 85),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3602,Z6815,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R (R Z6967 u70 70) u110 110),(R u65 Z127 65)⟩,⟨Z1257,(R Z4919 u14 14),(R Z7694 u94 94),Z1257⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5651,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3082,(R Z6408 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u88 Z399 88),Z4112,Z7095,(R u88 Z399 88)⟩,⟨Z1406,Z5043,(R Z7817 u118 118),Z1406⟩,⟨Z2470,(R Z5786 u100 100),Z2470,Z2470⟩,⟨(R u63 Z3234 63),(R Z6556 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4548,Z7333,(R Z589 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5162 u14 14),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u20 Z2656 20),(R Z6014 u110 110),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3380,Z6708,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z768 15),Z4799,(R (R Z7584 u94 94) u110 110),(R u15 Z768 15)⟩,⟨Z1930,Z5519,Z1930,Z1930⟩,⟨(R u88 Z2904 88),Z6140,(R u88 Z2904 88),(R u88 Z2904 88)⟩,⟨Z3641,(R (R Z6832 u40 40) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z178,Z3861,(R (R Z6986 u70 70) u94 94),Z178⟩,⟨Z1292,(R Z4969 u100 100),(R (R Z7721 u94 94) u118 118),Z1292⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5713 u100 100),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3111 108),(R Z6444 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4180 u14 14),(R Z7114 u110 110),(R u65 Z447 65)⟩,⟨Z1433,(R Z5094 u14 14),Z1433,Z1433⟩,⟨(R u49 Z2520 49),Z5813,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3256 127),(R Z6594 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4628,(R Z7360 u118 118),(R u15 Z631 15)⟩,⟨(R Z1761 u100 100),(R Z5191 u14 14),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6050 u70 70),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3439,Z6736,Z3439,Z3439⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z4823,(R (R Z7616 u40 40) u118 118),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1989,(R Z5549 u100 100),Z1989,Z1989⟩,⟨(R u113 Z2946 113),(R Z6236 u85 85),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3670,Z6850,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3746,(R Z6885 u70 70),(R u65 Z27 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z4862 u100 100),(R Z7648 u110 110),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z2066,Z5587,Z2066,Z2066⟩,⟨(R u106 Z2997 106),Z6291,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3993,(R (R (R Z7018 u40 40) u70 70) u110 110),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1337 u94 94),Z4999,(R Z7751 u40 40),(R Z1337 u94 94)⟩,⟨Z2338,Z5746,Z2338,Z2338⟩,⟨(R u127 Z3164 127),Z6491,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z499,Z4412,(R Z7138 u40 40),Z499⟩,⟨Z1507,(R Z5127 u14 14),Z1507,Z1507⟩,⟨(R u49 Z2549 49),Z5915,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),(R (R Z6638 u40 40) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4732,(R (R Z7443 u85 85) u94 94),(R u15 Z727 15)⟩,⟨Z1834,Z5460,Z1834,Z1834⟩,⟨Z2806,(R Z6090 u70 70),Z2806,Z2806⟩,⟨Z3559,(R Z6783 u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3774,(R Z6926 u70 70),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4903,Z7675,(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2107 u42 42),(R Z5616 u100 100),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3025 63),(R (R Z6336 u85 85) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z349,(R Z4052 u14 14),(R Z7066 u118 118),Z349⟩,⟨Z1394,(R Z5020 u100 100),(R Z7791 u110 110),Z1394⟩,⟨(R (R Z2373 u14 14) u42 42),(R Z5764 u100 100),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨Z3198,(R (R Z6528 u94 94) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z545 79),Z4496,(R Z7169 u110 110),(R u79 Z545 79)⟩,⟨Z1619,(R (R Z5148 u14 14) u100 100),Z1619,Z1619⟩,⟨(R u113 Z2622 113),(R Z5985 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3324,Z6672,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z750 79),(R Z4754 u14 14),(R (R Z7485 u85 85) u110 110),(R u79 Z750 79)⟩,⟨Z1901,Z5484,Z1901,Z1901⟩,⟨(R u127 Z2852 127),Z6124,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3614,Z6819,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3832,(R (R Z6971 u70 70) u94 94),Z139⟩,⟨Z1264,Z4955,(R Z7702 u94 94),Z1264⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5663 u100 100),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3093,Z6416,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z414 1),(R Z4135 u14 14),Z7099,(R u1 Z414 1)⟩,⟨Z1410,Z5050,(R (R Z7829 u40 40) u110 110),Z1410⟩,⟨(R Z2478 u40 40),Z5793,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3238 63),(R Z6563 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4568 u100 100),(R Z7339 u110 110),(R u108 Z600 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5167 u14 14),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2661,Z6020,Z2661,Z2661⟩,⟨Z3397,(R Z6718 u70 70),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z788 79),Z4809,Z7588,(R u79 Z788 79)⟩,⟨Z1934,Z5530,Z1934,Z1934⟩,⟨(R u49 Z2914 49),(R Z6153 u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3647,(R (R Z6837 u94 94) u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3866,(R (R Z6991 u70 70) u94 94),(R (R Z191 u84 84) u100 100)⟩,⟨Z1300,Z4975,(R (R Z7729 u94 94) u110 110),Z1300⟩,⟨(R u108 Z2278 108),Z5717,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3115,(R Z6452 u94 94),Z3115,Z3115⟩⟩,⟨⟨Z455,Z4320,(R Z7118 u94 94),Z455⟩,⟨(R Z1442 u84 84),(R Z5101 u14 14),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2526 113),Z5824,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),Z6599,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4644,(R (R Z7381 u40 40) u118 118),(R u79 Z646 79)⟩,⟨Z1774,Z5422,Z1774,Z1774⟩,⟨(R u49 Z2706 49),(R (R Z6058 u70 70) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3510,(R Z6741 u40 40),Z3510,Z3510⟩⟩,⟨⟨(R u20 Z926 20),(R Z4828 u100 100),(R Z7627 u110 110),(R u20 Z926 20)⟩,⟨(R Z2002 u40 40),Z5556,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),Z6248,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3686,(R Z6859 u110 110),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3704,(R Z6866 u40 40),(R u1 Z6 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4849 u100 100),(R Z7632 u118 118),(R (R Z965 u81 81) u84 84)⟩,⟨Z2013,Z5574,Z2013,Z2013⟩,⟨Z2966,Z6260,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z200 1),Z3880,(R Z6998 u70 70),(R u1 Z200 1)⟩,⟨(R Z1310 u18 18),Z4980,(R Z7734 u40 40),(R Z1310 u18 18)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5723,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3127 63),Z6462,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4348,(R (R Z7124 u94 94) u110 110),(R (R Z481 u14 14) u42 42)⟩,⟨Z1452,(R Z5111 u14 14),Z1452,Z1452⟩,⟨(R u113 Z2532 113),Z5853,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R Z6615 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4688,(R Z7397 u118 118),(R u79 Z658 79)⟩,⟨Z1789,Z5432,Z1789,Z1789⟩,⟨(R u113 Z2738 113),(R Z6066 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,(R Z6764 u85 85),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R Z6891 u70 70),Z35⟩,⟨Z1142,Z4868,Z7657,Z1142⟩,⟨(R Z2077 u100 100),Z5599,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3004,(R (R Z6306 u85 85) u94 94),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z308 15),Z4007,(R (R Z7031 u70 70) u110 110),(R u15 Z308 15)⟩,⟨Z1369,Z5004,(R Z7765 u110 110),Z1369⟩,⟨(R Z2344 u110 110),Z5751,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3182,(R Z6498 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u106 Z504 106),Z4424,Z7149,(R u106 Z504 106)⟩,⟨Z1553,(R Z5136 u14 14),Z1553,Z1553⟩,⟨(R u113 (R u82 Z2576 82) 113),Z5958,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3297 127),(R (R Z6647 u40 40) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4740,(R Z7450 u85 85),(R u15 Z735 15)⟩,⟨Z1871,(R Z5465 u100 100),Z1871,Z1871⟩,⟨(R u63 Z2820 63),(R Z6098 u70 70),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3575,(R Z6790 u85 85),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R (R Z6938 u70 70) u85 85),(R u1 Z103 1)⟩,⟨Z1235,(R Z4910 u14 14),(R Z7685 u118 118),Z1235⟩,⟨(R u106 Z2116 106),Z5630,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3050 127),(R Z6346 u85 85),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4080,(R Z7072 u85 85),(R (R Z377 u24 24) u40 40)⟩,⟨(R u20 Z1399 20),Z5026,(R Z7796 u118 118),(R u20 Z1399 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5778 u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3225 u94 94) u118 118),Z6536,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z565,(R Z4515 u100 100),(R (R Z7296 u85 85) u94 94),Z565⟩,⟨(R Z1630 u24 24),(R (R Z5154 u14 14) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),Z5994,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3341,(R (R Z6696 u110 110) u118 118),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z757 79),(R Z4759 u14 14),(R Z7571 u40 40),(R u79 Z757 79)⟩,⟨Z1918,Z5506,Z1918,Z1918⟩,⟨(R (R Z2882 u24 24) u40 40),Z6130,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3619,(R Z6825 u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3845,(R (R Z6978 u70 70) u110 110),(R u20 Z153 20)⟩,⟨(R Z1283 u81 81),Z4961,(R (R Z7712 u40 40) u94 94),(R Z1283 u81 81)⟩,⟨(R Z2211 u44 44),Z5676,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3099,Z6426,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4152 u14 14) u100 100),Z7106,(R u1 Z424 1)⟩,⟨Z1421,Z5056,(R (R Z7838 u110 110) u118 118),Z1421⟩,⟨(R u49 Z2509 49),Z5804,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),Z6572,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4588 u100 100),(R (R Z7349 u94 94) u110 110),(R u108 Z607 108)⟩,⟨(R Z1733 u42 42),(R Z5182 u14 14),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u20 Z2667 20),Z6028,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3417,(R Z6723 u70 70),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z794 79),Z4814,Z7596,(R u79 Z794 79)⟩,⟨Z1951,Z5538,Z1951,Z1951⟩,⟨(R u49 Z2927 49),Z6159,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3656,Z6842,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,Z6871,(R u1 Z18 1)⟩,⟨(R u20 Z978 20),Z4854,(R (R Z7639 u94 94) u110 110),(R u20 Z978 20)⟩,⟨Z2028,Z5579,Z2028,Z2028⟩,⟨Z2987,(R Z6279 u110 110),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R Z7006 u70 70),(R u65 Z233 65)⟩,⟨Z1318,Z4988,Z7740,Z1318⟩,⟨Z2303,Z5730,Z2303,Z2303⟩,⟨(R u63 Z3140 63),Z6470,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),Z4380,Z7128,(R (R Z485 u14 14) u42 42)⟩,⟨Z1492,(R Z5116 u14 14),Z1492,Z1492⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5869,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3269 63),(R Z6623 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4704,(R (R Z7423 u85 85) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1813 u100 100),Z5442,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2764,(R (R Z6074 u40 40) u70 70),Z2764,Z2764⟩,⟨Z3536,Z6770,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R (R Z6899 u70 70) u118 118),(R u1 Z40 1)⟩,⟨(R Z1181 u85 85),Z4874,(R Z7665 u118 118),(R Z1181 u85 85)⟩,⟨(R Z2082 u100 100),Z5605,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u106 Z3008 106),(R Z6312 u85 85),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4020,(R Z7035 u70 70),(R u79 Z331 79)⟩,⟨Z1376,Z5010,(R Z7772 u110 110),Z1376⟩,⟨Z2351,(R Z5756 u100 100),Z2351,Z2351⟩,⟨Z3189,(R (R Z6507 u40 40) u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z518 15),Z4440,(R Z7155 u40 40),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5140 u14 14),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),Z5968,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3316,(R Z6659 u110 110),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z743 79),Z4745,(R (R Z7461 u40 40) u85 85),(R u79 Z743 79)⟩,⟨Z1885,(R Z5471 u100 100),Z1885,Z1885⟩,⟨(R u127 Z2837 127),Z6107,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3591,Z6808,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R Z6961 u70 70),(R u65 Z117 65)⟩,⟨Z1251,(R Z4916 u14 14),(R Z7689 u94 94),Z1251⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5647,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3063 127),(R Z6405 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z389 88),Z4100,(R Z7079 u85 85),(R u88 Z389 88)⟩,⟨(R u20 Z1403 20),Z5032,(R (R Z7813 u110 110) u118 118),(R u20 Z1403 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5783 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),Z6546,(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z586,Z4536,(R (R Z7305 u85 85) u118 118),Z586⟩,⟨(R Z1655 u94 94),(R Z5159 u14 14),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2647,(R Z6004 u40 40),Z2647,Z2647⟩,⟨Z3375,(R Z6704 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z765 15),(R Z4765 u14 14),(R Z7578 u94 94),(R u15 Z765 15)⟩,⟨Z1923,Z5510,Z1923,Z1923⟩,⟨(R u88 Z2892 88),Z6136,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3635,(R Z6829 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3854,(R (R Z6982 u70 70) u94 94),(R u20 Z161 20)⟩,⟨Z1288,Z4966,(R (R Z7717 u40 40) u94 94),Z1288⟩,⟨(R u108 Z2224 108),(R Z5709 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3107 108),Z6438,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4169 u14 14),Z7110,(R u65 Z437 65)⟩,⟨Z1427,(R Z5091 u14 14),(R (R Z7851 u110 110) u118 118),Z1427⟩,⟨(R u49 Z2516 49),Z5808,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3253 127),(R Z6588 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z612,Z4612,(R Z7355 u40 40),Z612⟩,⟨(R Z1737 u42 42),(R Z5188 u14 14),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2694 u100 100),(R Z6040 u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3434,(R (R Z6729 u70 70) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4818,(R Z7603 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),(R Z5542 u100 100),(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨Z2935,Z6166,Z2935,Z2935⟩,⟨Z3665,Z6847,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R Z6881 u118 118),(R u65 Z23 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),Z4858,Z7643,(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z2060,Z5584,Z2060,Z2060⟩,⟨(R Z2991 u42 42),(R Z6286 u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z269 u14 14),Z3976,(R (R Z7014 u70 70) u118 118),(R Z269 u14 14)⟩,⟨(R u82 Z1328 82),(R Z4992 u100 100),(R Z7746 u118 118),(R u82 Z1328 82)⟩,⟨Z2318,Z5742,Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R Z6486 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4400,Z7134,(R u106 Z492 106)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5124 u14 14),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u49 Z2544 49),Z5882,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),(R Z6630 u40 40),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),Z4720,(R Z7433 u85 85),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨Z1821,Z5453,Z1821,Z1821⟩,⟨(R Z2777 u22 22),(R Z6080 u70 70),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3543,(R Z6777 u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3769,(R Z6922 u70 70),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u88 Z1216 88),Z4898,(R Z7670 u40 40),(R u88 Z1216 88)⟩,⟨Z2099,(R Z5611 u100 100),Z2099,Z2099⟩,⟨Z3018,(R Z6320 u85 85),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z343 79),Z4040,(R Z7057 u94 94),(R u79 Z343 79)⟩,⟨Z1390,(R Z5017 u100 100),(R (R Z7780 u40 40) u118 118),Z1390⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z5760 u100 100),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3195,(R Z6522 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z539 79),Z4460,(R Z7161 u118 118),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5145 u14 14),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2608 49),Z5980,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3321,(R Z6668 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z747 79),Z4749,(R (R Z7471 u40 40) u85 85),(R u79 Z747 79)⟩,⟨Z1896,Z5478,Z1896,Z1896⟩,⟨(R u127 Z2847 127),Z6118,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3603,(R Z6816 u118 118),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R Z6968 u70 70),(R u65 Z128 65)⟩,⟨Z1259,(R Z4920 u14 14),(R (R Z7695 u94 94) u118 118),Z1259⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5653 u100 100),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3086,Z6410,Z3086,Z3086⟩⟩,⟨⟨(R Z401 u70 70),Z4116,(R Z7096 u94 94),(R Z401 u70 70)⟩,⟨Z1407,Z5044,(R Z7820 u40 40),Z1407⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5787 u100 100),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3235 63),Z6558,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4552,Z7335,(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5163 u14 14),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u20 Z2657 20),(R Z6015 u110 110),(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3392,(R Z6711 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z785 79),(R Z4803 u100 100),(R Z7585 u94 94),(R u79 Z785 79)⟩,⟨Z1931,Z5520,Z1931,Z1931⟩,⟨(R u88 Z2905 88),(R Z6143 u40 40),(R u88 Z2905 88),(R u88 Z2905 88)⟩,⟨Z3642,(R Z6833 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3862,(R (R (R Z6988 u70 70) u94 94) u110 110),(R Z188 u84 84)⟩,⟨Z1294,Z4970,(R Z7722 u94 94),Z1294⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5714 u100 100),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3112,Z6446,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z449 65),(R Z4184 u14 14),Z7115,(R u65 Z449 65)⟩,⟨Z1436,(R Z5098 u14 14),Z1436,Z1436⟩,⟨(R u49 Z2522 49),Z5814,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3257 127),(R Z6595 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4632,Z7367,(R u15 Z633 15)⟩,⟨Z1765,(R Z5192 u14 14),Z1765,Z1765⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6052 u70 70),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3460,(R Z6737 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z917,Z4824,(R Z7617 u40 40),Z917⟩,⟨Z1990,(R Z5550 u100 100),Z1990,Z1990⟩,⟨(R u113 Z2947 113),Z6242,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3680,(R Z6852 u110 110),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3747,(R (R Z6886 u70 70) u85 85),(R u65 Z28 65)⟩,⟨(R Z1046 u22 22),(R Z4864 u100 100),Z7649,(R Z1046 u22 22)⟩,⟨Z2070,(R Z5588 u100 100),Z2070,Z2070⟩,⟨Z2998,Z6292,Z2998,Z2998⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3995,(R (R Z7019 u40 40) u70 70),(R (R Z273 u14 14) u22 22)⟩,⟨Z1341,Z5000,(R (R Z7752 u40 40) u118 118),Z1341⟩,⟨Z2339,Z5747,Z2339,Z2339⟩,⟨(R u127 Z3165 127),Z6492,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4413,(R Z7141 u110 110),(R u106 Z500 106)⟩,⟨Z1513,(R (R Z5128 u14 14) u100 100),Z1513,Z1513⟩,⟨(R u113 Z2569 113),Z5918,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3293 127),(R (R Z6639 u40 40) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4733 u14 14),(R Z7444 u85 85),(R u15 Z728 15)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5461,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 Z2808 63),(R Z6092 u70 70),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3560,(R Z6784 u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z88,Z3793,(R (R Z6928 u70 70) u110 110),Z88⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4906 u14 14),Z7677,(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2108 u42 42),Z5621,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3030 63),(R Z6338 u85 85),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z353,Z4064,Z7067,Z353⟩,⟨Z1395,Z5021,(R (R Z7792 u110 110) u118 118),Z1395⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z5766 u100 100),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3199,(R Z6530 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z550 79),Z4500,(R Z7170 u118 118),(R u79 Z550 79)⟩,⟨Z1622,(R (R Z5149 u14 14) u100 100),Z1622,Z1622⟩,⟨(R u113 Z2623 113),(R Z5986 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3325,(R Z6690 u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z751 79),(R Z4755 u14 14),(R (R Z7486 u85 85) u118 118),(R u79 Z751 79)⟩,⟨Z1905,Z5495,Z1905,Z1905⟩,⟨Z2855,(R Z6125 u94 94),Z2855,Z2855⟩,⟨Z3615,Z6820,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3837,(R Z6972 u70 70),Z141⟩,⟨Z1265,(R Z4956 u100 100),(R (R Z7708 u94 94) u110 110),Z1265⟩,⟨Z2189,(R Z5664 u100 100),Z2189,Z2189⟩,⟨(R Z3094 u44 44),Z6418,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4136 u14 14),Z7101,(R u1 Z415 1)⟩,⟨(R u20 Z1411 20),Z5052,(R (R Z7830 u40 40) u118 118),(R u20 Z1411 20)⟩,⟨(R (R Z2479 u40 40) u44 44),Z5794,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3241 63),(R Z6564 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4572 u100 100),Z7340,(R u108 Z601 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5168 u14 14),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u20 Z2663 20),(R Z6022 u118 118),(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3399,(R Z6719 u70 70),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z789 79),Z4810,(R Z7590 u40 40),(R u79 Z789 79)⟩,⟨Z1941,(R Z5532 u100 100),Z1941,Z1941⟩,⟨(R u49 Z2917 49),(R Z6154 u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3649,(R Z6838 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3868,(R Z6992 u70 70),(R (R Z192 u84 84) u100 100)⟩,⟨Z1301,Z4976,(R (R Z7730 u94 94) u118 118),Z1301⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5719,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3116 108),Z6454,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z459,Z4324,(R Z7119 u94 94),Z459⟩,⟨(R Z1444 u84 84),(R Z5103 u14 14),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2527 113),Z5828,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),Z6600,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4648,(R Z7382 u40 40),(R u79 Z647 79)⟩,⟨Z1783,Z5427,Z1783,Z1783⟩,⟨(R u49 Z2707 49),(R (R Z6060 u70 70) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3512,(R Z6744 u110 110),Z3512,Z3512⟩⟩,⟨⟨Z960,Z4834,(R (R Z7628 u110 110) u118 118),Z960⟩,⟨Z2004,Z5557,Z2004,Z2004⟩,⟨(R u113 Z2956 113),(R Z6250 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3688,Z6860,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R (R Z6867 u40 40) u118 118),(R u1 Z8 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z4850,(R Z7633 u94 94),(R (R Z966 u81 81) u84 84)⟩,⟨Z2024,Z5575,Z2024,Z2024⟩,⟨Z2969,Z6264,Z2969,Z2969⟩⟩,⟨⟨(R u1 Z201 1),Z3881,(R (R Z6999 u70 70) u118 118),(R u1 Z201 1)⟩,⟨(R Z1312 u18 18),(R Z4981 u100 100),Z7735,(R Z1312 u18 18)⟩,⟨Z2295,Z5724,Z2295,Z2295⟩,⟨(R u63 Z3128 63),Z6464,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),Z4356,(R Z7125 u94 94),(R (R Z482 u14 14) u42 42)⟩,⟨Z1455,(R Z5113 u14 14),Z1455,Z1455⟩,⟨(R u113 Z2534 113),Z5856,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R Z6616 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4692,(R Z7413 u85 85),(R u79 Z659 79)⟩,⟨Z1791,Z5437,Z1791,Z1791⟩,⟨(R u113 Z2743 113),(R Z6068 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3522,Z6767,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R Z6893 u70 70),(R u1 Z36 1)⟩,⟨(R Z1153 u24 24),Z4870,Z7661,(R Z1153 u24 24)⟩,⟨(R Z2078 u100 100),Z5600,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u106 Z3005 106),(R (R Z6308 u85 85) u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4008,(R (R (R Z7032 u70 70) u110 110) u118 118),(R u15 Z309 15)⟩,⟨Z1370,Z5006,(R Z7766 u118 118),Z1370⟩,⟨(R Z2345 u110 110),Z5752,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3183,(R Z6500 u94 94),Z3183,Z3183⟩⟩,⟨⟨Z506,Z4428,(R Z7150 u118 118),Z506⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5137 u14 14),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z5959,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3298 127),(R Z6650 u40 40),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4741 u100 100),(R (R Z7451 u85 85) u118 118),(R u15 Z739 15)⟩,⟨Z1873,(R Z5467 u100 100),Z1873,Z1873⟩,⟨(R u63 Z2823 63),(R Z6099 u70 70),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3578,(R (R Z6791 u85 85) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3814,(R (R (R Z6939 u40 40) u70 70) u85 85),(R u1 Z104 1)⟩,⟨Z1236,(R (R Z4911 u14 14) u100 100),Z7686,Z1236⟩,⟨Z2135,Z5639,Z2135,Z2135⟩,⟨(R u127 Z3051 127),(R Z6348 u85 85),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4084 u100 100),(R Z7074 u85 85),(R (R Z378 u24 24) u40 40)⟩,⟨Z1400,Z5027,(R Z7800 u40 40),Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5779 u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3226 u94 94) u110 110),Z6538,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z567,(R Z4516 u100 100),(R Z7299 u85 85),Z567⟩,⟨(R Z1631 u24 24),(R (R Z5155 u14 14) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),Z5996,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3351,(R Z6699 u110 110),Z3351,Z3351⟩⟩,⟨⟨Z758,(R Z4762 u14 14),Z7572,Z758⟩,⟨Z1919,Z5507,Z1919,Z1919⟩,⟨(R (R Z2883 u24 24) u40 40),Z6132,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3620,Z6826,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3847,(R Z6979 u70 70),(R u20 Z158 20)⟩,⟨(R Z1285 u81 81),Z4962,(R (R (R Z7714 u40 40) u94 94) u110 110),(R Z1285 u81 81)⟩,⟨(R Z2212 u44 44),Z5679,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3100 108),Z6428,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4156 u14 14),(R Z7107 u94 94),(R u1 Z426 1)⟩,⟨Z1423,(R Z5088 u14 14),Z7841,Z1423⟩,⟨(R u49 Z2510 49),Z5805,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),(R Z6576 u40 40),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4592,(R Z7350 u94 94),(R u108 Z609 108)⟩,⟨(R Z1734 u42 42),(R Z5184 u14 14),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2668,(R Z6030 u70 70),Z2668,Z2668⟩,⟨Z3418,(R (R Z6724 u40 40) u70 70),Z3418,Z3418⟩⟩,⟨⟨Z810,Z4815,(R Z7598 u40 40),Z810⟩,⟨(R (R Z1971 u110 110) u118 118),Z5539,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u49 Z2929 49),Z6160,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3658,(R Z6844 u110 110),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R Z6878 u110 110),(R u65 Z19 65)⟩,⟨(R u20 Z979 20),Z4855,(R Z7640 u94 94),(R u20 Z979 20)⟩,⟨Z2029,Z5581,Z2029,Z2029⟩,⟨(R Z2988 u42 42),(R Z6280 u110 110),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),Z3886,(R (R Z7009 u40 40) u70 70),(R u65 Z238 65)⟩,⟨(R u82 Z1322 82),Z4989,(R Z7741 u40 40),(R u82 Z1322 82)⟩,⟨Z2312,Z5731,Z2312,Z2312⟩,⟨(R u127 Z3151 127),Z6472,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z488,(R Z4384 u100 100),Z7129,Z488⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z5117 u14 14) u100 100),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2541,Z5870,Z2541,Z2541⟩,⟨(R u63 Z3270 63),(R Z6624 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4708,(R Z7426 u85 85),(R (R Z719 u70 70) u110 110)⟩,⟨(R Z1814 u100 100),Z5443,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2767,(R (R Z6075 u40 40) u70 70),Z2767,Z2767⟩,⟨Z3538,(R Z6772 u40 40),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R Z6900 u70 70),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4875,Z7666,(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2083,Z5606,Z2083,Z2083⟩,⟨Z3009,(R Z6314 u85 85),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z335 79),Z4028,(R (R Z7036 u70 70) u118 118),(R u79 Z335 79)⟩,⟨Z1382,Z5011,Z7773,Z1382⟩,⟨Z2356,(R Z5757 u100 100),Z2356,Z2356⟩,⟨Z3190,(R (R Z6508 u40 40) u94 94),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z519 15),Z4448,(R (R Z7156 u40 40) u118 118),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5142 u14 14),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),(R Z5970 u85 85),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,(R Z6660 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),Z4746,(R Z7465 u85 85),(R u79 Z744 79)⟩,⟨Z1892,(R Z5472 u100 100),Z1892,Z1892⟩,⟨(R u127 Z2840 127),Z6108,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3593,Z6809,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R (R Z6964 u40 40) u70 70),(R u65 Z118 65)⟩,⟨Z1254,(R Z4917 u14 14),(R (R Z7690 u40 40) u94 94),Z1254⟩,⟨(R u106 Z2170 106),Z5648,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3071,(R Z6406 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u88 Z396 88),Z4104,(R (R Z7080 u85 85) u118 118),(R u88 Z396 88)⟩,⟨Z1404,Z5033,(R Z7815 u118 118),Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5784 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),Z6548,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4540,Z7331,(R Z587 u44 44)⟩,⟨Z1659,(R Z5160 u14 14),Z1659,Z1659⟩,⟨Z2652,Z6006,Z2652,Z2652⟩,⟨Z3376,Z6706,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z766 15),(R Z4766 u14 14),(R Z7579 u94 94),(R u15 Z766 15)⟩,⟨Z1924,(R Z5511 u100 100),Z1924,Z1924⟩,⟨(R u88 Z2895 88),Z6138,(R u88 Z2895 88),(R u88 Z2895 88)⟩,⟨Z3637,(R Z6830 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z163,Z3858,(R (R Z6983 u70 70) u94 94),Z163⟩,⟨Z1289,Z4967,(R (R Z7719 u94 94) u110 110),Z1289⟩,⟨Z2241,(R Z5711 u100 100),Z2241,Z2241⟩,⟨Z3108,Z6440,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z440 65),(R Z4172 u14 14),(R Z7111 u40 40),(R u65 Z440 65)⟩,⟨Z1430,(R (R Z5092 u14 14) u100 100),(R Z7852 u118 118),Z1430⟩,⟨(R u49 Z2517 49),Z5811,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3254 127),Z6590,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,Z4616,(R Z7358 u110 110),Z618⟩,⟨(R u106 Z1755 106),(R Z5189 u14 14),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2695 u84 84),(R (R Z6042 u70 70) u85 85),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3436,(R Z6730 u70 70),Z3436,Z3436⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z4821,Z7604,(R u86 (R u82 Z907 82) 86)⟩,⟨(R (R (R Z1976 u70 70) u110 110) u118 118),(R Z5547 u100 100),(R (R (R Z1976 u70 70) u110 110) u118 118),(R (R (R Z1976 u70 70) u110 110) u118 118)⟩,⟨(R u113 Z2940 113),Z6168,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3666,Z6848,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3742,Z6882,(R u65 Z24 65)⟩,⟨(R (R u20 (R Z993 u18 18) 20) u24 24),(R Z4859 u100 100),Z7644,(R (R u20 (R Z993 u18 18) 20) u24 24)⟩,⟨Z2064,Z5585,Z2064,Z2064⟩,⟨Z2992,(R Z6288 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R Z270 u22 22),(R Z3980 u14 14),(R Z7015 u70 70),(R Z270 u22 22)⟩,⟨(R u82 Z1329 82),Z4993,Z7747,(R u82 Z1329 82)⟩,⟨Z2319,Z5744,Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R Z6488 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z497,Z4404,(R Z7135 u118 118),Z497⟩,⟨Z1501,(R Z5125 u14 14),Z1501,Z1501⟩,⟨(R u49 Z2546 49),Z5890,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),(R Z6631 u40 40),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),Z4724,(R (R (R Z7437 u40 40) u85 85) u94 94),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨Z1822,(R Z5454 u100 100),Z1822,Z1822⟩,⟨(R Z2778 u22 22),(R (R Z6087 u70 70) u110 110),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3553,(R Z6781 u85 85),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3771,(R Z6923 u70 70),(R u65 Z65 65)⟩,⟨(R u88 Z1217 88),Z4899,(R (R Z7671 u40 40) u118 118),(R u88 Z1217 88)⟩,⟨(R Z2104 u42 42),(R Z5614 u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3019 63),(R Z6328 u85 85),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4044,Z7058,(R u79 Z344 79)⟩,⟨Z1392,(R Z5018 u100 100),(R Z7781 u40 40),Z1392⟩,⟨(R (R Z2371 u14 14) u42 42),(R Z5762 u100 100),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨Z3196,(R Z6524 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z543 79),Z4464,Z7162,(R u79 Z543 79)⟩,⟨Z1606,(R Z5146 u14 14),Z1606,Z1606⟩,⟨(R u49 Z2610 49),Z5982,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3322,Z6670,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z748 79),Z4750,(R (R (R Z7472 u40 40) u85 85) u118 118),(R u79 Z748 79)⟩,⟨Z1899,Z5479,Z1899,Z1899⟩,⟨(R u127 Z2849 127),Z6120,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3604,Z6817,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R (R Z6969 u70 70) u118 118),(R u65 Z129 65)⟩,⟨Z1260,Z4952,(R Z7696 u94 94),Z1260⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5654,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3089,Z6412,Z3089,Z3089⟩⟩,⟨⟨Z406,Z4120,Z7097,Z406⟩,⟨(R u20 Z1408 20),Z5046,(R (R Z7827 u40 40) u110 110),(R u20 Z1408 20)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5788 u100 100),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3236 63),Z6560,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4556 u100 100),(R Z7336 u40 40),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5164 u14 14),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2658,(R Z6016 u110 110),Z2658,Z2658⟩,⟨Z3394,(R Z6712 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z786 79),Z4804,(R (R Z7586 u94 94) u118 118),(R u79 Z786 79)⟩,⟨Z1932,(R Z5522 u100 100),Z1932,Z1932⟩,⟨(R Z2906 u118 118),(R Z6144 u40 40),(R Z2906 u118 118),(R Z2906 u118 118)⟩,⟨Z3644,(R (R Z6835 u94 94) u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3863,(R (R Z6989 u70 70) u94 94),(R Z189 u100 100)⟩,⟨Z1295,Z4971,(R (R Z7727 u94 94) u110 110),Z1295⟩,⟨(R u108 Z2274 108),(R Z5715 u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3113 108),Z6448,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4188 u14 14),(R Z7116 u118 118),(R u65 Z450 65)⟩,⟨Z1439,(R Z5099 u14 14),Z1439,Z1439⟩,⟨(R u49 Z2524 49),Z5815,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),(R Z6596 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4636,(R Z7377 u40 40),(R u15 Z634 15)⟩,⟨Z1770,Z5418,Z1770,Z1770⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6054 u70 70),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3465,Z6738,Z3465,Z3465⟩⟩,⟨⟨(R u20 Z922 20),Z4825,Z7620,(R u20 Z922 20)⟩,⟨Z1996,Z5554,Z1996,Z1996⟩,⟨(R u113 Z2952 113),Z6244,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3683,(R Z6854 u118 118),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3749,(R Z6888 u70 70),(R u65 Z30 65)⟩,⟨(R Z1048 u22 22),(R Z4865 u100 100),(R Z7650 u118 118),(R Z1048 u22 22)⟩,⟨Z2071,Z5589,Z2071,Z2071⟩,⟨(R u106 Z3001 106),(R Z6298 u85 85),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z300,Z3996,(R (R (R Z7020 u40 40) u70 70) u118 118),Z300⟩,⟨Z1343,Z5001,(R Z7753 u40 40),Z1343⟩,⟨Z2341,Z5748,Z2341,Z2341⟩,⟨(R u127 Z3166 127),(R Z6494 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4415,Z7142,(R u106 Z501 106)⟩,⟨(R (R Z1521 u14 14) u22 22),(R Z5129 u14 14),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨(R u113 Z2570 113),Z5922,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3294 127),(R (R Z6640 u40 40) u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z729 15),Z4736,(R Z7445 u85 85),(R u15 Z729 15)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5462,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u63 Z2811 63),(R (R Z6094 u70 70) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3561,(R Z6785 u85 85),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R Z6929 u70 70),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4907 u14 14),(R Z7682 u110 110),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2110 106),Z5622,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3037 63),(R Z6340 u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z354,Z4068,(R Z7069 u85 85),Z354⟩,⟨(R u20 Z1396 20),Z5023,(R Z7793 u110 110),(R u20 Z1396 20)⟩,⟨Z2401,(R Z5767 u100 100),Z2401,Z2401⟩,⟨Z3200,(R Z6531 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z555 79),Z4508,Z7171,(R u79 Z555 79)⟩,⟨(R Z1627 u24 24),(R (R Z5151 u14 14) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2624 113),(R Z5988 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3326,(R Z6691 u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z752 79),(R Z4756 u14 14),(R Z7487 u85 85),(R u79 Z752 79)⟩,⟨Z1906,Z5499,Z1906,Z1906⟩,⟨Z2859,(R Z6126 u94 94),Z2859,Z2859⟩,⟨Z3616,Z6821,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3840,(R Z6973 u70 70),(R u20 Z147 20)⟩,⟨Z1267,Z4957,(R Z7709 u94 94),Z1267⟩,⟨Z2203,(R Z5668 u100 100),Z2203,Z2203⟩,⟨(R Z3095 u44 44),Z6420,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4140 u14 14),(R Z7103 u110 110),(R u1 Z420 1)⟩,⟨(R u20 Z1412 20),Z5053,(R Z7831 u40 40),(R u20 Z1412 20)⟩,⟨(R u108 Z2497 108),Z5795,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3244 63),Z6566,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4576 u100 100),(R Z7341 u118 118),(R u108 Z604 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5171 u14 14),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,(R Z6024 u118 118),Z2664,Z2664⟩,⟨Z3408,(R (R Z6720 u70 70) u94 94),Z3408,Z3408⟩⟩,⟨⟨(R u79 Z790 79),Z4811,(R Z7593 u110 110),(R u79 Z790 79)⟩,⟨Z1942,Z5533,Z1942,Z1942⟩,⟨(R u49 Z2920 49),(R Z6155 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3651,Z6839,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z3873,(R Z6993 u70 70),(R (R Z193 u84 84) u100 100)⟩,⟨Z1304,Z4977,(R Z7731 u94 94),Z1304⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5720,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3117 108),Z6456,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z462,(R Z4332 u100 100),(R Z7120 u94 94),Z462⟩,⟨(R Z1445 u84 84),(R Z5104 u14 14),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2528 113),Z5831,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3262 127),(R Z6604 u40 40),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4676,(R Z7386 u118 118),(R u79 Z648 79)⟩,⟨Z1786,Z5428,Z1786,Z1786⟩,⟨(R u49 Z2712 49),(R Z6062 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3514,Z6745,Z3514,Z3514⟩⟩,⟨⟨Z961,Z4835,(R Z7629 u110 110),Z961⟩,⟨Z2006,Z5558,Z2006,Z2006⟩,⟨(R u113 Z2958 113),(R Z6252 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3697,(R Z6861 u118 118),Z3697,Z3697⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35264 ok35264)
