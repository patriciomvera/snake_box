import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s30414 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277077) (lf 9002902897670079692812) (lf 155653)) (node (lf 1826959) (lf 927848737836482614) (lf 9002956974950468698186) (lf 1826959)) (node (lf 97926681115943860034904130) (lf 900805692481929244) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564843680) (lf 1062972117002059788) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 79791760605869320014209028) (lf 3162443) (lf 1062939679261065252) (lf 79791760605869320014209028)) (node (lf 12416524455) (lf 954876381639639118) (lf 12416524455) (lf 12416524455)) (node (lf 59928820162635) (lf 8265123222106065813544) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742795) (lf 11946156082) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013707411) (lf 3359103) (lf 828760191729549360) (lf 12013707411)) (node (lf 11289920815357025861650) (lf 837765192095219728) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102158438002440724053245970) (lf 1135012667535753280) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662549) (lf 7674476113383164837896) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269787) (lf 819744752848519196) (lf 8117477220718175928376) (lf 1269787)) (node (lf 16711622825) (lf 756688305382555672) (lf 16711622825) (lf 16711622825)) (node (lf 138003407855819) (lf 8265123242996786741326) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180253) (lf 8707854069482969071624) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1597579) (lf 3522847) (lf 129751768203276) (lf 1597579)) (node (lf 12953329817) (lf 963877535123947578) (lf 134156257230956) (lf 12953329817)) (node (lf 98531217821732469624815622) (lf 9150512887853136592924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 1004396186398179364) (lf 1990891) (lf 1990891))) (node (node (lf 5033517067) (lf 3342675) (lf 120957285662756) (lf 5033517067)) (node (lf 3288686629) (lf 1117009268907638868) (lf 3288686629) (lf 3288686629)) (node (lf 59928551661581) (lf 900815588086579246) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484331) (lf 1004417079266902084) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537312403) (lf 107214597963792) (lf 120952453562416) (lf 10537312403)) (node (lf 16443187349) (lf 1116992771199516688) (lf 16443187349) (lf 16443187349)) (node (lf 64327672045651) (lf 954873077803089992) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 6567788562548890320904) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 1008913529384468508) (lf 13556596796) (lf 1286173)) (node (lf 94905178124557991190806554) (lf 864774696439644184) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398229021) (lf 9150593984532266614870) (lf 51133398229021) (lf 51133398229021)) (node (lf 115457138689183988937637950) (lf 8707601870102859120652) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11074084997) (lf 3309875) (lf 1098959680723976212) (lf 11074084997)) (node (lf 15369314469) (lf 963877535526600768) (lf 15369314469) (lf 15369314469)) (node (lf 44535120453641) (lf 7600842277067709333544) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 882796792805621798) (lf 16443613413) (lf 16443613413))) (node (node (lf 85771370446980) (lf 3440993) (lf 108862791794726) (lf 85771370446980)) (node (lf 4093943821) (lf 1135043458626453624) (lf 4093943821) (lf 4093943821)) (node (lf 114912858300559) (lf 1008906378532192310) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040960209) (lf 1004417079669555274) (lf 16040960209) (lf 16040960209))) (node (node (lf 10268893331) (lf 123156241842192) (lf 945870276460675120) (lf 10268893331)) (node (lf 135802102669479) (lf 927851479636181008) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319253) (lf 8265105225299742343240) (lf 134704470319253) (lf 134704470319253)) (node (lf 17249018101) (lf 801715504489578504) (lf 17249018101) (lf 17249018101))) (node (node (lf 121506572230797) (lf 954870334661230632) (lf 7674755369545411149892) (lf 121506572230797)) (node (lf 11658900736126696767516) (lf 7822347312344609701912) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 121510733455517) (lf 105012487749640) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067553) (lf 936825693676109836) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 747687702123823140) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 1008916278633300040) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033081278475) (lf 7822284270745919422504) (lf 50033081278475) (lf 50033081278475)) (node (lf 15503777959) (lf 122607492284464) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175837705) (lf 3252619) (lf 891806189405831210) (lf 26939175837705)) (node (lf 8781505959233624260750) (lf 1008892084880637968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412305) (lf 8265069188806141919290) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 14764728412) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330320810210796666888) (lf 89620398833688) (lf 108863597101106) (lf 10330320810210796666888)) (node (lf 66524816023593) (lf 981901273039798288) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804116164759) (lf 1135023662652096588) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846250171) (lf 8117450172732132589576) (lf 16846250171) (lf 16846250171))) (node (node (lf 778267) (lf 107214061273134) (lf 8707854102468317904964) (lf 778267)) (node (lf 140750441922744) (lf 6862945485923151052828) (lf 140750441922744) (lf 140750441922744)) (node (lf 778319) (lf 1004400582834143244) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 909804095509331980) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 8117477196528920117260) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 1008906383028650038) (lf 8707854105766852788298) (lf 2214830097)) (node (lf 97926681115943859833552900) (lf 8043681221830785957916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 882810540257738772) (lf 942183) (lf 942183))) (node (node (lf 110511187370117) (lf 3391821) (lf 909817289648865316) (lf 110511187370117)) (node (lf 12416524425) (lf 981897979403911246) (lf 12416524425) (lf 12416524425)) (node (lf 42336231399437) (lf 8264961095818015064110) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 12348809272) (lf 16846266603) (lf 16846266603))) (node (node (lf 14161240211) (lf 3473791) (lf 882806686598234160) (lf 14161240211)) (node (lf 12550824083) (lf 927837185984806928) (lf 12550824083) (lf 12550824083)) (node (lf 118211795902611) (lf 8265069192104676802624) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664461525) (lf 666607515668217864) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3959644179) (lf 864780749122306076) (lf 134152767569976) (lf 3959644179)) (node (lf 136902151184537) (lf 9297915701458217795608) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956933029675162) (lf 9298167932724164952142) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 666609714691473420) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1089541) (lf 3309861) (lf 9003074034455920082956) (lf 1089541)) (node (lf 319523) (lf 1116999922454822970) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 9298113862040845713436) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990819) (lf 882810541331480612) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3424599) (lf 765703200144965670) (lf 13624254603)) (node (lf 4093992997) (lf 1008923977362178134) (lf 4093992997) (lf 4093992997)) (node (lf 100344827939109294114947084) (lf 8265123225404600696878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960527) (lf 14966882372) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108525703317) (lf 107214866432016) (lf 936856480001851440) (lf 117108525703317)) (node (lf 134152768077972) (lf 1008908577555300368) (lf 134152768077972) (lf 134152768077972)) (node (lf 64327135158293) (lf 1135017065582264392) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 6567806576947399835656) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537319477269) (lf 1135014318951071772) (lf 14093533244) (lf 33537319477269)) (node (lf 1126004372998013082) (lf 9298023787849274884120) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332555767837) (lf 9298167939321234718810) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105567) (lf 6789167508031340363788) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 7748524305053594992660) (lf 13221601413)) (node (lf 30239321546759) (lf 1008913531800387648) (lf 30239321546759) (lf 30239321546759)) (node (lf 110514274869385) (lf 9297942731852075089960) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 12819152934) (lf 15369543845) (lf 15369543845))) (node (node (lf 85771370446980) (lf 3539297) (lf 134151559610406) (lf 85771370446980)) (node (lf 1433647) (lf 864774695634010128) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 8265069186607118663734) (lf 131405532684431) (lf 131405532684431)) (node (lf 2105553) (lf 14966931530) (lf 2105553) (lf 2105553))) (node (node (lf 12282159251) (lf 138551552344080) (lf 1098992666072973360) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 1117002666804314128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 9298140907827865796680) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 882780298319200264) (lf 2056315) (lf 2056315))) (node (node (lf 720662262378037388) (lf 1116985077504344104) (lf 8707773037675025088580) (lf 720662262378037388)) (node (lf 516143) (lf 9150512885654113337368) (lf 516143) (lf 516143)) (node (lf 139103322218653) (lf 1004410478170505224) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657838145) (lf 801717703512834060) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 765702100633337892) (lf 11208417415)) (node (lf 26940786663461) (lf 1135017070347386952) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 900812289551695912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16711999689) (lf 107764957872176) (lf 16711999689) (lf 16711999689))) (node (node (lf 44533509398537) (lf 3449251) (lf 1062942977796046890) (lf 44533509398537)) (node (lf 35737416622121) (lf 837761893560287248) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750363153) (lf 8265123232001670463546) (lf 53331750363153) (lf 53331750363153)) (node (lf 16309182643) (lf 16375513151) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330428900450345582600) (lf 954870333587488792) (lf 134152364916786) (lf 10330428900450345582600)) (node (lf 12953526455) (lf 1008926169741606928) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951382) (lf 1117012562409111628) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727732084845) (lf 108860778528776) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319063) (lf 981891932828155950) (lf 8117513257211776352326) (lf 1319063)) (node (lf 1597507) (lf 7084333436405832597532) (lf 1597507) (lf 1597507)) (node (lf 1827023) (lf 882782499154460684) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 990868890009960460) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 114358605185036) (lf 1335429)) (node (lf 4362346521) (lf 1135014320695902262) (lf 9002956978249003581520) (lf 4362346521)) (node (lf 8412670170696942895236) (lf 954848888547278876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 909808494965243924) (lf 1925349) (lf 1925349))) (node (node (lf 900812293645844612) (lf 3440975) (lf 107763145932836) (lf 900812293645844612)) (node (lf 3959775243) (lf 1117005968225271886) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140421) (lf 864786791067549742) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943787) (lf 122609640030268) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190542357) (lf 117660831105059) (lf 12348489776) (lf 46731190542357)) (node (lf 12416606373) (lf 1008901980485435408) (lf 12416606373) (lf 12416606373)) (node (lf 120410953375891) (lf 8043735284817523802176) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 8117233999950018412552) (lf 2023543) (lf 2023543))) (node (node (lf 12550643867) (lf 89620667269148) (lf 13153894460) (lf 12550643867)) (node (lf 33539064487963) (lf 7084369463003828371480) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555817045) (lf 9150548947436481200212) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606910172) (lf 6125057699778824273932) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1409392645) (lf 3260711) (lf 8117333085738890510356) (lf 1409392645)) (node (lf 1368227) (lf 900827140743299136) (lf 1368227) (lf 1368227)) (node (lf 8486466157489772093634) (lf 8265123215508996046876) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315693637) (lf 945860936114782244) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3391835) (lf 91263492030502) (lf 13624500363)) (node (lf 7315365931) (lf 1008926176385433690) (lf 7315365931) (lf 7315365931)) (node (lf 61028331806791) (lf 864791189114060854) (lf 61028331806791) (lf 61028331806791)) (node (lf 1958095) (lf 936857586962661446) (lf 1958095) (lf 1958095))) (node (node (lf 10537312389) (lf 109964249595920) (lf 13288128560) (lf 10537312389)) (node (lf 31339772796967) (lf 927847081589604368) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 8265069196502723313736) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 7674611221371986198536) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569869) (lf 837761900606865448) (lf 16375513148) (lf 51131384569869)) (node (lf 68723839311931) (lf 7896107267041817853976) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556749) (lf 1564767) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056415) (lf 93467883945996) (lf 2056415) (lf 2056415)))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 8117477200926966628372) (lf 7231862348606289805445)) (node (lf 88858040197222780681601030) (lf 1135014321366990912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490495625) (lf 9150404808059149271080) (lf 13490495625) (lf 13490495625)) (node (lf 1958119) (lf 105014769352746) (lf 1958119) (lf 1958119))) (node (node (lf 5301739535) (lf 3342691) (lf 936842186350526506) (lf 5301739535)) (node (lf 91277957943849737030778894) (lf 1116976278524854288) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125265038) (lf 8265123229802647207990) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679251) (lf 1099000918181838922) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429905047) (lf 783715955561054232) (lf 16375513136) (lf 14429905047)) (node (lf 1515577) (lf 136347495530512) (lf 1515577) (lf 1515577)) (node (lf 1098995421161226388) (lf 963883575726948428) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8255135803) (lf 945830694041911304) (lf 8255135803) (lf 8255135803))) (node (node (lf 990878240020267148) (lf 819750800632234030) (lf 8707800059272789360708) (lf 990878240020267148)) (node (lf 1564847) (lf 8265096191712208519192) (lf 1564847) (lf 1564847)) (node (lf 9298167940976811344028) (lf 945860934235734024) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249050817) (lf 828739301277106188) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 40133852209159) (lf 3293509) (lf 7674611236765148987428) (lf 40133852209159)) (node (lf 26940786663433) (lf 116561319460940) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314768011) (lf 927833887450169384) (lf 129207314768011) (lf 129207314768011)) (node (lf 1876137) (lf 115461539381296) (lf 1876137) (lf 1876137))) (node (node (lf 82209907429036952849072136) (lf 3187075) (lf 8707746001783609655338) (lf 82209907429036952849072136)) (node (lf 3288670225) (lf 927833887449874448) (lf 3288670225) (lf 3288670225)) (node (lf 15101206735) (lf 7896107289032050409536) (lf 15101206735) (lf 15101206735)) (node (lf 68727597867093) (lf 1099008066416705644) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 101715094446217) (lf 1008913529116033048) (lf 7305793459875714990136) (lf 101715094446217)) (node (lf 106115288719529) (lf 1135030259721961488) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398278219) (lf 7896161339924160348238) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 8117504215927661133832) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269911) (lf 1135002774548742190) (lf 9003002008747719229510) (lf 1269911)) (node (lf 680003) (lf 7379535384781250838556) (lf 680003) (lf 680003)) (node (lf 12987084341976450695200) (lf 1004417075508805644) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260681) (lf 7453367388276404027404) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 115458116829196) (lf 1335431)) (node (lf 6510092321) (lf 102265520750650) (lf 134154512400466) (lf 6510092321)) (node (lf 56630687899719) (lf 7822347314543632957468) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925351) (lf 14966489108) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3211601) (lf 8707773020082839044132) (lf 1006739467)) (node (lf 1053944579064422562) (lf 963886881576763476) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132727140365) (lf 8043645202929371578414) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224444023324234301610) (lf 120952655151164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981046451145187332) (lf 92369915805712) (lf 108856349261872) (lf 10182981046451145187332)) (node (lf 16443138213) (lf 864791188308672528) (lf 16443138213) (lf 16443138213)) (node (lf 8929206032956583854226) (lf 9150548936441364922432) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147447) (lf 738665109706276872) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 954870333855924252) (lf 936857579513495612) (lf 12550627467)) (node (lf 94902964506261946789871642) (lf 9150404799263056248856) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398294605) (lf 9298167936022699835476) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056863) (lf 738667308729532428) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 101165002326036) (lf 4630683653)) (node (lf 2751766533) (lf 927848738507571264) (lf 2751766533) (lf 2751766533)) (node (lf 8486466157489704943750) (lf 6862972514117985091624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941733) (lf 14966620196) (lf 1941733) (lf 1941733))) (node (node (lf 42333143965709) (lf 3539291) (lf 891803990382575654) (lf 42333143965709)) (node (lf 7315267621) (lf 1117015863829921888) (lf 7315267621) (lf 7315267621)) (node (lf 61028197523471) (lf 9150449851752004452406) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040911055) (lf 13288333382) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 116561319460880) (lf 13556596784) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 1008911876090232848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206611) (lf 8043735289215570313288) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259515448) (lf 74770817613832) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127663781805736280076) (lf 900827139132686376) (lf 7748524331441874059332) (lf 85837127663781805736280076)) (node (lf 4362575901) (lf 927825091357147160) (lf 4362575901) (lf 4362575901)) (node (lf 123709890978005) (lf 860277697908342792) (lf 123709890978005) (lf 123709890978005)) (node (lf 1958111) (lf 76969840869388) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617368583) (lf 3326269) (lf 120956211920916) (lf 2617368583)) (node (lf 100617059377319) (lf 954873085252239432) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081294923) (lf 8264979106917989695528) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911047) (lf 1004418177033715754) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222791) (lf 3178869) (lf 7674674290458467172394) (lf 11745222791)) (node (lf 855780147877691534) (lf 819740897712504848) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412365) (lf 9150449853951027707962) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 14966997074) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301641) (lf 878304192119652376) (lf 11945869362) (lf 31337759301641)) (node (lf 31339772715033) (lf 1008919572671741968) (lf 31339772715033) (lf 31339772715033)) (node (lf 12618104422856248672278) (lf 1135020364117164108) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980598971) (lf 1098953083654209544) (lf 16980598971) (lf 16980598971))) (node (node (lf 270351) (lf 864786796906020910) (lf 9002956971651933814852) (lf 270351)) (node (lf 96718788228421268288241696) (lf 9150548914451132366872) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1826911) (lf 990896930509520904) (lf 1826911) (lf 1826911)) (node (lf 2105569) (lf 7674674273965792755724) (lf 2105569) (lf 2105569)))) (node (node (node (lf 40134926082057) (lf 3227975) (lf 882795691481890852) (lf 40134926082057)) (node (lf 31338833158153) (lf 123156241842252) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053962173196812426) (lf 8043708250025619996712) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16711753897) (lf 122607492366386) (lf 16711753897) (lf 16711753897))) (node (node (lf 5570207763) (lf 3416479) (lf 120957688315946) (lf 5570207763)) (node (lf 32439284424723) (lf 1008898681950502928) (lf 32439284424723) (lf 32439284424723)) (node (lf 50033618231379) (lf 9298059838636526469184) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250566740) (lf 630578717843881992) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 828750302635278484) (lf 756694358065217564) (lf 108863999754296) (lf 828750302635278484)) (node (lf 12953526441) (lf 6420223625954293252120) (lf 12953526441) (lf 12953526441)) (node (lf 121510733439179) (lf 8043744299713359953998) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 9002956938666584981512) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237135) (lf 864791194952532022) (lf 8707800062571324244042) (lf 1237135)) (node (lf 1728707) (lf 7379562406379015110684) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 9396019212) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440913) (lf 8117450174931155845132) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 286725) (lf 3293461) (lf 7674755338759085572108) (lf 286725)) (node (lf 8191210140627507527822) (lf 954870335600754742) (lf 120959835799626) (lf 8191210140627507527822)) (node (lf 97926090784102505085681668) (lf 7600959364060951412764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 860277698713649172) (lf 843877) (lf 843877))) (node (node (lf 92919001325703) (lf 3195211) (lf 101166076067876) (lf 92919001325703)) (node (lf 11342766217) (lf 954876383787122766) (lf 11342766217) (lf 11342766217)) (node (lf 44535388921869) (lf 9150593959243499175976) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742763) (lf 14966734898) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161191059) (lf 3383707) (lf 97860561813552) (lf 14161191059)) (node (lf 12550856883) (lf 864786790262095888) (lf 12550856883) (lf 12550856883)) (node (lf 102158438020455122562727954) (lf 7822347334334842257472) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980582645) (lf 76974940848136) (lf 16980582645) (lf 16980582645))) (node (node (lf 1946378259) (lf 878301993364799516) (lf 8707800052675719594040) (lf 1946378259)) (node (lf 16711622809) (lf 7822176175558769311768) (lf 16711622809) (lf 16711622809)) (node (lf 120410684874907) (lf 9150566958536455831630) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719085) (lf 9003074032256896827400) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335443) (lf 3178789) (lf 134149814779916) (lf 1335443)) (node (lf 15100813465) (lf 981891933633462330) (lf 9003074078436385194076) (lf 15100813465)) (node (lf 118211393167559) (lf 9298086840443081441308) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925315) (lf 105014366699556) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3424597) (lf 129753378816036) (lf 9597722763)) (node (lf 4094042155) (lf 1135023667417153620) (lf 4094042155) (lf 4094042155)) (node (lf 59929625468941) (lf 8043681231726390607918) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980484325) (lf 945863680263340100) (lf 16980484325) (lf 16980484325))) (node (node (lf 14295408787) (lf 102258473984016) (lf 129749620326448) (lf 14295408787)) (node (lf 16443023509) (lf 1135007169977434128) (lf 16443023509) (lf 16443023509)) (node (lf 51132995624981) (lf 981894675969966152) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 747672308961034248) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944730714125) (lf 1116982328255512604) (lf 990902974870536252) (lf 15944730714125)) (node (lf 855786745484361882) (lf 7822284261949826400280) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725718605853) (lf 9298167937122211463254) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 6272640659568023879692) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221568645) (lf 3326259) (lf 7305793440084505690132) (lf 13221568645)) (node (lf 1026913085091496068) (lf 981890282822516800) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535120437257) (lf 7822203205952626606120) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 1004411579695415334) (lf 15906676933) (lf 15906676933))) (node (node (lf 85771370446980) (lf 3473761) (lf 8707773021182350671910) (lf 85771370446980)) (node (lf 7315365925) (lf 756688302966505488) (lf 7315365925) (lf 7315365925)) (node (lf 131405532717255) (lf 1116992771199696950) (lf 131405532717255) (lf 131405532717255)) (node (lf 1958097) (lf 945866978798223434) (lf 1958097) (lf 1958097))) (node (node (lf 10268893319) (lf 123158389325840) (lf 13959299120) (lf 10268893319)) (node (lf 135802102669463) (lf 954873077803057168) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007206597) (lf 9298122893429356281928) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114361) (lf 97865662087176) (lf 16712114361) (lf 16712114361))) (node (node (lf 88521223348365) (lf 963877533915988008) (lf 7748542345840383574084) (lf 88521223348365)) (node (lf 532543) (lf 7896134288639582126104) (lf 532543) (lf 532543)) (node (lf 139103053766813) (lf 74773166522376) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 9395634188) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 91270471270436) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 1008916280780783688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233317385855918146) (lf 8265006128515753967656) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2040039) (lf 105015708942384) (lf 2040039) (lf 2040039))) (node (node (lf 44531361882121) (lf 3375481) (lf 909820588183748650) (lf 44531361882121)) (node (lf 3288719401) (lf 1134992876326060048) (lf 3288719401) (lf 3288719401)) (node (lf 53331750395977) (lf 9298113878533520130106) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 14967079004) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330428900450345598996) (lf 107212584878104) (lf 114361155321906) (lf 10330428900450345598996)) (node (lf 66524816023577) (lf 1135023662652096528) (lf 66524816023577) (lf 66524816023577)) (node (lf 135804116066455) (lf 981902372551442508) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 8707745983091911983112) (lf 16846119099) (lf 16846119099))) (node (node (lf 778263) (lf 927848737299611694) (lf 9003002007648207601732) (lf 778263)) (node (lf 1153027620231119008) (lf 7084306414808068325404) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843423) (lf 76970042294284) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 936825693676208140) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 8707773006888699510796) (lf 1106053)) (node (lf 4362346525) (lf 1008913531129298998) (lf 9003002010946742485066) (lf 4362346525)) (node (lf 117111478853765) (lf 8265042150715703230492) (lf 117111478853765) (lf 117111478853765)) (node (lf 942187) (lf 882786897200971796) (lf 942187) (lf 942187))) (node (node (lf 110512261243017) (lf 3457357) (lf 936838887815741476) (lf 110512261243017)) (node (lf 828755251310133384) (lf 981897981551394894) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59929625469003) (lf 7084387489496965791790) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906726091) (lf 14966784056) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161436819) (lf 3506559) (lf 891813885987192880) (lf 14161436819)) (node (lf 16308986035) (lf 954858784151683088) (lf 16308986035) (lf 16308986035)) (node (lf 133605361361107) (lf 9150512907644345892928) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549861) (lf 7231790284410349322248) (lf 16980549861) (lf 16980549861))) (node (node (lf 6107389979) (lf 878307490923020316) (lf 891820483057057852) (lf 6107389979)) (node (lf 9150449853405433495704) (lf 7084333434206809341976) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 9224371956933029609626) (lf 9298276019115222040654) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131228) (lf 7231790286609372577804) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 90169885884436) (lf 1409359877)) (node (lf 352291) (lf 1135009371618508858) (lf 352291) (lf 352291)) (node (lf 118210990497927) (lf 8043744272225569259548) (lf 118210990497927) (lf 118210990497927)) (node (lf 1597603) (lf 891817740586237988) (lf 1597603) (lf 1597603))) (node (node (lf 11476787339) (lf 3490135) (lf 93469628776486) (lf 11476787339)) (node (lf 2885984269) (lf 1117010368419266646) (lf 2885984269) (lf 2885984269)) (node (lf 100344827939109294114897932) (lf 9298167915131978907694) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449731119) (lf 990899676537126980) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268876933) (lf 105564055535632) (lf 13153894448) (lf 10268876933)) (node (lf 134152365310100) (lf 1135009369000722448) (lf 134152365310100) (lf 134152365310100)) (node (lf 64327672045637) (lf 7822347338732888768584) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 765686707470549000) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 783718705078321192) (lf 1098993765584617532) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 900803493458673688) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057741) (lf 105015709261880) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105535) (lf 765688906493804556) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 108861583835156) (lf 11074183301)) (node (lf 56628540153895) (lf 1116998271643877440) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399367) (lf 7084369471799921393704) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 11140849702) (lf 1892455) (lf 1892455))) (node (node (lf 10470137988) (lf 3162467) (lf 828755793683021866) (lf 10470137988)) (node (lf 26941189349415) (lf 900803493189845008) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297862) (lf 9150512902146787754038) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753462198480) (lf 990902975072010314) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 14429642899) (lf 734172511369134104) (lf 14093533232) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 113254932774928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 9150593976835685220424) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389615723) (lf 891787497708158984) (lf 8389615723) (lf 8389615723))) (node (node (lf 8117288054694580748428) (lf 1116999921246863400) (lf 9002920942854914785348) (lf 8117288054694580748428)) (node (lf 1581247) (lf 9298086838244058185752) (lf 1581247) (lf 1581247)) (node (lf 139103053717661) (lf 891817738707189768) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050873) (lf 7305712370893166362636) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 7231889378995314442276) (lf 13355901063)) (node (lf 31338833174565) (lf 113260637044812) (lf 31338833174565) (lf 31338833174565)) (node (lf 129207314800843) (lf 7600959370658021179432) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503794345) (lf 107758515421232) (lf 15503794345) (lf 15503794345))) (node (node (lf 82209907356971112272592904) (lf 3473785) (lf 1098971775351881770) (lf 82209907356971112272592904)) (node (lf 26941189333009) (lf 864783491727163408) (lf 26941189333009) (lf 26941189333009)) (node (lf 12396576851988690042896) (lf 900825483691229248) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056519836713138) (lf 16375513183) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094462613) (lf 963859940656201752) (lf 909828284765143096) (lf 101715094462613)) (node (lf 12416639145) (lf 1117012562409111568) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553853078) (lf 1135026961187029068) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889558125) (lf 111059801817096) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1319055) (lf 1008901984982138926) (lf 120959567364166) (lf 1319055)) (node (lf 565315) (lf 7600842270470639566876) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 891817738975625228) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 1062926485121630220) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 8117504218126684389388) (lf 1597573)) (node (lf 6509830169) (lf 864793393975787578) (lf 134154378182736) (lf 6509830169)) (node (lf 1026937276495052932) (lf 981870486714155036) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990885) (lf 945837291984273428) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793297612932) (lf 3457359) (lf 108862657576996) (lf 7379454317793297612932)) (node (lf 7181131819) (lf 1117005970372755534) (lf 7181131819) (lf 7181131819)) (node (lf 59928820162629) (lf 7600923345159537033262) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250187) (lf 1564732) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182981046451145187346) (lf 107212584452112) (lf 1062950674377408560) (lf 10182981046451145187346)) (node (lf 12416606357) (lf 1116988373152940048) (lf 12416606357) (lf 12416606357)) (node (lf 8929206034056162730178) (lf 9298113881832055013440) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147507) (lf 9002677715489687502856) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698127515) (lf 107212853313564) (lf 990899676335603772) (lf 14698127515)) (node (lf 33539064422427) (lf 7379517368183718068248) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555817037) (lf 9298122900026426048596) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153060609204256988) (lf 6272631652368769122316) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 81367887380500) (lf 2483134469)) (node (lf 1400995) (lf 105564055633984) (lf 1400995) (lf 1400995)) (node (lf 7896134315035445444742) (lf 9298140883638609985564) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564549) (lf 1004418176631062564) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 11140464678) (lf 7453250302387237781643)) (node (lf 7315218445) (lf 1117012567442522202) (lf 7315218445) (lf 7315218445)) (node (lf 61028331806735) (lf 7822284278442500816950) (lf 61028331806735) (lf 61028331806735)) (node (lf 1958063) (lf 945864786217418822) (lf 1958063) (lf 1958063))) (node (node (lf 14295474325) (lf 13086851088) (lf 1062958370958917680) (lf 14295474325)) (node (lf 31339772698647) (lf 954868679756480528) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544200348022960848916) (lf 9150512912042392404040) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2039929) (lf 93467615510536) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 878304193193394216) (lf 1062970465587003452) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 8043681219631762702360) (lf 4094124061) (lf 4094124061)) (node (lf 51132995575837) (lf 120959097626716) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023663) (lf 8707628891700623392780) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1105927) (lf 3440955) (lf 8707773011286746021908) (lf 1105927)) (node (lf 88859811120685952419553314) (lf 109962102145096) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14027399305) (lf 9297978760649094119464) (lf 14027399305) (lf 14027399305)) (node (lf 2023655) (lf 1004400584847409194) (lf 2023655) (lf 2023655))) (node (node (lf 5301985295) (lf 3244397) (lf 11408900138) (lf 5301985295)) (node (lf 96218744414351) (lf 1134990677302771728) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092016033906830) (lf 7379562422871689527354) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 14966980688) (lf 7852679219) (lf 7852679219))) (node (node (lf 7896026202252887867526) (lf 878297595049787416) (lf 1062970465587003440) (lf 7896026202252887867526)) (node (lf 35737953558569) (lf 954876376337989648) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002017000365523092) (lf 981897974504865868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599027) (lf 9127297032) (lf 16980599027) (lf 16980599027))) (node (node (lf 990879889489035404) (lf 878301994572759086) (lf 9002947964452679057476) (lf 990879889489035404)) (node (lf 1581121) (lf 9150539907251877609496) (lf 1581121) (lf 1581121)) (node (lf 1135030266232520860) (lf 12818907144) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105593) (lf 7231952416195958210572) (lf 2105593) (lf 2105593)))) (node (node (node (lf 22541666230281) (lf 3342661) (lf 93469494558756) (lf 22541666230281)) (node (lf 31338833174537) (lf 117660831105100) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173398212802) (lf 1008898681950797864) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2040009) (lf 1564720) (lf 2040009) (lf 2040009))) (node (node (lf 82209907429036952849055752) (lf 3219847) (lf 7674737340853250474026) (lf 82209907429036952849055752)) (node (lf 4362477585) (lf 954855485616750608) (lf 4362477585) (lf 4362477585)) (node (lf 15101206729) (lf 8043681241621995257920) (lf 15101206729) (lf 15101206729)) (node (lf 66528306045013) (lf 5460866824533992112136) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 101715631349897) (lf 1116999920173121560) (lf 7453367412465659838520) (lf 101715631349897)) (node (lf 136902151184567) (lf 6715317487938654404632) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961242) (lf 8043735292514105196622) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 115457848393736) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269903) (lf 1135014320159031342) (lf 7748569370736682729546) (lf 1269903)) (node (lf 1614019) (lf 837755297698627612) (lf 1614019) (lf 1614019)) (node (lf 106390194929471084095471648) (lf 945860934504169484) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293449) (lf 7674728317161321299980) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 8117513225325939146764) (lf 1597575)) (node (lf 10805813401) (lf 107214866579514) (lf 9003002015344788996178) (lf 10805813401)) (node (lf 98531217821735768226848834) (lf 7896134290838605381660) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990887) (lf 990873288258060308) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3162451) (lf 114360215797796) (lf 2885787659)) (node (lf 1053937981793255562) (lf 981901280086278228) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928820162573) (lf 8265006131814288850990) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 129755190755388) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657363) (lf 107213658325008) (lf 111055640952880) (lf 86321931657363)) (node (lf 16443138197) (lf 900819985864507408) (lf 16443138197) (lf 16443138197)) (node (lf 8929206034056095482002) (lf 8265123235300205346880) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798647) (lf 90169080578056) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111115) (lf 963877533110681628) (lf 13288128572) (lf 14698111115)) (node (lf 94905178124558541550665770) (lf 9297978751853001097240) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605909) (lf 8265123247394833252438) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007711) (lf 7453223273088327909388) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 9932603412) (lf 4630814725)) (node (lf 6778331173) (lf 954868685058244672) (lf 6778331173) (lf 6778331173)) (node (lf 1646665) (lf 7084333443002902364200) (lf 1646665) (lf 1646665)) (node (lf 2007269) (lf 1062972118612672548) (lf 2007269) (lf 2007269))) (node (node (lf 5167521805) (lf 3318163) (lf 11140562982) (lf 5167521805)) (node (lf 4094042125) (lf 1117015865977405536) (lf 4094042125) (lf 4094042125)) (node (lf 100948774286038799349235726) (lf 9298023804341949300790) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911023) (lf 14966898758) (lf 16040911023) (lf 16040911023))) (node (node (lf 3691192343) (lf 117660831105040) (lf 990902974870536240) (lf 3691192343)) (node (lf 101717107957927) (lf 1116998268757737488) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330785941) (lf 8265096218100487585864) (lf 121510330785941) (lf 121510330785941)) (node (lf 1693423836756623416) (lf 9127198728) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 85837127663780156267462668) (lf 92369916100648) (lf 108864805060676) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 954846689524023320) (lf 8389140541) (lf 8389140541)) (node (lf 139103322218715) (lf 105012487651336) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958079) (lf 882782497342357516) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 134150351650836) (lf 4765048839)) (node (lf 127005875314855) (lf 963880284506996808) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829174317131) (lf 9297996775047603634216) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911015) (lf 12819185706) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892706439) (lf 3277173) (lf 101166478721066) (lf 13892706439)) (node (lf 1071961176664260774) (lf 837755296490422288) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523155985) (lf 9298023806540972556346) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846332147) (lf 990907379560972370) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759285257) (lf 864780748853870616) (lf 1062947375842558002) (lf 31337759285257)) (node (lf 66524279136297) (lf 1117005965339246608) (lf 66524279136297) (lf 66524279136297)) (node (lf 12618104422856248573974) (lf 963886874261880908) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315739) (lf 7453367386077380771848) (lf 16846315739) (lf 16846315739))) (node (node (lf 778273) (lf 878307492130979886) (lf 120959433146436) (lf 778273)) (node (lf 96718788228421268288176160) (lf 8265123213309972791320) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 794719) (lf 1062954524547579912) (lf 794719) (lf 794719)) (node (lf 2105537) (lf 8707691942095406694412) (lf 2105537) (lf 2105537)))) (node (node (node (lf 79790579942186610048679940) (lf 3260743) (lf 909817289648767012) (lf 79790579942186610048679940)) (node (lf 31339370061833) (lf 123158389325900) (lf 31339370061833) (lf 31339370061833)) (node (lf 8634058124478159274122) (lf 8265069178910537269288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117019166727536808) (lf 1004411580500721714) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 5570453523) (lf 3441021) (lf 129753781469226) (lf 5570453523)) (node (lf 63225878470707) (lf 1116985074618007568) (lf 63225878470707) (lf 63225878470707)) (node (lf 63227757764691) (lf 927847081589702720) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712114419) (lf 6789032397843495747592) (lf 16712114419) (lf 16712114419))) (node (node (lf 828746454143238280) (lf 878294296783290396) (lf 8117459206319666413624) (lf 828746454143238280)) (node (lf 12953526425) (lf 6715371531134182948888) (lf 12953526425) (lf 12953526425)) (node (lf 138003542139091) (lf 8265105228598277226574) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 120955406614536) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1564823) (lf 878307492667850806) (lf 115462277578826) (lf 1564823)) (node (lf 1613893) (lf 864776895462899740) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 14966423564) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457297) (lf 8707745985290935238668) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 90119) (lf 3326229) (lf 7748542315054057996300) (lf 90119)) (node (lf 1318945) (lf 963877534855512118) (lf 129755928952906) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 7822320292945868685340) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 1004392886789505044) (lf 942181) (lf 942181))) (node (node (lf 110511187370119) (lf 3244363) (lf 882795691481989156) (lf 110511187370119)) (node (lf 12416524453) (lf 963883580894396494) (lf 12416524453) (lf 12416524453)) (node (lf 51132458688581) (lf 9298167911833444024360) (lf 51132458688581) (lf 51132458688581)) (node (lf 7181262891) (lf 1062972119552196658) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161207443) (lf 3408255) (lf 11945787440) (lf 14161207443)) (node (lf 12282388627) (lf 900815587817930768) (lf 12282388627) (lf 12282388627)) (node (lf 120410953392339) (lf 7896134310629814681664) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114405) (lf 8117197971152999383048) (lf 16712114405) (lf 16712114405))) (node (node (lf 3959660571) (lf 837759151358033948) (lf 115461069619256) (lf 3959660571)) (node (lf 106115288604825) (lf 8264898033328603856920) (lf 106115288604825) (lf 106115288604825)) (node (lf 9224371956933029675210) (lf 9298140911126400680014) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719069) (lf 6272559594774731063308) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597587) (lf 3195173) (lf 8707854071681992327180) (lf 1597587)) (node (lf 15101075617) (lf 1008908582051905594) (lf 15101075617) (lf 15101075617)) (node (lf 127007486189767) (lf 7896161312436369653788) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925283) (lf 1004400584444756004) (lf 1925283) (lf 1925283))) (node (node (lf 10403029131) (lf 3359063) (lf 134151425392676) (lf 10403029131)) (node (lf 3288686605) (lf 981902379597906006) (lf 3288686605) (lf 3288686605)) (node (lf 100344827939109294114947140) (lf 8043708253324154880046) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 138554371817700) (lf 13154902084) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 86321931657349) (lf 102265520603152) (lf 134148203708464) (lf 86321931657349)) (node (lf 101167016476820) (lf 864793387331960848) (lf 101167016476820) (lf 101167016476820)) (node (lf 64327135158341) (lf 1008916274136842312) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 91268592222216) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537051025429) (lf 1116999920441557020) (lf 1062960569982206012) (lf 33537051025429)) (node (lf 1126004372998078634) (lf 8265006119719660945432) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555767885) (lf 9298276023513268551766) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105591) (lf 747674507984289804) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 7453367392674450538516) (lf 10000375941)) (node (lf 1368103) (lf 981891934036115520) (lf 1368103) (lf 1368103)) (node (lf 1477224663142154308) (lf 8264925063722461151272) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15906676901) (lf 1004413778718703654) (lf 15906676901) (lf 15906676901))) (node (node (lf 9463480452) (lf 3490145) (lf 114360350015526) (lf 9463480452)) (node (lf 7315169293) (lf 783709901133381648) (lf 7315169293) (lf 7315169293)) (node (lf 113813078204559) (lf 7896134305132256542774) (lf 113813078204559) (lf 113813078204559)) (node (lf 2105581) (lf 1004418179181199434) (lf 2105581) (lf 2105581))) (node (node (lf 12282175639) (lf 136352529055760) (lf 990906273405468720) (lf 12282175639)) (node (lf 135801968418983) (lf 981894675969933328) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 8265123239698251857992) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018041) (lf 7674674271766769500168) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506840682637) (lf 981891932425502760) (lf 111063828348996) (lf 121506840682637)) (node (lf 516155) (lf 8043708241229526974488) (lf 516155) (lf 516155)) (node (lf 139103322218709) (lf 882810539452432392) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034785) (lf 990868890009862156) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 765702099828031524) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 1117002671837872200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 9150449844055423057960) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892553) (lf 4228350000) (lf 1892553) (lf 1892553))) (node (node (lf 44533509398541) (lf 3408249) (lf 936842186350624810) (lf 44533509398541)) (node (lf 4362477615) (lf 783718697226534928) (lf 4362477615) (lf 4362477615)) (node (lf 44535388905489) (lf 8043744288718243676218) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846315731) (lf 15838576735) (lf 16846315731) (lf 16846315731))) (node (node (lf 10330428896601853558792) (lf 927831143637172248) (lf 120958225186866) (lf 10330428896601853558792)) (node (lf 66524279021593) (lf 981902372551442448) (lf 66524279021593) (lf 66524279021593)) (node (lf 1108007568553951430) (lf 1008923970718318668) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298289549712696230074) (lf 9002893888271801679880) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86441664369572614215221262) (lf 954870335063883822) (lf 114362497499206) (lf 86441664369572614215221262)) (node (lf 140750441922720) (lf 9297915703657241051164) (lf 140750441922720) (lf 140750441922720)) (node (lf 1827035) (lf 76972189777932) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 945832893065166860) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 9002920912068589207564) (lf 1138821)) (node (lf 6509830173) (lf 1116999922186387510) (lf 9003074068540780544074) (lf 6509830173)) (node (lf 1026937276696404162) (lf 9298059818845317169180) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 106994141370981130044981282) (lf 1004410478975811604) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 756688309476966532) (lf 3359055) (lf 11006345252) (lf 756688309476966532)) (node (lf 1400875) (lf 1008919577168183374) (lf 1400875) (lf 1400875)) (node (lf 51132458688525) (lf 8264979110216524578862) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906726059) (lf 990893079265796152) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 909828284765110320) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 963865983540641808) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410819158163) (lf 9298086860234290741312) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980549845) (lf 7748299118475156291592) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537361555) (lf 900809546141335580) (lf 909834881834975292) (lf 10537361555)) (node (lf 1531963) (lf 7822203197156533583896) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 8043744303011894837332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975724) (lf 7453151215494289850380) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 765693304540315668) (lf 2483101701)) (node (lf 417827) (lf 1135014320964337722) (lf 417827) (lf 417827)) (node (lf 127008023109831) (lf 8265105201110486532124) (lf 127008023109831) (lf 127008023109831)) (node (lf 8929278100447367282850) (lf 1004411579561197604) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 3539287) (lf 801731996492890150) (lf 13624270987)) (node (lf 7315218469) (lf 1135024766928781398) (lf 7315218469) (lf 7315218469)) (node (lf 44535523139655) (lf 7084387493895012302902) (lf 44535523139655) (lf 44535523139655)) (node (lf 1958123) (lf 1062957271447494724) (lf 1958123) (lf 1958123))) (node (node (lf 117108257235077) (lf 107215269134352) (lf 990899676335603760) (lf 117108257235077)) (node (lf 134152767963284) (lf 900825483422728208) (lf 134152767963284) (lf 134152767963284)) (node (lf 51132995510293) (lf 7896134315027861192776) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 7231889363602151653384) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 878297596123529256) (lf 14764703804) (lf 51129237020685)) (node (lf 4362575931) (lf 7600959361861928157208) (lf 4362575931) (lf 4362575931)) (node (lf 53332555702301) (lf 12818571324) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056439) (lf 7231889365801174908940) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221666949) (lf 3178809) (lf 7748542319452104507412) (lf 13221666949)) (node (lf 56628540203047) (lf 1116999922857476160) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512009) (lf 7379517376979811090472) (lf 13490512009) (lf 13490512009)) (node (lf 7449927719) (lf 14966636582) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3195235) (lf 93462515286058) (lf 1171471)) (node (lf 61026184060971) (lf 954846689523597328) (lf 61026184060971) (lf 61026184060971)) (node (lf 8191291231262545068174) (lf 8043735279319965663286) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 1062960569982378058) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 878287699444989976) (lf 14764703792) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 116553870311440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 9298167929425630068808) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615707) (lf 909801896486076424) (lf 8389615707) (lf 8389615707))) (node (node (lf 990879889489084564) (lf 1134999476013858856) (lf 114362363281476) (lf 990879889489084564)) (node (lf 1564859) (lf 7896161310237346398232) (lf 1564859) (lf 1564859)) (node (lf 1135030266232520916) (lf 909801897895477256) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105597) (lf 97865930522636) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 7305676355290286866468) (lf 13356032135)) (node (lf 22542605918217) (lf 113262784528460) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439435) (lf 8043681228427855724584) (lf 120410416439435) (lf 120410416439435)) (node (lf 2040037) (lf 108864469516336) (lf 2040037) (lf 2040037))) (node (node (lf 82209907429028706310520840) (lf 3506553) (lf 7674728333653995716650) (lf 82209907429028706310520840)) (node (lf 35737416622097) (lf 900812289282998288) (lf 35737416622097) (lf 35737416622097)) (node (lf 123709085573321) (lf 7600959383852160712768) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007157) (lf 16376389748) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462601) (lf 963877532842246168) (lf 945857082320977976) (lf 101715094462601)) (node (lf 12416639129) (lf 1135026961187029008) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 1117015860944044108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 8707773004689676255240) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564833) (lf 1008913530592428078) (lf 129755660517446) (lf 1564833)) (node (lf 581699) (lf 8264925057125391384604) (lf 581699) (lf 581699)) (node (lf 12987084341976450695248) (lf 909804096918732812) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3350935) (lf 1098955282677465100) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 8707800028486463782924) (lf 1138823)) (node (lf 4362346513) (lf 878307492936286266) (lf 8707854109065387671632) (lf 4362346513)) (node (lf 1630279) (lf 1008892084881031196) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 12819005460) (lf 1876163) (lf 1876163))) (node (node (lf 900812294652502150) (lf 3490127) (lf 111061680865316) (lf 900812294652502150)) (node (lf 129205167055019) (lf 1135020366734786638) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388872717) (lf 7822284274044454305838) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 778300) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981044251920580612) (lf 89620666875920) (lf 1098979471933243440) (lf 10182981044251920580612)) (node (lf 16443187379) (lf 1135002771930857488) (lf 16443187379) (lf 16443187379)) (node (lf 8043744303020015894674) (lf 8043744292016778559552) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147495) (lf 6125057697579801018376) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627475) (lf 927831143905607708) (lf 1062957271447273532) (lf 12550627475)) (node (lf 32439015923739) (lf 819738700165857304) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057755) (lf 8265123246295321624660) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 738667307924226060) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 9932505108) (lf 4630618117)) (node (lf 1466531) (lf 107215269232704) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 9298167905236374257692) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 12819136548) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3473755) (lf 101166210285606) (lf 1155085)) (node (lf 4094042149) (lf 1135026963804553306) (lf 4094042149) (lf 4094042149)) (node (lf 61028197556295) (lf 7896071254737473241142) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 1004418178912763974) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295408773) (lf 113262784528400) (lf 936859778536783920) (lf 14295408773)) (node (lf 30239992635415) (lf 963875879145439248) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262509764628) (lf 9298086864632337252424) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1693423836756623476) (lf 8707628889501600137224) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 85837127537679366701088780) (lf 864783498371137576) (lf 1099008059235991612) (lf 85837127537679366701088780)) (node (lf 8389107771) (lf 8265042148516679974936) (lf 8389107771) (lf 8389107771)) (node (lf 68725718556701) (lf 129755190755423) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 9002776796880513089548) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 9002920916466635718676) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 109964249628744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 936859236700815496) (lf 7084387486198430908456) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1892551) (lf 105014769451050) (lf 1892551) (lf 1892551))) (node (node (lf 11745222795) (lf 3285391) (lf 1062942977795948586) (lf 11745222795)) (node (lf 131403384971431) (lf 756690501989793808) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 864793388137316410) (lf 1712209) (lf 1712209)) (node (lf 8255332403) (lf 1062972121565462608) (lf 8255332403) (lf 8255332403))) (node (node (lf 1253401) (lf 878301993096364056) (lf 1098999263142838320) (lf 1253401)) (node (lf 35737953558553) (lf 963883575726948368) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269653250196) (lf 1008919572671742028) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980599019) (lf 990866690986704904) (lf 16980599019) (lf 16980599019))) (node (node (lf 270363) (lf 837765199141748782) (lf 115461874925636) (lf 270363)) (node (lf 35738222010417) (lf 8043744270026546003992) (lf 35738222010417) (lf 35738222010417)) (node (lf 1135028616763703452) (lf 9127583752) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249018081) (lf 7305739392490930634764) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 40133852274697) (lf 3162439) (lf 828752495148138532) (lf 40133852274697)) (node (lf 31339370061861) (lf 119857706909772) (lf 31339370061861) (lf 31339370061861)) (node (lf 981897982089117834) (lf 1116985074618302504) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2039977) (lf 778288) (lf 2039977) (lf 2039977))) (node (node (lf 1812111379) (lf 3375485) (lf 7674755355251759988778) (lf 1812111379)) (node (lf 35737416572945) (lf 963862685005709328) (lf 35737416572945) (lf 35737416572945)) (node (lf 123159329751240) (lf 8265042170506912530496) (lf 123159329751240) (lf 123159329751240)) (node (lf 13724918087124272316500) (lf 6051162634893771505672) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 6789122479188201341064) (lf 1134996726496591896) (lf 7674728341350577111096) (lf 6789122479188201341064)) (node (lf 101717107875993) (lf 7084252369413516525592) (lf 101717107875993) (lf 101717107875993)) (node (lf 104576584825608357357895706) (lf 8265096221399022469198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419804) (lf 8117513223126915891208) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564827) (lf 837769597188259894) (lf 114362765934666) (lf 1564827)) (node (lf 1630403) (lf 7822257242551085383708) (lf 1630403) (lf 1630403)) (node (lf 12987084341976450596896) (lf 1004418175020449804) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3375377) (lf 7748515293456293724172) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 9002956940865608237068) (lf 1204363)) (node (lf 12953329821) (lf 927848738104918074) (lf 129757136912476) (lf 12953329821)) (node (lf 98530627489893313900199942) (lf 8043708243428550230044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892547) (lf 1062972117538930708) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3227987) (lf 8707800041680603316260) (lf 5033271307)) (node (lf 1053944578863022218) (lf 1008922875703066708) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625468997) (lf 9150449847353957941294) (lf 59929625468997) (lf 59929625468997)) (node (lf 8389501005) (lf 909834883244310596) (lf 8389501005) (lf 8389501005))) (node (node (lf 10268876947) (lf 95668450738192) (lf 114354578489392) (lf 10268876947)) (node (lf 12416491669) (lf 981884780365135888) (lf 12416491669) (lf 12416491669)) (node (lf 1744981) (lf 9150593972437638709312) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 8707601867903835865096) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 981891931620196380) (lf 1062958370958917692) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 7084387477402337886232) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 9150566962934502342742) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 7674584201973245181964) (lf 974959) (lf 974959)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 990873288056471572) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 954870336271843392) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535120453701) (lf 7379481348182792060968) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876165) (lf 1099000915631702052) (lf 1876165) (lf 1876165))) (node (node (lf 42333143932933) (lf 3375457) (lf 1062940778772791334) (lf 42333143932933)) (node (lf 7315365937) (lf 1135030262339436640) (lf 7315365937) (lf 7315365937)) (node (lf 100949364644900102929465358) (lf 9150485880549023481910) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 990900782491205702) (lf 16040714415) (lf 16040714415))) (node (node (lf 5838675991) (lf 119857706909712) (lf 1062960569982206000) (lf 5838675991)) (node (lf 135802102669491) (lf 1135012667535654928) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319301) (lf 9298113886230101524552) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130805) (lf 990866690986606600) (lf 16712130805) (lf 16712130805))) (node (node (lf 85837127663781805736230924) (lf 107213658619944) (lf 8117459212916736180292) (lf 85837127663781805736230924)) (node (lf 68723839311901) (lf 981868287690899480) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890977949) (lf 860285394489851912) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445859000902036996286) (lf 891789696731316236) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 9003001981259928535060) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 981894680869027912) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 58829979623499) (lf 7379562412976084877352) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781959) (lf 11409285162) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892968591) (lf 3309941) (lf 8707691958588081111082) (lf 13892968591)) (node (lf 1071961176664260750) (lf 864776894657298448) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412361) (lf 900822185156345914) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662547) (lf 1062972121699680338) (lf 16443662547) (lf 16443662547))) (node (node (lf 31338296188937) (lf 878307490654584856) (lf 107764085456946) (lf 31338296188937)) (node (lf 66524279136281) (lf 1135020364117164048) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116164807) (lf 981901273039798348) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 7748515291257270468616) (lf 16846315707) (lf 16846315707))) (node (node (lf 221207) (lf 900815593925050414) (lf 129755526299716) (lf 221207)) (node (lf 96718788228421268019740704) (lf 9150593950447406153752) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 778331) (lf 666609717040283660) (lf 778331) (lf 778331)) (node (lf 17248821441) (lf 882782497342455820) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 79791760605864921497911300) (lf 3293511) (lf 936838887815643172) (lf 79791760605864921497911300)) (node (lf 11342766245) (lf 136352529055820) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921925) (lf 8043744278822639026216) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 1004413779524010034) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3506557) (lf 134151828045866) (lf 10134659219)) (node (lf 11289920815357227327522) (lf 1134999473395925008) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 47834460741651) (lf 1008911876090331200) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104664576213) (lf 630578718649188360) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 828750302635278472) (lf 783715955829489692) (lf 7674755362948341383224) (lf 828750302635278472)) (node (lf 16711688377) (lf 7084306412609045069848) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139083) (lf 9150548944137946316878) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 129751499767816) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1826967) (lf 900827140072210486) (lf 8117513259410799607882) (lf 1826967)) (node (lf 46734412161093) (lf 7822284264148849655836) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564941984) (lf 990868890211549196) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490065) (lf 9002893890470824935436) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 155655) (lf 3375385) (lf 111060070252556) (lf 155655)) (node (lf 2214830105) (lf 981891933365026870) (lf 134153975529546) (lf 2214830105)) (node (lf 97926681115941660810297348) (lf 7896107269240841109532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827427) (lf 828743701672427540) (lf 827427) (lf 827427))) (node (node (lf 92919001325701) (lf 3375437) (lf 891802890870947876) (lf 92919001325701)) (node (lf 11342749833) (lf 963883583041880142) (lf 11342749833) (lf 11342749833)) (node (lf 59928551710789) (lf 7084369475098456277038) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 12819300408) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013756563) (lf 3441023) (lf 101159096746032) (lf 12013756563)) (node (lf 16308953267) (lf 95662612267024) (lf 16308953267) (lf 16308953267)) (node (lf 133605092925651) (lf 8043708263219759530048) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712114389) (lf 8707493781512778776584) (lf 16712114389) (lf 16712114389))) (node (node (lf 6107144219) (lf 878304192388087836) (lf 120958627840056) (lf 6107144219)) (node (lf 136902151184553) (lf 9150341748868272947224) (lf 136902151184553) (lf 136902151184553)) (node (lf 8191345281055680184474) (lf 9150593980134220103758) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224653533) (lf 666609713886167052) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 9003001976861882023948) (lf 7158066364012550996100)) (node (lf 303139) (lf 1008913531397734458) (lf 303139) (lf 303139)) (node (lf 113812943986823) (lf 8265096193911231774748) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990851) (lf 105014366797860) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3408215) (lf 765703199339659302) (lf 11476770955)) (node (lf 7315267627) (lf 1008923975214694486) (lf 7315267627) (lf 7315267627)) (node (lf 100344237589254090412032012) (lf 8265069182209072152622) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 13154115652) (lf 1957999) (lf 1957999))) (node (node (lf 10537345173) (lf 102259078152208) (lf 909834881834975280) (lf 10537345173)) (node (lf 134152768077988) (lf 927843783054671888) (lf 134152768077988) (lf 134152768077988)) (node (lf 46734814781461) (lf 1117002666804346952) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 765686706665242632) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143888187405) (lf 1134996726765027356) (lf 1098989367538040892) (lf 18143888187405)) (node (lf 1126004372998078618) (lf 9150449835259330035736) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057749) (lf 9150593986731289870426) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105583) (lf 765688905688498188) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 107762072190996) (lf 11074117765)) (node (lf 30239724216359) (lf 1008911880586788928) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512069) (lf 9150368779262130241576) (lf 13490512069) (lf 13490512069)) (node (lf 16443547845) (lf 1004418176765280294) (lf 16443547845) (lf 16443547845))) (node (node (lf 10470137994) (lf 3514795) (lf 115459861659686) (lf 10470137994)) (node (lf 7315365901) (lf 819738698689216528) (lf 7315365901) (lf 7315365901)) (node (lf 131405532717199) (lf 8043708257722201391158) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941713) (lf 13556768842) (lf 1941713) (lf 1941713))) (node (node (lf 14429659287) (lf 138549404860432) (lf 1062963868517138480) (lf 14429659287)) (node (lf 7010591510958326464662) (lf 1008916274136809488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206549) (lf 9150566955237920948296) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315284664) (lf 101164197019656) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572181645) (lf 1008913530189774888) (lf 8117477227315245695044) (lf 121506572181645)) (node (lf 516151) (lf 8265069170114444247064) (lf 516151) (lf 516151)) (node (lf 123709890928797) (lf 882780300131205128) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034753) (lf 1062926485121531916) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 6789167521225479897124) (lf 13355835527)) (node (lf 1384489) (lf 1135017068199903304) (lf 1384489) (lf 1384489)) (node (lf 99740291233316286277107722) (lf 9298023796645367906344) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1892521) (lf 12818284592) (lf 1892521) (lf 1892521))) (node (node (lf 26940249612297) (lf 3424633) (lf 11408998442) (lf 26940249612297)) (node (lf 3288719377) (lf 819747494782369808) (lf 3288719377) (lf 3288719377)) (node (lf 53331750395921) (lf 8265105217603160948794) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315699) (lf 15839518828) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330428900450345598984) (lf 927848735823216664) (lf 129754318340146) (lf 10330428900450345598984)) (node (lf 11511308769138242404392) (lf 1008923970718318608) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 999917328870719638) (lf 1008926169741606988) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072701) (lf 7674737322161552801800) (lf 2072701) (lf 2072701))) (node (node (lf 1319067) (lf 963877534318641198) (lf 115462009143366) (lf 1319067)) (node (lf 1153027620231119008) (lf 6715398554930970476572) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1827031) (lf 882810539720867852) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 9395732492) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 7748569336651822268428) (lf 1204357)) (node (lf 2214797329) (lf 1135007172595253302) (lf 115462680232016) (lf 2214797329)) (node (lf 1026930679425286276) (lf 927827290380402716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892581) (lf 891817739512496148) (lf 1892581) (lf 1892581))) (node (node (lf 900803497552822404) (lf 3408207) (lf 1062939679261163556) (lf 900803497552822404)) (node (lf 3959808043) (lf 1008919579315667022) (lf 3959808043) (lf 3959808043)) (node (lf 59928551710733) (lf 7379562416274619760686) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 107758515421244) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 95668450910254) (lf 936849882931986480) (lf 1220629)) (node (lf 8929061901273685835922) (lf 981880382318559248) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605361377491) (lf 7896161332227578953792) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513108) (lf 81372987424776) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537361547) (lf 900827138327379996) (lf 936856480001851452) (lf 10537361547)) (node (lf 33539064487979) (lf 6863008534118911098904) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 8265105231896812109908) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 8707529812508821061644) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 93468420816916) (lf 4630585349)) (node (lf 1351843) (lf 900825489529700416) (lf 1351843) (lf 1351843)) (node (lf 118211393151111) (lf 9150548916650155622428) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852630117) (lf 1004413778584485924) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3359067) (lf 828753594659766310) (lf 11476885643)) (node (lf 4093992973) (lf 1008926174237950042) (lf 4093992973) (lf 4093992973)) (node (lf 61028331806795) (lf 7379562420672666271798) (lf 61028331806795) (lf 61028331806795)) (node (lf 1958119) (lf 1062972120760156228) (lf 1958119) (lf 1958119))) (node (node (lf 14295441557) (lf 109962102112272) (lf 1062957271447273520) (lf 14295441557)) (node (lf 1499191) (lf 105558217064464) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 8043708267617806041160) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 7453250292487068925960) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 878301994170105896) (lf 15838576700) (lf 51131384569877)) (node (lf 35738222026781) (lf 7822320290746845429784) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 107764958093380) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 7674611223571009454092) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 111060607123476) (lf 13221798021)) (node (lf 56628540137479) (lf 1135012670153392192) (lf 56628540137479) (lf 56628540137479)) (node (lf 14027399365) (lf 819747496258879528) (lf 14027399365) (lf 14027399365)) (node (lf 6912794663) (lf 1062940778773078054) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154255887) (lf 3309923) (lf 882798990016774186) (lf 3154255887)) (node (lf 91277957943850287122169870) (lf 981868287690473488) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125297806) (lf 8265105215404137693238) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255348851) (lf 1062972121162809418) (lf 8255348851) (lf 8255348851))) (node (node (lf 14429642887) (lf 878294296514854936) (lf 15838576688) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 123151745384464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 954876376337989708) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615675) (lf 936823494652952584) (lf 8389615675) (lf 8389615675))) (node (node (lf 990879889489084556) (lf 1135014319756378152) (lf 8117504248913009967172) (lf 990879889489084556)) (node (lf 1564855) (lf 8043735262827291246616) (lf 1564855) (lf 1564855)) (node (lf 1008927827197329564) (lf 936853734980976648) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249050849) (lf 8707664920497642422284) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1122313) (lf 3260741) (lf 7453250307880231714852) (lf 1122313)) (node (lf 31339370061863) (lf 116559171977292) (lf 31339370061863) (lf 31339370061863)) (node (lf 129206509461643) (lf 8265042157312772997160) (lf 129206509461643) (lf 129206509461643)) (node (lf 1876169) (lf 122608834625584) (lf 1876169) (lf 1876169))) (node (node (lf 82209907429036952849072140) (lf 3539321) (lf 107763548586026) (lf 82209907429036952849072140)) (node (lf 4362477609) (lf 92364077334544) (lf 4362477609) (lf 4362477609)) (node (lf 14027448521) (lf 7822320312737077985344) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867109) (lf 1062970465587028060) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 101715631349909) (lf 981891931351760920) (lf 1062950674377441336) (lf 101715631349909)) (node (lf 16711622839) (lf 1117015860944044048) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1135030259721961548) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 114358336749576) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826977) (lf 1116999921649516590) (lf 134153707094086) (lf 1826977)) (node (lf 614467) (lf 7084369465202851627036) (lf 614467) (lf 614467)) (node (lf 12986944728738600452128) (lf 1004413776973873164) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211529) (lf 7305793435686459179020) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 9002947933666353479692) (lf 1204359)) (node (lf 6509830161) (lf 900827140340645946) (lf 120960372670546) (lf 6509830161)) (node (lf 47834058006599) (lf 1134992876326453276) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876131) (lf 9932890132) (lf 1876131) (lf 1876131))) (node (node (lf 900812294652502148) (lf 3539279) (lf 8117477209723059650596) (lf 900812294652502148)) (node (lf 837765199679471754) (lf 1135020368882270286) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59929625501773) (lf 7896071250339426730030) (lf 59929625501773) (lf 59929625501773)) (node (lf 15772246187) (lf 1826876) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182981046450943836164) (lf 107212852920336) (lf 107756703416368) (lf 10182981046450943836164)) (node (lf 12013838485) (lf 837769590141796368) (lf 12013838485) (lf 12013838485)) (node (lf 8929188018558074372242) (lf 8265105220901695832128) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147479) (lf 6272631650169745866760) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111123) (lf 927848736091652124) (lf 1098986069003108412) (lf 14698111123)) (node (lf 67623924949035) (lf 7822239225953552613400) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555816989) (lf 9150566961834990714964) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 6789140486433576091660) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483200005) (lf 3359023) (lf 990873288056373268) (lf 2483200005)) (node (lf 1351717) (lf 927847087293972544) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 6715398561528040243240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 11006631972) (lf 6778560549) (lf 6778560549))) (node (node (lf 1946296333) (lf 3490139) (lf 882796790993616934) (lf 1946296333)) (node (lf 3288637453) (lf 1135026965952036954) (lf 3288637453) (lf 3288637453)) (node (lf 43435743043599) (lf 8043645207327418089526) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943791) (lf 13289119814) (lf 16040943791) (lf 16040943791))) (node (node (lf 7822122132367603810436) (lf 116559171977232) (lf 945866977925742640) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 981890277923356688) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330785989) (lf 7896161336625625464904) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710259515448) (lf 828737101985349640) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127663781805736280084) (lf 878307491728326696) (lf 7453376426261984362564) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 9150485864056349065240) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718491165) (lf 1004384089891045384) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023615) (lf 828739301008605196) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 115458653700116) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 927851487487967304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 7379535391378320605224) (lf 1663051) (lf 1663051)) (node (lf 1892519) (lf 882798991828877354) (lf 1892519) (lf 1892519))) (node (node (lf 13892706443) (lf 3482023) (lf 828755793951522858) (lf 13892706443)) (node (lf 131403384938639) (lf 783712100156669968) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523156041) (lf 7822284280641524072506) (lf 44535523156041) (lf 44535523156041)) (node (lf 7718199347) (lf 14093639762) (lf 7718199347) (lf 7718199347))) (node (node (lf 31337759301653) (lf 837759151089598488) (lf 1099008059235991600) (lf 31337759301653)) (node (lf 66524816023607) (lf 981897974504865808) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761367) (lf 1117005965339246668) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 1062924286098374664) (lf 16980599003) (lf 16980599003))) (node (node (lf 270359) (lf 878304193596047406) (lf 8117513256112264724548) (lf 270359)) (node (lf 96716463925156082222497824) (lf 8265105198911463276568) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1135030266232471708) (lf 14966390792) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249018049) (lf 7453313345080875483148) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 40134926016521) (lf 3211591) (lf 90163980402724) (lf 40134926016521)) (node (lf 26940786647049) (lf 119859854393420) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053955576127045770) (lf 7822347321140702724136) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1646761) (lf 1826864) (lf 1646761) (lf 1646761))) (node (node (lf 3422724115) (lf 3391869) (lf 115460130095146) (lf 3422724115)) (node (lf 1466419) (lf 981877083783626768) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9150485886046581620800) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798484) (lf 6272523563778688778248) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 720660063086346376) (lf 1135014318682636312) (lf 107764488110136) (lf 720660063086346376)) (node (lf 136901614297241) (lf 7822122132363240767512) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825607806998102042) (lf 9298113889528636407886) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672658288700) (lf 8707809033486695284744) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826971) (lf 878304194132918326) (lf 8117504252211544850506) (lf 1826971)) (node (lf 1663171) (lf 9150422815860589019164) (lf 1663171) (lf 1663171)) (node (lf 141302345474209) (lf 12818939916) (lf 141302345474209) (lf 141302345474209)) (node (lf 3408145) (lf 107761535320076) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335435) (lf 3490079) (lf 120955675049996) (lf 1335435)) (node (lf 15100813469) (lf 954870335869190202) (lf 134155183489116) (lf 15100813469)) (node (lf 98531217785703672605851654) (lf 8265069172313467502620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 1004393987374891044) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3277139) (lf 115459727441956) (lf 2885804043)) (node (lf 8633913991695749628042) (lf 1008922877850550356) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132458639373) (lf 9298023799943902789678) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788191944845590604) (lf 1004413780731969604) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 117108257235091) (lf 107214061027344) (lf 491568) (lf 117108257235091)) (node (lf 16443187365) (lf 1008906378532012048) (lf 16443187365) (lf 16443187365)) (node (lf 51132995625029) (lf 927851479636213832) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 6272640657369000624136) (lf 16712130803) (lf 16712130803))) (node (node (lf 8043618171440365453450) (lf 1008895937198424092) (lf 945866977925742652) (lf 8043618171440365453450)) (node (lf 94905178124558541550600218) (lf 7379562404179991855128) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 9298140915524447191126) (lf 68725718605901) (lf 68725718605901)) (node (lf 974943) (lf 90169349013516) (lf 974943) (lf 974943)))) (node (node (node (lf 10000343173) (lf 3277107) (lf 1062930883168141332) (lf 10000343173)) (node (lf 11342749829) (lf 963875884313002048) (lf 11342749829) (lf 11342749829)) (node (lf 40136939708425) (lf 783718699239850024) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876133) (lf 1004396186532397094) (lf 1876133) (lf 1876133))) (node (node (lf 5167620109) (lf 3408225) (lf 107763280150566) (lf 5167620109)) (node (lf 7315267597) (lf 1135030264486920288) (lf 7315267597) (lf 7315267597)) (node (lf 100949364644900102929432590) (lf 981884780365316150) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958125) (lf 1062958376529264710) (lf 1958125) (lf 1958125))) (node (node (lf 5838921751) (lf 119859854393360) (lf 1098989367538040880) (lf 5838921751)) (node (lf 101717107859607) (lf 109956263641104) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 8043744296414825070664) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130745) (lf 1062924286098276360) (lf 16712130745) (lf 16712130745))) (node (node (lf 86322065875085) (lf 927848736896958504) (lf 9002902928456405270596) (lf 86322065875085)) (node (lf 8389107741) (lf 1116976278525280280) (lf 8389107741) (lf 8389107741)) (node (lf 139103053766869) (lf 74771019038728) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067577) (lf 909804095509233676) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 6272640672762163413028) (lf 10134560903)) (node (lf 8486322024707362447522) (lf 981894683016511560) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 50032947060747) (lf 864783492532666408) (lf 50032947060747) (lf 50032947060747)) (node (lf 16577781927) (lf 14966669354) (lf 16577781927) (lf 16577781927))) (node (node (lf 927837190347636870) (lf 3342709) (lf 882798990016872490) (lf 927837190347636870)) (node (lf 1071961176664227982) (lf 900805692213133328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523123217) (lf 1135009369000869946) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 1098993770618060882) (lf 16443662515) (lf 16443662515))) (node (node (lf 84626873552489231146975240) (lf 900827138058944536) (lf 8707746006181656166450) (lf 84626873552489231146975240)) (node (lf 35737953443865) (lf 963886874261880848) (lf 35737953443865) (lf 35737953443865)) (node (lf 118211661586583) (lf 1008922871206674508) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250203) (lf 107761266884616) (lf 16846250203) (lf 16846250203))) (node (node (lf 221199) (lf 900827139535339566) (lf 134153572876356) (lf 221199)) (node (lf 106115624272032) (lf 6420223628153316507676) (lf 106115624272032) (lf 106115624272032)) (node (lf 778327) (lf 860277698176778252) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 891789696731414540) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869319544422404) (lf 3457353) (lf 11006246948) (lf 79791760605869319544422404)) (node (lf 101716168335497) (lf 138551552344140) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132727140427) (lf 8265105207707556298792) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449976939) (lf 1004417078058942514) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403094675) (lf 3539325) (lf 9003001993354556440618) (lf 10403094675)) (node (lf 11289920813158002606098) (lf 819750793317302288) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102158438020456222141603906) (lf 1116998268757835840) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980549875) (lf 7231754255613330292744) (lf 16980549875) (lf 16980549875))) (node (node (lf 828750302635262088) (lf 878297595318222876) (lf 111063023042616) (lf 828750302635262088)) (node (lf 12416524441) (lf 7379454317788934766616) (lf 12416524441) (lf 12416524441)) (node (lf 138003542139035) (lf 9298122896727891165262) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245789) (lf 134149546344456) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1564815) (lf 107214598144054) (lf 8707809069770579001418) (lf 1564815)) (node (lf 55531042086981) (lf 9150449837458353291292) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005126304) (lf 1062926485121916940) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178773) (lf 8707754992490189996044) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p30414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6dc40bc867102d4cce10c9332a68f062c3a884f90ae54d163ac83a48beb176c2fa53438cae19ea9a0c6af0d5a18b299fc3cf028a0d1a99ec20d0b524cee2ed87c50be24ce639a8f099182239e47488e69897176c10685a90be12dee7848c4b16fa0d5c5bd4c4b86c60d746254f0986ca0d6c1b08b909de73c2499c81af03623bca99ccf1103563c12784cf091dfa06b47aa53378c5a090c98a52e5890e128480651ab8c924b9282ec83b10d1336682e91e30a4e486a628c3eb0072045497384068a2f1ba428b4b9998a22e625ffc3f907e615425fbccd917fe0eb45fb51978bce1cac214856aa08341048d58527232d145e0858516a66b1f3498a865b0c594cce2ed87c90be24ad4922533187ee1a5c316532f8c3a006c131532d8bc6088c3e785fc874f0f341d34cb983ce07c40ba4c65844617f2628cc6506be0d546284c6598ca0d6465c532b809e104a5cccb99170e0d4c5d3532982061462993c01300360232992c65b263d4c8e01f8137002e0232990d09f0a3e424298fc06104c54c762f285e70a25196e32f865b0f790bfe11682fea637149c7af4cd987660ee466c5319857a0b1c7ca53178eb20e9a98ac7cd25590f8e3e883e2a6270fe428b531197260d4c5cf530f8c8a032a3f9c8bb0fe54006800900d095a405a8e9d1bf239612b48e9530d8462195c12f530b879608841f143a9879a0ea2984c3cd0eb20ea2983c191039d4c1634b80b105390b7e1e882dea6070f2c10e83dea6034c047d98fab054e3faa7d9d22905463eca980cfa71f720ac47e3523f857648fa97fc2db0d771aec35b862c88070fac201460189e61f6430052fd967e02dc60052fba5f64bf47fc848720494bf697d92fd090a3fea97ec48b25f7402c804849d1fe14be624c84950906471a97bd2f71e6e038c7db52f781ca03a477d52f5828e15a2979c48d09124782978c03525d94bbe0f381f102ed4bb6318840890e322ec43852eb83ce07c40be48039176200a974c3650de94b9e439880590b62012972c04f019547e633091f8a5c718e432b8242a5c30f2c3ee822507c54b7e3ee822507c94b763e883e487b71f041e1821907760f6a96dc7c307b14b661f584930c62101296bc2430f961ef20bfc7dd02fd1d1639f87450f7920ee478883a82ff178c112860082f705ec0f4817ea5ab042c28d4337878e0cda3f7c7ef10d54b4e31f80caa5670f0c95952d1805e1012967c3f500ce037421c52cd8c7e4b2e02380caa59302a423a4837920620da963c5db0be606d4962c8bf101f23e440752bf828e05f2121c7550ea618b2065c22f0485031e063800d019509861188260a49702a423b51f98462492a1f3c3cb0fae0dcc1f351d1a3f2474495f91c0a3f347e42448487202947e68fc84a120054b0e1e583e6a583061c2ba52bf891e121c7f944cf8bd2037426752bd815211e295dc75b0a16162295cc6930c594ade95b91d1093e405295bc49d09463fca90ad013242a12848e752b590c6231646388c4a56708641ee52b18ea2062c1ce52af879a1d84956c6ad0f794aae2f185c70bf94aa62f283cd0ec61ef20e9c04d081d07460e881e703a54a9e29880f7022d4a961af835919614a8e03e8825904a1fbe47987eea543114c048529f8d661b2a94ec045038e032a94dc7590f7908f6113823ca53322944818806a52f071c06152958fc221a2400c21b02f11f9e43787e71002045a0dfc0c1037e070c101529380160312469c8e111a54a463b786f6a51f071c946c04501854a2e3f388db0ded4a2639781510695220644088f110d14a1e31980390a621022942c6c50d7e1ef2941c52901f2045a940c72f02a215a293fc20d03ca17c440c8903117949f646a8800a4f71cf43a087bca4f301242075277827a1c5c93ac16724e71cec938c80b118e23b2937c6b10d9549b60f581e905be1ecc1a6526b8d660b7a934c3c702761c6419c873b108a240c47152678eae162278ecf1d05720adc7834f1d9dea0afc78e4097814e030204ac09700160252932c1ef03d215a43de85070d2a18b2931c5e30c01222e1fb888aa4c3195c140833f00d2098a445c697016211da07fc7610749000e0018001111503f607f80fd0405133e35e84ce85bb0f4416e525f8bd21af4269488b8da60bfa41ac5e9099d1fb63f6883490fb22ec43e487591e222023f0c7e110e91e4e3e687929107235c445454987e615223f1c7e31105496e0a38202913f1f9c44f48778c7a496a41fc7e7107d1f8e3f18876905f20bc479883ca4bb23cc417525b87e6113c20745498c8e152420942d987a20b62416c8f110594966079925791861fee46b87faa4ab052c0a78026828705340a480268283050c0a0802687cb0f2c1f252538eae064c2c45251819e0bb4078524f817612a2926c6390d95492e0368262a49308741f25247909e240c47a524587860f6a921d2431f4e0b1486a524385720adc1508fb2a483428c83f82bf1f3d48fe15f82a521d148f68bb851f230948ee0f481f1039d48e61fb83f324724694250918ca473123c2449194a46f08c400d861d04c948d60f581f3039d0c36118861b061a0992919ca7709f229ca918c7ab0f4606441d3522f89c6139426b8b58a45b01940348202a45701242095229858e0af41588fa6a0cb0ac415e82c320c9489e9139021093e4872913c4a1093a407a912c21907b1) (ReplayFast.packedGroup 6 0x4ed60a2834aa7673e747d782a11f811ff692287fd01dd4ec606880eaa75f22bc406481b901e206a9d6c81711fd4eae0c58574a75307ac0fc8176a74f018413052ffa5fe106a9d2c65704c14e8e321840ca743087c2e485fea73f087c931539d8326162a9cdc661086d4e6608881b6a72f108c26893958f6615aa9c9c39f051a0b723fec7fd10c54e462e4934ca71f1f24922538da58a06e29c5c18503714e2605480c8a70f06e4962841aa70b1f7c434537586be0bd41eb53579016218a9a6c21f0bf94d1e0c3874d09f215ca99ac6b305b94c9635e82dca633227c437531583f205f297fc77925e7236c45f52f1823e05e2976c7eb1179496610e92c280bf085c27380bb24b2106a02ec05d00be080a3f4c7e9103d4b8e0f288d0a5b70304968c01501194b1e3199374a583108c2b548c78e9a231a95bc5af27014a9e35982daa543215c464527f8eee18bc3bc526584664992936c23126690b5e1e882d6837f01140df52698bb649fa928c717269948961e892fea42b08c49924fb3841a4b1a5ccc2bb1f6517c63e285f096f70d74934490da56e4852485c5e326ad24262ee9346920f123c979490389424bc23aac755262923e6161931891ef2dec5cc48f384624b8a478c3c325b523a61f592ec91c30fac96848d78fb61b2a463c5dd258122ee0f6926c916f00e49534469807a4a821eec3c307b90b3e1e482ce87df0fbc23445f3842a494220dc5db0be50fb61f6841a88430fb42104339878e0ce212bc22904ad094e114825284ab08a412a425184520942232c3ef08c90e6e1e2839a85a30f241684301845a0c0217ec22d05f9219e1e1922487b30f0c1ec43d787860f5a202c3eb080910061f5840088130fac204450187e2140220ec3ed0839107e1f6841e89ff0fc427f45758bba15d225ec5e109792076433881c90cb219c432485790ce215a425c8671095079646381e4902b231c40a4895918e225242dc8c7116d1ff646387fc9017231c405400990b6002242cc85b10b120ae42d882a9087216c42147e991761fa2449c8d7112521fe46b887e9073235c41c48a391d2228a454c8e91151236e47c88f6916323e4458488991f22222428c8f910a1233648188cc8fd7240c3f548af920622ba452c90311492236481888c909f240c42748459206211246ac8d511b522164708884913323cc44c48cb91e2232a3efc8f10fbd226e478889a8f4324243d04905921a1e82480c9050f41234648587a0919f241c3d048cd92021e82306c8cd0c19232e465860c90432344306481f919e18320f2c81f03c9207641081e4903320740f247eb90320792004c7eb00111fa63f480088fcb1f9400447df8fbe00229c1c04d0a8a104a1d0c3c507410e661e28398873b0f141ce439f878a0e7a2bbc5dd0aed15ce2ee85728ab3177c2ac455b8bbe156a25dc5e1097512fe2f084be88cf0fbc233446387de118a281c3f10a054e062ed85f08bdb176c2f645ef8bb617ba9b3c3f326cd4d6e10c935aa6a709f49a95345879a4d12933c5e524cd18062f1860087c70f2c1f14c658bc6319298fc231263d48ae1f9922aa6570fcc99552f58bce4bd2998c23326614c5e1e69316a6530fe499452b38f924aca964c3f725914b5637492d4a57b0fdc95e528787d64a1a955c21f25554ac61e292b0a4970fdc92541d387e6074a93cc3f324f14aee2f292baa4d70f4493540ff879a03fa929c5c324a50b6e1e882da85c30f4417044d38bd2134a14bc233052d0a6e119829a853308cc14c535d87ee48aa208c3f30821103e1f9840e8b0b17942c2441387e6104a206c3f3081911ee1fb847a88eb0fdc23a447387ee11ca266c5e90999132e2f484ca89a317a42684349879e0d221a6c3cf06990d3e1e7834e8a270fe428943ab879a0eaa1d2c3cd07490e8e1e683a284c708c4131425f8462097a132c23104c90a76119829c8a370fe428d451587f2145212ec23104b910de1fa84368adb179c2b6456b8bce15aa2b4c5e70ad10d1e1e7834686970f3c1a55249879a4922187c235061d0a7e119829e886b0fd421a443187ea10c2219c3f5086511de1fb847688f30fdc23c451987f214622b2c5e70ac9159e2f3856687c30f2c1f043df87960f7a2fec5e30bf916362f2858c8b1317942c445878bca161a2c5c5e50b1517ee2f185fa8bf3178c2fc45ff8bc617fa21cc3f508710dde1bb935ca65f1914965531d87f24c72982c233260918ae315932ea6ff087496e52818bce4a02944c3cf251121de0248876a4c308c49304549809a15229bec16326f72304404c8e91011206e40d81e4a6f3045c9bbd2e7080d22ae46388aa908f23a442353758dea4dce203937190e223729b7c0f718a14db610e83e4a6d708841f25369900623729b3c64308254d9635086a30c590b5e3de82d7040510e6036866108714d8e06c80d5004d101e1f58406a6c3004c30a80caa6bf187400d8260a6bb0f3c392814506954d6e2ed87c90be14d5e2e285fca06f40dc89081ab1f894c4698885290a4a411a988d0570a624752626d35726222dfc1aa8c4ca6230d7c98853598eae170c3c75357973e32bc1ac8c5c8a2f0fe428b5355828e465a9a9c22f0cae4b4c0058262a6a3082c1d7934f830a06da9a6c7c50bbe4d1c27c88af1162240c47c88bd114e17c40eb8558a69718e433d53498f8a16a4625820d1192)) (q (ReplayFast.packedGroup 6 0x3846ef4dcf805e18cc21f84431c563af4758823d105221c4204849d0d8e3afa6e5c6331b72372c6ec803b047a20a44388407081210f424e8dcf0d8e376a6e8c3cf07a2195c1328017002a014c005930d04ce0a04141827d2982374494b8df29c6300bc7184df38c6637cc7158e231b72377c017843f01c238c620387ef00f937ce319803b047a20a443884071ba610fc75b4dd18c661bb429294df1c6200ec11e88290fe637cc7368dd09be70c9ca5b8df31ce23acc070843f00f937ae6f5807e9c6338c4736d4b7064d37ae03d843f1cda03846f554df8a3a07ec0f681c702fa04daa6ec3cf07a24c341408e86903f21f440f54db8c321a92a5ec3cd079e0f4414c94bd052d536609e93c329af49c40b154d58d16492aa69c6410f121c3a9b7c53126dd534602b807ea90b00dc0ad82792909533e36e81030a824c4aa00d40104795336053829ea98718f4a6154cb8d0a1192a61d4c31c9153265df94c7a98e330aa61c3cf07a25324a61840ea9930f3c1e886772619531e1aa835d19fd227e2568b4a90f7227c43d54c58bc2034c0f247f180fe1fc493e8114958f2b1c1ab8ac8a987002c32b826496832d049178d3109b62d1aa60c3cf07a252fe330806d04c952f630c801504c94af634592bca97715e495e54b980c610da233c0a10d0a119a915c6470a8648aaa5bc3cd079e042c374830ea96b010c20754b3879a0f44a5554b1879a0f449e654ad8da603dca5682ff108220ec40188d9022a0d8c37a54ad86ae0d54a5654af8da603dca5782ff108220ec40188d925d34ba408a54af86b20d6ca56c11526d21bd2a55c0a7052d108602b8420a953195421b54a78dae03ec280482791aa209aa52c04308a2103aa51c6d30de9528636e9328a93f0f3c1e8806104b9527627893fea9370f143a788cca93308cc11882daa92f1f6c1c2549589f211642cc91fc8dc71b9c37154938e9e1de2a48c0b9041206e2a47c223028e17f43d2856a8e6b1c5c39a548d83e216329f1c0d327c5522e0a38176a9131c5c09e855aa87b085c068943d0be9521e11083dea90b01fc412c8250479520e0ce87630b1150d63e09434a9031f543a3547f830a1d3c1ce47dd844a1f72a3ec59308b213648fb547b8f9251e2a01c21709c2500aa3cc21709d217d2a36c38728d91ade16f86b70f4e4922a3bc3bf051e4f42a3ac5af037151ce09e87170ab151c60878fb2a8df18dc203546d8fae4b0aa23c185076e511c9e8546ba5424e02a34c5f528cf489c42588c88e6f1c641ae8736a71b08340c3859725f74e349c0418d86ba0632913c35d02761c6419c4907a5f6241c91391c4a6771bc499d48ab8e2e4f0c47688c5115617d40eb8558a8cb4c14119858d015e065c14e8623004d49069209465058a0ae47e15465a29e0adc810546382a215b2a30c21302cd4f0e38b8738831b04ec9e14109831a0722082c109020a080a902d205204212248ee4c338b5616b42c98c32a8bf14142b241238246009aa2ec5ab0b5a169461453c38f8a084c9e1545b86f605d2a2cc1910391515e10f85c70bf55156a2a8b6f09b22d6aa2ac4e709b6361aa29c5bd0bfd51460c883a8a49b1e8c3ae8761249a18b29f9c07527e50f8e10e837907c5513e35e80dd09a1513683b8fb9055643329e2c13f27894e3e14783ad0ea2062c9c7839f10a2217aa25c0a728931a3414d4b4189b2139c2718b40a60f172410f9306a88f509c0dc412d81a2082427093d324ae03ba08fc11f025a009aa22c5050ad1510e2ed813d25da17d2a17c6bd285d51063a68778a87f509c0db543d897a50ee44988c2a873169c1099434a86f05442b55435a7024bcc3bb52ff8f824bfaa19d36305bd50c61fc83f70b0d50be06e82dea78b1c7419b52f1899e4c149924083810605f40bd812d0281020e041808702824bc401348199032059a448d3c51121225e40e88968fbb1f742ff542d8f461e9ca15c58b285307cc41a541d86e24b0c3d287a728394eb69d681b8a84f205442a481990122062a12c045012d508e9d68776a843061c2b9541f83e6162aa0dc25905b60b643d9941aa83b096416f941b83f20d32a0cc50525014c9606e9324a82f087c2fd53e1879a4f8202ec03f00ba009aa0ad2f32701504e404886107b950460c985bd039d503e06687eaa81b04440da540b916222faa04d245280f06e4a02c81510c5500e06880eea8034f0420353a18f9e4e829ffc7d924c54ff605393fb8d5a0a6a9fcc8a5117a17d29c8c7cf27214f3e0c293cea7ef06340c78026a7eb051c2b553cf876e4f3a9f9c13b02cd4fc61d68124911f22c444753ef83224c223e1c7c3077604929f6cfc51f7612147df53eb851e43329f4c489225d4f9e39387bca7cb11649f1c6ab09794f863ae83a70dc71b8c3de53df843a4f763ed83e4859f1aac16753db90c623142fa53d9a7b2127c2469126a7b344b4244913aa7af1d5c2dd8790a7ab06141d781b8a7a716bc3e0841aa7a306149e7c74f073d4f363468298a7970adc7d7525b8bce496a9e4c7c3248a1de43fec8db10bd049610a82f301761ff208dc1250236009a9e3c28f073d4f16454855aa78717d49bd81668d6f0b6416f86b705394f064158872906f20dc3fa53bf83f205d29dec75108b215d29abc3d926ae059a9ddc4d50bf14ee63b1858c870b08841c292c2a76f16342c585050bad) (ReplayFast.packedGroup 6 0x423c15e82bb1f41423e7cc82bf211d55a663383bf17c5559e07b951eaacb2334ab1c8e30e71557e057829aa93f079c1d3524d8f5e4932a21c2132885518e3df94629ba718bc6e9543d89c250f2a3ac20d28e950e63e09438a7e7083c9f95215a93e4852aacc2e72ab125b6106896caa4b165ca9254f5806a53d294dc3cd253553161e494c4a8b70884a2d53e581a64f929dec18b27794d1e2ce9346a6eb083c9ba45f18bb617c2a9bc6372abd54062d99500a8130514a0454b78d6252daa3fc3b728fd514e10f9452a823087ca0853d3841a4f4a95fc223257d240e1f5890290cf1f2443354a1808254da2a0c541294155863e8936aa4a71794929555f80761012aaec3b1077a2612aadc2b505424392aacc2e3123131c663884e118e5555e2bc8478a94b035c26654378e5e50da328c6510ca61ef231ec63d2949555631e9278aa9b1704aa655538e320cdaaa8c5bd282d553e05380a305b950ee20d943b097d55362829548aa97007400781c5018555260c98588aa8f01e41ac9460aa8b1ecc3d786eb2681550eaa18443088246eaaa1cf69087a3d7aaa0c289012954fe0338202a45f48bca9f8b4f09be3552a9fc4e909ba2d2aa9ec0d109c212eaa9cd5392a7754ec07180e91f8554ee78180e51e7554e68a18f6f01c24042189c313039954de14392d29b7701fc13682691b7525b62cb938092d725ac4b6862caa6b54d424e8487234554d68c9848b231954ce2ed85df1b4154c62d49058aa5f1ad4316552d8f5e20d2a95c6df0e1d54a6053829c87131f5c1c45393830207cc9c95525830e5492a93c20d036d549610681b8a7ab082c9ea552386ae0d545ee55218f8a4f0aa8fc6d305fd4fe63e2821327f251caa8ed2c91d914e363e2938caa370d2c96188f6a78300f404b486d907608b446583010cfa4f02413c82704791a7e34f886caa33071c2e7427f84fe4c7a309c6210c261a92a00c03b2801545e053829a9dbf147c2428edeaa2b190c93c48d38f1a174a34fc8d30d3d4c7629c931ca65719249955513895a4f42778c3231de154460d087670ba1543e346829caa1b14ec715550b8d0a232aa84c2190f920f7495a935aa983150ca604897912e12f2a83ced32a0b178c2f484f4aa07179c2f48e4d08723aea9b3c04d26cd54062f185e50b3a16a46b34e0f8ae2383aa7fc7e7080553f62f285e9259153ee2f185e50f12174aa60d22b0bc607bc0fb85e50a9253929e8c05b0c9e107a2b9cf090e75016636988050c660fac45b80f70dee1bd4103818729820c0417f85a30ae60edc09d88b31172211c42b881d244e01649e854f9827a084c3e0937d2701209641294d0a5174a2c43754db8c1e536aa73c5e30bca539aa7bc643270553d624484089cdb39b4439447b8bca17a4058869708f553ce3cb841aa9e3179c2f292d4a9df04549b4d3690ded53b609981cca9d7096c31642cf81a60b3aa74c7fd0eed539e3c485cc9c57179c2f28e2aa63b1b7498e54e58392173a715c1030a2937d636980f7080e21a4439886f107620147154de19bea378496ac3f925a9538e2f285e929c31a2c23954df80c610caa6ec7c10ef5530e43093ed91ce1cea001c63311b2237441d88710006101a9ecd3d927d9530636a874f060152f639c8f0927010e26110838925854e6e036939aa96f13bc26854638bb6169c37885f11e121ce294dc7cd253550261ba834ca7830e3414e425580b609529c7c65508694c6644d87fea5231d5c2c24edf8ae2357276dc68d0d493afe34584769d7b1a5c23c4eb781320792759c5cd0326175a758c5cd0bae3a960c9858c9ce302743408e709ba7374c0d588dd10064a0a19dc33b04c539c624784649cdb201408a470b8e161e32734c72f28c5392698c84089c572354714c301116e379e1db86f6905f20ec41142539bce208c11e86050c060bfc41782529bcf20b441d8de68fd308a4124824b0fd1389e3f5885c9c2b082ca044e0f81f61b5c2814e039d2637dc7018e349c131a2c3524e03855252cc72d4df38e720f7443288ee813f0c04421882080b308a404f8059001137ae41d82fe9bcf094c30482fe9bbf0a8c7394ddb803a003c0624dd9888638c26e9c5290da24a426e8c5250de9373e007801d0185372e172938e8fc71f8c2324cf7847a4f04202407f9c92530ca6e8ea5079e0f44986828304fa530403f8e2b1b7210fc7138cf7079e0f4432b82651b8b002c6dec015018933de71183d51b720f2c6ec8677165901fe73982b5054252f472a407b995e0d7467b405380f6537475283cf07a24c3414182810cae099400b801500a6002c133827d298201fc70a803b0c6e08f441488030fe637446e78115023203dc07c81a11b9637146de4dd18a4e372c1924dcf82b6374a6e5c3cd079e52dc18786df1dbd37160618dea80ff0f3c1e8930d04fa38d203dd4dd079e0f4432b8265002a014c005930d04ce0a0c13e94c11b9601ec319807f1c5636e4701843f005e056c29894d10fde101a03fc07f1ba6056c70a407f8c6600ec11e88290fe6200c6e9807f1bd610fc0618e0f034214c408c407b9c5237147348e090c6a00b40ad823d10521fcc03d80e1018a379a6e5cea50dda0f3c1e8865704ca0054029800b261a099c140828304fa53046e88dcb0a5614947368eda9b9718cc6e5802f1b9e101c71888731056031411e8dd99c46))) (q (q (ReplayFast.packedGroup 6 0x25741ae89fa8ae73c7438b85729017554c4248845118a202c47185f102c614bc39c56618d5e1ac43d99607028e22ec2b59341003210d2b2fc08b2c29597606984dd1121596e3c486a4acb304740ba565786da5832b2ac21709c217d2b29c2771e4959460c387eaac9f07a430056458d8217e2b15c5e1277a1d44b154183840e060c1ec55a78d5a1ebc1859644830721844318809102a569a04fc71902760f243df8207108a1fac46692272aa6060c04f564d82761c647f552b183d215a22bbc45903161d44958857709ee0bdcaa2564b8b7e4aeab24c50f24a505361a58349029a0982aafd55f074d591e0c8963aac8b58ec1d2964383320a6a9f6c5af27da23049c0564184263c74784cf090f8a5602b1fc7a72c7658f60f383e4ac771ab43d783a7075208d4185829b00424d02b0ac37f2c2958e6093817aac6f043c0da563582223faab19c19106060e9aac3c70d2b0d58c611882350691569ead38162ac5f1ebc3d3878cac5b23d43bb562b91622402a1fd47f076e0614a1f56298846580aa97c6b92a5d589e3768550ac4b0c2c1d356238f7e1bc439c5621917618b2ab9d1a52ae64652b0fc01300420322b0ec7bb0f7203f409b561b8a165522b0cd3f52ada4afaac7c13f2b1d585e0c893168ab3239c2ac86ed2785501ea0383d8ac2b04bc0bd56138a0e50762b48565029e10d245dc3f907ea15921b8c371283a096445d561186f20f82b07c36d27691c76183834a8ab31c7409f87af0f6622a44238558ac1b0c1c9da537d842604449be8c4aa7f304f49fc93c30a525642b05c4df278b034444845598ab24f1427b960985ee1baab03c50725e9581638b873aac07141c2b25601882a50eaafed5fd05e60b94aec95ef2bff088c30055fdabee088c30095fb991e0b9c5964c3b98761acc3388ae4abf30ff420b91baabef57641738c9aabeb02e47fb55ed8f8257b2af9c4dd191d4f5605f93d4a7c70ec43a786f10eed225646288950bda312c9f1859115ba115c9ce8b36abe3037c10155ef991e0bcc5824c3b98761e9c9b555ed8b5617b2623cc4705e20b8c5894c47988e0b9c57d55eb841a17bc45f80bf101e5492ae4c56b2b921592af4c0ab0535223e9de888f27c94fce2c681f10ad9093612693f2aa8f04ecaa355e7917e02fc407938a912304fc44855e587760d8c4785415a82a524aac4c3632b11224620b871d11211d2e3a582ef05c6323a3a5cc3d05ca3172126c2a1057243ea04fc74b049a027aaf1c18525c557860c2813b24d11dee3df86f10ef5577e2d895dd87fa12aaaedcb3109b22cbaaeccb3905ca2c42564cac505ca2b229cec5c3273930ee3388c3a9fd7535c39c4f1d8f8a17d261dc6b31e3a2b9661d8ae505de0b8c5814ae598762b941728aea98770bc417982e718753c76359866f012a4f7caed95dd1fd60b8c5628079018e18e431f8f1c9fd71acc9ef80c72bb205a47f555d9a7be1ac435986a30d825762aeecb0505c62bb2aedd3df0cde025435982e705e22de461e8bdf00ea02dc0638f02abaf05441a74febabae0bc41718b0715ae3fac58a55d7abae576c5778ad51fd71a741df80bf1fd5576e1738c3f17be02ec34e83bf1fd55766aeb95d915e22bbc56a83bf017e4b7c7f184d915f157661738c41187e2f7c26d80bb077e3f8aaebcc4905ce2bf2638c5eb09ce31c2a6ed41529b94b16962938aabab04fc2ac506780e606327d4d2c527013e5e8338f9705423ea2833c2b7054a419a448c891097d574e2cc8459238d574615a82bb1f3d4a6694c8166ab9f16bc1de958aab9b0d5cac055cb88b24712ae4c14b0a31571e1fe8ff6ab8b0ff42d98ff88ab704f42ad55c386064c5aae0c5ad271556fe0f8834eab7b04ecaa9538b841a0ecc9c555bb8b1616140cb93128ab7105c38b855aa8d3084ca3455b98b76162aadbc5c90f1d56d626e958c82a703f40a955b38e320d7439d477b8b621dea7b6d5b31eda122478355b3890e3daa8f2d1e5087e4732ad8c48711d156be0b392710e7156b60a8834c9fff10fc7ff55ab807608f292bc017011d43ce9b680c6a1db495c07542558c9e0952798d0ed21e610fc79855a987fa4772385cf7d23ba10fc8f641bd89f248620ddc1bb03aa06f20ebc4d524c505a63d787a70e1505960b481d702c9569e0ee81b6ab4b10d406c82d89a4f2eac67583631a4d460e7ec82bf230523ae3e388eaa1b3460c15390d880d301a413155a38152031284ed09d057e3e72ad0c4f927f11fbe036826081031fbc040433f80d20cfaacfcf1b04e2418a9f9d0a3054e41ca939c71924e64fcaacec0c52b270354ac955878f5e1e9cac3559ba442121c8ef54638e32518aa61d4c307b14b8e38c813b25c556663e282130be9565e26c9588867f0cfc13155958446498a9abcf1b212210fc8494dd981d23762475c21126ad21fe39d887f11d55626108958889db13b49315593814e0b62ac8d37d0be9563e20b855aab1b0864ac4558ba6b64ad443355898f924f6c43355878b8a1e2a904c59f08b24822ac2c5730be9560e12c9408aaff55fc2fa55818e321ceaabfc8c127db1c649f65579805e55e2abec44d00c64e3aabdc453012955e603e87ef11c155de0c883a6aaeb3f842438fdcaae712247f55571814e0312ab1c719108a558aab7c03d018955b60318434aad70e3441d8300a11f1b4c07b83009f43) (ReplayFast.packedGroup 6 0xb442bb86ad0d621a9c37780c70d4a19dcaf79661245e2b5c8c146ef8d661bbc1cd8c9f190e2fa464a8719158907763d3809f070a1acc1bf86d505a215dc35886a710720774b2f84f483bb1a9c3d3809f070a1acc61d86d506fe0b442bb883903ba1ab435886a50cee57bcb30922f21b22b5e1cd8b031926321c564d3c5192d20e63e285db0dde0e6c5818c9f190e322c64a82170e32526c2d388bd0be11bbe41c82f304321bba41ccb03193e321c9a48c948f43276c179891e8ddf2c5457f9463161515de58882f32bed0e6e179835715fd0b4635686af0d6630ec3d982e705ca24b4afb8b3d125618b4b068b1905a215dc56e42d18e321ac459880d30f8a176c35786ad125624b431683c90d661ebc35396652c8e2c94147874f0f42240441c885105a20e6c1cf833103aa062ca318b372c362cca2bbc71905ce0b9435887c50d5e30ec356892b125a18b459e86b30b5e1bbc2bb8b2506162b1459987012a8a576c597850b2bd62cda562c6f126792b0e0f8834a924f0fe41f9854a9247292451a84d914711fde006829a8ef7556c84582a320e11bbe35686af07660efc5288a4f19b6569c316455b86c616b4ac542e38e9e0ed4a1c409f8d661e9c04f81b30ab60b9c1719611158515de2d794770aee215415f88152715156e359809f158a06cc1788b790f4e58420d9cac905ce0bcc5c5409f8d6606cc04f855a8d8359444034577877e51dc92394928ab730ec57286d50ab60b9c17286c1167224ac4969341167a1ac435687af165e1a9434e8677165a15dc56e86ef16661034ad446ef965e2cc4b0d85c7166e11cc90446c198760b9c172892b125a4d0435686b10f5e084c59e8b31165e1a94aed869d1e3a22f445f888d11b64f9459b86c115ba586cb32877b16651b0659785778d3a068405f96668ab71abc35886d518761ecc2bb891f123a4d045818211162a579442f88db10c222a41dd8b0915ca2c1c33b869d2bde1dec2ad8b0b2c262c322bbc6af0d621b545728c3b0f660bcc4ec89db2682324c0688c9f041e324426d869d017619dc647807501d61fe43fb88a91112156caef8c972c2632521ccc6772bdd06ce3598c3b0f5e1a9c1cc86b10daa1bbc49182f3192627644ed9341036657dc3e29655287a22fc40795a71916324422b80bb08b232649ce95c117d106ce4ec89db26821ac464980d1041e1ebc3d386ff1922136c05d81b32b6e2fa20d9c9d913b64d04ad38c8b078a1bfc64886b1192617843d786a703420ecc0c280c70d82325408881b3101a213c44688af0fd615dc25e813d1932115c64b85bb0a1e1612360cc910f4e1714ac386c10bfe404c0f385a125763262491c6ef0d660e6436a86b118762c2448f8b03123a4d041b189232bb2569c58083ad2b2e2c1a491c3630f8e084448e891f26821ac458487af0f4e1bfcad38b01160e0eb41ec886310ba216c4278577161e16ecb22878a8ddf1acc1cc86d518761ebc3d382e705ca24ac49693410dde2ce437f95a7164a077414789232b6e2b72491cb2f03420ecc06380bf1f551bbe61d82e505ce24ac49693410d622cc43d987bb0f721d543d386ff2b4e2c940ee828f0dde2b74b1793590d822cbcaed8b3708e6116487a46ef84261ac459795db0b5a02fc9628f1c8dab1b5458982f319391b5617382e516750e66359809f8f4e027cb088c46813f4b7c56b82e705c61e9c04f961115f106d60f288550731027e04f8ad70d664dfc17382e30f4e0f840da837915a906d63d383e106a24df43e282130d620b9c1718c3b2c7e0de45788ae715d2061409d94c511da560204fcad70d66027c35882e705c60f2461d87a70d4e1ecc5b8894312822d6457c87bf268217849b683792c7e2b849618b2903d251dc3a7871d10a22c7c38c8900813f2b5c17382e30d6630ec04f963f03ba1e9c9b687b3122a2b5448b8adb26820de414792c303d21c7456c835d21b5027e56b86b30f8a084c1738c3b0f4e58fc04f835106ba4b0c0f481b516462c5c2d7946b28ed06d63d9871d069658c49a082f7129224a4a3f85af28d5027e61d963f0d621f1417382e307921e9c35381b526fa027c57e8b63128e25245ae8b2b16460de49a080d3030a04ec9618be724d2079cb318b6c813f1f1410985db079216bc9c088c1117a211c473884f28ee248c4938b17164e1c64ade80d3119a1ce436a86ef013d2f9e2cb818724d12f7e1fc9483156d2b5e3598c3b0f4e2b5c9bf83e107ca0d441bc820503ce2f7cb1d8bed188a1ebc3d387c5036a2fac386878f0b1e2f9caf3938097db30e41788b0097d72c2c1788c4297cf2c1c1788c3e95af2b5c1a887a707c12b5e359937d186e2b5c9ef8bec95af1ac49ef8ad717ce31245f54c37a6fa30ec3d386a7040e1ac4b1f8c37162232ac6538c89191a1efc3a785e101a20f1caf14c37ac2230da7d4c5af1f5251d2624c4e12c8130de3e28207186e2c549f68afe986f0bc46248c41186e30e42d780d1078e5782622cb1105e231129bec7a706d20f829a4c21728c52f7e56b82f117bd06d63e281b483bb1a4414c41b5842616a49a4811118964df415d88bf03ba203c0da5667818e4082a6bd4d70e7559961da9577164943760238096a1af435c15e82a321b9435e86b82a722dd598e2c792baa47f48fc9805349a6fa07749a45577861655dab0dc5c12c354d2608893489093)) (q (ReplayFast.packedGroup 6 0x46611181138faa498a000c1190002044a819c3df17c307ac93541b187622f820d6c1ad036240ca962c3f5258931565f18c67076e31526e9c0311ba5372e10c8dcaa4a31644928453b838e14ea9f9c7572b714fb63e89610a7b70d74ade53c58e4e580a9cec7292cad4e663ad961aa7171d74abb53878eae4e729bec72f2b591fbe33087eea4cb07b493248978bc2225a962c6590c5947465df9171a3a233fe9628493093612047f84bbfa2e24df45df8cfea6fb0d841b28ba0a03f476c80f848924052efe1af8bbea6b301049875349892211fc893533da256450c21e9130a6531a3c23952c5a58a120c24a91c8a58b3fec23e900aa577473495bc49f20214a8e0b68202a54340448fa848923992b1699485c31589417e01f961ca007121480150218b4216b46ca4cf78c6e00ec67b4f919f220abc82f46f98c6600e429893730df13dee7bd902097bb0d845ee526d983e0ebc67052438a6e4caa914cb8118be0d5462741838222060a7bdcf7b20e60acc7cf5021a1f6408415590a2a4130c5419092ef262d47ae05094caa3cb0b041548fa2a3073f9c84682ab21cd45f61548ef6a2e32e0463a836318bd430e47b91109ef303e42938c509ecb11f48614f139eca3c2c78685251e253d967b285310a4e3de27b2cf650a523d72832c26d20c943d686982ad229d439689591510a6240d229dc0450a762b1286dc6d10ded43664408464a1ab3cec85990c584da41fa84ed131225610fc79d48e191c2450a83dc47d20f505a63d787a70f1a05a437f93409edf3dbc84d826d2189422e0118235268a067a832c05500593dee156924291c33cec221912a805b00b4951823c810323840178080965300e429892c68dd31ba45944f45a25e44cc21f8f3e9be7427415c9015056e4272669d07d058a3f02653cdf3194d2fc65f88bf90766334a6f9d06521aa0aa48404cdba19a0acc8914cab855e48a486a4ca7a19a448c1569076993b1ebc3d3878d02d21bfca974c9b851e3eb264cc5971ab92fc61dc83ad17e128361d98cd4909321245064c97830e165ca934ad986ae0d8c5ca484995b20d8c4244c93a29a44ac89c8edf2295323e9ed92b2991b437c795844321c9322608895308e3b1f1c39987192a4637ca0a8c36b2c620544ad6871d29d5321e9a29643262d31c61fa83f308a931269e992a1279d311ea2285d29123065c4484a0d941a25ca276c22309d93116244917c9873581cb104bed842e2fb261bc6f10b4e50d25f6c0b90b5a4e1a5f5cfd901c23d125dac45920052e760c3944284af016c12b4b8f8b6a4e625c5c7bf256d2de64a08a4705da27aa5bac4f30bf1242e3d787a70b8a242a5b9c2171e392db610c85f496c7236c3ba4b3ba1da106a595d56d051515ce3e285729653042c28c4b27968248bc59f4b23a80a2b22561c30315860e9a590c3bd112b1c641ab8894962f00f40474ac7962e2b1c1b1835d16312c5e59d8ad106aa2c8258ac7c128752c4e10b87c509d25612588c1e70bfd06ee40a81ba961f1eccb14952e961b004400f80c296070ef42ad4aff8f5e1ecc9f94ae796ea0d5c5b94adb973a0d5c5c74ad990920d5c4aa4a0d949a0d545064ad78b5e5052564c7c707b12b16081813692171c343c748ad9fce46842449190912322442c648958f8e530a448c58b0a1a175a425d1db1ef610fc8f54839aa8647947b747bb8cb210c23d0cbb506c6352a377c11f02ed1abe37891e28aef16dc2d18d668ab31a3c23b44bf8ba6154a1cdc7bb0f720e6605280a304050776638839915e1027e35981dd013e1e9c9b58ae487331364577438595f21374578437580ce10d219bc0b728e10b460a09659004d07763d3809f070a30ec3d986b30d5e1ab40ee86d505a20dd4b18839905ca0cda1cccc3b0d5a1abc3d996310d660e6419bc7a1066d0e663d996310d5a1abc61d82e7125a0cdeb06862c85a30e6435987a7070a17acafe86ad0d5e1ac435382d107860bcc172839b0f8e2bfc3d08b09123a2c3438c862d0bc204fcac78559115a2294467884b11c60cdc9e182f70dda551425f8b150e9a588c587850b161512fe35986b116120e6458684170446180435784310f4e242c5858b07081a0ff41bf917085a31acc2f595fd0d621a9c1688b03190e324cb058c9685a31acc2f595fd0d621a9c1738b3116322cd406982d111210e6611186010d5e1ac43d9837f2c310b4626b8b2e83bb1acc3d3809f070a30ec3dd87af0f721ecc0ee86d505a250241ba84bf0f420e6225fc7b30f761ebc3dc82e705ca24b41ccd60d24d90b4635686af0d661ac43d3838518761bbc2bb87a105a20bcc1cd8b09123a18b4ad38b01075a56d41cc42d18f4e0e1435986ef0f421ab43578c3b13b218b4ad38c8b0cee1acc6438719078e15dc58186b11926138406887c50bb61a9c3d995ef28f20b4445e8147111a233425f8751082a3264287856c8ddf1ab435786b30f4e0e1461d82e705ca5764495892d163218b4ad38b250cee1c643588b3101a61abc356892d125618b43e285db07921ebc35387b3165a1374b2e8b35028e5984599889511a21d4459b96490a1e2b742b6820d0b525802168cb031926321c5648c9b2be6324a0eec6ad0d5e1acc3d3809f070a30ec3d9837f0daa0b443d081dd2c1a58c431641dd8f4e027c1c286b30daa07743618c3b0d66591c3d3838506fe) (ReplayFast.packedGroup 6 0x297626a869302be24f43ec850782fe177c2ee8d150bc235e42fc939f09da163c5b28c2b17aa0ef4283880f10be4dd433b8c7c8a0f17742ef81e12922358a0afc4d50d2624f40bf8eeb0bc217740f081db1646108c2ae8d070a0e35cc52e8e111b0a044c3ea81192902087c2fc8bc506a219e460e858f022231e41b783bd02be331a52ec5dd0bc224f426a8eeb1c6e1a4c52e8b230846141c6b98a890aba13dc1fc85d903c2076c9d087cf048630742fc92630b1e2d5c0f682231aa61ef45e280b926520444a06853b1022228c2994507927a135477586931646108c2f085dd0a0e3614651c7cf2a85141e2f0893d09aa3bac3498b23084617746a985e1127a13547758e370d26297459184230bba515c60e817f1a0e0ef43008b5703d6141c544855d07f207843cc80b90b6e38543ec934105da499499a8ca4964729d4300945702fe17842ee81e103b607a40f582230ad651d43d287b30bf2550c268858f1b0a354c6838d83178a30745ab83bd06c62c8ca484a7582fe17842ee8a7503d207ac111821f0ad651d43d984d11ae6341c6c18bc5183a3026088960294eb044c93187a50f4e1f3c2b595231c21297630085e10bba177c0f481eb232e35e421286b909a124f634987d914ba1a4cb0e84d502fe0fe471b85dd0bb2177c2fc939f24c6550c2c781ed1766351c35886e5106a134449e84e51ac629d4604493d8bb21b941fc85dd0bbe24f45b28c098aba10b495c87bc976717842ee81e10f3234bc6798d491a4630245a286b1077a02e441a8e150cc20bb49928ca294bb1a4c26a87d9273e29742ea85f894bb177426a86932c3a1f64931822303da4e7c0bf83f91c6e17842ec85df176634fc6978a5d02a21c8c35894150f792ece2ee84d50d2658743ec926303da38dc6a38bb316c213946ae4d478bc217746a984e516ad2ece1fc85dd0bb21ac437284d10a26586c2ae842d14ea37b20a8c5e10bba177c69f8d391a8e34bc6048bb30d6204440a88834ac3b13540f593fe9c2317842ee8e111ae53a8e7518d44ac3714741fe9531881a3a9a727c5dd0bb617843588d808d27176c2ee86931a8a2c3e2ed85dd1d451a4e2ed85dd155e17846c085df1b360fe471b84d52bbe50dca278cd119521a4c6ca8509161e132c26881f9015a036cad48479004e09946b3868b081619dc64082471c82124c727469389aa3bacaef85e10bba176c6c085df1b361ac4a5b84cb2a6207e405684791b4e4b04349868b0de21e943c68da89d472da4709c4e51acd382e7058ea30a62384a705c5251c15586626584cd0f66584e0fc856cac1b132c26687af03e616329f9d3f31a8150a63ab858c9c1714a4705541f899613343d7941e8b0f16142c387af28514ee60ce93b8ac17176c2f08c1f0a3a2f1c29d81111d3a382c2418137008a37a2b03ca612bdf25042728a78a7e713946b2487b8bc2177c43d4b118f9e2c42765ce9d09223b2a761c47d08fe3aaa708c5e10bba57ba588c5bb16224fca6f6c2430f7934ce2408eac8a771244292849508fa14c47658ded1c2214ec7614aff9a661bc469a475f95fe132a3adc75b0ebe18b2657c6b1106905461fb85e10bba535c1b2835d06c633cc6768caf18ba11ac0a843dd8bbe176c1ee8d172c0e0d441ef56078bbe176c93a8b6700e619dc63f43dd8f3e076c3cc85df0bb60d8c39d927511de21941ee80e916cd580e1b194d68a5f14c42978eaa82a31cbc0a854d78f3e076c0f1879929ad21ee6b88d7d0de235fa27fc05709fe21ec20e56018bbe176c6b28d4109ca2d9a69bcd3709ca2d7a93ac79f03b6078c3cc9274abfb1ecc261856c804700440118136abef194c393862cabe735643788d56abdf360c3788d84abcf036c01355e58d121a2c2c253c9877a4f22af1c52f1c2d5786345862c87df17842ee80a10d0a0fbaaefc5e10bba177c2ed8d9b08463602aedc49b1bf113fe2ee85df0da213fa71bc63f2bb638dc1618e94abb718e477255d989263b92324c649081d570605180a9106956f63ec85f885ff1b5c17f4d1f8fa20f82632c7d518c92c9e5938b411a4a138468f555b879e1c943de4ebd85e6556a330c0b11d7901b60368660ab7319b4331862cab6f004400f80c4a45b48b413255ad8c46185435246618cc210d2ad4c72b0ad5561e359926b2b0e0b6aad3c6190c2219ea9d7d3bd275e5242a13c185279e509ca4840d5802a0354acbc26324d51b9637286e10f79563e39387bd0dca15b2813c5372745407680690271ffa3b7c80e558781aa0a72879c7db21e5491e923839eab0b1b6c36c87bcab030a049a155778e9a166c3ba555b842a0eec92246ef95522a9c03780730dde2f5a745c12102624d8a743c21505e60eb492247959b460ec467347219d163a1c101415f827606dc408880f1012211c42f815f07b20f5c138879506711c7e390871f0c5955163eb837d24b1550e2e285f8aa631c8ca93c4232582548e0fc84d0a9d7007c23c54cb8abe530e0358436a8eb1c8c2b554718c6622dc3699368a8d719743de44118c9210423ddd39b05be1af43dd5463a932009c9b1806105bd47a60088019012105160a28174a09341248f4852d237150f630d837499b3166c3788cd880cf10dc0338834a8770dec92c466f8cca19bc1214c8f8432323aa1cc7af0f461b2aa0ac66d0cc6090a9f5c3ad27d5502633386710485)))) (q (q (q (ReplayFast.packedGroup 6 0x35d4205844715c1065e0cb80268cd7177c2ed85e11af64d543358bc718f62d640398dd488e338dc185851d26ba11242f085db16b237540718df8861711242ef85db0bc235ec2b181511c6e3bac26a84550caa10ac1858d7508e2144675385250a563b5c2bc8ee088e317842ed8eeb1c6e0544224856309aa115432a85df1af610ac1858d7518563bac33c85e10bb638dc0a884490ac6135422a86550bbe35ec215830b1aea578c7708a8f151a11c4287862d0aba157c28885d918161bac0bb46798bc2176c54785630892135422a8655151a38dc2ef8d7b02a211c4287855d1dd610ac185875b0bb219e4006819b0b161a646c48ac5270e307cab08d09266e0ee46d647558bb205f4375c1ed0ea91a662f085db0d3235d233cc5e10bb62a3c2b1844909aa115432a8a8d1c6e177c6bd815108e21444775842b061635d4013812b02621e2a297cc7b0cf2361a238c5e10bb63bac71b81510892158c26a84550caa177c6bd842b061635d45468a8f0eb6382c2c2858d03e2066c0cb8569004e1c8c6c386f11b1204ac605430b8bb617845468a8f0eb6177c6bd85050a961544aa685bf06161634448819b026a009a185c5e10bb616fc6c4858f061604d42f085db151e2a34091430b8bb617845468a8f0eb6177c6bd954d183e043c28281db08e218b4afb86eb05ee0c2ca1f8ce0889317842ed8a8f151a177c6bd856302a238dc224852f0a0a154401f844d15c114be7758e3702a2158c22485e10bb62a3c54685df1af617646ba957d17aa14bc2b385651c1607c40f481fb029657dc2c6847100b914be2ef85db0bc235ec0a885111aea3bac71b8563089214bc044803f2bc63b842bc8c0b1857362434cc6f10ce6361a297ceeb1c6e05442b185e10bb635d42248bd50bbe35eca1b8cc90a1e2a3c546869903e2051c92a8bc7185614bc2c584710c5a19a45b58d8697ab17842ed8a8f151a1d5c3ad8d890cd22f52615c5df0bb617846bd8d750d32051c0a78eeb1c6e05442b184490a2215e46058d890de2361c33c808c9817054477585e10bb6170c3c5d60b1aa91a667758e3702a2158c22485df0bb617846bd8a8f151a15aca3a91970f4a1eb43d995f71b0e1bc46c48d550f1615e42e186a119fe025c34c478b8bc2176c0a88eeb1b0e1bc46c485df1af6143c5478a8d26ca1e2a224c5e10bb62a3c54685df1af611240218ae108252f563788d8695c314149e2945f0ace1eb439581f124aa18b4238858c8ac738dc2f085db0ac634c45708bc596e252d475c84411ba92d3e2878b4e95c319545704b4f8e4e5072570c5db0bc2158c6988e37086a55b45a7456382a238dc77585d90bb613542b183f92c0214142878ae114c234eca978b790aba10b43ad862d08d620d40ff87bd0bb2176c3aa87d31a9a1bc46a54b79aa5e132c268846b03f256a43164ae18ac60544b0085051c6e2b842068b719d4e10f475c4ae18ac60544b00850f0a0a0fe471b85db085a2dc4235840d0c5a2b8453c4b71ac02158c0a885051c6e103426a84cf2c0210b42b1855d02a20fe471b85d90bb636c475384431baa1ac441a81eb16e219ec144828307be4df473a8b790eb630ac3de4b718fa619d43de91e90eb52dbe32a94b9168d158e2b19600969f002c2078b479d4e110c6ea4b2183e207e4a96858c8ac7054426a8bbd0ac61ecc3d784c3163f52342b4456389aa2ef421683f502a238dc2ed8bc503f220d42b1857d0eb600445308a79081e152c570ca9d07fa3a9a2b1c4d5177a2f142b185d903f61ef40a881f9106a11b4235814b085e10b41fa92811c6e3bac2ed8bd5004e2b8458f87d30f9a352c6a686f11a7604d42a84b1f8bb6349420692792a9a302c5a380b91bf12b8671b85d903f61ef45ea862d03e205440ed85db18f2103493c94b52c9655343e987db169e13945b78b1f16e22b845908b38969f54ec5a74c798fa630ae77581db0bb61f343ed86c5179e35bc67e8cc11dca1dbc44a8d6c97ab38dc2ed801114f2103c3628bcfabb23a9a5e2c4d5177a10b41fa81511c6e176c2b487ad0e4e057c41a846b0c5a298426a8bbd1c6e15a40a8846b07ea176caf795f682bf07cc262858c82a317842ee85df0bb613540af81511b3636045de95df1d452ef62b3856503f21ecc2684b6b86ba535a53ac35d24e505460a88a750a0f177c2ee8d9f0fb217742ef84d50a0e2d9469f8b2389ca358a544c1130e464ac253ac4d502be29d42b481e927fd29d60a884d502fe1e943d987230bf24e7c931858f03d6088c544883514e92a260af84d50f4a498c0f4856707ea1cac39387b31c6e24f434586ca94eb17842ee81e103b61e646838c1d16ae354c5e28d831b0a0d8c1de8a5da92250141ec493da9d618b2349cbbd09ca2b3a28acd6909ca2daa0a8c4d502fe057c71b8eeb0bba1e6465193a10f9e17e4931858f03d207ac1118515250229d42b483f50f661c9c391872b0d26108c2068151127a34446668b61179e365c1aa9272927b382c011885fa6ca1b2a349c5e10bba341c6b98c1d178a331c6c1811106aa535a28ac1eb03ce17842ee81e103b61e642ef84d51af234546c68c2b16ca358c5ea80b9281a1ac4407883510be19849848e8719c9057e2f085dd0bbe1354349893d02be35e452e8d9f19464e843e78d8d0a2a30ac276800f003a040c5b28bd50186358c08880b91bb9) (ReplayFast.packedGroup 6 0x1bbc31d84268ddf1474375467d87ee00fc26a867d16f11bae01f8ee1092212647538df90c8e4d7235cc4c909aa0b842c08bbd0d331eb42ae815e8b0307fc0fc85d909aa1ef42c083f5085a108c01f85db2c0e18ec3ad45818ada160426544c985c207e43d984c90ad519f61f786470a7519e630b86290e1d14ee29d86788afb176429d861f0f7a15f433cceab09263bba30fcdaf092636d22b1c5b528462e3a29dc491092e3ab229bc03f0bb21446ac2850f8c761c3a285c6b9085a1342231cd1b06f24962170c6b105c200fc2ec84d5106a1344238842d08c61a6c26a926e881b191c206446387ee00fc77286410d1624f21f7c3f70c825782170c51d007e17642ed84d50d6220d426883f708d6108c21683dd081a118c1f78ee508e218b4998823105c2142c72b8e410a1e27ac1658e6a8a1f17e42bc8a8929a5142e3cd81db0bb613541fe849114c205fc2fc939f0b762774517892f131a299c17693c888e3561436e847087df1ac426a84d108460f7428e840d08c6124c1f7446389aa1344217842d084620d423583f7007e17642ed842708c618b427f84718db207ec2b444638bb6004453c8a53293a088c0478b46884f0fdc36e85790c5a17e453c43ef89a2108c28e953087bb18ec01f4151807e1904323805d88e23b3423e8eac807f13547758e3702a200fc213926303d60fbc02e83dd195d01761f7803f09aa109c93181ed03d607a40a885f90b72017471b85d90a1a118c5388a6f0a15143649c89370a17040c27f87b32a5e143c2b444ff8eb61ef441a872708d618b2231c3ef007e1354213926303d605442fc85b90b76163c9cf805d02fe139427f850b083a118c69e450b88c633ba27fcc0508c7108ca5b441d8f3607843cc83bd2922205447e87790d3649ba1f7c03f02a2135421385f90b7216ec2c7939f02fe17840f0879907de340c6bb8c1916a6353c1de80b909ca385469582f50cee31da1f7c03f09aa109c931822303d205442fc85bb0b1e4e7c02e817f1dd617841f7943728ea118caf9841d1a1a362c6118c09179510762f081e103b61e643788d0b18422f2466583bd06aa29721f7ceeb1c6e054401f84d5084e17e41f7926303da07a40f385bb00ba17842ec83f50a16107423184e515fe465c286875b0b1a143c2ae84fe8a1b2a443788a94883b00fc26a842724c607b40a885f90b72017471b85d90e462a242bd8481250a1072285d26303da17e42dd85e10bb257cc5358723151215ec28784ffa6821ef2240c447081910767758e3702a200fc26a84270bf20fbc931822308390fbe2bc851127060fba238c48109263a72231cb5d0de22d6a224c7a70f4a549a081c61b0c3e10b45bc405d807e1f6426a803f02a23bac2f085df0bf216ec2dc805d10f62d546a884e50ce634b202ec03f02a213542fc85b900ba177c0818d911ab619cc69b4103807e135493181eb02a217e42dc8e371dd6040c2888cae883b14ec6998e9c8207103420e84470999017601f81511c6e3bac2f085df09aa017408186f1084e17e493185bb03d635fc1ee8834884f1f6401f43dd883a1442185c30b1ae1040e01f815109aa040c185c5b92b79040e0a8803f09aa177c6ad87d90bbe05fc68781e103b61e642fc939f24c6163c2dd8b5f184a088c6c980b9179a0ef41b1940680bb1ccc01f81511dd613543d385f90b7616e4358887a807f054477584d50616118c01f8511195e112418580d70bbe176c2b1847108462a9c02e83f9084e040c013804b099217640ff803f0a3a38dc0a884250eb6145c0958bd707ba54cc3a2832687bb0c2c2b18471084607ac1ee444989aa38dc0a88563061601741fc8449007e11c4231844d1baa03a4872447189aa0c2c775815108c600fc28881238d62132a02eceeb02a2118c01f851106161354b0684d51dd60544231803f0a220c2c2b18e370bbe176c1fa8423084a2a9c3ad815f195d00fe231830b0ac6054471b85df0bb6135402e803f07ea108c2138425154e363c3ad854b0aa2057c2c785bf0b82043c6d18c2d08e211b409a812288e3177c2ed8aa703b64ee441a8ce70f6654bcb04943e807f017418581510bbe176c26a8bbd1b1e00fc23694a4807f13542b1830b08c611545de8551296e00fc2ef85db154e2aa406d811f0cee023202ec4630616158c0a88e370bb2177c2ed84d507f211c422a84ff154e363c286850b2a5e132c268846d0b0615e40f581ff00ba1552238c3f908c60c2c2b181511c6e177c2ed84d50846109c2128aa71b1e142ca97862d08d620d40f581f901ae11246b2844d0cee31fc3778dcd08fa371a231c30b0ac6054471b85df0bb613541f9846308e214dc2118427154e363c286850b0816009ca97846d01ae20d229bc3f30bbe176c27f8aa71b1e1434285840b0a6e54bca0f84d108da579a27fc50f0a0a2a745bc447188c6158c21d8eeb0bc2177c22884471baa3b5c27f8eb888c73bac71b8151061610742b184d5088e132c358830a8893177c2ed894116ce108c2878b78883b1474209804d2bc63b842bc83ef9c2e14a476b430b8ac61124335830b0ac6111c2f085db1c6e05442ef8d7b151a2a3c2248471087617743ad86790a1e18b433e8eb91baa3b1c02b841d10f2221423183ef090239743468ee48cf316340f884470acd11c618585e10bb62a3c54685df1af6158c0a88e3708e2)) (q (ReplayFast.packedGroup 6 0x36541ee952f09a207e40a8803f177a56a429e83ef0a76359a0a8c25b0bb617742628aaf1562072c01f84d502a213fcb0c84cb0dba54ba0a8c5dd0bb605446b344ff8bb6131412d85dd0396131e2118ea2898b072c12d81d7007e176c26a84c50b0e507c36e85050aba2a7426385811069131e01f86b50c764b12262c1cb04b6075c01f85d90bb613fc0f981ff098e1314ac285810f5a1cac2c48505153a19f46af44ff88d6072c12d803f0bb6135428584ff0f5a1ebc36d875709a2108c28680110c2e29e420786a50af914361fb803f0c7618b227fc5d9007e072c28684d50a1611ac1fb825b03ae176c28a85110c5a191c27f853b1abd144612d81d70bb6144228ac5d9007e072c28684d50a16096c0eb85db07de144627f8a9c8a1b1b742c481f103ea57f4ac244ff839600fc2ec85050b1207c40fa95fd2b0a18ec0e584d509a2108c285846b07ee096c2ed96070c59072e12d81d7007e17742ef85db09aa366c5548aa71b1e13fc0e58da30dfa1d5c384952f285611ac316850d0caa1342286c5db0bbe096c5548aa703ae363c01f81cb1b461c2437e85dd1b36135427f87572a5e50ac235862d0bb207fc32841cb8ece13fc0eb825b0bb6177c6c78aa7155217746cd803f0c76143461693990326144409984250396186401f863b09fe096c2ef85db1aca1a9429d866524f1109635885db0bbe13540f584d116ce10949f945118eb618b4235858a8a1b13fc12d85078342177c2ed8d650b6e02fc0638dfc89ff075c12d85db0bbe363c2ee8d9b007e16fc2e08da3185a13fc1de83b71a2e339c0ce8763074e0c541f044ff807e096c0eb85db0bbe363c2ee8d9b0b7e17046168d651b46163c376879b03c21e643bb88fd102a52445b3425b89aa4eec12d84ff0b72328c28344ff89aa00fc35885df03ae096c2ee8d8d1ab64eec2dd85d91a6e13fc288958489ff18ec20ec6730e1d096e9dd858f09aa498c0bf939f03d207ac27f939704b616e46518bb284b7135493181e903d64e5c27f939f02fe096c9dd858f03ae17746028d3919de16ec690841d1a7913fe26a926303d6142c11181ed04b64eec0eb803f0bb21394286851514e229bc358863b09fd14569dd825b09aa498c111850d09ca075c2ee8d5c8a1b139401f85dd0f32135429c85b925022a24349851514ea32fa12dd3bb007e177426a825b0a72150c2dc9281177a498c0bf8b1d0846088c5678b37168a0d545a395411d11096e0eb803f0bba176426a926303d207ac0f68b610c7614320ebc4d503ae17e412d803f09aa1e24937425b807e147412d873307ba1c3c36c86db03ae135435885d90f7a14460f69262890323ec4739622873b0da497041d784b61ccc0eb851d007e17742ef85db1b360e742408511185a145c38786470c8214ec6b245178db61b74aa445118bbe176c6d1851d0bb216d46d986b10a2112061ce825b0e66147401f848129a6188432086a4890300fc31d81d70bbe176c6b2803f0a3a0e7412d87330e1e176426a85170d62561424081ff09a1145e1ce825b0e66147430f86b10a6d0e762ee85db0bbe075c6cd851d007e176426a8757073a170c3c48d650a2e05442c18835099607fc0af95852626003c6e7841322e1160e2ef85db007e1e245538aa91939145e01f863b0bba176c2ef81d71b3611ac26a803f0a3a0e746b287890eae2a9c55486ff0c5a145c332840c8a2f176430f8650873b17742ed85df1b361d5c5538aa90a3a17641ce846b1aca1ae461685b31d32145c933948303ce339c1d78d172ac24b0c5eb83210222385a28bce990bba176c2ef8d9b0eae1474a6785170b06386c1d3811119ce2f5c1d795611a2d1ae63ab87910c82064c92986dd299e18b4a9781cd03d607b4a3584d0873b56ec36e858685c306743b183a684b70b842ef81d70bb60e74616825b17ae54cc01f87030706368c35c83bd2616345a35cc1d705c254cc2ed85df073a30b401f87031b4616d428e85d71d310e7617085db03ae177ca99803f0e06551468b86ef1d29096e0eb82e12a6600fc2ef85db0d7230b45538aa90bba366c376879b0bb207840ed87990e0a1c0c37d95451b4654bc68b86ef0e3a4aa4673872711ea23fc4278865073a23c417b835106be0d5463f8ccf2ab60d2412d875a8e4f1ddc2d88d648e3b1c946678d6506aa16c4a7483d88ddf177c2ed83bb1b451ae62ef85db0dda1e6c0f081db0f321c0c6d18563877e158a170c1d7007e1bb43cd85dd03c2076c3cc85df09aa0b84276817f0bf24e7c3398d9d17b2346461785bb08c63692170c1d70a3a00fc170840d09aa514c01f86ed0f3607840ed87990bbe498c0bf85f9044616ec2138cf1180e2ec46a18463877a158a213cb6f16e10b860eb85dd0bbe34fc5b281d70bba177c59141d789aa0b840f581f9084e075c93185dd0bb62da46d384631c263512231c7232581075e26a85db0bba00fc170842703ae1ae46a2842301ba32a45b481ff03d607cc2ec846326aa2ef4a1b922d19a21504725948b048e022c64044638a3a00fc376879f0bba076c0f187990bb62f6c3778cd106ba56bc7f5807301d20444640871d08c630c2377c6ed1cd21ba4944835106d656bc0398c808d73109c58781d785c207ac0eb442785c207ac26a9263084d132624a8dfe884f0b8426485810d72135434c84cb0af211ac395803f0bb6) (ReplayFast.packedGroup 6 0x307c376879b03c2076c3cc81e30ac61c0c6c4411f8bc217742ed8d81151e2a343ad85df1af61e6c0ed8799023e2f1c3808134823f14145478a8d0dda051c97a87231b0e047c2c4858f0a8e16fc0bb817b1b1208841a884231a11047e0cd811f25dd04d62ed85e1151a2a3c31685df1af617746c08505250233243ad86ed0f361e64217841d1b0e1cdc47188e5108a236c9ed82f7084e06740cb8ce10e1a04d46c4854d076e163c3bb4427951e2a343ad858d0b124cc42c785bf0756362467083b70eed107628285d90e461d0ca228dab03e249ec347858c83c717842ed8d751b0e177c6bd86ed0f3e076c0f18799022258d41a8842f1c2e332418d92888817109c2648eac832f066c0cb404d8bb6021c2f0922f1a61010e1ee85e10bb6021c0218bc51a61010e2ed80870bc2177c6bd803f00861b7436c85648087176c04385e103960f745478a8d0bbe35ec2ee8d81007e10742058449028e51d438784130bbe176c2f08d7b028e307c0268043009235540bb817b044234245ac9209017249b46f244498bc2176c2ee8d810bbe35ec5468a8f081635d4a1b8cc9183e1bb43cf81db03c61e645e38449085e58d46c3440b88162b82224c5db0bc2177c6bd943719922f1c2178c1f0bba3604391947528be052c6ba811108921d0c7034449809a04da20ec5db010e17840e58c1f07ba2a3c54685df1af617746c0803f09aa115420e8449028e4fd404494750f4a1ecc570885f0e1d11261ee80870bc217742ed8d81151e2a340e58c1f09aa10743ad845500de177c6bd9437199200fc5e3842f08921c8c93a8d86889317842ed8bc7183e177c6bd85dd1b0217642b5945f03d207e40fd8d750222535c6c3874324f6417c703442f86ba0d64297441d8bc2176c2ef8d7b286e33242ee8d810e564d54334945f178e361c6ba811116d5072e0e5861b085d072e224841d0bc2176c04385dd1b02072c6aa85c307ba2a3c546803f0eb618b436e8ea52496109c3528ee488931884217c5e10bb6021c01f85dd1b02072c2e183dd0b821c3c20e842d0ce634c2216c087168e55f45b844278936124c6f4441d87ba021c2f085dd0bb636040e585c10826010c006803f081a48ac6aa85c3151e2a34335875b04b63afc75286dd083910960a3821b02ed096eaed8ee48397072c1ee85e10bb6021c5478a8d0bbe35ec2ee8d8104b649e402484132a9a2b84214875a84b700fc0e5854903a1072e01f80870bc217742ed8d810a2e064c1ee8a8f151a177c6bd81cb1aaa14ec0a8923b232e2d020e5c03f010e17842ee85db1b02145c0c983dd0bc2176c0438a8f151a17746c0803f1aaa14ec76181510c32492c76541518eb60fbc2c54103a75a1dda043c03f0c7610b426a81510f4a109445d80870206096c0e587a70f4600fc0ed85db0fa61f6c21385052a9a5064a22815f03e211ac998862d046a2ae45238a090756557444a442d89aa05443d284251176021c081825b03961e9c3d1803f0bb61f342138abd0a0a18b4235815e884b10bc0e58151007e1094213c7d30f9a1c3a212c1510f9a054412d85df0bb6109c21781cb154e2aa404384d5285a11ac316842d084a064ca76442d885a109e21785df04b6176c5538aa9010e072c0a887a70f4600fc26a85430a72057c235862d0cca109c6a0442f84b6177c2ed803f0c82191c5e78d64885b176c12d85df185a141c6d14423877a075a043c1510fb211c41a885dd0bbe176c6cd80870986334494486e92501021e2ed85dd09aa0544211847108920f745578ab10bbe366c1a887330f4e1e9401f84c517b6051c9fa92f5085a10bc2a08509187205e40bd95a703d6021c41a846f004d13162ed85dd06c61f6c68d44c38bb61774211847106ae131468d44498bba176c2ef84491b3511c612d81510bba176c23887cd1b5111c621184c311de2194471884504b605443d185dd03b6078c2ed84c51a3611c456444c58fb60542261c03f0dda1e7c3cc873888e30ef41d88c3119d248c4b1982f72aa63342211c1510fb205442ee85db0fa6369a0e5c1510fb2072a0ebc7770ffa2b220e5c5db03ae177426a81510f4a1e9c01f86dd0bbe366c26381ca83af00fc36e81510f4e1e8c26a815f03ae108c375847102a21e8c01f86dd03ae16240f887a50bbe176c2b48d6488e3054426a87a3007e1b740eb846d8b12079c2fd44238e0200fa0ebc03f0e02054401f87850f36076c3cc85df0bb6075c12d85d71b46363c37687d30fb6368468b938b0f2a1c9c47f886515920d8c1ab8bd7273a333a0afc4cb02be20d212dc7d902a1075e0a8803f0dba18a431387a70f461e9426a81cb0846057c41a846d0ad249543ec803f081a1e142eb81a100521b7436f86cd0bbe04c47408ed71d4e385c07b85270a024c6408b41cbac2613420a8c03f09aa096c0e581510dba1b640eb8471164215a2238c03f0bb2393c23841d7807e054436e81cb0bb2135423884c31779054601f863b09aa072c0a884ff04b6075c2ec85db098a2a742828bbd0846581a27fc3f907ee0fd43af44c5aa5e040c5bc875b0c5a11ac41a81ff0d321ef20a8c1510396096c0eb803f0bba176c26a8d950a72131c5de41518396096c01f85dd0bb2176c26a84c5155e054427f842d098611c41f7926e89ff072c01f84d509fe1b745de44ff89aa177412d85db098a2ac455781cb03ae))) (q (q (ReplayFast.packedGroup 6 0x1ba63ea939e88df035c237417983d605e236ec7a307511b3680c852520451b0624a803508090bd69b986f685d30bd417582e916650bd664a82f5161518a634686288d73136c68446998c664dba349c2f505d22c1a347c1eb05bd19f626d8c7a8c93553c06246478c92191a33cc491256d19ae320952a8cd342348d883232075192623e84892021191e8fa8495200d14162828ba28c53543c14c80ab05bd11be23788348c3f18dca00461b86d2521a30bc13d253252222fdc68d2a5117dea4e84f103d620d4345926e8b874ddc000458ba6022e6465545898b120ad47d0458991f242041608fc689831cbcaeb4429885210e223ac66d0e3d02b605684c108e9161e131930d00ca0b722c1c185076e06e22c0ce930b0252cc6ef8e5a8b033a4c6fb82bb1ce5093e41d82290da603dc46587df049e547a2bec5e727cd15d62ba8ba705e62b422bacad105e214bc5c3456b8dc60c3a2b1c5552aae15420ecd0cb22020e3c88340f3947226fc1b08a9281db03b40ec80f28a930f1c09d881c8a8301fc6dc82711c4514ee0f681fb02ed14de0f883a68a5f1f6cb0845178e520c1c1a745158836502c2ba45058a0a2f4c3eb837d07c1141696f93df018e14145668b77016e08245e88f1d11861fec28a82f101e6500c7e08077178213bc5d745158fb62f449ef8b77159a08242828f1d170602dc46187fb0a222e341b88b971e120d441f0451185ce033c077450589aa2b340bf850517a114363ed83e08a171d74b12450789ce2fb2282c4e7177513fe1b483de89930bd41b092b2898f28d451980268423258c4b0802682cb05941089412898b126424b8ffa85ff03ec17f44c38d1611e20a9c153040511c631286170d4911b62368fd31fb211f47eb446d88da45d4241917288db125462244638cf20c9a20ec493083911261dd83ad19bd10be8bb91850a4e40e20edc1db23750c2e256830a885b13e420b91e688534a048fc4427a86e1fbc9be430587a21f6435987bc84a71c941a54251860a0d1a003c2531046001c416825088471f4c365441d87f6243424a84912049104e43088e706c61f14b0241ad835a3e1c0d78fb8881b30446b085af1abd102e02592d287bb013c324430b88fa4364a9b425b8c6a209c86d41e38f123fa20f0c7c129b9076e8f7852523cd075e07c85290da2140a0cdd2df09e9054613890c4826b16bc1069434823f166c48441198b3a5082089c1e92585021e45888a680bb1b040b1404d841a4bea021c655086100fe021803f09aa0174089804d0396191c2fd85f903ce1f5408f86dd0a7a1c3a026c4d50086044caa881cb007e0174323817f010e1e6c2f081e103b61e642ef85b9026a341460d819b0232088c0264135807e01743238043022616e4209800d010e135409a9263009a1e943d186210dba11dc58f413580ba00fc3238043022616e42098011001a103491584d52aa2072c1f9817f010e1bb43cd85e10bb207840ed879903ce07a40f682230bee465c09a825b02a104d63ad8ebf0b1a1b74a69862d0e461a1c3de4113807e017404385e10bba04d49158d5302261e2412d411380ba00fc09a854309aa1e640ed81e10bba17843cd8087008610340bf8d070dda075a02ec4d5008605fc043803f0dda1e6c2f085dd03c2076c3cc842d0226341c697813500ba075e6c281d70c010176043803f0bc217743c48d5300ba4b2420541d7843e30745ab858f077a040c05c8d52826b1354ade8042822700fc31d84d5008655442168087007e1e6c2f081e103b61e642ef81350c36013408981e90446075c60d91971805075e26a8043039605fc043803f0dda1e6c2f081e103b61e640cd8505232e34ac69a8ced08c62eb20cdc4d50086072c0bf8087007e1bb43cd85e103c2076c3cc85df1a0a35fc5e18463061504d626a80432aa2072c0bf8087007e1e6c2f081e103b61e642ef81350db61b740cd8d05183604642dc846c823335fc6b886ed0b6a118c1de8bc3023235f49ce81d706ae33120cdc03f0db21b7402180870ad2593c5a741518336303a09ac4d50086072c0bf8087007e1bb43cd85e103c2076c3cc85df009a088c10f8113026a2a1454a899512ca28dc2828463150104d626a85df0f32076c0f085e10f3600fc043804302260fe402681e703961d6c31681350b7214140a8853b1aa1072e3e785bb0bf104d626a85df0f32076c0f085e10f3600fc04380430226013411181ed02fe1bb42ec870f0faa17e42bc81350336017434387bd0e4635c46828d7f08c62f0a0cdccfb1ab22ee42318d4e826b010c3ea821f03da021c2f085d90bbe306c39192ac8227013410f822303ce05fc3768113023e16e43878a891ae234146bf8bc308c6306a08fc5890f4617e2089c5bb24cd013693185fb02261e142dc870e8087021c01f85e10bba177c2ed8d811af62a3454783dd0396307c021804d085610a4abe8447023e04d45e3819b032e04ac977419b8bc2176c043803f07ba072c02685df1af6010c2148447183e10acabe811f026a2f1c0a3819b0ad21b64391870f2ac234245468a8f0bba36043ad858d07de4cc477293091aaa124c67083af1d1d066e2ef85db0bc2021c6bd803f07ba072c02680430852111c60f842b2afa047c09a8bc7028e2a3c54685d90dba1574316819b0e1e1d54190817703da4cda0cdc673009904d62f085db1aea) (ReplayFast.packedGroup 6 0x1af451c8a3509b628bc2c780d1042e221c52984a713ba2914010801307ee0fe420d8b3b117a22fc446880f2a7a12f421f879d1462297452892530186401a52ec3f907ee4ee450a858f0b06262c2e08a3d0ce64cec5264a538d7a28e449680d1146a136c10b8a2f0b1e221c4ee8a450bd60fcc1fb83f9016a02e44c593870b823a945288a3d0e921f0420d88bf11b6129434d84a122e2449c27a845301c23d6a252c3f707f212943ba852523fe1b1c8f949dd945e163c49682170d7a28e451a84db01a211644ee869b249e221e4438883111a230ca7984bc93bb1af451c8a3508b228bc2c7892d042e17ac26d83f307ee21e48b884f514a6106c46187fb0176402c4ee8fe094a71f143398a4c945f24b435e8a39146a008400983f7145e030c4488a450b2611649014a2f8d7a28e426d83f7145e29142c9845901764022517c3f707f24ee444894310b0a28544c581f30eae4cd4528828d18912826099855293bb0b1c15e9402932b28d4496802100260fdc9d08b111316030c52280b9176916f62de8890912b0edca4946bd8d7a22524a0ca150e9a24be9dc8a44912b0fd41fb80dd09a5094e4588413125e4f7c4a08253132a22544ee49eb87e60fe44b148959122049c43d81f3131a22524eec43b0c4e006c30a83f300260fd41fc921723b6212c2928093243e19d4387499584a6259439188ba931b0fd41fb86b109a525964a086270c2a0fcc1fc870f12c7485c8ed8525243d24f61fa83f909c7051c2b3425392c625041f9825309c629245138a7b075a0ff48c942538f9a0644129896089c70fcc49e83fd09c61b1c8e7493d943628d449e893292c71f344a080210c461e443ac829d235a487415890f892c30fcc1fc921723b6149c82c494191222504558859914f5250644885a50b2229da49ec7c928f64ad4743492f9162104c4d0892f0b4a264a497c3f323b60ff44c948fb929a10ec00d83f30026245c04788fa9163104c012801b07e6004c1fa875f122e22c44c7892f1336523c047894d026e23ee03a88fb126e3d842938f10926f148c28f8f0a925f22c44c787d900420fcc00983f507ee24bc11185ff09e2264c061899707fa105c7f791bd091a46da497c8b1131e245c3ec80250036004c047894d026e01d447d84f9133a50c40f385fc91f70fcc1fc8f0d1eea14b47ae48b18fb22dd244ac3f307f222541fe88b111f62a2c543859909f2475a47dc3fd07e60fdc20b95d3154922c61f983f507f246f48dc8523208522561f983f507f229dc5368a7309f2105c8244891832650c241bc5b10b322ada413c92d05ce276a3fec2f305ca247a209c413133112ce1f983f7120e29c2209c1cf03262a6c0c88a1f03e60084311875f153e4f7c51e829d1b964cd44f242cfa80620dc16743e387ea0fdc06780d1104d073e0e78a9f07c64b7c51e43e394e250c454d83e31546167c20943e3839e4e4454f4253a62e1d6418d878e839f21ec4b48891039e287cae1931714060f8c51e82530ffa1f2425947fd8eb21ff2259c6ed0e062a84ab188b087c71f4410e8894839f21ec4b48891042623fca188a9b0bba0fd41fb83c503161d440e78a3d07c61f44aa2879f13824964550810f06ca0da419087c502c65644501878f100e202426a87190f5e1fac46784cb09662a0a0e7d4311536073c47cc59314e1073e3e4943115361d440c5838d078a21ec4b48891042623fc0e785dd11f64e0445e88af0fd64eac47c87a70f2224e42fd80cf01a227949928a8291ff0fd41fc813b027a217a47dc75103160f1410985dd07ea0fe43d687af270222f445793ab11f21fac09c813d0ada2a6247cc3f507ee03342698a8308b229c2448d43115362a8c2ca8891154255142098a3c9123224450f943115362a8c2ca887b12d2084c2f888c910ca4f7c51e83b106c6219a448d43115362a8c2ca887b12d2084c4488a3d2a8a2a842f888c1108e22c4478d23126d922c617b830327b6280a44ac31324b12246a188a9b15461654209487b8436049c0e648798042004c0624413954618543118a710d4a0eec34e91b284a7073c311835106c60d541af8aa114062704392830306920e8c12c9516839f50c454d923b03a2073c0878127043a087c4b48a3d153e104c50f88791546165443d835106c60d545508a030606094a43dc3f507f253e42b38a9890f34c5c3ac831b0ff9104e0e7821f153e50c454d83f307ee21e42098aa30b2a3fa48c991a3091229c2209c879039e087c54f821d147a1f2449c81d1024e25a491a943115360fd41fb887b1d0e218c462841315421f2c3c787af09a65954541441390c623143e483f507ee0fe4ac484132caa135454c9619150521ee1fb83f90e060c8455083632b1645b42b8916a90f3073c10e83ad1479217e5018e691531209e541925f13c91ff63e6878e86e70dcc1f047d78e9a4d1c3df86f1115e58b23cfc21d03991e6eae8908c8f3352849204795876230da3c3c7870f021ef23c5cc470bad1e1632086ba8d271a4c64882eb165d1de63ed936a8e4f1c9c577475f8fb24d32026c1850b5a0ecc05f804c8eab0ec4a4946878d0e1a243de46798cf24aec24c8ff68e6f04ec1ae94608e4f317c1768c3e8e3b573c56a4709873257c2347c68f07c91bf61798c5e8ddf0ee457146bb8d7618b434682dc8dd7423415b8fe68ab350bc2ac888b05b5)) (q (ReplayFast.packedGroup 6 0x68401083f300260fdc279892d018628c405c8907094e116452285b92b8e28f210ec3f507ee1ac427884ca840b1bb45ff413f946a0fcc1fb813f1461066e2dd8892827f0ff48e240eb827e08140758589065e08742c786bd003618743fc92df27be265c4d489a1042e13843e0841b118220240cd826312f649ac40d81eb129a26561bd83de9037419caa389a50ce6263a3fcc7d1003618741f293ed03d6565a2c4c0eb027e162430dc3690a1916269ef898286e30dec98141df8682098a075c13f040a1624075412d821e2ffa075c1a10042004c060821d0d7a02dc96f80eb025a2afc0ef89c6825b02dc0d08021002603042c7812d152e26fc0efc3bf05e23ee2096c0b70412185431183f307ee13840ef82f11f7e3eec0968a7f0d4a121c7e341df87ee0fe44e783bf27a622fc40785832a4a26cc9dc89c481d74b7c10e80b70412163c35e8371292e19dc075881b152e259c52b83bf0f8213a403a8fa903be2cea075ca8f141625c430d80d114c6137c03a80eb0ff2202433a816706ba2aea40dc20910360efc0689497016e163c1fb83f909c21f049e98b3b117e203c2c195250cee235c03a88fb92de4ee44ac48d787ee0fe450b93b914bd206ea4b837125be284455f897709c219d456087c506ba55fa2c4c13f0a1a4fb43e883e50d660f440f581ef0b1249ac3de83410c551e9e1048a8f144e25c454f85e101a20f140c2861b1036503230dc3f507f204ec09e84ff941639a455444b794e615241c3ce6913fd0dce22c8a82843b087496f8942867707ac9ee421d8fb60084311821d053a4cd40f583e4843b087448b85eb003618741fb83f9277224fc9ee850d03d649ac1b9833b1026174a1b9c50d06e20e1c49087a712890b5e4908e691275087616b821c86271f142f6421d843a1f6c1ef924906e50b5e10e84fe840b04fc16b87db26da081448b836906262514102861b12260dc448d836507ea0fe4734893b027a4b7c4a187c50d7a24d41fb83df03ce50c449f8597030e45ec8c08e8d096e49a2102c921040a0c4c4a2937f1126245c49f87a7a5be250c3e287db27ba4dac0f5891324d60914a33896c840b2484189894525be250c3ed894927be4f749b58917040a07ac4898b8b24d623041228847244d0dce31183790c56561a189c37d0626006c30e83df03d649ac33a826286271f6c1b942d7827e0b5c1f383128d6f0fdc54b8ab7157e51f453f43e787e60fe4099854c86274dfc47d8891043a006c30e831304c60f9c46b4313843a0f7c01086b703e60874311936d06261e9c918829d05b523ee448821d26fe51b446bc6270c2a1c3c010862307e6004c1fb83f9018a1a94259890714ee29fc53e859b0de2488c80e82bf22a90b5e09f80210026030c16b48b5930639a44cd48838f460f923d7cefd22fa3bd22c4c0210c461ebc3ac829d05b90b5e2c4819b2b5a224c3e8801b0c3a220c16b88130a1a4f7419d8be085af009400d80210c461874ac3829d033e098c99a81eb040207e4961834105ad220e01086230eb20a7444193dc91270fdc1fc9290910f139c26d8a8e8b130fcc1fb89070336264c1f983f7120e26f49b0858905e202dc7dc419b8d7a066c30a862327da1a92441c1eb2669066e35988d70cee066a409c7d12c7a4c5a3cbc7970b4616bc5584797934216544ce44bd897a16d42d78a9e897b26642d389a08977266447d898e827f1acc35e8a39125a0fdc1fc8a35027e28549dc8a4508b221e405d84a787ee401a09fc4a7149224b435e8a39146a136c09f84bb14a2265443c83f307ee1b1c48344bb827e129c524892d0d7a28e451a802100260fdc3a7875f1316030c10480b90b6e0edc5309009101a116442793932862291209fc4a7149224b435e8a39146a0fcc1fa83f707f21294528813f0412083c4c5895d0b7a171caff8a45147a28c422c83fd236e105c2718a40894b24b451a84db00420fcc00983f7132a17242dd85c509e6262c0618a45147a28c405c845907fa3fc209fc58f078a1af451c84db01a217841fa83f707f21d3c252898b017206141db942714c20a344068813109e22bc3f587fb277a04e40758a4527260b6c2c687ad0ada290409f813d13f6257412c95ff136e01dc51844a58e9e163c1e287d90d7a28e426d80d10bc20fd41fc85bd0b8e291451e8459277a062c45a88b9115e2074441889311ea04e425d84bd0f2e129434d929f09e628c42b384171481129e49686bd147228d426d86270c2a0fcc1fa83f707f2085c517858f13ba29149dc8a15094e221c52887c10e9e106c45f880f11b6294c25a8a5d149a29844c585c1147a1c3c3788775090e46fa530c0b90b05297625386bd1472294c25a85eb125a28d426d801b00260fd43398675146213d44db809100ee3d9a529ca2f0b1e24b435e8a39146a136c10b888714a21f0420d88bd07f20fdc4ee8a452772285406885e1162a526c5298a4d14ba290420b86731461297638888ba94a70fd41fc87190e2e27ec7348a40910f0fe41fb89dd148a4ee450a83c50bca28bc2c7892d042e1af451c8a3509b603442f083d10f9a494c3ab85bf13161ef42c68a3d017206140f381f1110e29343e28b3b1f6601bc087811102ee2572443d55b0e4627ec520813f25da17ba253ca2f0b1e24b410b86bd147228d426d80d1094e1e5c25e879d911a22f42f744a7925a) (ReplayFast.packedGroup 6 0x19cc049470b87e6248c3859090931718cc36982ff1086237c6e8495d8e4a0d224a0c2ff107a497412b492f8d622ffc5504923a94200b2440c43d095a1b044408e70915b06441d1484b851200b2416c43b005a006c009809084b700ec12d482587ee44e212dc52504b5208653987ed927a04da3cec3f707f22a6c44994311122161455181e70f4617f425e470b84ea44aa334cabf0b3e2ac22e8c4e7042e43b42f7453787e60fdc49191de89fb0fcc1fb82558c8e4a848e284831fed08f61f983f711590276902809d238a123c7fb4237a03e08dc8e2848d1fed05460108013252d02762438150805b1e7411e8a55013a00b41f983f510721b1c8ee82bd232108f604e83f323220fd41f9823d10721b1c38582bd005908f601080130f3a02741f98931018a02ec7fb4237890a127c803409d813a1e74016893105ce0bcc07589de82a31284803409d805a0fcc1fa8839013a10fc363870b057a466a04ec151013a00e4787802d063a3d1c7a9850d044f0f54094409d82a202741339360813b0fd47b4815107f2027413e85d126be39a435e89c3082e26fa04ec3f71ed60fe47b983f51ed2054411b809d07e620e401683e91e4a08a412b864f10661fb443886c70e1618c4340848710421024368931b057a19a20a8c3f307ea4d5c41c802d0d8e0ae4385409d87ea0fcc41c802d104a4d5c04e843f09f902761f983f5104a4d5c31b81510a6e0cbc016801b0c3a3d0c04e826304ca0a040758f4707aa3d4a04ec3f91ee603ec36b83f71ed60fd47b48227005a188c1f4892d1e4a08f402d88230fbe20b441d80a1013a09541808f331e060b241c694cc904b14dc19785d1104a0a149b0482587ea209421f916122f20cc486048259e863d1c1988f248ba3006c30e827d04c514de197802d0c4e00941f983f507ee0fe418793b90a6e10fc7b98f6b104a4d5c18c8311062e3d4c5ff8f131e8e0f5454d81290ae24b849818d1f0ba2212a412c537087e00b415a8f528a6f0fd41f98839005a14dc27e93568a6f0fd47b483f307f20c64188831717fe076c8bc817b2096056c4b444fd8d8e0ae48f644fb86060d241a387ad0a6d0546017803b1e3500b63ce8f3b07e60fd484e802d20fe05448a88323063e40d4888817b02b6257a0a8c02102a2099c1fa913100ae0fe48a583f322561bb431985251c6229642a58bff02664a3c4c780b71f8500b63ce8f3b07e60fd484e815104ce44ac017913100ae0fe48a582370c6e00b4888828b290a40d4412832f1cd2296c27d91510a4a187a27dc3f3225618dc1fc914b0c3e08f418d84fb09fa208c6f59104904b006c30e89fd04ca03ac1aa8824805b0fcc89586370f3a3cec1fa909d02a2099c898805707f2452c1a8838106d60de41bf802d0c3e29944fe812912be149429387c7042a59320a8c01b0c2a18744dc892f20fe054413c90b32222098c1b79342925f0fcc1fc892f063e0c748a893110aa22962497c6151372006c30e911104e642cc33d935f04c61f4c07587250e8e0d7c18c93b512bd24b6acf82692ca51e7633b879c9247408c24492069177278435e8a6c91471c4438b88bb14e5209e35e89ee9037163c2d585931582224c55947f987e60fdc1fc91c50a4a47ea3fad12b090e44e23cecc7100264b4c01080130d8e0314920477f8f5a1e8c3a342578c9e095a358c3f307f214ce98891df20b6149c90c44c781da17ac35e84f481db085c3e484a50bea230c3fd80ed00de19dc2c484a5098e0bcc1f983f507ee500c41c91352252122452a44c787e60fd441c8a5681db16242638a6d05e602ec07644c781a20bcc07844a7942239a455644a589aa1384273858914d90b3e1e383c913a5055e31386150c4618741fa83f90272055c2b6896a84a7164c447413f85364fba094c0250036008400984c70252294407589db125a033c43c84a70b1e1294524821704a60b3c51c898d0b1213bc0f981eb03f228c42f788c30ff614d42998a3d0b96262c05c813e8a6b0fdc1fc94288a6704a45288a490b1e094c10b85ef1182228c1fe85350a3a22fc44483f507f229142e781c90d62043c3d685330ada13e452046b1825229443e6878d0d3602ecaee45358a3a163c1fb83f90dda1dfc29a858d021e5392167c4a5149224b4129821701d6276c1fb83f9104e02ec28882cf0fea0a3c4468a1527ca24ba252c4a70252294410e84a51471129e43c80eb07e60fdc41393d888371e749f2425389aa13842c48a38827f209c077412982521a7451a4129827e04a426a8589124504a609f8a49146a16ac3e0841b131603ac4ed84a7112229143fc86b1117a22349f28a3909de26344968a31019a07cc0f59235042e094c0e680b502522cec03a895c8ff30fdc2c4947d147116261fa83f70245129e3b3813f0b1215bc2e68a350836262c3588133094d1ac609f95ed1491129e09f8a490b561f0425383f307f222fc46d96270ee9162609f8a49146a16ac25383f707f229149dc8a150b120ed497f4589827e292410b892c827f106c4c585bd148a087c51a85890b8e28f410e8a3908b2180409f458988361d7c4c544a787ee0fe43a7894088371d9cad684a7149208343e08a350b6e06843b3802107e6004c1fb83f9125a030c27389070836174c45f93b9101e298450a44a7946a068401083f300260fdc25380c322e1129e10e8a39146a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21b4476884d06ba28447348aad027a221445e889d17ce033c4a4489d87922adca1881811292033c3f548858f8a084c9c085ad14fd21b63e2821307ea0fdc1fc88c512da566455b84d528621614a0f818103e21eb454b94c50ada04f4556484d8f8a0fd41fc884c8f3f1f1410983f507f20d8c3cf884d8e725484415c719094d1e7e47688ef118a21944b683d917be0ebc5164009801220ac3cf484b87ea0fe44e98e6913cd210e1fa83f90e2e1c6445a482b8dda163c491882b107b1854010862301d60a6c352882f92460932415c219077642340f082b926651e7e1fc810f07e61532004c275001204cc41588910f821bb40108623207a1654559896f042620bc1b180eb025227a43cf819114460a3c14d902c905f0fd41fc94d92c9a20b65528e69140d20ae44887c10dda008431183b5077603ac094829b0f3e064451189590e9a1654109903127020ac4412cb63117d208e981812884eb00843118547124640ac81d83bb055203ac14d902e826b04d4a1a8213129900262f583f707f2002413a831b22ca45642d78797076a4ee44c3479d81d6254a3a1c4d50b121d0a2b8d5ff0ae11d0e49d84e1150d11a609784688deb0f0c1e480eb13d91b5e54786bd13d91b3606880cf117518ae54185c7132d15c61f983f509e6115433b93268a5b04bc1bd83248a47264c2e58a7e88d31c345ff446781d6279a156c943017229ea13fc02500360084009821082cb4b7c09440fb88b2231a019c2f3016e3852003c03305ee248c0108013000e03ec94b832a81f70fcc8c8803323620fe48d4852501f6248c31983f723421e7401086231fce460c13f94f4800f0ab417b86150042188c2338007038e11a414e96170d49001e233810f0066001c17b8923005a01bc010862300260324ae88469053603ac3e383b9064e0d440b88165129911a623482c105523ec2234c9231f3e0abc839437781e641fa156c02100260ddc0648377055a248c010862307e60fdc04e8f7b053603ac1dc899286ef0ab423382f712460fcc1fb81c7013a0ddc7bd446780660bdc491832a86ef0084311829b053a03acb0b83bb14fd0ab61fc80330f3a248c010862307e60fdc8d8908d235246848c891af007603ec29282ad090e23a4873827f90d255ac14e426f81924902126c24d194d03ce0798fb1056e434a079c2a105563f0a02dc1f70f7900ce234800992460fcc004909123220ad489540099246008431183f307ee0fe40049095213e428424280fb0dae15c499085031142227442188850602119c1c6829d20e50026004803300b646b2019c3f9056a00cc28f914a80670ad48a6400980120ad48a6882507f2452c01d863701e5002601d863707ee0fe48d4826f2341001e49183f3000e0024019827f210645dc31b803b06ed09fe1f983f904fe0c842a68743154109fe190809387e60fe413a89610a4614b48ea4033801200b41f983f90a9618ac01986b102e200b4425932680b70fcc1fc91a90a3e4642019c02d10462a841c09326801308b4491802d00420fa41f9861d07ea0fdc1fc84690c561e740049091212a427c84990a501f618cc4c585250dea0cbc46c827f20c6193c465886d0d0a41ca004c46907f2002416082b700661b3431b805b235214948d8405b8c5600b400d80131046016c21d82890125016e1fc879d00b5208e0168171070624ba366c3f3225500261fc84690f3a18ac116802d0042188c1f483f30c3a0fd41fb86cd001246ec8e291d523be03ec31a86f511b220ec17f8301065e0e3413f829d217e43bc327950a801318ac016863700760a2400446cd805a00941f9801307f214743588171026e071c3668ff680130fe43ce862b045a00b4010862307d20fcc30e83f507ee208c8dd91c523aa477c07d86f511b2237c41d82ff06020cbc1c6827f053a42fc00490ee90470fe43ce882d00b7101c43488731076016a3cec6d70da6486202dc62b045a00b4010862307d218741fa83f707f24b1c903921923de03ec17f8301065e0e3413f829d219243f4004c05b01420022315c00712460fcc1fc908322ee46148c4863700761b5c29286f5258e237c415836704ce20b201bc92307e600e401b909088d3248c234907f1246423430a8623057a596c85144698c2a188c23482b50586596c8a744698c2a188c88f82b92cb646ba1bbc3f307ee0fe48bb918522fe461c91e80f284eb0fcc1fb83f9208e1534827905720b215c428f879c84df46b4079c4851c92383a003c923000e03cc135c26b04ea09bc831426ba0fe09ac85940f3800e099c17b8923005a006c30e83f507ee098c9af86bd01d60f4c177835f227244c407984ad228611a4363924081e7259c1bb80f286cf18dcad54007800e20f4491802d07f241fc8a586372b56208c41d82ff065e0cc431590b2800f248c010862307f226dc00380eb06ce0a6c426883b05fe427c15090f6800f26dc41e82f7005a006c00982e5000e20bc14189ae800f248c1fa83f9000e427c4a09092800f18dc01d80072b5520be49183f920c6431c31b82ff105e56aa4dbc32f066226e407582f3136e246a4dcc9230042188c91b829b20c60a8485549b7866200b41ea8283217520f601683f3107a0cbc19890bf0c570a0c315483d87e61c2c1fc91d507ea46ec17b802d05fe20f492e8257217e0a0c016801b002626be4e589af06ee) (ReplayFast.packedGroup 6 0x25341b888c30ff608349c6851107721e7219bc33717fd0dfe137800086e31f144b64153800209640a9870d027a09bc0b08ab084df1c341f983f90b8a152a0a9c0010e1a04f410287170bbe0fd41fb83710f3e03b40a983c30f8e0d8c47581670c2e201c4048845033e1f3c2e2890b0f1e1d243ac88cf04de1fac06684b909a628741d7899684df061c137415381da04f40948153100e059c167c3511a3d054e09487d1079603ac076870d027a177c2ab8259004a006c01083f307f221140a9819f93421bd44a18187094e1faa0a9c5e30b8a089497085530f1e0da43ac82cf033e1b740a9818b281d0dc6000870d027a058610983f307f200b45ff854b00de043c2c7816126f617c213ac0d1019e265c35e897e84df06040c58987262e570c17b93db130509662df8892840b00040f0c5cb07e60fe43868a08828b139c489413589de1622076c207041e245a02fc3f507f21c5c41540099f2e002201bc6270c2a188c30e83f507f21c5c38c896b1cd22552004d0cb20ea0aac7db40018c2a008431183f300260fe4004812f0002248c2a685c70d4a09ba000c009040a0004b2f803700be03b435e813514ae24c43e08ebd256a595209ac37f01da1af41dd893d025e188c09a82f3128a24d4ada83571242096499f83032b0d03b6097965f127a03b43fe813587761f041f983f907b64ccc43088630b1e239c462855316da1bb426a84dd0b122a4c39a8a8681db0eec4ef82e52666163c2ca85af14be22444c7405f801204d4000403780120004b2f8a69127a2ab45608205006e081456087c500120004b2f837f025e252409a83571422017c07684f500de26340f58144826b525c094405f94d22524a3c88c30ff612942f984c713e500061028009127a04bc1f983f900022b0455687c50e2e15342a8858f0dda252410b9339270100de38b8b13129100061028001006e1854010862307e6004c1fb80c50d4a02744de403789fe1f0401b8ab30b2a00b4037894514fa0bc402f40378012086c09a803704322654094413586c204d201bc7c1001204bc30a80210c460fcc00983f7006e228c06286a5013900de1f983f907ce15442c786ed2979000610287c1001224f409781550a3a0fcc1fc81e1133626944bd8371005a15342a8806f0b1e1bb413a8917006e000410b82f100be49f49c0886f1182100c473870b2a410dc64bd89a5127a266c1b8821906c215cc26a84dd0b12265a1b8c779025107861df8205001204bc2d7820d0042188c1f983f707f21544376943503c21d3434d882f053a0a6c9dc80eb156627141b095ce840b2afc10289a1077e268401080131286030405b8fe6840b00242c1813586e204a2004c009026a0f844d08205156213fe2e08890840b04d400483e1134204cc55f8abb12e215bc53d8669040a13fa36bc4d50b12221a2c1c943094e29ec55f86150042188c1f9801307ee1a940628cff0f85156e9ef812889ff2684411874d09fe1efc39c88e511b61a743ba44ff87ea0fe438b871909fd148e4a28a93019e209a25fc5df0bba2a92258c08f005904d6004813507c229ea253c0d1019e1b5a1f0c57102c700b400d8013011d04d60d086150c460fcc1fb86a52c3e0272096c3f707f223ea05ec3d3107900261f983f707f217ac004812d094e068425883e1017a4ee42e98553021e148c5598b0301d6058c09440bd87c212c409684a70b5e1f041069381117e236c40788bd109e068428e84bf02520ef4ae7855b14521d3c2c1947f26a204d493f80bd295912fe2d787c1041a4e0445f88db101e230442384bf1452143436ec3d301d6275c1b4837913ee26cc1239226897f0edc2c188950d3648e21f0c4b1025a129c2d787c1041a4e0445e884f00120fdc1fc84bf0f2e03ac4f08a77277251dc50d43df86060ca20b1c5af0f8208349c088bf101e230440483f507f2213451183df02c653e409d882c87bf0084311835107be0f8414d81e70db921361db934e8f2f573c1b18a7c897f06842f583f307f215bc291810f097d15b61fa83f9140239a454342d787ea0fe416b45238b5e1f041069381117e203c1df8c96896304b42538009004a006c0108013042216bc3e0820d270222fc40781a10bd60fcc1fb83f91226298405c8959277225bc2e981872c6e154a253c0090962129c4a644b1801212c44d28133125d12c6109812d0f8200242f585db07e60fd41fb83f90a46201c40488a5118256649c084d50b1e154c09988430f2e4ee4a188585283e261c0f887ad132e526c2b684b12912266a291c12d00120fd41fc85231cd22134253899b027a1e7ca30484d86c604a41a8850c8a47148c1a8835d10924c0c4c1452384261f041f983f507f2148c2a9858f27022304473879f0e6e059c09c813d140a15b4388873a8a47043c09981630276260a253c13317fd04b64bb8ac10a46002409682130f8a163c9c088c11012129c0b0879f80de00b2291c009124d129e1fa83f9027a04ec25340098dda00244bb8ac104261f143cf852311222adc42693810b2629fa426c8c111ce2134411c35106c6208a291c1a10f8a084c37686150c460fcc1fb858f0a464e0446088e70d4a213404e835106c607141ef81288f3f002456087c512ee084c37689a90f3e163c9c088c111ce21341b18365025214bc4e7479f8f8a084c2ed83f507f21e7c07589f30792)) (q (ReplayFast.packedGroup 6 0xe3401086230026248c1d6829d018a460a0abc3f307ee0fe48e391fd0a4e4142069c1e101261f3c000802100260fd41fb93a101a61f742ff812903d6088c06184cd02ae060c4cc8997122e166422c84db23ed060e3ee80010b42060c49c8a830172136c809418382520ebc2d081390c4e1854311861d05ae04644b5803712cd04663e3811882af04e43e38001004a006c010801314e2264c108859d075e04661b1818281a7024c9d081e1031604e42c782590232264c10e8a6d02ae278435580d302ca062c3a885dd078a009400d802100260fd41fc87c704160ebc1668a731cd224f44ff92e30421055e9d0899301d61f1c1d780331265046609c815701d61f1c35e83d104b2163c04993a103c2178c000862700420fcc00983f70d66030c8b894d30f0e04644cb891709b603449f84119871a0084311829d027203ac3e383d30d7a189c30e820b075e0b5c08c873110c62b241a8836128363a1c48d41578b1e024c9d081e102ae25fc10e89e3277a22e440b92df27aa04a20abc58f01264e840f083c50272055c421821d132e1aacb1587c702c9055e12c858f012607840c585dd078a04e496f81290f8e082c1d7821d05ae0b3454393bd0d56223c06988b92c56135c40e881710ca1c4452d81b7159257fc0ab42cd8f8e062c3a885dd078a1c5c48488b910b6219442b88d1248a0b341cf42d782520ebc10581390f8e062c1fa83f91cd224f442483d910c6205442d81b7277a04444b342598b1e024c9d081e1000229c44cc821d15064ef445c881704b2279444784db127109669ea80ea82cf04e400083f507f2059a045cff30116403a129c7170e320e1c5394119875e1d441f983f9102a216c9a88119021e14a482041e180022a6c049838d0042188c1f98013053a0784279893f018a297c53b80bb07fa3eb414789e91f76078e17980ea83c3087454583f307ea0fdc9d0899d076629dcb0f85b3017e45c40f1900107e60fe47ee85251fc9024e09c8093156229dc3e2893f09ce085c19b85f513d2232407588651d0d024e0f0813900021f1412980eb02520964928802100260314049936105ad024e000802500264f7ca4b85cf026e024a16bd35f00420e34311829f07ea0fe416b89e114e626f41478e6906fe27fa16bd35f00420e34311829f05ae279c425891f135a139c833893d12a50b5e147833712360b5c1bfc24721520d6e8f28f90866f139c10b8b730176230c3fd851084b329c4026937f1331094e000826f26b622f44578253277a096435e87fd075a4cca129c00104de04e41fa83f914e249445398e6904a627fa137c59111f1096609c8001150649442b6825386ae0eb4ac541e18002078453d825309aa04e43e38943094e4fc2129c1390f8e000454f85990b122a3c9de88b910ca3a1c4a141e194f62a7c2cc80eb13da07842c48a8f111e1b5c4a141e181d627b4010838d0c460a7c53d859907e6004c26a888f151e13bc4a18a6307fa031405d8c9a833f13e4aea41678e2e1c6442f416189b2094a0a9c3f507f21c5c38c882c8273251409c8abb14fa139c0008aa10b4a085c2f788c30ff602ec28889ef0d7a03ac54982f3280505161fb83f90b1a3acc2c2413994fa0874549800115420fcc1fb813909e629941fe81450b7a572c559414580022a8409c84f314ca0ff44a2802107e6004c4d280c32be904e609c821d1526251426d802107e6004c1fb91c108b22acc2de89a5018602e47f9413980022a841fe857114c9022e2929016806f0fdc1fc94948003000401b8139006e29f401b8945028a2a4c270808b01d627bc1ed8973041e000412c8ab31036106a0a2c037128a022c07589ef019e0f6c4b9858914fa13bc40d8a6500ea03c605d85d08117022c01b800101e204e61378aba81e300dc09c8523152603c426a8588827300dc4a280d106fe2aec27080f187860f4c01b83db12e6000412c8ab307ea0fe43e4958d109239a40f08aab173a2692045c03700020ee40f089a4806f054c1bf8167006e24f409c802d0e8624ec037808b042e2dcc4e188c311920bc43fd886501e213240678466827300040f08037127a054c1bf816714b604e449d800104b22a943e2899b030e165c3868336827313a449d40378272051426a837f02ce009400d80210026129448988c3042e1fec01b84ef005a259c108806f033d00de000837f02ce0fd41fc84691cd2244c01b895512be05844a78b1327da21220b0c35b162505161fa83f908d239a41bf8167000209641fb96190272051425c413988d20fd41fc856702720dfc0b380010e1a058225cc7c5004a006c010801312de25544b382110b2617b446088bd11ce2234ae693e50f391296acc8b73122511a61bf816702a6000412c8aa507ee00b4252858914e62a1c26c8468894b188c30e86150c4e25ac10984d52b32230c3fd816309aa01bc277893b150e29cc0cfc0bb2761059e0a98001155224f44b883f507f239a4505835d027609645588943041e067c403879f02cd067e4a184a70bba1bd442287eb033e554c0c582f72c2e289a234c45923e90f9e1f983f7120e29ea1f0d5610251054e0a983db88d20002102c3b92bd5054e000820502a60dfc1ed8970828b009400d80210026051410843db929a009400d80210026244c1f083db09ce08421f0c0250036008400980b904210f6e489825912de) (ReplayFast.packedGroup 6 0x481c22c821d0ad904661f483f307ea0fdc90591e323e2116422e83ff07fa207c1f6408780be001c2d886270c2a0004026870f13d60fd41fc8e69000e04e402f86270c2a0004026870f0b9a12fc2d887bf0e9e0f1410e808715162a9408c88cd0d5627a407583b1127e136c09241198de21efc47188f527864f8c1a892e10251021e2d886f10f7e0f140438a87277a58ac35588af13ce23d49f180ea810f16c43a783f307ee0fe427c811f23b24804457848711ea1dd202fc139000e189c30a8001009a1c3c1fa83f9010e04642de8a7114ee1bc402f8e69037a29ca02fc00114e2001c0438119027216f453b89ff0e32017c539893d0b361efc13f835d2c46239446d93e30ab504660498992810f04640498139000e268400089990de212f43df874f010e0ed461b877703aa491a043c0930272001c4d080011332021c075828f12fd046653d81191122001c313861500020134387838d027200843118a7114ee09bc378808701d60a7c4f0828f21fd04661fb83f9000201342e68ea50f4604e40038a7114f6021c094943b000e04e40008a710de229ec012801b0042004c1718210810f1d3c10c879480bf067c043811e800f013453f804d07ea0fe40038e69155a024c4d4813900022a8c081805f156e494448484f9157e22cc45494730479034e0e386b080bf01340008aa3012626a408183f507f2001c7348aad0bbe034c09c805f078a0fdc2de8ea502322afc3d68a970f8a13642f688c1117a232447388cd10ca1aac4f980eb030625dcac189cf099225220c1c2190f8a0d8c9fc41038b1e224441b4007812601344d480011546040c55f85bd14fe20dc02680931352040c55f85bd156e04e40008aa31422087454b8a7f00be4ef445988a9108e067c556893d12ee4f6c00388b08207013404989a900022a8c2f581030b9a2592081c1390f8a176c081804d012626a4069805f078a224408c858f152e29fc26c85ed117a233435589f3075a03aa081c04d1422024c4d480d30272017c1e281030b7a224455f858f0bb61f1453f8119152e13642f688bd1192233443286ab030627ca08cc04d012626a453f81390b7a2afc35e89f3066e2522081c04d1422024c4d48001154604e455b8103157e04642cc8a7e82332adc08c87c701d608744f98a7f152e223c26d8948823304644f9818b0d56087454b418b83161774069805f078a241442b93c682331af40758a9706ae046442e83d9042a252208cc8af277a29fa081c04d156e062c50880931352034c09c8001154616449288aad020622f4464884f073e0464432818381d60d5c4334119851e27ca081c5f1042624f44bb40d387ee0fe43a487511d4a2ada049c1a10c4e1854000804d0e1e04e401283f300260fe410480930baa040c1db80d314ee29c466c87d71041034e08183b70e9e01340d080010126175410486270c2a1c3c09c80210026046454d80d3017302e406183f7201208741b940b9817224e2069c103076e04e43df874f030a000454f820d15ae3ea434d80b501a504663df83f307ee0fe4378920b2436478c3bb84890a4e06ec47e4103809a068400080930baa0824313861500021c3c4f58aa281270134081874f14fe013441e818301260fdc1fc81030e9216340f381e10002013455182090272046411ec977127a2ab41f983f5043a57fc54b95f914d1082610485b70b662a8a104ca7f0b6a29c2081c1030127068401080130f460324049410384b250c40d086270c2a0004026870f0272008400980c30206082449c89490de214da104c0b912463f0cae8823c8207163c0c28001009a04e453f8a7112661efc1db86f1041202dc08142598306079c2fe802100260684061857f0125060e0d0804d000200841f9801307ee175c0a294310e921e8c0f381e1030656b40648906841754d48d29195090a46ca0f0c3af07ca04a20c1c139000229ec53f8a71041a30da069c001009a06842eb813907e60fdc1f384b3120e083453f83b7186d024e1c6801b00260fe449183b328ca460a026c0931126163c29a818107f2494c0cd83c5027201344d08993122e1f1410b938109ce232413a80d30bb60fd41fc94430a9222d2069c04d07f2024c92989170336268410b81390f8a224c2c79381119221944a687c5041501360108093002614d40f9818103360f1409c80250036034c0268a7b12661f141068c4b0d9a2324432818303c20844105d5611d0e04a20f0c5db07ea0fe4a2184b683070fd41fb84d509c21334536404d8126224c2c7853503e6066c1c681390002060c02687c5131a0782026c0930a6a079c02692dd025107864a180b90f4d060e09c81830f8e0f820c1d561025201361d780931126163c29a8181033600cc026894281a7024c449858f0a6a07cc0f8818103360f1409c8001153e29c449c83e30f8a083428384e7017249a459d83af1f6623fc0378129021e516c4b44093812607840698183041600042798a7107ea0fe452a8163127a10b4539420b8306024c0dbc21d14d9060e0c181e101a6024c96f80210026068406184f3043a168400083f307f204a41d781b705ae082c49a8a57150e02e41fe84f91fe9082e2d093bd1172205c9ea41b78b42062c54193af1271060e0f080010306163c2cc8412824b0344092418381a613540f08093030603ac094937f12fe223c10e89968307))) (q (q (ReplayFast.packedGroup 6 0xa6c35986cb29a61ac2064c4d509f9024e51384d91439021e01b804d0066000431383f307ee0fe40438093092a032467f900529a6149480640c9809a13549d0961e81270fdc1f991c5010f013426a93a1033600dc2c480330002189c01283f300260fd41fb83f908fa120c07d8cff1fde3fd4a6984ad1ffa2a2c29484f91f161fb45434037810e013426a802107e6004c1fb92f9006e4e84061900908fa3fe201bc04d09aa1624443803709b224d201bc04d09aa162444980870066001c00080250026289c5588a8f023200dc0ab80f115520c6c49e9617026d021e019858f0b4a166406488931561013601980010126013404980870066001c09c80010c4e18541f983f707f203ac38780f10b9a175c9dc8a2d0de2034c90091cb25ca149c0e3905481d700cc04380eb01e20fcc1fb83f90206470c8e58529208a05447f8918d07e60fdc15d912682070fdc1fc8103240214c48268151200a44dc15d919e82070fdc292852720aa0544806913f0576469a078c3f307ee0fe48e391fd0a4a482a075c08700660fdc07581570646425c8d182b5227503ae04383f307ee1e2407591c9231a0fcc1fb82bd224d03ae3c4808707ee0fe407591ff07ee0fe404384a110f24012075c0330f12021c1fb852701d6414c25088791f1903ae3c4808707ee0c8c07591a521320b040a8900a81d7021c1fb84a102a23e6c1618fe08127021c1fb91f507e60fdc04991c509e600cc1fe800711ae006c00984f914b624f425840bd8002189c30a870f0ff2022e1fb9206810f008400980bd010e066c2de80c301d5021e05e821d006604e400086270c2a0fcc043870f01161bc4ad6959a81d7185431186a501d5022e55b8459152d021e05e80330002189c04585c901f603ac07894d308b2021c4ce40fb8b92587a078c21d0b92265c01980010c4e03aca698087817e1b1c04340eb87e60fdc04e408b8042004c3af80c30115032601980010b1e16cc45840bd8066000405e804d8b1e0134449805e817b00cc003813907ee0fe406493b9144e1f142f688bf1186203c3fd80bd01e2494c29a8a1d130e060410680eb091250340dc8fb312b2149c298893d144224a4ab088ab044e500a075c3f907ee4ee40039253130e083429a81810eae04e43e285ed117e222440783f907ee4ee44c3801b07e6004ca32961f017e3eb425582b1037102f609c800707f20fdc06493b90066000431386150e1e28b437880bc819303242c484ef0d7a03ac01980070002008431180fb144e298c1fe811f020604fc2e741038b1213bc531802107e6004c08189a101860ab4ae2411f806604e400086270c2a0fcc38785cd0d5e2afa07dc0c900660004313861501f61c3c2e689ea81f71af400080210c460fcc00983f701e20a6c06293ef0b9e08da078c98d019a001c0788928819303ac0038001023203ec50e8a8b0192173c10d81910042004c09380c50391032609c87c500660004313861507e6047c3878a970de21d3406491e2823f001c50e9561025208144cb8103832221ea07dc459127e116409c87c50bda230c3fd8337017627a40f1940281e300b403780f081d7001c08180eb12ce116409640eb8272040c08c87c50bda2304473803301f603ac22c95a10ad903ae09c803307ea0fe45038e69154a060c07589e9066e24fa08ccab108b22a3a081c13502c503ee09c879f031902e61fb83f9240211f4908409387f20fdc8fd408b87e60fdc11b408787e60fe4045405f841216c408189a8809b16942cc8ab0806704e402f87c700020fe41fb8007143e4ee454d804d1332061c2d083b9006624e2026c00100be01345518007143e06440e7858f0b922a7c04382f31271021e0008007143e04e4a8483572b86280a02fc001027203ac09489e512720cdc96f8a9e809b0004026805f1332087c04393dd0251021e000804d043a2a0c49c84db01a21f0a02fc04d0002001c50f876707f20fdc9dc8a9b0b3e008400981a10baa02e2026c001000e287c09c87bf0ece1a741fc83f727722a6c2cf874d0bba059c1fa8a9f0b9a01341b888bd117e22bc46d80fb28822a0c1de86bd025227941e488cd0d4e0cec269404d8002104a003c00700be1a7402f8007010e0004049811902721efc02686150042188c1f9801307ee047c35280c5120d047e4cc85bd1536167c3a7811f275622bc47a875502c9047e4cc85bd1536116410e862a8233021c00080931332017c09c80070f7e013400d861d07ee2a7c2d5811f0d3a0464075812913ca104c2e681450f4656b492c943b06d20de44b48a0304ca27041238f6528d1047e02680010126001c09c87bf00be021c54f85ab0d3a2a7c4cc838d0c4e0094010862307e604640758129053e104c2e681450f4656b492c919521e20da41c7830f22bd04663aa92f326b5034e1fb95ad241903262d5847d090e2094af640bd823227aa043c08700be001c2d881390de2024c31386150002013438780bd01a627aa05ec5b10f7e210c4c180bd02520d5c24093e2810f017c00385b10c4e1854000804d0e1e27ac043805f000e04e437886270c2a0004026870f0042004c08f85bd019214da08fc05f000e04e437886270c2a0004026870f0233175c069c0d30a6d021e1fa83f91cd20cbc02f80070b6204e437886270c2a0004026870f010e1c5c389871502a6244408c85cd07ee) (ReplayFast.packedGroup 6 0xb942388ca6817b08cc117802d010e0a3c83482b90d36329a05bc0b7046a08cc1d18191161902de045802d805a01f411a823307760efc05e88ad131100b64a3808700fa293c1728233005a4fac515402d80fa293c10a8087019e0b941e48235003e08c41198011005a0e8c0688191156a060450780c1134e17741dc80b71f4a3f2419883351c4e0f5a078c7d92b2903b6043822f046208cc83b906905964182075c7d92555034e11a82310466429c1c790ac81a308d41188233074a0e8c3d695be80fb14bc06980eb0fb6021c00c801101da008c068808d01e201f407d8111048e040c4e64111941e0ed44fa40fb845e08c41198f1505523c7a078c22f003e08cc00880c102221ebc1da811281db021c11a822f003e08c41198011115a0e941d180c10f5a07c41ad834f01da27341238a0e81db021c08183bf048e2602075c235046603b44a380eb077e0ed407d40eb81d62462076d2df01e2021c076802313920cdc4dd40ed8fb601cc075811901da25d2075c7db010e55640754119877e0ed408c80ed1295046611a8233115a50ec4ab4113930a02dc4924111928e08bc00f8233002203044d380b70f5d040e11a8233077e0ed44d888ad12f103ee49288ad122903c655e80d3046a08cc1df83b5144a22b44cf40ed87120342075c019045e08c4008936b20ee42c4046826d1e71034e00f801127be03040454023aa8a008a068c235045e0decab0852d08c5008e11a822f06fa0e2419283270e0e008a064c1270649030e1d683b9130902f652783b51425021e04380b9846208cc9534087810e023eadb808b845e08cc045808f01273e641529068811f0a8415b8faa811708bc119944c810f022c4ec83ad0776275404389f08117022c29789aa8117099c3bc89510126006411780110116023c48e408b812608c4119808b215209a4866408b847208ec487808b13aa024c05c89d105260a4415080bd01860bec17c87e8818708d488140bd812608c485840b986d208d41188349068e1e940894093811627541da83b313e24dfc4be408f811a01cc78c408b846a08cc1d181e711060e92016c19d0059021e11a8233268901f61b4925880bf1b4c21f864f0c6600bc1f5805504520cc412b88331062497443e87f310e220fc30693d129a201f4202951f05fa1aa422d84db01a205740ac8189112d017632b8283263d013601c8633295d00fe01f9349227611f4896403fa26a45142429128806f00043ae87612b7100ce0d69036805b08d41198763075500967df9127094244f2010c15b1e75006e79190b9087e42da009c633080d001e3e48c8e8003001c33a8000800f006c0098007012200b2003c673000304e4010800106c60172000c0250066264c019800114e2001c01f961705ee008401b8139009a001c01f8759006658cc4ff404d84261f1438c813b1015001e019800714350096019800714360094000802102aa004c0d08137006e013401983f707f24ee453885cf1911017601f82cf025100de026805e80430134019800702720004012801b0042004c1fb83f9143629ec0648211277209bc49e8a73006e24cc10b85f1118201744c985cf018602dc80d405d8066001c50d8191007e04e438b8001019229c4454819f2b8627fa026c033004a006c0108013010e24f4108857107ea0fe40438e69007e00cc09c8001009a172453880c913fe24cc07689930bba0f1c09d835d0d9a044402e404d80662954043893d0036004c047804d007e00cc0038001004a0fcc50d8a711266022c03a8137012624dc0888f108127009400981370975022e3ac87cf0b92585c10f81910f1e0c6c0e64087809a00de0198001006e29c2026c03f0066001c0108013143601344c980c5260d013601989330042004c1fc81a1018602dc80c403f806629fc064804d010e04e437887bf007e1784313861500021c3c01983f507f21d34abb808b01723ba447a84b504a62332026c04d010e166c064404d81260134313861500021c3c04381390de23ba4045803f017212d43df85e100660fd41fc877711ea233438b8719070e00cc53940b987e60fd41fc81da8127189c30a80010e1e021c09c86f10171017e0198a7a809b1d34064403f810e04e402f8093006629ec043803f02721f1402685a7017a0c4c45f88db2aee032205ec0bd019300cc00383f707f2286c9dc8a76817b04e401f80870b4e0c4c45f88db0f8a189c30a80010e1e1d343bb80b992460b0c8524093806606da01bc0372465021e019800114e100fe0198001007e29c202fc6f1009b00cc53f403f806e02f401f84d50c4e1854000870f006604e41fa83f707f229fc53b87bf0de21d3402684f914e639a4b0c893d13fe29b413f83c70e320d742579564809b0fe490c40378066001c1fb83f92772286a019c0070272000431380250c2a0fcc00983f507ee0fe4019804d09aa162401b870f010e017c2b793b90b7a28b450e86f109ae474c46b847d017257fc293813720a9017e019804d0c4e185400080370e1e017c04380930fb213549cf85d48127135401083f300260fdc97c80f1282e11f40618ff8810f0004019803700be189c30a870f009a13542c4800702720fcc1fb83f901264ee42e686b701e21bc423e91e2806f013426a85890066001c00086270042188c1fb83f90f9a00dc04380932772173c9f780c9038e)) (q (ReplayFast.packedGroup 6 0x375c70c8ed9041200ac121843b04a63aa4293805706622e5a129c1832655090e0bb8209003e3b8c98e8ed91c3207bc0fe8175030608dc02782431d52149c5d741839bae05dc10081fd03de07dc390801f1dc64c7476c801f1dc6150c132854704a605dc28e818300aa09cc70c820901f21fc20c1c177003e3b8c2a3854304a6099412b851d00af0fc42f285e91c320824a8180f918a2015c08a86070c0a180c31887ff1dce1f8444d87df29c2107c0c184611d9105de142817684df142c06f4177a35618fc96581ef063a07dc0e4826f06220c7c31f87a907ca007c77187b103fa1ea42f185e703de1ed42f285e902ee0e2c1a784392b02115436388d284df0c4418f831d06fa0dbc8d5826504ea439413742758f7208049a982df15c909be1378eed0da63a0a137c2530e663aa49638eec84cb10ec11b824384863aea12cd4f11ca5095e00f8ee30a863aa2129c253007200bc6db42539c1a00ac6e4425184e23762123c3d51d2d082610081fd03de07dc10442439bae10fc754423d9bae1104769423ba5aa3ad211cd54f004d08de2f385e90085089e01c85c2844b00e4a7f421d84d239ba109c6d10da6084c71942198bce179473e92d51d8908562f385e51d0a4b5476e4213a9e23892108d287007239b2104c7211bae056c70c41e187aa39da0e7ce7d1cfe12b473d41cd9bf638e415b8e76803f163c3d887a9039e1e3c38681cd003d073e2c781ef03ee0784a7681ce839b163c0f781f704120732107c87f0889083601e8dbd0121081600a8090839f073c2f185e5040a359c6b7859b1abd08262c787b10f5217942f481330f2238aca7093671d523b6476f8ec8840b08142d385911ad508166b085951ab9078e3d481ef258507860e785e30bca076c6b78d670b4630520edc1d9182e165460941d98b2e16bc6b541d58bca17a4a8e401f839e179400f81d50b5232620eacc130b2230420e7c1d50bd217940e784731d9107562f485e5039e11cc23f848d091612140ec81db0d8e0754aaa8eae83b71ee43d486cb1d42178c2f4951509ea37c20ecc5e90bca073c23981db090a122c0ec844f1d5d076e36381e0839f076c0e781e188fe3b4a0e7c1cf0d163b220edc6c7039f073c0ea81d910ee076c76784851d5d076e24e848b1d3d07660ec849709163b020eccecf08fe3b520eac1d51c02123476741d58946122c6f741cf8bca17a49648ee7094637ea00fc5e30bca007c6138c150b3230c200fc5e30bca540400f8d5e837b06dc3a341bb801a0054057808d02e64a8a0dbc7050df6037a0d6c2852355067e07c85270a01067631b803b0a4a0bd20cdc6330a5612743b6928b11d1040e29f936681df085c077406b80d654fa058c0b10d2e0a6a00cd6330606040c00c4197843632e40e4418d86821cc20c5c0db004d06261798aec830f0124062418381f2140a0c0c657046218ec3a0927b2b0a1a5406f41698cb251aa000c0010d75059e000878482cb0004a194163800211d20aec0010eb5056600095f682af00040cb41538002518a0a8c00127ed05260009408828b0004a0a414380021c7a0a0c0011d1504fe000866e827b0004adc4139800205a209bc00105a104d6000952e8237000408d412d80024932041c001010504a60009364824b00049a0411f8002489208cc00111e5044e00092d68223000412141038002050a07dc001028103b60009254804f000401340df800218b2069c0d305424f2a069d071054a3e72068c2b91dcd032646a927d25d100d61f586c1006a4e1202dc1f500b5008e1068022818718c444040b789aa1072047d22f164d022e6dd8540810f178c182407d82920942039c6b508dd013e027841080b30004164808726c500b62ee805880471f0456b401f8b66408200cc7ad069d004604780b7075a0044061808b016e021c4da8019148e01f452583371465006601687cd0046021c00f8625274213c451984d508ee28dc9c38a43111e16649558a3a8023030c04580b7010e0bac069801101a227e2008c0df046a08c4260836d01a6022c51f85df0192099c04380c3019e02dc1e480190022256c046820f00e604f440c823504660e4c1c88f2881bf022c06980c90186021c17580b7046a08cc0ec40c9804608d4117835101be03244ad40df86a208d4118835906ca27e44ae8a4a81a70eb405b40d1848e034a061c08b016e0eb449540b7846a08cc0169345124a022c509808705da08bc50c95b701763e9c1548f94811700b49bf802280fb00b411a822f0e060e041934023811608d4119802d268a02dc01180c31311008e05b8915046a08cc0169345130a008c043823107964b84112839d2ac20de40688981129601f44bc40d1805a008c3e785e3010e0b2400c801f04660044048808d265a13b40b685bb01be422c10140b7816e022a05ec7cf27ad02de1d98235046600b49a280b70186284a05bd2df004501f6123807300fa0e3c790407d810e08c4119824700e63c7a011c07d004608bc00f801101160aa415780c11f29022e586808a80fb008c15182a101d9008e0118235046600b49a28087003e0044060892502260b9c7d34023810e007c00880c100fa02dc4c4899f122a008c4d18337132102de1d9808a80fb08d4119802d268a021c17280c3219900b6043807d051e00b41198471017a43a203ec0b700fa021c11782331426) (ReplayFast.packedGroup 6 0x60c01d803d0f72187ca378869107600d475a80571c8608c4030805d03aa0cbc17f804d1cf5015e2f480032afa087201ad4fd006a3b22026c101047100d60118183007651bc43488750fc2007c771802d038e000c01e81e108fa12b4a8991eb006a025c71f4035805a000c3dc820103aa0b74001801f1dc6071c9e0402d800a3862011c0050306000c01186310c6600b470281e31c3900b6001801f1dc6071c0168287265e3bc2016c01f1dc638eca7d8e3c804707840c180030bd255f4011843d0069008e2f480032afa53f401e800503c2060c3dc802300ba0754197802d046e38b47178e0502ea10042568869107621d417f91eb1c4a388408080a702a500b600182832599008e2f480032afa00b40118035841238b2016c2091c3d008ea7e8003294207840c182371c5e100494a9512800b060c011852703ee001412180f9044a53f474b81ab1bf500160028eed004603e40c1852703ee00e40f08003003e3b8c0168493092a11f47678def03c653ec11b81a10fce51ba016cec90306008c293803903ee100c434883b0fc218ec2f480032afa07841008ebb2a263934118805d0cae07541978e7705fe3a0c36f83190002034471c4023847a00160f08183005a0014249847d0486008c10c402d830618cc0fb80390a62101c43788d510e62014376810e800b00140c1863303ee00e4298840710d6226443485e9000655f40f781e109aa179401a8023042a53840e78e6105e213aa011c1830c6607dc01c8531080e21bc46a8873100a21a441d81ef000601bc2f185e70bca1b4c34c80f7009a547c45b830116521bdc1e38de7040e1efc01692770046366a01ac8750fc217a4001957d03ee07842f385e5046a0bdc96a82151d6a538431c82190192544c1238e470d1a017432b830701bd00160c1863303ee00e4298840710d221d42f480032afa179c2f2803501860014115868300ae0324a7e8de08193078426a85e70bca08648f581cf095a08ea02bc1830c6607dc01c8531080e21bc46a8869107607bc1f586d30d3203dca8f8b290dee232c3df824b16f5001601a81830c6607dc01c8531080e21bc46a8873100a21a441d801f000a1b4c34c80f7116e0c0437b8207288d001606181830c6607dc01c8531080e21bc46a886910ea1f842f480032afa0784123847b04321a0402b86f70c123aec2568465000a107a02bc0570187060c31981f7007214c4203886f11aa21cc4028869113607bc001806f01f21b4494190db1ef203240cf8b29040e1dac93b4035858a0acc061803504261dac0d380568427060c31981f7007214c4203886f11aa000c37b94a10425015e3b78056806b08a40c1863303ee00e4298840710de2354439880510d220ec0f781e10bb21b4c34c80f72a3e22dc19a83010dee081c1e3824903464f3c01a8eb710a9069e0c1863303ee00e4298840710e62014434889b10de07bc001806f01f21b449418f79033e2ca406481a724ed030e15980c283fb182c37b40c3830618cc0fb80390a62101c43788d510e62014434883b0dda17a4001957d03c2043c75d80c303fa01741979567043211ec123c2591cb1090e0c181e1092a124ca7194fd1c0108f600f8ee31dda4c7476c423783c2060c23e84930bca17a471d94e11c5d0826a50800283df000ca5081ee83fb391423d8e3e83df07bc71c41f78306078400185e70bd207da0f7c1e10306000c2f385e903de07de21d843d29be3aea0f7c18306ce20a443886370072078496c86c119ee07bc700847d29fa3b3a0f7c5e90bca007c77194e10306078430f8cf70a3a14c423e94e71da1078e143932e839b000ca5081cc83c3000ca8384531da5043e0c185310072043c1fd801f1dc6178c2f284f72506436c2a8951083ab018414193a4833b51546ab8b5109c235b20c1cea90c7a000a0bbc6d10339000e0f081d503063aa476981771bae000c71c81ef1bf6078c764847b29c63dea0f1c0e303c6007c77185e929822d2c77684ad0c6a4194a8141ef83c207540c18ea9000607bc71c41e383c637ec0f7c0492ae23a5c1548e5e83c717942f4849b09063b9ca708ec883073b4c0bb8dd7000638e41fd863708aa1054a81826d20ca33dc07181831bf507560f081771bae000c71c81e30d8e39dc7738277058a33dc6fd848703a9078e2278ea883c354142f185e9011e3b4a0c1c5e50bd211f4a8e4177887608dca82823d1d7505d600f8ee31c66543470240579d2253c473c400382ee060c00181e100ae05dc3d487b50e8e078c0ba820883c705dc6eb800303c21ea40f792c31cee09ec1238b7c82eb07f43d481ef0f6a0c5ca8d400382ee1ed40fe827d069a078c0ba851d00ae007c77187b103ee090c77682091cee3934a868133062e151476c83a71d063a5c75482650da20cc41ea8633000632b46f38bee8487078c0f0827d04021ee416f81b31ced078e0bb81e283c305dc0fe81ef02f905d602b817703fa07bc121825302ea08242f38eed1c3217941948e9725aa3b6429481e10a09094e129824302ee007c77181fd0f52179c0f787b50bca543418b834b258605f447b8ed91d063a5c13e8e4d1cee0cc41ea8cb5196613e465b425380ae05dc3d487b50e8d090e0bb8183840207f40f781f70e41015e0bb820103fa07bc0fb87210306007c771931d02ee07f40f787b506460c640ba834b1d06)))) (q (q (q (ReplayFast.packedGroup 6 0xca41ef8345260a0a7434a802d0d9247420efc2bd05760f5415b8f0704f62df2017c63f002205041648729000100a60d0804904fa195c31f80cb001609840258029001a4d4c19792cb23565284122807f063e0c440ef82c9005e0b3415f903f232a46d40f1915a859300440a086c700ae4cd4096950e82cf012431f827d2596059c91f86570196002c130804b001a46ac9a994a10ce60b2411d82cf06320b44277817b013b2efc445809c85a350e494f87a5276a2b0c98291d0859f19cc16a824500fe0ca41818345260a0a7434a802d0d9245c40bd8bbe8593012413e81670c7e032c025802926a60cbc96591ab08760c7c18882c5053e0b3415f903f232a46d4164915a859b3e247ee8fed1f920b26ab3853120ba004a162c0110f9a04fc3c64167809209f432b863f0196002c130804b23564d4ca50824500fe004435f86c70d8a09d416283292512060c0b392cf08a90b16024863f04fa1b14065800b048a01fc0ef805703aa0464352402f857a0aec7838ffb20523e3c0178fce85731e8c1d342b7857a0aec7c7815b1e0d0ab607280e11e9d050600881f303d605040e441df8cbe077a150c2bf01c23d5a14ac17b03650a0e14182f305ce327c1df8be885070ab4150423b84760af415d8fda832b543c089c195022509fe96580c718764f7c062954f15c909de15390df090e438a13ac24500fe043c1a2826f83aa037a121c24305e60b9c648423b9fa20afc8b74239aae60afcaba402f805e078a115c7030f961e320a9c35d15ce0ecc56d4113852a0406008824104dd024e00b8152809308ec04980490456004431c86b30d8a4a9c935868d022617ea024c6c70456024c13a8093045618e432b86c50092545411c80c702020374169837529aa1dec141827684b3096413f8bf884b30eec1dc8c0c809308ec0498049047b4a9c346823c8093024c115825900920ad63598648804707140e0802284b3096411d429f84da0bbc17882a084b308ac04986b32a9e0a7c11c83d1002218e436386570cee1b14062800b04c6031c08080dd05a653543bd82770506096421c80df0e5e0752141c23905060a8c8378f1720da11f4074889e85073c64844828301d211f45a541018d66004499a80010bf6064408042ab85560eec1dc8c28855b0eec37742ab9a260efc5fe423b847208ec84642a195ba0efc59e429f8456024c13ac6b32a9e55ba136d56907720eec5f242658306043c195423d8c720044359926b0d8a561c33281f3047909663628677033e10a211cc2b9056a46bc049801104721a34359822b0bf618e4362825924d6044e0f981128313062417782f11659096636286390bf61acc34680110cae037c0808191018d095e320965a84931bf457741898312317211bd1991e9e10fc8c741438286030a110c4e719ed08263c18182812708dc124825904420f2c3ed82751f42024c9fe9517014e184434a80c906f20822089c10101be194c08986a4812708849ef8249018e024a110c26d057a088412490a2849700441254221853e0a8c124826504b2545471a944b04ee088412b8f16853f092413282592a2a38d4a2582770442095c78c42658492024c13280af15c90966124828f04b243cc7d042598ce6027c147824904b243cc0494259a7ba079c346826504b218a2149c0492ae10a460c180de851f19dc5724221846e0a241248ae504424f747d0809303d606eca244283a11212b4843427f877e33e2049c09305460aec7c94277a10a0a8c835427584da0a8c1248275289641ca13ac2490f3509b6124908c84872cbc1728b06815f1afca24868d0c5202bc121426995da0b9c61e42598c72004433287db0d7e08f2110c03d27ba4f7c11092da849308ac11c944b05720ad48d7423985420ad48734237849208e412c82370516423415c91af04cb195c00894490d1a18e400a80af0532037c186875d074d0966124822b007a55c212bc2530d8e110c3bd4253abf60bcc1728b048493092411c908c849704b41d4424984720a84873423985460ad411c9072848f069c0624239846e19d411b82390d1a0a64a2480af013e090e00886670c721b1411ec10101bd08ee15e90a284730af415a90a2846f1434572422baba21baa114c76d0ee64492060c011018203ec400422596362d241ab8b2c843b37cc669914684331e943d986ca842b0a6cad3944927f6108a109d111210609a485a40d3a76602d4069907d05564342104c67b2b4e05841e6829e806f0f3401b802c84070e1426f84e918f508067a9843f233507de1aa8363198507be0f593be80b30474095805883c714c445b92e70025078606e94b680d71f14ad992710e6d000e001806a8303000c0c04169800605a20ddc0030375076e001870883ab000c34341cf80061e1a0e6c0030ad506fe001958e834f000c1cc419f80061b920c1c0032b0905d6001955a82c3000c328411380064a6a087c0030dc5041600181048203000c9f040fd800606fa07cc0030cb5034600192148193000c3a240c38006044a030c00324f5015e0019284809b000c9574035800603f2016c0030f79008e0018202803f31ac6348c3d18de315c0b08c6c800b30cc0ed4003800602d40e64003800637ec28e8005003e3b8c2f185e52a323862001cdfb03c2060c00185e92afa008c21e8eba804717a4001957d003e3b8c011802d2a1a) (ReplayFast.packedGroup 6 0xc2a0b3c647225501ee03d835506c632f20adc01b06ed013ea64804f15b22e82027c04f298d054e0fc8178829318e4352414183f2498416f40c1818200f40bd413d8a62084209bc5090acd04860c1819f0aa1024e32a95a8809b0f34016804d0125044e23e9008821b07543b241018b0202fa07cd4490d1a57a40dd40e7833e4c4a001c003086d02fe025802c80cb0f4416d82dd00ca02fa005c0150015030e1aa8c52817f03e413140af821a009a055c68901271d7406f400b8016024a052c57d0e56037a051c4e119f5027e1499240813b011cab8404f83ee0d74658404b8e5a1ca406f40498c520b6a01bc68d01bd00a60cf80de803700440248029003646ac027809d0c7e528496992cb00160034025923f27f60a6c14b86190d2a569c1e687d3019200dc0bd850d04761c8c3a581df086e08048c8409d809e012400d91ab00520f4431f94a125a64b2c005923f0d660274a1782df271e07ac9ee8189013e02bc165829c813f00a4024801b0c7e4b2c02783d1247e1acc04e82df03d64f740c492d3001650bc9c794a123560af415d8ffb1ffe3c1a04ed2d3009618fc008934326a6195c04f81810fa61c940ba822b065200dc34a815d0dce1d92027c049003646ac014932f261e4d64005800d009e51249d286c701460a9404e816704e209a2051c01b00921b1c987800b009e4e94006944926b24cbc8d5802905460aec77b8fa31f5a09c47d7844304d1013e024801b261e002c9ac91ab00520f4436380a50312013c051942f271e08dc0558f4b087a3d22055c4410886462a051c645013e028a052c2b90c364d4a027c2bb003601241e880290d7e4c3c025800b26b24cbc8d580110312013c051942f05b649ac314938f0d1a07cc0f784fb0a16040409e88f681471b1435f930f00961914008934326a6195c392827502ea030c0ea80370652057436d8764809f006c024864500521afc9978311009e027e9a1836f26a5013e16d926b0c5207cc0a09317053d006e0528049050a143413e801b0cce19d404f80a30daa02fca50829d015606cc014923f01620ab4b0a804e815748fc058802904a608ec1b1835d00ea2c649be84fb166a0a5c00a80ab086e134c0ca8417166102fe0528049050a006c051823b247e199c28694a10482004405f825105064e2c0c880df0d2a0e9c18b8197056e06ca05fc01b00920a1428680a3014a528415d82bd1e0e02fc364823b002205243c68323056e0a5205fc2bb057a00a41298049202a110c11c40a58036028c91f828d00920a1411d8675013e199c286827d294208fc014801124d6059409080cd03d602ac06c807d022604dc05f8ac705e6029414e8261054201d40738de51bc615d45c88ae715b60cc419981850369029617982bd05762fdc0a98f0700ea2e42051c66700920a14286801b294208fc01482d3058a094c1538877059e435c16682bf059210fc13f80c7018a090c00a80a5014602a4105843704ee07140e3925b207e056c0d942a78a1a00a41298049294246bc153957107ba3232169c01b05460af487d82cf809208fcab842cb887e0652115c011022208aa162c04904fa08fcace42bf9caa0a9c74d427f84fe43820cad19d057e3f7a057d195057e3f7200dc049050a09f4a50802900361afc363850d0cce0654057825305960f74152c09d058a323422182a51fc50b2e02482850a1a00a413e86bf0cce065412980af0d8e006ca5082a305763bdc7d783dd08863eb20cac23f00224a9c935816501560652080cefb1fa610fc7ea401b80920a1413e94a1047e00a4a8a81010d7e1b1c286866705a6512c1298c8d018a090c00a95c1086a006c11b82cb09ca135c584410180525454024828504fa528411f82a30d7e1b1c286866705a6512c16780c7018a005405295c1086a040479882512742023a169c23f0022564c953819502c90b460ea86a48437086c0e442cf805214bc12942c59fba0a9486f427f854e4672128c2d105a60b941d68b0084934da408b423d8d4a1d4c06f423987ba3fea05fcac705e601ec5cf4055817e02ec56f40298cee012413f823925a600345728029247e0a6c14b86950a1a4f74188949e8053012433b823915ca4b4c025800d294209fc8d58029289214349ef86c7063e092404e816704e201541288fed1fba3e247f18633047909460248677235610ec15280e121d6437c56a8633017e55e2124c2a305763e8c7da8ef71f5e3eb47c2863300aa08f62988250847300a411c903306fa027c3ed868e8473012433b92d30096528431f802904fe46ac3398665254e49ac0fc823d049208ec0f788f703be145c9988239177d09260148677009209fc11e92d3009649ac0f981eb03920034a5091ab063e0b1414f8261053a09c42ac823904910ae6819831106fa027c16f82db0d1e07cc15c862884ff19dc024804704fd048600882cf02420592169cb25076a2cf20e7c1d5039e1a92168c2f305ce322c1da8c9e859f004416f816503d60422166cf57054e3caa164d0df054e4652080c3a90ec20402156c23904850a767ab82bf1df909ee1568fe284c33e9415f90bc82cf42a41528fa4813b3cac1528efc805f1cc40ea402988760124122807f0c7e528413e93530cae032c8d592cb0016003402582610c36059c33986b30052065c017923f047609ec18c82d109de027213dc24500fe)) (q (ReplayFast.packedGroup 6 0xee01d801b2222004433981bd040a4b34205903500420884363868b11c20abe0b38baa8443006c7e1914f058e447a102c6730036097c0cb86c711c2450c6348aed09ce31ba01dc01b1e76444401d840b0c7e40d401082050cf64d0c32a90b3213a09cc5bf420580364b4c00692cd1f8618fc88880110cca447c28682af058e23dc869914f0d1a543c35f86c50097012c026403b803644ac888825f20fe18dc1b3882910e200ec7e192410d8e238436091428077006c895911104be41fc01d81970d8e23848a18aed044231ba01dc01b20fe0d9c4148871222200442c0843b0cca33dc01d851d018e4c0c47b82010b4a45340e381970d7e1b1405f8204855b15442aa855d0f1505a628690c280cb195c2c340298d66004436280290d661b14344868d03aa1cbc032402d805a05a439842a7803644bc88b82c71f7509e6348869500c1097e79d827920fd0976063924080d34a048fc85650ace197c034414f884e09743f7825f029e56a20fcc01b03f108ae920822b02b50a8609a84ca841734a467583bd180107c6150820b1a260edc66b40b7921a02dc0f842a184160ef41d78ce28487090c27384d91661090e35c8b3883e313148f0849b1ff1044e089824303e20a8202dc05b039107c624f900283b307c40ec4237846e0282152c03926f10a8e1e788f71cc509de9358ae4804b09dc01242a19fe612348e0414ba72a052a134c26901610a7e0d5811a85370d7c1a98b9a85330b84330427784ee4fa47e3428385c2204c47885d284ef121c2478fba84e344ac7e184a1229d030e061825084d3513c44541f783ee077a120c51f243108ee1d88c58843b0a0c9144215a2a244ac295914c84172fd461483b117f90816196866b064905d68879109215e442c8658175221907d62aa85510b72146a0f1c01b20fe3f0c160911e800355ec00041e186060e920ecc1e90391044e26a811282eb10f410541658d1609c20a6c03903c504e62d681d8823f52640b240978d5a025a08dc53128e102e605c811e807700eca3740d18d461a8400880de81471a2c2b140978fb217da046c01b21e901be008813880d72cbc0518cfc801707746394001811a55bc0008095089a199400586bf0c724d6421d808d00d601bc75f8097029a0174068868d00360282068c6bf0d8a1a3c14d815a812f02340058095089a4d64228800100d601bc75f825480df1afc26594b70d1607ac96e814880d7199433986bf0c7205341c54001811a55bc2868095089a01ac30081eb296e002c362939f2b7a114433286730c724d6421d808d0022046c75f8bbf00de18843468001051e025a037c0950ce62efc36286bf0c0207b431c81cf03d6114433280110292037c06885c5033e49ac991821480d70254228844d0cca19cc00586bf0c724d64046806f0236053402e806a829b00440fa823b0d49046e33286730d7e18e4362801104aa3afc34581e1051e053447b827e814344c486991432272028485940c184d209dc613409b88da026c885910f221a42bc05090ca81371a4c3934097a0ea3edc884910b221e432c886809b02e9023600692d08017002c04680890f32081410e8799001602340428089294214345728ca70022029c04b811b018108160b9816d040a031210ec7990016023404482b4832f006c0cb911e811b1e6401e8dbd011904361c581e927b901ae086806a842b44442178090840b0e6c0d387ab0d95054e02c815281230ba404840418aa215542e0851a8017010404a800b294208141c4821515ca329a102d4a100160104ad3829b041a3dea048cc6115e60bb46214041801a0812005c219012a0904359800b0122010401e9439010e023c10e4241a5e2513ca17824123f10a0e95282828403080414c429d8022046c10d4243822647dc8098489239d044e1218112840308041af83651a390a666318c8306c62e1214ac19f0ad10a4e36586ad037b198c3e981bc85072e841a98b94837b058c0de427fa21e442424a8fb6836309fc0d8425184a22ea2061c0c3171109fe62a83bd075e316a0d8cbe503622f8a13bc5b30b6e3662135ce0304c905160a281b284d317aca2e840d0b4e16a460b411384d24be408941298d461f3409481110af908c603682138caa4df421840a5814a00b2064c145019107d61e787cd017e1b2a068c2310f5a012c0684193925a43520c8c67922990436135821280b7064c0fa805b03220432138c6430d4a103c3ab800d098509a68e792f91ff1050e0a1934a84c7433488b911d21624464105911a84c30eb41dc8bf284a70caca2c830e84a3319c1ac8cba8487126423f84911fe10906181960e84771a340ad423983061c3a0dfc01b2221052e0df95a901bd04de0a58136846f450c89c847f229908ae31c8eda8197183c30c87f7019500d601a81050aa107deaaf81f6842310348a6420b88fa028634280a1095a1f8ca89414d879e037c025810f029908065ee8ba480d7313c6398b8100d631d20fcd10720ea0b0c88941f785320a5c308800d019507be7db9113058e441a0efc58b0036336c98041bb8ca61cc20dac44919aa0ed468041b38f9a1e320cbd14f058641fa03dc07b176e2e4c1ab8b9e832b006c72882a91c45062600d907d055243420c2c01b220e3edc16090748303043c19340bf8d421a8c08880be82f3348c6508d2519d6372c66e41758d0a) (ReplayFast.packedGroup 6 0x4040a0809e822303ec3f740418a2614ca01ac035008103868a2901301c23dc202cc0592751040696782de81fb4e6c94094be81f74c9403680b9287a0b62079c1f303d60722077d11f206a44147e19151053e44aa034c0690319035e06b818a81b7134406b84c2818b031456a409f813e15a2043c96301b614ac04340db8482477a065c7a501950336642823b18c50306060840c81971eb43d980a4818b2bf41db8ae8813f1eb43d987b70149026e1b68000810f14848ea407b8986173c089406f8ec20782033c0c70262070c123405f838a07040ed403b82ba163200cc03b003100961308a0d17f50066012963900310096063806f00f6006408e812b00ce04bc04394870d8e03ec3648011003607ec153863f013e0c8c18b82670cce0204012809b04b244648818e651e7242c402f9124804b004436486c701021b1c07d817d25d6009495f8223030d009600d81df016200942eb82150421026e153801b01363d141638fbd087e3be204fc63f0cf6032c0ef409b9e72445c21f9118810f01bc36380c701350206088878c80df021c010867704ce040400c823f00f60c8c18b811d267e019c00d8127025e521c0aa808111c2089405d8bf104b201bc3508c868103027c88a827f01fa442479b8b4916861bcc04040bd84f603940748efc80df1f3403786ca81773ee488e80e31e71025e2218f38810f00640bd825f003101ee0bd801880ab069c946404380aa4bf200cc01b0032021c01086770cea199c02181bf25c218e435f86c70fb2004403d8839012e0f3c9be80bf04260054352861308d6028204bc04f158e02ec2728fc080f7004403d8d27079e02fc704816680871b1c3ec939f018d00560218437002a036c2618834810f00ec04b80cd012e040402380c50152006c0434097837e02f400c80ef0cee013c693809709e208c400d909c81df06fc05e8bbe819b006c13840bda5c20062053c4e7042e17bc45f88c311121fec25480bd01de115c0668834814320d415080db086d013657e8aeb07622ba2025d12522461db48904019803200ee33a8020803300ec145801900362384363911f0036453c16382b11f8602748694019837e006436386bf0c721b1401d828b0cee199c286807b014e03cc025801b2a72450c023804d09ce568c050404b80221a34025862880fb33dc7ca4019844206fc07d80210516006400d90d3229e0ac488f4019808e4374981807b003201f403340fda21203f479b411f95d62be438e8afc82030a2c01040fd8886443a07dc677004103ce3d08cf4814f2cb45a48363159500660238011014e437400c94aa809b4df410984372b824a4a003cafd190a319c27380068053004402687ad28a1002e014800a819f18c434f92d8818715442af82ac817b03bca0180cf1881024e04980df02b20a52051c1830a1d025e9be821910720d3432a94c2810f1fd48a7406b848601aa033c6b3023d011603380428053077433e8af88043025c01091ab01fa00a402280110402056a010c09701fa00a43ea86c72b2a03f40148097010e011400d88e1002208040ad840b037a008434582ae808b1b1c0224097812e03f40bd840b0052319494e9240812f021c04b91ab2aaa490204bc0290cc603f405186c309e24b8404387d50036025c05e94810efe1c8c39281b30862313410e8f450d3a094414d80c2817b0044331866d0e7a013405e92cd25a6077c00681b707a20a5a05ed241049a52cc0db40a381fa00a43ea80110525021e3398028808b1ba40634029805205ec07e840b01f61b1c078402981fa00a40229411043e4e44970822b2356021c36393fe810f006c04b826d03bd011607e8029008a1b14363939e808b4b349c8824d2ae2011419680eb010d026e00d81ee805303f401487cf25c2004404d840b03f6081431c80c7030a23dc36386bf02021e042fc409b805203f4970801b0136028c063832d23564b4c0069111177e1b1c3508167039611e2051d2e1003602f404b825d018e2efc8d581df0cc2009204dc0fd00521f3c04d87890d8e17e204dc12504b9025e00d81f9220e444c96682c71f6d00a60638029081608aa014c0f301fa1b1436385f9018e498c0f486bf0c72006c97082a3012e0cb48d592d321ca2384194800d001e07dc08780a303ea15440b380930052073c5df814f2892157404d409781e61b1407e86c724c607a42fc86bf0c72006c97082a30472150c29c8149018e569c04b822b08aa10a418c834702d109b63308025177d03ce079840b03f70934a12924081e703f497081fb01fa4b8400d80f3010e07dc87291ab065907de00d82ab223d021e31d952b0e1e0c9431086d90db64b3404381f681e703cc1968125a59a0882079c63b01fa1f64008801b0e02049436584f3268603ca102c68d03c503ee1269241040a03ec0bd41fb803609b488f41b7846609e40db417d83da07ec0be425f824e031a07ec0fd007605ec205812703c7031c0ad40fd807605ec205820503c603ee1198045014e52cc07d80fc840b07ac98a42018d1a06f20c3c6550005053e31c814f005201a2079d1111e7609cc8594021a222008481a409fa5ee2fac887408d82c2037a01dc01b002200ec8d5907f013e19cc0de808d2a2a1a34079409f803600ec8d5911104be023436386bf2286078c0c380c72b824c0c0ee8200811b006c83f809f0119))) (q (q (ReplayFast.packedGroup 6 0x1d4c3c086552b7a007ca50932f08164b4c41c855503a20034020803f1a41007e3638639003a1a942c0806f0f0256f408c87592b0e1afc3148011028619543ab801700f620e40ad92bd0246023c7b7801e80f708340ad401d8b021b1c36286bf0c72004430c86210d161a340ea95a70e7e1c8c010801d0142528410680f100cf023c06940178b021b1c31c863d07ba005cade93a30b8a008435280672b4d01be36286390022015c0b081630cf5005e31e806f0d8e5454a9c83fb0b021b1431c802106a201ec03e934b268605840c9816515da2bd457c8afb0246080c3e2801715e101f631e80210b02019a03dc63d004201bc2c086c50c72019ca1b80210022569c08e814b071607a41f240678d8a1afc31c80110e7e019a037c5810caa18e433d80210e7e1b1435f801100cf0324168406581ba1b1435f86390caa044407e939b01f60a04a65855d01d20d2a030c5790cc1016e24980ce80b306ec212838a808357240204019850a0062029c7cd0c761df435086bf0412023201ec6d301ee0922014c0610145007604a8020802f1c5c20b820e801f199c320803700b21b1433380d10cea5844320801101be1a2436383ef0e1e00dc35f867728ae02ac0998017050a003c0ea81ed1c0602d402d40178cce034433a86410e1e04cc01b80110d8e515c36283ef0d7e19dc00c832500520a2c00b80110036056c0aa803d01ae023a00bc01d002e041c6ed829d028100a60998325006e004405580df00a603a40ea8731039a03ec09b400f84ce0dac1408289050a1cc405c954d00ca147400d8155001e2384014406582f2006c0da8155012e003a02cc0c700b20176142815a80b3078c00cc27d050e006201ac5c50f25008e2aa802301da00d202ac7710452455a028d1530ede4552026c55d0cba1b84398402d9eda00b201fc5cf00f602da017c02f1e7d00eea548838806718cc945402f9e4e0ac479c402d9ec63d6c2478efe8053187c83d402780fa3eea002c6770009009600d8c92801f445c09890ce800f1534190854a800b19cc35f8005000e1bfc33280d0800f00140038001063e1904a6d8613015e00dc0ad40078022001433286c5001e0c54190831f0c821b1c30986a5006e02e438783ef01fe11540128ae5000e03ac0638028800f184c01b80b915ca1a9407f83510d3600a405a8193000e447a012c613006e1a9400883cb26da4b7c01281d5018e10ac2ae805100761532007c641048a013403f8290800b00143e686650d7e0344007802726b21604132400f8b0200143e686bf0cca0344008813f0f1e00bc36384550d461a8405f91f9013e1d9c0878157001e0dec572802c805f02d499780c7038e09aa016c02d01dd003e3b3838b26fe031c007802d863a056a007c10f003603ba002c005001e009e0b88000801f001404d800f07161b1c044808502e657fc9ac832b0136017405794db0c260424013801d01aa0c3c07c81990495009e00880270612042ca8792a70121003e002837b0001001600295ff0d8e0d44008837b06da199436286bf001e051c01f845500b20a3c016831d02de00ba016c1470d7e1b1431c8011084a14ec97780930c421a2c34493b7018e00b42e98032801f1afc332800506da0decaff86c706a211548fc8101051e003c18e816f02d600be093802f0116399a017c0550326047a007c00506f60db4363845523f2199435f81010c721b1401795ff0a764bbc03286bf0d8a0dec987932f06220034007821b2892039c1d1809080cb004403281ff296209dc0ca8e6680cb0994398826e805f0db409785550a76048439881ce804b0524309802e800b1afc36286650d8e0044012803f00ca1b140a48005071604d4260400582921a2434586c5079605fc9b693dd03aa031c0f3855d276e174c002854b010e044c0708b4c80cb1b1c22a403f8c72091419f804d00fe024a012c6bf0d8a1994032802502021b1c0a486130d1a1a2c017838b051e0f3c09a806f03aa0d0c014932f00ce0caa014c167036a447a012c0650d8e00949ef838b079e1afc36286650c7210ec0a4868d0d160754953802909960d0c1478263036a059c01f8dc500bd009603286c50cca1b1c21d81490c26031c346868b254e00bc1c5828f00de0092017c3cb06d200ba032c6c50d7e0524026c24500fe1a340ea834100c9001e0da80cd009a001c2d580a6815f05cc05a8e03029d00b60618555005a154201dc03b0ba607640598151015d001605e8005182a30d42cf8c308183054c99a40918a66154404880c103e2175c890402d8ba615ec01640e181c203940714033842a00cc0c88c1081e7150ca6940b381e602ca05fc3cf017d02f609c80bc81370dac04d4037846600da0a1c6bf028502fe3e680be81f352c407c40e9846a09d2055c0ab28a1012616f804903e64c5a072c0e901ca3c12012c26302ce0092092c12520f9055e3468c8727990426084825282ab062488e414f82da022412340bd8aee02f2059c18f016504d61e7833d03a9035e06b81351069038e79e80e31f89047ea9c811e80db01b426780fc8283003c92b403b82ae00ea098c2a920f104ae8ae843f22c103eea5f80dda64a03ea06cc7bb01b2037421940fb81f601b430795a481170f3404581b0824b45248948177228104760ac93f4817b35bc2d08da8817702f405d405980b20b7a04fc3d1033e) (ReplayFast.packedGroup 6 0x4c1ee80112942007c41d908f013a010c3b783b3023500b600983dd00225284000801f063e3e0c7ab8f6300623cd4017811b116e1dc43ff927d1f02226c4379287013a00b433080610ade075c7bb4031863e0004a508f83003e004c1ee8f630a6200443698f57071e423c420883b1006236445b83bf001100be0d081ab21ba3c1a009c00129423df4a508f5308760044a508001003e0c7c18e8031007a1b4c3b78013005e0104021c2c71dfd01063b7862f2656490c28e87931de607440118c171e0a125c2278f00802700e42988012805f5284000809d003600ba01ed4a1063e3dfa018d4a1003e0c7c7bf8f731ba60ac4781809d1e65008e01881ab00790046a5083111e860c44020843b07ba0044221915c80230c4418f91690046010400082850c7e10ec1ee80430ede458c36480450256195433d801107062bf403c8ad2808b0c448b18311063e45a4011876f008201d403b8001050a18fc21d83dd0d92011432a812a808b19ec0088383171101060d6804106224572020c31122b2007c188831f22d214c401580230c5e101c43480450fc20a143b780130c12010421082c7259a3f2a020c01f06220c7c8b480230ede1be43998531005618bc203886f11aa18fc14286550cf6112c0209162808b0c4400f8285008a010c0d592cd1f99011600f802b00460c4418f916906a245643178531054a03d4113840710e6201494188590ede1be4009871728e61b3c45388a510a2238c39d87c705620e841e04023862200048b3400f838a02a42bc94bb001e02b4310802280870c448ac404183fa016a01bc531006d00fe3b786d30dee236441d83b3211d00ee3178633232900de31980f70da638a2019cf591e9205347a040138066004a000c285000100a631786f726e2240a013c2852599009634b82992a51007e18e801b206900767a482b11e59005e07b86d329dd00460088080802b4b7c141400fa97615e431080ad0a32552c082400d80960154028400b8072045c9738408801318cc37b400780221c0c0a24005800a1a3431c86a50002199c35f86c50b0200dc08781570002001434686390d4a1604333800905021afc3628037021e0122002c0010cee001ca8a800905024a9c00282850512003433386750b021b1c36286bf0c72004400e8dc5018e015ca54803b273e1cc40cf810f0306184c3b392532c2e4dfc00a801b02f2048c5a0804e800f000402e8008800b0004004828505120a0400686670cea19dc13385810d8e1b1435f863900220014003819f204e037c01b80b90d1607540268561024620e40058067273e095400d8043004d002e6e2805f018d001e31c80010cce001c0048037050a19dc01f86c50b02004431c80010cce001c06f86890d16002401b80050d7e04a414282890cee1b1c007800b02fe4e7c063801b11c2005a005ceb10aa24a740ad40078d7e004400086670b0204a430940058d8e56f435f80110002199c2c0800d0cea19dc3628639000e067c06f868b03aa013400240078d7e0004333858100120a1433b86c50c72007c0058183000e00dc01f401f8d7e004400086670b0204a431c86a50d165794000867727460092005c54b03a6153a004c6390d8e007cade86c524c607ac35f802909a20104000800b03d24e7c06380f102fe003433a86770b02073c02286210d1a06ec2b390270011011631c86c7003e56f436286bf0002002c33385810022037c12b818080831a2ca7081cb0d4900a600086c7003e56f400586c524c607ac0f4800d0cce19d433b85810d7e18e400881cf009a00a434586a5012616ec00a4029995e01b4595401f8002002c00680010cce19d433b82670b021b1c36286bf0c72004400f801d00ae00a43988045033e043c0c1861302461d9c04780412136483c8e6825b2425013e99e8124808318e40e983248053000400f86770d8e00a4002c123000900fea8a815a8053160400886390002199c00e805701961a3436286bf0afa04a400f800d0cea19dc363804d00ca0a2c31e957d00c620d40af807303d64b0c01480250002003c2a5402980223ac40418b17001309540278008803f000433386770b021b1c36286bf0c720044345801f260a02c409680a501b209a200fc639000219dc2c086bf0d8a0044333868b01be067c363801d0d4a029400a925303c5005600a80db29c1003600886bf0002199c05f86770b021b1c3628639003a1a9430980570d161a3439780a1001600349cf81e2801b19dc002c08f0009002e33b83dd0031001600d91428003006c00685810d8a1afc00084512356008400286210d1a1a2435081d50016040c00f803f067a0cac29e8028807f040c8d584510ce601640f1401fa7be078a005c00d0002114401084470ce6002ca1b856709c60432005c00d0cca00042288021000a188433986c50b0207548d586390e620cf4005938301e60caa005c0050d1a0034000845100421b142c081d50cca19cc3108069088e1b1c345843b046d00160068001235619942c086c50d7e18e400880df03060994a7b801d0f1e1a92000c00d000a008400095ff089a528428686650ce61604363801f0d161a3409180c1274e05d48a1819d00d60d84005401f8d8a1afc31c80110d4a037c0298180803b1a2411e401782ce2cfc10580ba801b005c2c086c70c72004400e86a500de014c0a187570f5a)) (q (ReplayFast.packedGroup 4 0x1ffc46c883f006d003e00091dc8017000418f9221063e002401382c72045002600d911e8007007c00880f729420004188831f06a2004c1ee802d00123d646e18dbf00763d242988003051a003c77e802521ba3d340d084870015003e298803907d61b4c07b84a10052240c09e800b0ed61da4434886f040e068c41d88d52ace423ca51813b279e1c64429885510a2211c0f289010672026433f824e8007528400983dd00123d24016831f1eb2007c01c80110da6066c29883eb000200ec6df8dc301ee08b41a88f2b0d06000c943813d001621a443782071076232c46a9567211e1bdc09d8397072a1dac00782b30371003e38d8811101a211c466864d0671000e016800929423cac341801307ba3d2418f8f59003e00e400886d303363d54000803b0622124c25084871e9e3bf47a68047001e3d449c48f591e9214c41f586d31b8208b40d081c5038200cc45b87ff1136232ca53864b0aae10640018f4a801f011ca50800900260f747a4802d063e3d6400f803900221b4c0cd8f551b820c74117800f27110026a50831f003e0044009802d005e3dfc1ee86d30c5e1dbc00e80390a62046c15880230012068477b88dd008e21c4ad893891e5d00bea50831f1efe00b400983dd0022528400f86d30c5e1dbc01788d90dee14c47af402f805a) (q (ReplayFast.packedGroup 3 0x60d68001003a003a000c2850016002400f800300560044000831f0c6614c40118443001a046c00b81af0352069403a807900e22bcc5778afd00261e4c2df8035000e06cc57b8af915f61d2422f87c50a2900360008285003e0044001802b0012002c011853101ee0c4418f8767004a210440188b7022a06841de807500f22bac00d80c5002a0032012c00900160004142863f003a007c00880030056008c21f843b0a6218cc07b908f076e045c40188dd29461ccc33d8655003644ca011c5310c6637d200ec01f0022002c31780090ede06b400e8531007e046a00ec009004e0b1c7fb401387d603dc11687df0fca) (ReplayFast.packedGroup 1 0x14001800129420082002c677000e0f7400380050ce219dc93c9240800f0064001c005032d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30414 : (runProg 6 (evenMask 217) (s30414,get4 s30414 0) p30414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h72 h86 h88 h90 h94 h102 h108 h116 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30414 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,Z7008,(R u1 Z5 1)⟩,⟨(R u79 Z755 79),Z4440,Z7807,(R u79 Z755 79)⟩,⟨Z1733,(R Z5148 u102 102),Z1733,Z1733⟩,⟨(R Z2505 u108 108),Z6096,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z167,Z3661,(R Z7213 u88 88),Z167⟩,⟨(R u116 Z1005 116),Z4622,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1927,Z5303,Z1927,Z1927⟩,⟨(R u49 Z2706 49),(R (R Z6431 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R Z7489 u88 88),(R u65 Z440 65)⟩,⟨(R Z1260 u26 26),(R Z4801 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2107,(R Z5724 u102 102),Z2107,Z2107⟩,⟨(R u90 Z3001 90),Z6724,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z618,Z4138,Z7663,Z618⟩,⟨(R u90 Z1435 90),(R Z4928 u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2338,Z5828,Z2338,Z2338⟩,⟨Z3211,Z6879,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R (R Z7029 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u79 Z790 79),Z4492,(R (R Z7848 u44 44) u108 108),(R u79 Z790 79)⟩,⟨Z1789,Z5170,Z1789,Z1789⟩,⟨(R u113 Z2534 113),Z6176,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3706,(R (R Z7283 u44 44) u108 108),(R u1 Z213 1)⟩,⟨(R u22 Z1077 22),Z4668,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1943,(R Z5464 u102 102),Z1943,Z1943⟩,⟨(R u120 Z2781 120),Z6544,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4000 u72 72),(R (R Z7518 u88 88) u94 94),(R u90 Z491 90)⟩,⟨(R u90 Z1330 90),(R Z4836 u72 72),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2142,(R Z5754 u102 102),Z2142,Z2142⟩,⟨(R u127 Z3049 127),Z6766,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z671,Z4176,(R (R (R Z7707 u44 44) u94 94) u108 108),Z671⟩,⟨Z1473,(R Z5003 u102 102),Z1473,Z1473⟩,⟨Z2357,Z5858,Z2357,Z2357⟩,⟨(R u63 Z3247 63),Z6915,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,(R Z7127 u94 94),(R u65 Z64 65)⟩,⟨(R u90 Z905 90),Z4532,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1825,Z5214,Z1825,Z1825⟩,⟨(R u113 Z2572 113),Z6255,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3760,(R (R Z7365 u44 44) u108 108),(R (R Z294 u72 72) u86 86)⟩,⟨(R u22 Z1093 22),Z4732,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2007,(R Z5621 u102 102),Z2007,Z2007⟩,⟨(R u120 Z2888 120),Z6604,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4034 u72 72),(R Z7546 u88 88),(R u79 Z539 79)⟩,⟨Z1376,(R Z4860 u72 72),Z1376,Z1376⟩,⟨Z2172,Z5775,Z2172,Z2172⟩,⟨(R u116 Z3108 116),(R Z6807 u94 94),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z706,Z4228,Z7741,Z706⟩,⟨(R Z1523 u26 26),Z5029,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨Z2381,(R Z5986 u94 94),Z2381,Z2381⟩,⟨(R u63 Z3267 63),(R Z6952 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R Z7177 u94 94),(R u65 Z117 65)⟩,⟨Z966,Z4574,Z966,Z966⟩,⟨Z1886,Z5261,Z1886,Z1886⟩,⟨(R u113 Z2636 113),(R Z6352 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z365,Z3854,(R Z7435 u94 94),Z365⟩,⟨Z1181,(R Z4764 u72 72),Z1181,Z1181⟩,⟨Z2039,Z5683,Z2039,Z2039⟩,⟨(R u113 Z2952 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4086 u102 102),(R (R Z7600 u44 44) u108 108),(R Z587 u44 44)⟩,⟨Z1412,(R Z4884 u72 72),Z1412,Z1412⟩,⟨Z2231,(R Z5801 u102 102),Z2231,Z2231⟩,⟨(R u127 Z3165 127),Z6844,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4336 u102 102),Z7764,(R u15 Z734 15)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5061,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6052,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R Z6984 u94 94),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,Z7012,(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4454,Z7813,(R u15 Z760 15)⟩,⟨Z1737,Z5152,Z1737,Z1737⟩,⟨(R u49 Z2515 49),Z6130,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z182,Z3672,(R Z7240 u94 94),Z182⟩,⟨(R u116 Z1016 116),Z4630,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1931,Z5439,Z1931,Z1931⟩,⟨(R u113 Z2731 113),(R (R Z6475 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3884,(R Z7502 u88 88),(R u65 Z450 65)⟩,⟨(R u90 Z1267 90),(R Z4805 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2113,Z5728,Z2113,Z2113⟩,⟨Z3008,(R Z6737 u94 94),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z630 15),Z4146,(R (R Z7681 u44 44) u108 108),(R u15 Z630 15)⟩,⟨Z1439,Z4936,Z1439,Z1439⟩,⟨Z2344,Z5834,Z2344,Z2344⟩,⟨Z3220,(R Z6890 u94 94),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z35,Z3495,Z7036,Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z4508,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1799,Z5177,Z1799,Z1799⟩,⟨(R u113 Z2538 113),Z6194,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R Z7296 u94 94),(R u65 Z227 65)⟩,⟨(R u22 Z1081 22),Z4680,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1948,Z5499,Z1948,Z1948⟩,⟨(R u63 Z2820 63),(R (R Z6552 u44 44) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z498,(R Z4004 u72 72),(R Z7524 u88 88),Z498⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z4845 u72 72),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2146,(R Z5760 u102 102),Z2146,Z2146⟩,⟨(R u127 Z3057 127),Z6780,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z683,Z4188,(R (R (R Z7718 u44 44) u94 94) u108 108),Z683⟩,⟨(R Z1497 u94 94),Z5011,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2361,Z5865,Z2361,Z2361⟩,⟨(R u127 Z3251 127),Z6934,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,Z7139,(R u65 Z68 65)⟩,⟨Z925,Z4540,Z925,Z925⟩,⟨Z1848,Z5221,Z1848,Z1848⟩,⟨(R u113 Z2577 113),(R (R Z6274 u44 44) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3764,(R (R Z7391 u44 44) u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨Z1129,(R Z4740 u72 72),Z1129,Z1129⟩,⟨Z2022,Z5628,Z2022,Z2022⟩,⟨(R u120 (R u116 Z2902 116) 120),(R (R Z6612 u44 44) u108 108),(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4048 u72 72),(R Z7551 u88 88),(R u79 Z550 79)⟩,⟨Z1389,(R Z4866 u72 72),Z1389,Z1389⟩,⟨Z2182,Z5782,Z2182,Z2182⟩,⟨Z3124,(R Z6829 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R Z718 u94 94),Z4246,Z7746,(R Z718 u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5034,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2390,Z5992,Z2390,Z2390⟩,⟨(R u63 Z3274 63),(R Z6960 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R Z7191 u94 94),(R u65 Z128 65)⟩,⟨Z971,Z4588,Z971,Z971⟩,⟨Z1897,(R Z5268 u102 102),Z1897,Z1897⟩,⟨(R u116 Z2681 116),(R Z6362 u88 88),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z372,Z3861,(R Z7442 u94 94),Z372⟩,⟨Z1187,(R Z4772 u72 72),Z1187,Z1187⟩,⟨Z2048,Z5698,Z2048,Z2048⟩,⟨(R u113 Z2958 113),(R (R Z6685 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z591 u44 44),Z4096,(R (R Z7626 u44 44) u108 108),(R Z591 u44 44)⟩,⟨(R u90 Z1421 90),(R Z4894 u72 72),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2238 u108 108),(R Z5809 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3182,(R (R Z6851 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z743 79),Z4352,Z7783,(R u79 Z743 79)⟩,⟨Z1659,Z5091,Z1659,Z1659⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6063,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,(R Z6988 u94 94),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R (R Z7017 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z764 15),Z4468,Z7822,(R u15 Z764 15)⟩,⟨Z1762,(R Z5158 u102 102),Z1762,Z1762⟩,⟨(R u113 Z2526 113),Z6139,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3683,(R (R Z7252 u44 44) u108 108),(R Z190 u72 72)⟩,⟨(R u22 Z1031 22),Z4642,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1935,(R Z5455 u102 102),Z1935,Z1935⟩,⟨(R u113 Z2739 113),(R Z6512 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z472,Z3950,(R (R (R Z7507 u44 44) u88 88) u108 108),Z472⟩,⟨(R u90 Z1316 90),(R Z4809 u72 72),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2122,Z5733,Z2122,Z2122⟩,⟨Z3018,Z6744,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z647 79),(R Z4154 u102 102),(R (R (R Z7692 u44 44) u94 94) u108 108),(R u79 Z647 79)⟩,⟨Z1453,Z4980,Z1453,Z1453⟩,⟨Z2349,Z5841,Z2349,Z2349⟩,⟨(R Z3227 u94 94),Z6901,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3503,Z7078,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4516,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1812,Z5183,Z1812,Z1812⟩,⟨(R u49 Z2547 49),Z6210,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R (R Z7309 u88 88) u94 94),(R u65 Z239 65)⟩,⟨(R u22 Z1085 22),Z4696,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1983,(R Z5599 u102 102),Z1983,Z1983⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6574,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4012 u72 72),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u90 Z502 90)⟩,⟨Z1343,(R Z4851 u72 72),Z1343,Z1343⟩,⟨Z2156,Z5764,Z2156,Z2156⟩,⟨Z3068,Z6786,Z3068,Z3068⟩⟩,⟨⟨Z691,Z4206,(R (R (R Z7726 u44 44) u94 94) u108 108),Z691⟩,⟨Z1504,Z5015,Z1504,Z1504⟩,⟨Z2365,(R (R Z5935 u44 44) u108 108),Z2365,Z2365⟩,⟨(R u127 Z3255 127),(R (R Z6941 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z87,Z3591,Z7148,Z87⟩,⟨Z938,Z4552,Z938,Z938⟩,⟨(R u116 Z1860 116),Z5245,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6294 u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3774,(R Z7404 u88 88),(R u15 Z309 15)⟩,⟨Z1155,(R Z4749 u72 72),Z1155,Z1155⟩,⟨Z2028,Z5643,Z2028,Z2028⟩,⟨(R u49 Z2920 49),Z6628,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4062,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u79 Z557 79)⟩,⟨Z1394,(R (R Z4874 u72 72) u102 102),Z1394,Z1394⟩,⟨(R Z2186 u108 108),(R Z5790 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3140 63),(R Z6833 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4318,Z7752,(R Z722 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5038,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2397,Z6006,Z2397,Z2397⟩,⟨(R u127 Z3294 127),(R Z6971 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z150,Z3639,Z7195,Z150⟩,⟨Z976,(R Z4596 u102 102),Z976,Z976⟩,⟨Z1917,(R Z5277 u102 102),Z1917,Z1917⟩,⟨(R u120 (R u116 Z2686 116) 120),(R Z6378 u88 88),(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩⟩,⟨⟨Z378,Z3866,Z7451,Z378⟩,⟨(R u22 Z1194 22),(R Z4776 u72 72),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u120 Z2064 120),Z5711,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z2977,Z6712,Z2977,Z2977⟩⟩,⟨⟨Z605,Z4108,Z7643,Z605⟩,⟨Z1425,(R Z4900 u72 72),Z1425,Z1425⟩,⟨Z2300,Z5817,Z2300,Z2300⟩,⟨Z3196,Z6865,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z747 79),Z4366,Z7793,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5128,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2477 u44 44),Z6076,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3355,Z6993,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R (R Z7022 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u15 Z768 15),(R Z4478 u102 102),(R (R Z7836 u44 44) u108 108),(R u15 Z768 15)⟩,⟨Z1773,Z5165,Z1773,Z1773⟩,⟨(R u113 Z2530 113),(R (R Z6152 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3690,Z7270,(R u1 Z195 1)⟩,⟨(R Z1071 u86 86),Z4652,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1939,Z5459,Z1939,Z1939⟩,⟨Z2750,(R Z6519 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R Z485 u26 26),(R Z3982 u72 72),(R (R Z7513 u88 88) u94 94),(R Z485 u26 26)⟩,⟨(R u90 Z1323 90),(R Z4827 u72 72),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2134,Z5741,Z2134,Z2134⟩,⟨(R u63 Z3025 63),(R Z6753 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4164,(R Z7698 u94 94),(R u79 Z658 79)⟩,⟨Z1468,Z4989,Z1468,Z1468⟩,⟨Z2353,Z5849,Z2353,Z2353⟩,⟨(R u63 Z3235 63),(R Z6906 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R (R Z7113 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u22 Z876 22),Z4524,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z1817,Z5210,Z1817,Z1817⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z6216 u44 44) u108 108),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨Z262,Z3741,(R Z7344 u94 94),Z262⟩,⟨(R u22 Z1089 22),Z4714,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z1996,Z5606,Z1996,Z1996⟩,⟨(R u127 Z2849 127),(R (R Z6583 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z512,(R Z4024 u72 72),(R (R (R Z7541 u44 44) u88 88) u108 108),Z512⟩,⟨Z1366,(R Z4855 u72 72),Z1366,Z1366⟩,⟨Z2168,Z5769,Z2168,Z2168⟩,⟨(R Z3094 u44 44),(R (R Z6795 u88 88) u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z695,Z4216,Z7735,Z695⟩,⟨(R u22 Z1514 22),(R Z5021 u102 102),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2375,Z5962,Z2375,Z2375⟩,⟨(R u127 Z3260 127),(R (R Z6948 u88 88) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3604,(R (R Z7163 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z948,Z4564,Z948,Z948⟩,⟨Z1873,Z5254,Z1873,Z1873⟩,⟨(R u113 Z2632 113),Z6328,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3842,Z7427,(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),(R Z4755 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2032,Z5661,Z2032,Z2032⟩,⟨(R u113 Z2940 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z573,Z4076,(R (R (R Z7583 u44 44) u94 94) u108 108),Z573⟩,⟨Z1402,(R Z4879 u72 72),Z1402,Z1402⟩,⟨(R Z2212 u44 44),(R Z5795 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3154 127),(R Z6838 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4326,Z7758,(R u15 Z728 15)⟩,⟨Z1629,Z5045,Z1629,Z1629⟩,⟨Z2401,Z6014,Z2401,Z2401⟩,⟨(R u127 (R u120 Z3298 120) 127),Z6975,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨Z161,Z3645,(R Z7205 u88 88),Z161⟩,⟨Z984,(R Z4606 u102 102),Z984,Z984⟩,⟨(R Z1922 u102 102),Z5287,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 Z2693 116),(R Z6408 u94 94),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3875,(R (R Z7479 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1247,(R Z4780 u72 72),Z1247,Z1247⟩,⟨Z2084,Z5716,Z2084,Z2084⟩,⟨(R Z2991 u26 26),(R Z6717 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z614 u108 108),Z4122,(R (R Z7655 u44 44) u108 108),(R Z614 u108 108)⟩,⟨(R u90 Z1431 90),Z4922,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2326,Z5823,Z2326,Z2326⟩,⟨Z3201,Z6873,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z751 79),Z4426,Z7801,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5138,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2501 u108 108),(R (R Z6083 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3394,Z6997,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3418,Z7009,(R u1 Z6 1)⟩,⟨(R u79 Z757 79),Z4444,(R (R Z7808 u44 44) u108 108),(R u79 Z757 79)⟩,⟨Z1734,Z5149,Z1734,Z1734⟩,⟨(R u49 Z2509 49),Z6102,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z175,Z3663,(R (R Z7233 u44 44) u108 108),Z175⟩,⟨(R u116 Z1006 116),Z4624,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1928,Z5308,Z1928,Z1928⟩,⟨(R u49 Z2707 49),(R (R Z6432 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R (R Z7490 u88 88) u94 94),(R u65 Z441 65)⟩,⟨(R u90 Z1262 90),(R Z4802 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2108,Z5725,Z2108,Z2108⟩,⟨(R u90 Z3004 90),(R (R Z6726 u44 44) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z619 15),Z4140,Z7671,(R u15 Z619 15)⟩,⟨(R u90 Z1436 90),Z4930,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2339,Z5830,Z2339,Z2339⟩,⟨Z3214,Z6883,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R (R Z7030 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u79 Z791 79),Z4496,Z7851,(R u79 Z791 79)⟩,⟨Z1796,Z5171,Z1796,Z1796⟩,⟨(R u113 Z2535 113),(R Z6178 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R (R Z7285 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R u22 Z1078 22),Z4672,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z1944,Z5468,Z1944,Z1944⟩,⟨(R u120 Z2790 120),Z6547,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4001 u72 72),(R (R Z7520 u88 88) u94 94),(R u90 Z495 90)⟩,⟨(R u90 Z1334 90),(R Z4837 u72 72),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2143,(R Z5756 u102 102),Z2143,Z2143⟩,⟨(R u127 Z3050 127),(R Z6768 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z676,Z4182,(R Z7708 u94 94),Z676⟩,⟨(R Z1494 u94 94),Z5005,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2358,Z5859,Z2358,Z2358⟩,⟨(R u127 Z3248 127),Z6917,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3561,Z7128,(R u65 Z65 65)⟩,⟨(R Z913 u86 86),Z4534,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1831,Z5215,Z1831,Z1831⟩,⟨(R u113 Z2573 113),Z6260,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3761,Z7375,(R (R Z295 u72 72) u102 102)⟩,⟨(R u22 Z1094 22),(R Z4734 u72 72),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2015,(R Z5623 u102 102),Z2015,Z2015⟩,⟨(R u120 (R u116 Z2891 116) 120),Z6607,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4036 u72 72),(R (R (R Z7547 u44 44) u88 88) u108 108),(R u79 Z543 79)⟩,⟨Z1377,(R Z4861 u72 72),Z1377,Z1377⟩,⟨Z2179,Z5778,Z2179,Z2179⟩,⟨(R u116 Z3112 116),(R (R Z6813 u44 44) u108 108),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z708,Z4232,Z7742,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5030,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2384,(R Z5987 u94 94),Z2384,Z2384⟩,⟨(R u63 Z3268 63),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R (R Z7183 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z967,Z4576,Z967,Z967⟩,⟨Z1892,Z5264,Z1892,Z1892⟩,⟨(R u120 (R u116 Z2678 116) 120),(R Z6354 u88 88),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩⟩,⟨⟨Z366,Z3858,(R Z7436 u94 94),Z366⟩,⟨(R u22 Z1183 22),(R Z4767 u72 72),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2041,Z5692,Z2041,Z2041⟩,⟨(R u113 Z2953 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4088 u102 102),(R (R Z7613 u44 44) u108 108),(R Z588 u44 44)⟩,⟨Z1413,(R Z4888 u72 72),Z1413,Z1413⟩,⟨Z2235,(R Z5802 u102 102),Z2235,Z2235⟩,⟨(R u127 Z3166 127),Z6846,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4340,Z7765,(R u15 Z737 15)⟩,⟨(R Z1655 u94 94),Z5062,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6057 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3320,(R Z6985 u94 94),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,Z7014,(R u65 Z19 65)⟩,⟨(R u15 Z761 15),Z4456,Z7814,(R u15 Z761 15)⟩,⟨Z1753,Z5153,Z1753,Z1753⟩,⟨(R u49 Z2518 49),Z6131,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z187,Z3675,(R Z7241 u94 94),Z187⟩,⟨(R Z1017 u88 88),Z4632,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1932,Z5443,Z1932,Z1932⟩,⟨(R u113 Z2732 113),(R (R Z6476 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3885,(R Z7503 u88 88),(R u65 Z452 65)⟩,⟨(R u90 Z1268 90),(R Z4806 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2115,Z5730,Z2115,Z2115⟩,⟨(R u90 Z3009 90),Z6738,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4148,(R Z7688 u94 94),(R u15 Z634 15)⟩,⟨Z1445,Z4955,Z1445,Z1445⟩,⟨Z2345,Z5837,Z2345,Z2345⟩,⟨Z3224,Z6891,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R (R Z7048 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4510,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1800,Z5178,Z1800,Z1800⟩,⟨(R u113 Z2539 113),Z6198,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3722,(R (R Z7302 u44 44) u108 108),(R u65 Z232 65)⟩,⟨(R u22 Z1082 22),Z4688,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1950,Z5505,Z1950,Z1950⟩,⟨(R u63 Z2826 63),Z6555,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4006 u72 72),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u90 Z499 90)⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z4848 u72 72),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2153,Z5761,Z2153,Z2153⟩,⟨(R u127 Z3061 127),(R Z6782 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,Z4194,(R Z7722 u94 94),Z688⟩,⟨Z1499,(R Z5012 u102 102),Z1499,Z1499⟩,⟨Z2362,Z5907,Z2362,Z2362⟩,⟨(R u127 Z3252 127),(R Z6935 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,(R (R Z7140 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z926,Z4546,Z926,Z926⟩,⟨(R u116 Z1850 116),Z5236,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2594,(R (R Z6275 u44 44) u108 108),Z2594,Z2594⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3765,(R Z7399 u88 88),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1130,(R Z4741 u72 72),Z1130,Z1130⟩,⟨Z2024,Z5630,Z2024,Z2024⟩,⟨(R u120 (R Z2909 u88 88) 120),Z6615,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R u79 Z551 79),Z4050,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u79 Z551 79)⟩,⟨Z1390,(R (R Z4868 u72 72) u102 102),Z1390,Z1390⟩,⟨(R Z2183 u108 108),Z5784,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3126 63),(R Z6830 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z719,Z4248,Z7747,Z719⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5035,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2393,Z5994,Z2393,Z2393⟩,⟨(R u127 Z3291 127),Z6962,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,Z7192,(R u65 Z129 65)⟩,⟨Z972,(R Z4590 u102 102),Z972,Z972⟩,⟨Z1911,Z5269,Z1911,Z1911⟩,⟨(R u116 Z2683 116),(R Z6363 u88 88),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z375,Z3862,(R Z7443 u94 94),Z375⟩,⟨Z1188,(R Z4773 u72 72),Z1188,Z1188⟩,⟨(R Z2053 u56 56),(R Z5708 u102 102),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2961,(R (R Z6687 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z594,Z4098,(R Z7635 u94 94),Z594⟩,⟨(R u90 Z1422 90),(R Z4896 u72 72),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2240 u108 108),(R Z5810 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3188,(R (R Z6858 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z744 79),Z4354,(R (R Z7787 u44 44) u108 108),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5094,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2454,Z6066,Z2454,Z2454⟩,⟨Z3327,(R Z6990 u94 94),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,Z7018,(R u65 Z23 65)⟩,⟨(R u15 Z765 15),Z4470,(R (R Z7826 u44 44) u108 108),(R u15 Z765 15)⟩,⟨(R Z1763 u102 102),(R Z5160 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2527 113),Z6147,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z191,Z3684,(R (R Z7260 u44 44) u108 108),Z191⟩,⟨(R u22 Z1032 22),Z4644,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1936,Z5456,Z1936,Z1936⟩,⟨(R u113 Z2743 113),(R (R (R Z6514 u44 44) u94 94) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z482 u26 26),(R Z3976 u72 72),(R Z7510 u88 88),(R Z482 u26 26)⟩,⟨(R u90 Z1317 90),(R Z4811 u72 72),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2130,Z5737,Z2130,Z2130⟩,⟨(R u63 Z3019 63),Z6747,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4156 u102 102),(R Z7693 u94 94),(R u79 Z648 79)⟩,⟨Z1455,Z4981,Z1455,Z1455⟩,⟨Z2350,Z5842,Z2350,Z2350⟩,⟨(R Z3229 u94 94),Z6902,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,(R (R Z7084 u88 88) u94 94),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4518 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1813,Z5186,Z1813,Z1813⟩,⟨(R u49 Z2549 49),Z6212,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z244,Z3737,(R (R (R Z7315 u44 44) u88 88) u108 108),Z244⟩,⟨(R u22 Z1086 22),Z4704,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1987,Z5601,Z1987,Z1987⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6578,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4016 u72 72) u102 102),(R Z7537 u88 88),(R u90 Z504 90)⟩,⟨Z1349,(R Z4852 u72 72),Z1349,Z1349⟩,⟨(R Z2158 u44 44),Z5766,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3071,(R (R Z6788 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z692,Z4208,(R Z7728 u94 94),Z692⟩,⟨(R u22 Z1508 22),Z5016,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2366,Z5939,Z2366,Z2366⟩,⟨(R u127 Z3257 127),Z6944,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z88,Z3593,Z7150,Z88⟩,⟨Z939,(R Z4554 u102 102),Z939,Z939⟩,⟨(R u116 Z1863 116),Z5246,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6300,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3813,(R (R (R Z7406 u44 44) u88 88) u108 108),(R u15 Z320 15)⟩,⟨Z1167,(R Z4750 u72 72),Z1167,Z1167⟩,⟨Z2029,Z5653,Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R (R Z6636 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z562,Z4064,(R Z7562 u88 88),Z562⟩,⟨Z1399,(R Z4876 u72 72),Z1399,Z1399⟩,⟨Z2187,(R Z5791 u102 102),Z2187,Z2187⟩,⟨(R u127 Z3151 127),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4320,Z7753,(R Z723 u94 94)⟩,⟨Z1606,Z5040,Z1606,Z1606⟩,⟨(R Z2398 u102 102),(R (R Z6010 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 (R u120 Z3295 120) 127),Z6972,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨Z158,Z3641,(R (R Z7197 u44 44) u108 108),Z158⟩,⟨Z978,(R Z4600 u102 102),Z978,Z978⟩,⟨(R Z1918 u102 102),(R Z5281 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u120 (R u116 Z2690 116) 120),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u120 (R u116 Z2690 116) 120),(R u120 (R u116 Z2690 116) 120)⟩⟩,⟨⟨Z379,Z3868,Z7454,Z379⟩,⟨(R u22 Z1196 22),(R Z4777 u72 72),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u120 Z2073 120),Z5712,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2979,Z6713,Z2979,Z2979⟩⟩,⟨⟨Z608,Z4116,Z7644,Z608⟩,⟨Z1427,Z4908,Z1427,Z1427⟩,⟨Z2318,Z5818,Z2318,Z2318⟩,⟨Z3197,(R (R Z6869 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z748 79),Z4368,Z7797,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5129 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2478,Z6078,Z2478,Z2478⟩,⟨Z3357,Z6994,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,Z7023,(R u65 Z27 65)⟩,⟨(R u79 Z785 79),(R Z4480 u102 102),Z7839,(R u79 Z785 79)⟩,⟨Z1786,Z5166,Z1786,Z1786⟩,⟨(R u113 Z2531 113),Z6155,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3697,(R (R Z7273 u44 44) u108 108),(R u1 Z200 1)⟩,⟨(R Z1072 u86 86),Z4656,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1940,Z5460,Z1940,Z1940⟩,⟨Z2753,(R Z6526 u94 94),Z2753,Z2753⟩⟩,⟨⟨Z486,(R Z3984 u72 72),(R (R Z7514 u88 88) u94 94),Z486⟩,⟨(R u90 Z1324 90),(R Z4828 u72 72),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2135,Z5743,Z2135,Z2135⟩,⟨(R u63 Z3036 63),(R (R Z6759 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4168,(R (R (R Z7700 u44 44) u94 94) u108 108),(R u79 Z659 79)⟩,⟨Z1469,Z4990,Z1469,Z1469⟩,⟨Z2354,Z5853,Z2354,Z2354⟩,⟨(R u63 Z3239 63),Z6909,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R (R (R Z7123 u44 44) u94 94) u108 108),(R u1 Z45 1)⟩,⟨(R u22 Z877 22),Z4526,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1818,Z5211,Z1818,Z1818⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6228,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u22 Z263 22),Z3756,(R (R (R Z7348 u44 44) u94 94) u108 108),(R u22 Z263 22)⟩,⟨(R u22 Z1090 22),Z4716,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z1999,Z5607,Z1999,Z1999⟩,⟨(R u127 Z2850 127),(R (R Z6584 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4028 u72 72),(R Z7542 u88 88),(R u15 Z518 15)⟩,⟨Z1369,(R Z4857 u72 72),Z1369,Z1369⟩,⟨Z2169,Z5770,Z2169,Z2169⟩,⟨(R (R Z3096 u44 44) u52 52),(R (R (R Z6801 u44 44) u88 88) u108 108),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z696,(R Z4218 u102 102),(R (R Z7736 u44 44) u108 108),Z696⟩,⟨(R u22 Z1515 22),(R Z5022 u102 102),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2377,(R Z5974 u88 88),Z2377,Z2377⟩,⟨(R u127 Z3261 127),(R Z6949 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R (R Z7166 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z952,Z4568,Z952,Z952⟩,⟨Z1874,Z5257,Z1874,Z1874⟩,⟨(R u113 Z2633 113),(R (R Z6330 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3847,(R (R Z7429 u44 44) u108 108),(R u79 Z344 79)⟩,⟨(R Z1177 u88 88),(R Z4756 u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2034,Z5662,Z2034,Z2034⟩,⟨(R u113 Z2943 113),Z6658,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z579,Z4078,(R Z7586 u94 94),Z579⟩,⟨Z1403,(R Z4881 u72 72),Z1403,Z1403⟩,⟨(R Z2214 u44 44),(R Z5796 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3162 127),Z6840,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4328,(R (R Z7759 u44 44) u108 108),(R u15 Z730 15)⟩,⟨Z1630,Z5047,Z1630,Z1630⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6022,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u120 Z3299 120) 127),Z6980,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨Z162,Z3647,(R Z7207 u88 88),Z162⟩,⟨Z987,(R Z4608 u102 102),Z987,Z987⟩,⟨Z1923,Z5288,Z1923,Z1923⟩,⟨(R u116 Z2697 116),Z6416,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u1 Z426 1),Z3876,(R (R Z7481 u44 44) u108 108),(R u1 Z426 1)⟩,⟨Z1248,(R Z4782 u72 72),Z1248,Z1248⟩,⟨Z2086,(R Z5717 u102 102),Z2086,Z2086⟩,⟨(R u90 Z2995 90),Z6719,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z615 u108 108),Z4124,Z7656,(R Z615 u108 108)⟩,⟨(R u90 Z1432 90),Z4924,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2327,Z5824,Z2327,Z2327⟩,⟨Z3203,(R (R Z6874 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z752 79),Z4428,(R (R Z7803 u44 44) u108 108),(R u79 Z752 79)⟩,⟨Z1712,(R Z5139 u102 102),Z1712,Z1712⟩,⟨(R Z2502 u108 108),(R (R Z6084 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3395,Z6999,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3420,Z7010,(R u1 Z8 1)⟩,⟨Z758,Z4448,(R (R Z7810 u44 44) u108 108),Z758⟩,⟨Z1735,Z5150,Z1735,Z1735⟩,⟨(R u49 Z2511 49),Z6104,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z176,Z3665,(R Z7238 u94 94),Z176⟩,⟨(R u116 Z1011 116),Z4626,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z1929,Z5309,Z1929,Z1929⟩,⟨(R u49 Z2719 49),Z6444,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3882,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u65 Z447 65)⟩,⟨(R u90 Z1264 90),(R Z4803 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2110,Z5726,Z2110,Z2110⟩,⟨(R u90 Z3006 90),Z6727,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4142,(R (R Z7673 u44 44) u108 108),(R u15 Z621 15)⟩,⟨Z1437,Z4933,Z1437,Z1437⟩,⟨Z2342,Z5831,Z2342,Z2342⟩,⟨Z3215,Z6886,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,Z7032,(R u65 Z32 65)⟩,⟨(R u79 Z794 79),Z4498,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1797,Z5172,Z1797,Z1797⟩,⟨(R u113 Z2536 113),Z6184,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3716,(R (R Z7286 u44 44) u108 108),(R u65 Z225 65)⟩,⟨(R u22 Z1079 22),Z4676,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1945,Z5483,Z1945,Z1945⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6550 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z496,(R Z4002 u72 72),(R (R Z7521 u88 88) u94 94),Z496⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z4838 u72 72),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2144,(R Z5757 u102 102),Z2144,Z2144⟩,⟨(R u127 Z3051 127),(R (R Z6774 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z677,Z4184,(R Z7710 u94 94),Z677⟩,⟨(R Z1495 u94 94),Z5008,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2359,Z5862,Z2359,Z2359⟩,⟨(R u127 Z3249 127),(R Z6921 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,Z7129,(R u65 Z66 65)⟩,⟨Z917,Z4536,Z917,Z917⟩,⟨(R (R Z1839 u44 44) u52 52),Z5218,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u113 Z2574 113),Z6264,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3762,(R (R Z7378 u44 44) u108 108),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u22 Z1095 22),(R Z4736 u72 72),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2016,Z5626,Z2016,Z2016⟩,⟨(R u120 (R u116 Z2896 116) 120),Z6608,(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4044 u72 72),(R Z7548 u88 88),(R u79 Z544 79)⟩,⟨Z1382,(R Z4863 u72 72),Z1382,Z1382⟩,⟨Z2180,Z5779,Z2180,Z2180⟩,⟨(R u116 Z3115 116),Z6822,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z712,Z4236,(R (R Z7743 u44 44) u108 108),Z712⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5031,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2386,Z5990,Z2386,Z2386⟩,⟨(R u63 Z3270 63),(R Z6955 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R Z7188 u88 88),(R u65 Z126 65)⟩,⟨Z969,Z4584,Z969,Z969⟩,⟨Z1894,Z5266,Z1894,Z1894⟩,⟨(R u120 (R u116 Z2679 116) 120),(R (R Z6357 u88 88) u94 94),(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩⟩,⟨⟨Z369,Z3859,(R Z7437 u94 94),Z369⟩,⟨(R u22 Z1184 22),(R Z4769 u72 72),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2043,Z5693,Z2043,Z2043⟩,⟨(R u113 Z2955 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z589 u44 44),Z4090,(R (R Z7623 u44 44) u108 108),(R Z589 u44 44)⟩,⟨Z1414,(R Z4889 u72 72),Z1414,Z1414⟩,⟨(R Z2236 u108 108),(R Z5803 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3175,Z6847,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z741 15),Z4344,(R (R Z7777 u44 44) u108 108),(R u15 Z741 15)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5072,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6059 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3323,(R Z6986 u94 94),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,Z7015,(R u65 Z20 65)⟩,⟨(R u15 Z762 15),Z4464,Z7817,(R u15 Z762 15)⟩,⟨(R Z1759 u102 102),Z5156,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2524 49),Z6132,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3680,(R (R (R Z7243 u44 44) u94 94) u108 108),(R Z188 u72 72)⟩,⟨Z1023,Z4634,Z1023,Z1023⟩,⟨Z1933,Z5450,Z1933,Z1933⟩,⟨(R u113 Z2733 113),Z6477,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z455,Z3886,(R Z7504 u88 88),Z455⟩,⟨Z1274,(R Z4807 u72 72),Z1274,Z1274⟩,⟨Z2116,Z5731,Z2116,Z2116⟩,⟨(R u90 Z3010 90),Z6742,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z645 79),Z4150,(R Z7689 u94 94),(R u79 Z645 79)⟩,⟨Z1447,Z4959,Z1447,Z1447⟩,⟨Z2347,Z5838,Z2347,Z2347⟩,⟨(R Z3225 u94 94),Z6893,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R Z7071 u94 94),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4512,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1808,Z5179,Z1808,Z1808⟩,⟨(R u113 Z2540 113),Z6200,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3724,(R Z7307 u88 88),(R u65 Z233 65)⟩,⟨(R u22 Z1083 22),Z4692,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1978,Z5587,Z1978,Z1978⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6563,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z500,(R Z4008 u72 72),(R Z7527 u88 88),Z500⟩,⟨(R (R u90 Z1340 90) u94 94),(R Z4849 u72 72),(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨Z2154,Z5762,Z2154,Z2154⟩,⟨(R u127 Z3062 127),Z6783,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,Z4196,(R (R (R Z7723 u44 44) u94 94) u108 108),Z689⟩,⟨(R u22 Z1502 22),Z5013,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2363,(R Z5911 u94 94),Z2363,Z2363⟩,⟨(R u127 Z3253 127),Z6936,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3581,Z7146,(R u65 Z70 65)⟩,⟨Z935,Z4548,Z935,Z935⟩,⟨(R u116 Z1854 116),Z5237,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u49 Z2607 49),(R (R Z6276 u44 44) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z300,Z3767,(R (R Z7400 u88 88) u94 94),Z300⟩,⟨Z1133,(R Z4744 u72 72),Z1133,Z1133⟩,⟨Z2025,Z5633,Z2025,Z2025⟩,⟨Z2912,Z6623,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z555 79),Z4052,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u79 Z555 79)⟩,⟨Z1392,(R (R Z4869 u72 72) u102 102),Z1392,Z1392⟩,⟨(R Z2184 u108 108),Z5785,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3127 63),(R Z6831 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4250,(R (R Z7749 u44 44) u108 108),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5036,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2395 u102 102),Z5999,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R (R Z6966 u44 44) u108 108),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,Z7193,(R u65 Z130 65)⟩,⟨Z973,(R Z4592 u102 102),Z973,Z973⟩,⟨Z1912,Z5272,Z1912,Z1912⟩,⟨(R u120 (R u116 Z2684 116) 120),(R Z6366 u88 88),(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩⟩,⟨⟨Z376,Z3863,Z7446,Z376⟩,⟨Z1190,(R Z4774 u72 72),Z1190,Z1190⟩,⟨Z2061,Z5709,Z2061,Z2061⟩,⟨Z2965,(R (R Z6688 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z599,Z4100,(R Z7637 u94 94),Z599⟩,⟨(R u90 Z1423 90),(R Z4897 u72 72),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2241,(R Z5812 u102 102),Z2241,Z2241⟩,⟨Z3194,Z6861,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z745 79),Z4356,(R (R Z7789 u44 44) u108 108),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5098,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2475 u44 44),Z6071,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3328,(R Z6991 u94 94),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,Z7020,(R u65 Z24 65)⟩,⟨(R u15 Z766 15),Z4472,Z7828,(R u15 Z766 15)⟩,⟨Z1765,(R Z5161 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2528 113),(R (R Z6150 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3686,(R (R Z7267 u44 44) u108 108),(R Z192 u72 72)⟩,⟨Z1064,Z4646,Z1064,Z1064⟩,⟨Z1937,Z5457,Z1937,Z1937⟩,⟨(R u113 Z2744 113),(R (R (R Z6515 u44 44) u94 94) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z483 u26 26),(R Z3978 u72 72),(R Z7511 u88 88),(R Z483 u26 26)⟩,⟨(R u90 Z1318 90),(R Z4812 u72 72),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2131,Z5738,Z2131,Z2131⟩,⟨(R u63 Z3023 63),Z6748,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4158,(R Z7695 u94 94),(R u79 Z656 79)⟩,⟨Z1464,(R Z4982 u102 102),Z1464,Z1464⟩,⟨Z2351,Z5843,Z2351,Z2351⟩,⟨(R u63 Z3233 63),(R Z6903 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R (R (R Z7090 u44 44) u88 88) u108 108),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4520 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1814,Z5189,Z1814,Z1814⟩,⟨(R u49 Z2550 49),(R (R Z6214 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z247,Z3738,(R (R Z7338 u44 44) u108 108),Z247⟩,⟨(R u22 Z1087 22),Z4706,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z1989,Z5602,Z1989,Z1989⟩,⟨(R u127 Z2846 127),Z6580,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4020 u72 72),(R Z7539 u88 88),(R u90 Z505 90)⟩,⟨Z1355,(R Z4853 u72 72),Z1355,Z1355⟩,⟨(R Z2162 u44 44),Z5767,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3092 u44 44) u52 52),Z6791,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨Z693,Z4210,(R Z7732 u94 94),Z693⟩,⟨(R u22 Z1509 22),Z5017,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2367,Z5947,Z2367,Z2367⟩,⟨(R u127 Z3258 127),Z6945,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,Z7151,(R u1 Z91 1)⟩,⟨Z940,(R Z4556 u102 102),Z940,Z940⟩,⟨(R Z1866 u108 108),Z5247,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6306 u94 94),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u79 Z340 79),Z3823,(R Z7409 u88 88),(R u79 Z340 79)⟩,⟨Z1168,(R Z4751 u72 72),Z1168,Z1168⟩,⟨Z2030,(R Z5654 u102 102),Z2030,Z2030⟩,⟨(R u49 Z2930 49),Z6648,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z565,Z4072,(R Z7563 u88 88),Z565⟩,⟨Z1400,(R Z4877 u72 72),Z1400,Z1400⟩,⟨(R Z2188 u108 108),(R Z5792 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3152 127),(R Z6835 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4322,(R (R Z7754 u44 44) u108 108),(R u15 Z726 15)⟩,⟨Z1617,Z5042,Z1617,Z1617⟩,⟨(R Z2399 u102 102),(R (R Z6011 u44 44) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3296 127),Z6973,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z159,Z3642,(R Z7203 u88 88),Z159⟩,⟨Z981,(R Z4602 u102 102),Z981,Z981⟩,⟨(R Z1919 u102 102),(R Z5283 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R u116 Z2691 116) 120),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3873,Z7461,(R u1 Z411 1)⟩,⟨Z1199,(R Z4778 u72 72),Z1199,Z1199⟩,⟨(R (R Z2078 u72 72) u102 102),Z5713,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R Z2989 u26 26),Z6714,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z612,Z4118,Z7645,Z612⟩,⟨Z1428,Z4910,Z1428,Z1428⟩,⟨Z2319,Z5819,Z2319,Z2319⟩,⟨Z3198,Z6870,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z749 79),Z4422,(R (R Z7798 u44 44) u108 108),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5131,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2479 u44 44),Z6080,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3392,Z6995,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,Z7026,(R u65 Z28 65)⟩,⟨(R u79 Z787 79),Z4484,(R (R Z7844 u44 44) u108 108),(R u79 Z787 79)⟩,⟨Z1787,Z5167,Z1787,Z1787⟩,⟨(R u113 Z2532 113),Z6164,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3701,Z7276,(R u1 Z201 1)⟩,⟨(R Z1074 u86 86),Z4658,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1941,Z5462,Z1941,Z1941⟩,⟨(R u22 Z2773 22),Z6539,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u90 Z488 90),(R Z3990 u72 72),(R (R Z7515 u88 88) u94 94),(R u90 Z488 90)⟩,⟨(R u90 Z1328 90),(R Z4833 u72 72),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2136,Z5748,Z2136,Z2136⟩,⟨(R u63 Z3037 63),Z6762,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4172,(R Z7703 u94 94),(R u79 Z660 79)⟩,⟨Z1470,Z4991,Z1470,Z1470⟩,⟨Z2355,Z5855,Z2355,Z2355⟩,⟨(R u63 Z3241 63),Z6910,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R Z7124 u94 94),(R u65 Z62 65)⟩,⟨(R Z888 u26 26),Z4528,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1819,Z5212,Z1819,Z1819⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6232,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨Z265,Z3758,(R Z7351 u94 94),Z265⟩,⟨(R u22 Z1091 22),Z4718,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2001,Z5615,Z2001,Z2001⟩,⟨(R u127 Z2852 127),Z6586,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4030 u72 72),(R Z7544 u88 88),(R u15 Z519 15)⟩,⟨Z1371,(R Z4858 u72 72),Z1371,Z1371⟩,⟨Z2170,Z5773,Z2170,Z2170⟩,⟨(R u116 Z3099 116),(R Z6802 u88 88),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z697,(R Z4220 u102 102),Z7737,Z697⟩,⟨Z1516,(R Z5024 u102 102),Z1516,Z1516⟩,⟨Z2378,Z5978,Z2378,Z2378⟩,⟨(R u127 Z3263 127),(R Z6950 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,Z7169,(R u65 Z115 65)⟩,⟨Z964,Z4570,Z964,Z964⟩,⟨Z1879,Z5258,Z1879,Z1879⟩,⟨(R u113 Z2634 113),(R (R Z6331 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3848,Z7432,(R u79 Z346 79)⟩,⟨(R Z1179 u88 88),(R Z4757 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2035,(R Z5663 u102 102),Z2035,Z2035⟩,⟨(R u113 Z2946 113),Z6668,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z582,Z4080,(R (R Z7592 u44 44) u108 108),Z582⟩,⟨Z1404,(R Z4882 u72 72),Z1404,Z1404⟩,⟨Z2229,(R Z5797 u102 102),Z2229,Z2229⟩,⟨(R u127 Z3163 127),Z6842,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4330,(R (R Z7761 u44 44) u108 108),(R u15 Z731 15)⟩,⟨Z1631,Z5052,Z1631,Z1631⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6031,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3300 127),(R Z6982 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z164,Z3649,(R Z7208 u88 88),Z164⟩,⟨(R u116 Z1000 116),(R Z4616 u102 102),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1925,Z5298,Z1925,Z1925⟩,⟨Z2700,Z6420,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R (R Z7482 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R Z1257 u26 26),(R Z4783 u72 72),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2087,(R Z5721 u102 102),Z2087,Z2087⟩,⟨Z2997,(R Z6720 u94 94),Z2997,Z2997⟩⟩,⟨⟨(R Z616 u108 108),Z4130,Z7660,(R Z616 u108 108)⟩,⟨(R u90 Z1433 90),Z4926,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2329,Z5826,Z2329,Z2329⟩,⟨Z3208,(R (R Z6876 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z753 79),Z4432,Z7804,(R u79 Z753 79)⟩,⟨Z1723,Z5141,Z1723,Z1723⟩,⟨(R Z2503 u108 108),Z6087,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3397,Z7000,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3432,(R (R Z7011 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z759 15),Z4452,(R (R Z7811 u44 44) u108 108),(R u15 Z759 15)⟩,⟨Z1736,Z5151,Z1736,Z1736⟩,⟨(R u49 Z2513 49),Z6123,(R u49 Z2513 49),(R u49 Z2513 49)⟩⟩,⟨⟨Z181,Z3671,(R Z7239 u94 94),Z181⟩,⟨(R u116 Z1012 116),Z4628,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1930,Z5432,Z1930,Z1930⟩,⟨(R u113 Z2727 113),(R (R Z6474 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3883,(R (R Z7501 u88 88) u94 94),(R u65 Z449 65)⟩,⟨(R u90 Z1265 90),(R (R Z4804 u72 72) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2112,Z5727,Z2112,Z2112⟩,⟨(R u90 Z3007 90),Z6729,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4144,(R (R Z7678 u44 44) u108 108),(R u15 Z622 15)⟩,⟨Z1438,Z4935,Z1438,Z1438⟩,⟨Z2343,Z5833,Z2343,Z2343⟩,⟨Z3217,(R Z6887 u88 88),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z7033,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4500,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1798,Z5174,Z1798,Z1798⟩,⟨(R u113 Z2537 113),(R Z6190 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3718,(R Z7293 u88 88),(R u65 Z226 65)⟩,⟨(R u22 Z1080 22),Z4678,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z1946,Z5484,Z1946,Z1946⟩,⟨Z2806,(R (R Z6551 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u90 Z497 90),(R Z4003 u72 72),(R Z7523 u88 88),(R u90 Z497 90)⟩,⟨(R (R u90 Z1336 90) u94 94),(R Z4841 u72 72),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨Z2145,(R Z5759 u102 102),Z2145,Z2145⟩,⟨(R u127 Z3056 127),(R Z6779 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z682,Z4186,(R Z7711 u94 94),Z682⟩,⟨(R Z1496 u94 94),Z5010,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2360,Z5864,Z2360,Z2360⟩,⟨(R u127 Z3250 127),(R Z6932 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,(R (R Z7132 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z922,Z4538,Z922,Z922⟩,⟨(R u116 Z1847 116),Z5220,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2575 113),Z6272,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3763,(R (R Z7383 u44 44) u108 108),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u22 Z1096 22),(R Z4738 u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2019,Z5627,Z2019,Z2019⟩,⟨(R u120 (R u116 Z2897 116) 120),(R (R Z6611 u44 44) u108 108),(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4046 u72 72),(R Z7550 u88 88),(R u79 Z545 79)⟩,⟨Z1388,(R Z4864 u72 72),Z1388,Z1388⟩,⟨Z2181,Z5781,Z2181,Z2181⟩,⟨(R Z3120 u108 108),(R (R Z6824 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z715,Z4240,Z7744,Z715⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5032,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2387,Z5991,Z2387,Z2387⟩,⟨(R u63 Z3271 63),(R Z6957 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,Z7190,(R u65 Z127 65)⟩,⟨Z970,Z4586,Z970,Z970⟩,⟨Z1896,Z5267,Z1896,Z1896⟩,⟨(R u120 (R u116 Z2680 116) 120),(R (R Z6358 u88 88) u94 94),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩⟩,⟨⟨Z370,Z3860,(R (R (R Z7439 u44 44) u94 94) u108 108),Z370⟩,⟨(R u22 Z1185 22),(R Z4771 u72 72),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2045,Z5694,Z2045,Z2045⟩,⟨(R u113 Z2956 113),(R (R Z6684 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z590 u44 44),Z4092,(R (R Z7625 u44 44) u108 108),(R Z590 u44 44)⟩,⟨(R Z1416 u26 26),(R Z4890 u72 72),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2237 u108 108),(R Z5807 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3177,Z6849,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z742 79),Z4348,(R (R Z7782 u44 44) u108 108),(R u79 Z742 79)⟩,⟨(R Z1657 u88 88),Z5089,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6062,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R (R (R Z6987 u44 44) u94 94) u108 108),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,Z7016,(R u65 Z21 65)⟩,⟨(R u15 Z763 15),Z4466,(R (R Z7818 u44 44) u108 108),(R u15 Z763 15)⟩,⟨(R Z1761 u102 102),(R Z5157 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2525 113),Z6134,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3682,(R Z7246 u94 94),(R Z189 u72 72)⟩,⟨(R u22 Z1025 22),Z4636,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1934,Z5454,Z1934,Z1934⟩,⟨(R u113 Z2738 113),(R Z6495 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z459,Z3915,(R Z7505 u88 88),Z459⟩,⟨Z1287,(R Z4808 u72 72),Z1287,Z1287⟩,⟨Z2121,Z5732,Z2121,Z2121⟩,⟨Z3012,(R (R Z6743 u44 44) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z646 79),Z4152,(R Z7690 u94 94),(R u79 Z646 79)⟩,⟨Z1452,Z4979,Z1452,Z1452⟩,⟨Z2348,Z5839,Z2348,Z2348⟩,⟨(R Z3226 u94 94),Z6899,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R (R Z7077 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4514,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1809,Z5181,Z1809,Z1809⟩,⟨(R u49 Z2546 49),Z6204,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R Z7308 u88 88),(R u65 Z237 65)⟩,⟨(R u22 Z1084 22),Z4694,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1980,Z5598,Z1980,Z1980⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6564,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4010 u72 72),(R Z7529 u88 88),(R u90 Z501 90)⟩,⟨Z1341,(R (R Z4850 u72 72) u102 102),Z1341,Z1341⟩,⟨Z2155,Z5763,Z2155,Z2155⟩,⟨(R u127 Z3063 127),Z6785,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,Z4204,(R (R (R Z7725 u44 44) u94 94) u108 108),Z690⟩,⟨Z1503,Z5014,Z1503,Z1503⟩,⟨Z2364,Z5915,Z2364,Z2364⟩,⟨(R u127 Z3254 127),Z6939,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R (R Z7147 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z937,Z4550,Z937,Z937⟩,⟨(R u116 Z1856 116),(R Z5238 u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u49 Z2610 49),Z6287,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3773,(R Z7401 u88 88),(R u15 Z308 15)⟩,⟨Z1153,(R Z4746 u72 72),Z1153,Z1153⟩,⟨Z2027,Z5639,Z2027,Z2027⟩,⟨(R u49 Z2917 49),Z6624,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z556 79),Z4056,(R (R (R Z7559 u44 44) u88 88) u108 108),(R u79 Z556 79)⟩,⟨Z1393,(R (R Z4872 u72 72) u102 102),Z1393,Z1393⟩,⟨(R Z2185 u108 108),(R Z5789 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3128 63),(R Z6832 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4252,Z7750,(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5037,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2396 u102 102),Z6002,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3293 127),Z6969,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z7194,Z141⟩,⟨Z975,(R Z4594 u102 102),Z975,Z975⟩,⟨Z1913,Z5273,Z1913,Z1913⟩,⟨(R u120 (R u116 Z2685 116) 120),(R Z6368 u88 88),(R u120 (R u116 Z2685 116) 120),(R u120 (R u116 Z2685 116) 120)⟩⟩,⟨⟨Z377,Z3864,(R (R Z7448 u44 44) u108 108),Z377⟩,⟨(R u22 Z1193 22),(R (R Z4775 u72 72) u102 102),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u120 Z2062 120),Z5710,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z2976,Z6695,Z2976,Z2976⟩⟩,⟨⟨Z603,Z4104,(R Z7641 u94 94),Z603⟩,⟨(R u90 Z1424 90),(R Z4899 u72 72),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2295,(R Z5813 u102 102),Z2295,Z2295⟩,⟨Z3195,(R (R Z6864 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z746 79),Z4364,(R (R Z7790 u44 44) u108 108),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5116,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2476 u44 44),Z6072,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3352,Z6992,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,Z7021,(R u65 Z25 65)⟩,⟨(R u15 Z767 15),Z4476,(R (R Z7833 u44 44) u108 108),(R u15 Z767 15)⟩,⟨Z1770,(R Z5164 u102 102),Z1770,Z1770⟩,⟨(R u113 Z2529 113),(R (R Z6151 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3688,Z7268,(R Z193 u72 72)⟩,⟨(R Z1070 u86 86),Z4648,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1938,Z5458,Z1938,Z1938⟩,⟨(R u113 Z2745 113),(R (R (R Z6516 u44 44) u94 94) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z484 u26 26),(R Z3980 u72 72),(R (R Z7512 u88 88) u94 94),(R Z484 u26 26)⟩,⟨(R u90 Z1322 90),(R Z4826 u72 72),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2133,Z5739,Z2133,Z2133⟩,⟨(R u63 Z3024 63),Z6749,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4160,(R Z7696 u94 94),(R u79 Z657 79)⟩,⟨Z1465,Z4984,Z1465,Z1465⟩,⟨Z2352,Z5845,Z2352,Z2352⟩,⟨(R u63 Z3234 63),Z6905,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,(R Z7091 u88 88),(R u1 Z43 1)⟩,⟨Z864,Z4522,Z864,Z864⟩,⟨Z1815,Z5209,Z1815,Z1815⟩,⟨(R u49 Z2551 49),(R (R Z6215 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3739,(R Z7343 u94 94),(R u22 Z261 22)⟩,⟨(R u22 Z1088 22),Z4708,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1990,Z5603,Z1990,Z1990⟩,⟨(R u127 Z2847 127),(R (R Z6582 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z507,(R Z4022 u72 72),(R Z7540 u88 88),Z507⟩,⟨Z1364,(R Z4854 u72 72),Z1364,Z1364⟩,⟨Z2167,Z5768,Z2167,Z2167⟩,⟨(R Z3093 u52 52),(R Z6794 u88 88),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z694,Z4212,Z7733,Z694⟩,⟨Z1510,Z5019,Z1510,Z1510⟩,⟨Z2368,Z5960,Z2368,Z2368⟩,⟨(R u127 Z3259 127),(R Z6947 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,(R (R Z7158 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z941,Z4560,Z941,Z941⟩,⟨Z1871,Z5248,Z1871,Z1871⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6311,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,(R Z7423 u94 94),(R u79 Z341 79)⟩,⟨Z1174,(R Z4753 u72 72),Z1174,Z1174⟩,⟨Z2031,Z5656,Z2031,Z2031⟩,⟨(R u49 Z2932 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z568,Z4074,(R Z7566 u88 88),Z568⟩,⟨Z1401,(R Z4878 u72 72),Z1401,Z1401⟩,⟨Z2189,(R Z5794 u102 102),Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z6837 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4324,Z7755,(R u15 Z727 15)⟩,⟨Z1627,Z5043,Z1627,Z1627⟩,⟨(R Z2400 u102 102),(R (R Z6012 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3297 127),Z6974,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z160,Z3644,(R (R Z7204 u88 88) u94 94),Z160⟩,⟨Z982,(R Z4604 u102 102),Z982,Z982⟩,⟨(R Z1920 u102 102),Z5285,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 (R u116 Z2692 116) 120),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u120 (R u116 Z2692 116) 120),(R u120 (R u116 Z2692 116) 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R (R Z7474 u44 44) u108 108),(R u1 Z414 1)⟩,⟨Z1235,(R Z4779 u72 72),Z1235,Z1235⟩,⟨Z2083,Z5715,Z2083,Z2083⟩,⟨(R Z2990 u26 26),Z6716,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z613 u108 108),Z4120,(R (R Z7647 u44 44) u108 108),(R Z613 u108 108)⟩,⟨Z1430,Z4914,Z1430,Z1430⟩,⟨Z2321,Z5822,Z2321,Z2321⟩,⟨Z3200,Z6872,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z750 79),Z4424,Z7799,(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5136,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2496,(R (R Z6082 u44 44) u108 108),Z2496,Z2496⟩,⟨Z3393,(R (R Z6996 u44 44) u108 108),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3465,(R (R Z7027 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u79 Z788 79),Z4488,(R (R Z7845 u44 44) u108 108),(R u79 Z788 79)⟩,⟨Z1788,Z5168,Z1788,Z1788⟩,⟨(R u113 Z2533 113),Z6172,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3703,(R (R Z7278 u44 44) u108 108),(R u1 Z206 1)⟩,⟨Z1075,Z4660,Z1075,Z1075⟩,⟨Z1942,Z5463,Z1942,Z1942⟩,⟨(R Z2774 u56 56),Z6540,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z489,(R Z3992 u72 72),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),Z489⟩,⟨(R u90 Z1329 90),(R Z4834 u72 72),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2141,(R Z5753 u102 102),Z2141,Z2141⟩,⟨(R u127 Z3045 127),Z6764,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z669,Z4174,(R Z7706 u94 94),Z669⟩,⟨Z1471,Z5002,Z1471,Z1471⟩,⟨Z2356,Z5856,Z2356,Z2356⟩,⟨(R u63 Z3242 63),(R (R Z6912 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,(R Z7126 u94 94),(R u65 Z63 65)⟩,⟨(R u90 Z904 90),Z4530,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1822,(R Z5213 u102 102),Z1822,Z1822⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6236,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u22 Z267 22),Z3759,(R (R Z7357 u44 44) u108 108),(R u22 Z267 22)⟩,⟨(R u22 Z1092 22),Z4720,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2002,(R Z5620 u102 102),Z2002,Z2002⟩,⟨(R u120 (R u116 Z2886 116) 120),Z6594,(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4032 u72 72),(R Z7545 u88 88),(R u15 Z531 15)⟩,⟨Z1375,(R (R Z4859 u72 72) u102 102),Z1375,Z1375⟩,⟨Z2171,Z5774,Z2171,Z2171⟩,⟨(R u116 Z3106 116),(R Z6804 u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z702,Z4224,Z7740,Z702⟩,⟨(R u22 Z1520 22),(R Z5027 u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2380,(R Z5985 u94 94),Z2380,Z2380⟩,⟨(R u63 Z3265 63),(R Z6951 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,Z7173,(R u65 Z116 65)⟩,⟨Z965,Z4572,Z965,Z965⟩,⟨Z1880,(R Z5259 u102 102),Z1880,Z1880⟩,⟨(R u113 Z2635 113),(R (R Z6332 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3849,(R Z7434 u94 94),(R Z349 u72 72)⟩,⟨(R Z1180 u88 88),(R Z4758 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2037,(R Z5679 u102 102),Z2037,Z2037⟩,⟨(R u113 Z2947 113),Z6670,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z586,Z4084,Z7595,Z586⟩,⟨Z1411,(R Z4883 u72 72),Z1411,Z1411⟩,⟨Z2230,(R Z5798 u102 102),Z2230,Z2230⟩,⟨(R u127 Z3164 127),(R (R Z6843 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4332,(R (R Z7762 u44 44) u108 108),(R u15 Z732 15)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5058,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6034,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R Z6983 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z165,Z3656,(R (R (R Z7210 u44 44) u88 88) u108 108),Z165⟩,⟨Z1004,(R Z4620 u102 102),Z1004,Z1004⟩,⟨Z1926,Z5299,Z1926,Z1926⟩,⟨(R u49 Z2701 49),Z6424,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,Z7485,(R u65 Z437 65)⟩,⟨(R Z1259 u26 26),(R Z4800 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2104,(R Z5723 u102 102),Z2104,Z2104⟩,⟨(R u90 Z2998 90),Z6721,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z617 u108 108),Z4132,(R (R Z7662 u44 44) u108 108),(R Z617 u108 108)⟩,⟨(R u90 Z1434 90),Z4927,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2331,Z5827,Z2331,Z2331⟩,⟨Z3209,(R (R Z6877 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z754 79),(R Z4436 u102 102),Z7806,(R u79 Z754 79)⟩,⟨Z1729,Z5146,Z1729,Z1729⟩,⟨Z2504,Z6095,Z2504,Z2504⟩,⟨Z3412,Z7007,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30414 ok30414)
