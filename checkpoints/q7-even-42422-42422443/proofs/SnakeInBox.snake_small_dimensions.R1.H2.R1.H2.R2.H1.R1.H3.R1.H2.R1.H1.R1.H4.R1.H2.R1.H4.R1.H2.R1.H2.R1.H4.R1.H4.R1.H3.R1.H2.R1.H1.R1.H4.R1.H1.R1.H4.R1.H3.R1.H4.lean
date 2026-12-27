import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s33541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 7674674287159932289060) (lf 57349)) (node (lf 319523) (lf 6715317483540607893520) (lf 319523) (lf 319523)) (node (lf 68723570810925) (lf 94563771875372) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282196222757368004648) (lf 936849883938816056) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 2885902347) (lf 3375481) (lf 882806686598266936) (lf 2885902347)) (node (lf 1044936279962468516) (lf 774704900767711256) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436432397) (lf 1080963974181027894) (lf 5436432397) (lf 5436432397)) (node (lf 7986896979) (lf 1004423677276291154) (lf 7986896979) (lf 7986896979))) (node (node (lf 82814444134824463330082835) (lf 113262784528408) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816485367955) (lf 756690503600504860) (lf 102816485367955) (lf 102816485367955)) (node (lf 14161584277) (lf 107758515421192) (lf 14161584277) (lf 14161584277)) (node (lf 2072701) (lf 7674512144379207122956) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 107214598225974) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 828762948696850582) (lf 6715425583125804515368) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 106390194929471084095471648) (lf 990873288258060308) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3277077) (lf 7231862348601457147924) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3342673) (lf 8117450188125295378468) (lf 1335435)) (node (lf 99517145063557) (lf 9297915697060171284496) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 9298239971626505338924) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 120952655151164) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946263557) (lf 3506559) (lf 8117459206319666413624) (lf 1946263557)) (node (lf 1417261) (lf 92365419511832) (lf 1417261) (lf 1417261)) (node (lf 61028197556295) (lf 113256140750912) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867109) (lf 882782497342062600) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 29138736029701) (lf 878304192388087836) (lf 29138736029701) (lf 29138736029701)) (node (lf 33538661834789) (lf 810733699129049116) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 1004384090159480844) (lf 1794139) (lf 1794139)) (node (lf 1056863) (lf 7231871351402665394188) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230805) (lf 10939531328) (lf 121506572230805) (lf 121506572230805)) (node (lf 35737953542185) (lf 837761897721184296) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990887) (lf 936838887815766052) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 7305739396888977145876) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 7674674288259443916838) (lf 11074117765)) (node (lf 127005875314855) (lf 810727105817378832) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503843527) (lf 1080962874132135988) (lf 15503843527) (lf 15503843527)) (node (lf 138554573095084) (lf 1044942872669577284) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 1171471) (lf 819744752043212816) (lf 990899676335603772) (lf 1171471)) (node (lf 95119165653132) (lf 98962489376792) (lf 95119165653132) (lf 95119165653132)) (node (lf 5436465169) (lf 113256140816462) (lf 5436465169) (lf 5436465169)) (node (lf 8121147479) (lf 936839987327189000) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 981891932425502760) (lf 3691192343) (lf 3691192343)) (node (lf 101716973740197) (lf 9297996768450533867548) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675210) (lf 1004411577950584844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958111) (lf 7674674273965792755724) (lf 1958111) (lf 1958111))) (node (node (lf 221199) (lf 119859854393430) (lf 221199) (lf 221199)) (node (lf 12416614568) (lf 981877084186689576) (lf 12416614568) (lf 12416614568)) (node (lf 1908965) (lf 1004411579695415334) (lf 1908965) (lf 1908965)) (node (lf 3457325) (lf 8117450179329202356244) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 909820588183748650) (lf 11208417415)) (node (lf 57727112241161) (lf 927820694518611984) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181295691) (lf 837769592691966006) (lf 7181295691) (lf 7181295691)) (node (lf 62129856913489) (lf 945866978798223434) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361882121) (lf 107212048367632) (lf 7674755369545411149892) (lf 44531361882121)) (node (lf 4362412049) (lf 138546787123224) (lf 4362412049) (lf 4362412049)) (node (lf 50033618214931) (lf 1135026961187274842) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615731) (lf 114354578489352) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959660571) (lf 107213927415852) (lf 3959660571) (lf 3959660571)) (node (lf 31339772796967) (lf 85769960816668) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441861148) (lf 1004393986301149204) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3187075) (lf 8560172032700990390284) (lf 3187075) (lf 3187075))) (node (node (lf 1826959) (lf 1135039060579942512) (lf 1826959) (lf 1826959)) (node (lf 35738222026805) (lf 810742498980167724) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577798375) (lf 1099000916034355242) (lf 16577798375) (lf 16577798375)) (node (lf 3326269) (lf 7305676355290286866468) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 882795691481989156) (lf 155659)) (node (lf 1368227) (lf 8855139796094808195088) (lf 1368227) (lf 1368227)) (node (lf 95509714816837451367415836) (lf 1135001672419377196) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 132506789404841) (lf 1044936275599810616) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476770955) (lf 3506553) (lf 990893079265771576) (lf 11476770955)) (node (lf 1400875) (lf 85767678558232) (lf 1400875) (lf 1400875)) (node (lf 6241787973) (lf 102262634971194) (lf 6241787973) (lf 6241787973)) (node (lf 16577896691) (lf 1099000918718709842) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 13087014936) (lf 14161191059) (lf 14161191059)) (node (lf 133603213631667) (lf 8855193845887406506012) (lf 133603213631667) (lf 133603213631667)) (node (lf 2007237) (lf 122609103093768) (lf 2007237) (lf 2007237)) (node (lf 14020102025499227619388) (lf 6789140486433576091660) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 51129505521685) (lf 107214598504502) (lf 51129505521685) (lf 51129505521685)) (node (lf 1107986125593821334) (lf 810740297675210792) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 942181) (lf 1099000914557960212) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 8560027921910960783380) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3277139) (lf 8117477209723059650596) (lf 1089541)) (node (lf 6641602578041397330052) (lf 774698305040252944) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 8855256909476329340980) (lf 1728707) (lf 1728707)) (node (lf 16980517099) (lf 134155384815676) (lf 16980517099) (lf 16980517099))) (node (node (lf 95117487743115) (lf 107214463729699) (lf 8560199078488010473528) (lf 95117487743115)) (node (lf 33538124898341) (lf 810742494416699416) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929465358) (lf 6443155520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724936101522781798452) (lf 738671705165299720) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10182836931262867980292) (lf 981891931620196380) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64324987412517) (lf 810733702887145500) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626072694859) (lf 1004393985764278284) (lf 67626072694859) (lf 67626072694859)) (node (lf 974959) (lf 765688906493804556) (lf 974959) (lf 974959))) (node (node (lf 121506840682637) (lf 8053588003) (lf 121506840682637) (lf 121506840682637)) (node (lf 66524279119913) (lf 981877083783823400) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925283) (lf 1004418176631062564) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 8560117993903508357140) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 936839987327369254) (lf 13221798021)) (node (lf 127005875298439) (lf 8855256889685120040976) (lf 127005875298439) (lf 127005875298439)) (node (lf 14027382981) (lf 8855364995867386429492) (lf 14027382981) (lf 14027382981)) (node (lf 7584211023) (lf 1004413780866187334) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 107212047908880) (lf 936859778536783932) (lf 9731956875)) (node (lf 16040386703) (lf 100059853537304) (lf 16040386703) (lf 16040386703)) (node (lf 7584096337) (lf 113257751511118) (lf 7584096337) (lf 7584096337)) (node (lf 7986667575) (lf 990885382684229640) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 107213658980392) (lf 5838921751) (lf 5838921751)) (node (lf 134702322573477) (lf 85768349941788) (lf 134702322573477) (lf 134702322573477)) (node (lf 9224371956382669815962) (lf 1004417075508805644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 9002839847275296391180) (lf 8658067569) (lf 8658067569))) (node (node (lf 516119) (lf 13087211606) (lf 516119) (lf 516119)) (node (lf 32439015923739) (lf 1080956277062631464) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876165) (lf 1004423674323501094) (lf 1876165) (lf 1876165)) (node (lf 3162419) (lf 7748569341049868779540) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13745036271623) (lf 3342697) (lf 7748515309948968140842) (lf 13745036271623)) (node (lf 31338833158153) (lf 1080943082923016208) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033081278475) (lf 100061330014262) (lf 50033081278475) (lf 50033081278475)) (node (lf 8657969233) (lf 1044957722653294666) (lf 8657969233) (lf 8657969233))) (node (node (lf 114908697059469) (lf 107213658325016) (lf 9002947964452679057476) (lf 114908697059469)) (node (lf 1369129474045837328) (lf 1080983764853276696) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 12470512451469747699730) (lf 122606552866852) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255266907) (lf 936856480001851400) (lf 8255266907) (lf 8255266907))) (node (node (lf 3959644171) (lf 107214464008244) (lf 3959644171) (lf 3959644171)) (node (lf 93696104730989123407855654) (lf 1134992876326813724) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353181) (lf 81368088805396) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 7674755338759085572108) (lf 3326211) (lf 3326211))) (node (node (lf 2214830097) (lf 774698303697911824) (lf 2214830097) (lf 2214830097)) (node (lf 33539064504349) (lf 7600878308063751618604) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911015) (lf 909824987639660594) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 8117333094534983532580) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 945846087204700196) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 6641584550441164013584) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575929) (lf 1080958476085805100) (lf 4362575929) (lf 4362575929)) (node (lf 16175145129) (lf 108858027065404) (lf 16175145129) (lf 16175145129))) (node (node (lf 13624369291) (lf 3375485) (lf 7453367412465659838520) (lf 13624369291)) (node (lf 90068884532266470469812234) (lf 85769960259608) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1495245659191197764) (lf 102261024538682) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 16577880275) (lf 1099000919389798492) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 13087211544) (lf 14161240211) (lf 14161240211)) (node (lf 8929043885775664726162) (lf 6715389547731715719196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832672917) (lf 122609640030216) (lf 14832672917) (lf 14832672917)) (node (lf 16980599029) (lf 7453223273088327909388) (lf 16980599029) (lf 16980599029))) (node (node (lf 51131384569869) (lf 981891933633462330) (lf 51131384569869) (lf 51131384569869)) (node (lf 31339772813337) (lf 810740299956912168) (lf 31339772813337) (lf 31339772813337)) (node (lf 843811) (lf 1004403882979688484) (lf 843811) (lf 843811)) (node (lf 3522845) (lf 7231889370199221420052) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 8560226089090658467876) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 774698307187736592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 837768493180338228) (lf 1630279) (lf 1630279)) (node (lf 16175112365) (lf 909834883244310596) (lf 16175112365) (lf 16175112365))) (node (node (lf 95118293082253) (lf 119859854393379) (lf 9002947957855609290808) (lf 95118293082253)) (node (lf 3020201997) (lf 927836086473162776) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092566125297862) (lf 119854821228608) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662517) (lf 828752495148040200) (lf 16443662517) (lf 16443662517))) (node (node (lf 12147925139) (lf 107212853674012) (lf 12147925139) (lf 12147925139)) (node (lf 64325524332597) (lf 819740899860201500) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357961242) (lf 1004400582834143244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105591) (lf 8560054939110678544396) (lf 2105591) (lf 2105591))) (node (node (lf 990879889489084564) (lf 138551552344128) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 66524816023577) (lf 1134999473396121640) (lf 66524816023577) (lf 66524816023577)) (node (lf 8929278100447367282850) (lf 1098968476817285156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 909808493555843092) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 7674737338654227218470) (lf 1543577607)) (node (lf 31338833174565) (lf 837748701971038224) (lf 31338833174565) (lf 31338833174565)) (node (lf 1908935) (lf 981883682867068980) (lf 1908935) (lf 1908935)) (node (lf 16175194319) (lf 1004418178912763974) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171595) (lf 107212048089104) (lf 990906273405468732) (lf 1171595)) (node (lf 15973269646) (lf 102261024309272) (lf 15973269646) (lf 15973269646)) (node (lf 12396716473473078771728) (lf 1080983764853276758) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 66528440393833) (lf 101159096745992) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13745439023113) (lf 878304193461829676) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702322458773) (lf 927827291588378652) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332555816989) (lf 990868890211549196) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 936825693676208140) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 119859854639194) (lf 1319063) (lf 1319063)) (node (lf 94905178124558541550600218) (lf 1134999473396580392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892455) (lf 882798991828877354) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 6789149506826970382372) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740061028098481635332) (lf 3482023) (lf 7674674294856513683506) (lf 9740061028098481635332)) (node (lf 7046897705) (lf 981863891657768976) (lf 7046897705) (lf 7046897705)) (node (lf 120410416439435) (lf 100063611715638) (lf 120410416439435) (lf 120410416439435)) (node (lf 17248952553) (lf 1004418179583852624) (lf 17248952553) (lf 17248952553))) (node (node (lf 114358941237388) (lf 107213926793240) (lf 8117504250012521594950) (lf 114358941237388)) (node (lf 1466419) (lf 8053850136) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 122604941836296) (lf 16309182611) (lf 16309182611)) (node (lf 16980599003) (lf 990906273405468680) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 98966986227764) (lf 10537361547) (lf 10537361547)) (node (lf 101717107957927) (lf 774711499179786280) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 891794096455729172) (lf 778331) (lf 778331)) (node (lf 3260681) (lf 8117504218126684389388) (lf 3260681) (lf 3260681))) (node (node (lf 4362346521) (lf 79169132363792) (lf 4362346521) (lf 4362346521)) (node (lf 68723570860061) (lf 8855256905078282829868) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076870068535266164902) (lf 1098976173398679602) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 801730897652367396) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 7305793448880598712356) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 756683908007133200) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 1080958476085887020) (lf 1597507) (lf 1597507)) (node (lf 1958123) (lf 114355585286204) (lf 1958123) (lf 1958123))) (node (node (lf 1140957189) (lf 3359103) (lf 8560172056890246201400) (lf 1140957189)) (node (lf 102815948431499) (lf 819747494782369816) (lf 102815948431499) (lf 102815948431499)) (node (lf 1695823) (lf 1135009369001033786) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 738667307118723080) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944596496403) (lf 878294296783290396) (lf 15944596496403) (lf 15944596496403)) (node (lf 33538930286643) (lf 8855211860285916020764) (lf 33538930286643) (lf 33538930286643)) (node (lf 47834326425623) (lf 127558314950664) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549853) (lf 8560027917512914272268) (lf 16980549853) (lf 16980549853))) (node (node (lf 85837127663781805736280076) (lf 107214866939962) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 66524816023607) (lf 819747499211669544) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 891802892548751396) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 8117369114535909539860) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 9003056033251550101540) (lf 2483200005)) (node (lf 12282306727) (lf 6862999522521609830416) (lf 12282306727) (lf 12282306727)) (node (lf 12027736550504854511682) (lf 927840484519837748) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1135039063198040236) (lf 945863680263340100) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 774698310208405636) (lf 734172510832263184) (lf 891820483057057852) (lf 774698310208405636)) (node (lf 95119232770189) (lf 1135001672419213336) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092016033906830) (lf 138546787385408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135041812513980596) (lf 990882084149297160) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12147925125) (lf 878304193193394216) (lf 12147925125) (lf 12147925125)) (node (lf 33538661720085) (lf 837755296893321244) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733373595) (lf 122604942229516) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056431) (lf 828739301277106188) (lf 2056431) (lf 2056431))) (node (node (lf 270363) (lf 113262784675918) (lf 270363) (lf 270363)) (node (lf 101717040857256) (lf 981877083784003624) (lf 101717040857256) (lf 101717040857256)) (node (lf 7047258149) (lf 1004403883113906214) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 1044916484390223892) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764852231) (lf 3260771) (lf 828755793951522858) (lf 4764852231)) (node (lf 2751782921) (lf 79171280175120) (lf 2751782921) (lf 2751782921)) (node (lf 1908945) (lf 1080962874669400116) (lf 1908945) (lf 1908945)) (node (lf 16040911055) (lf 1098987168514957382) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695887) (lf 1080943082922598416) (lf 1044956066809086012) (lf 1695887)) (node (lf 7583670313) (lf 113254932676632) (lf 7583670313) (lf 7583670313)) (node (lf 16174948497) (lf 131949449314390) (lf 16174948497) (lf 16174948497)) (node (lf 13872496543863466164280) (lf 936849882931986440) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330428900450345598984) (lf 107213927219244) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9002839869819446395028) (lf 1134992876326535196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389402717) (lf 1098955282677751820) (lf 8389402717) (lf 8389402717)) (node (lf 8657838145) (lf 1098955282677465100) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269903) (lf 13087211616) (lf 1269903) (lf 1269903)) (node (lf 137451504287914) (lf 810742496698466348) (lf 137451504287914) (lf 137451504287914)) (node (lf 7047274535) (lf 1004413778987139114) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 8117315080136474017828) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2885787659) (lf 3277173) (lf 1098976173398392882) (lf 2885787659)) (node (lf 128104447402149) (lf 1134986279256850448) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053962173196812426) (lf 8855419040162426601526) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1990771) (lf 1044957723055947856) (lf 1990771) (lf 1990771))) (node (node (lf 1812111379) (lf 4295254040) (lf 8560280153176907939914) (lf 1812111379)) (node (lf 92487031319405306755432466) (lf 6346436651858344083484) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2007251) (lf 122606686879752) (lf 2007251) (lf 2007251)) (node (lf 16846250203) (lf 6051198665889813790732) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 878304194132918326) (lf 14698111123) (lf 14698111123)) (node (lf 135802102669479) (lf 774711501327269928) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 936830092729516052) (lf 1827023) (lf 1827023)) (node (lf 3195149) (lf 6272631656766815633428) (lf 3195149) (lf 3195149))) (node (node (lf 6510092321) (lf 1134986279256260624) (lf 6510092321) (lf 6510092321)) (node (lf 35738221912093) (lf 837764095133827116) (lf 35738221912093) (lf 35738221912093)) (node (lf 66528037642341) (lf 1004410481391730744) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293509) (lf 828752495416639524) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 8117396144929766834212) (lf 155653)) (node (lf 352291) (lf 6862891436130552741904) (lf 352291) (lf 352291)) (node (lf 68723570810909) (lf 94564442964012) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282196226605860044840) (lf 1004418177973239864) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5033517067) (lf 3408249) (lf 891813885987225656) (lf 5033517067)) (node (lf 127554691580068) (lf 819740897712504856) (lf 127554691580068) (lf 127554691580068)) (node (lf 6241738821) (lf 927843783054721082) (lf 6241738821) (lf 6241738821)) (node (lf 8255332435) (lf 1044950569250971730) (lf 8255332435) (lf 8255332435))) (node (node (lf 10134659219) (lf 10939449368) (lf 10134659219) (lf 10134659219)) (node (lf 133603213615283) (lf 756690505076899868) (lf 133603213615283) (lf 133603213615283)) (node (lf 1810629) (lf 122608700391432) (lf 1810629) (lf 1810629)) (node (lf 68727732084797) (lf 6125057699778824273932) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1286173) (lf 981891933365026870) (lf 1286173) (lf 1286173)) (node (lf 1107986675685277862) (lf 6862999535715749363752) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12987084341976450596896) (lf 1004423673115541524) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293461) (lf 7453223277486374420500) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3162451) (lf 8560172045895129923620) (lf 1597579)) (node (lf 125906229469349) (lf 6641602564839673528336) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 1135001672419835948) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 122610311200828) (lf 16846250187) (lf 16846250187))) (node (node (lf 3020136461) (lf 3539327) (lf 8560181064089500958776) (lf 3020136461)) (node (lf 3020251173) (lf 1080956277062172696) (lf 3020251173) (lf 3020251173)) (node (lf 43435743043599) (lf 1080977167783411776) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867061) (lf 909804095508938760) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182728842672787832836) (lf 107212853215260) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538661834773) (lf 810733700605444124) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398278219) (lf 738667311078342668) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007735) (lf 7674593209172499939340) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230797) (lf 13087014976) (lf 121506572230797) (lf 121506572230797)) (node (lf 35737953542169) (lf 9297996775047603634216) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892547) (lf 936838888822538276) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 7453313349478921994260) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3244381) (lf 8560118003799113007142) (lf 13221601413)) (node (lf 12282290311) (lf 9297969740255699828752) (lf 12282290311) (lf 12282290311)) (node (lf 13893165191) (lf 98964100087860) (lf 13893165191) (lf 13893165191)) (node (lf 1957999) (lf 1044957722250641476) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 837759150552727568) (lf 1044942872669356092) (lf 5301739535)) (node (lf 11476983951) (lf 1080962874132037656) (lf 11476983951) (lf 11476983951)) (node (lf 62128917192783) (lf 113257751429198) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 990883183660941320) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 107213658783784) (lf 5838675991) (lf 5838675991)) (node (lf 101716973740181) (lf 927827290380304412) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191345281055680184474) (lf 909804096918732812) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058960071049438) (lf 7748461250260765179916) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 516123) (lf 10939531350) (lf 516123) (lf 516123)) (node (lf 1531963) (lf 8855419032465845207080) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 1004413778718703654) (lf 16443580645) (lf 16443580645)) (node (lf 3211569) (lf 8560172037099036901396) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355901063) (lf 3228009) (lf 936842186350624810) (lf 13355901063)) (node (lf 3825541157) (lf 8855364976076177129488) (lf 3825541157) (lf 3825541157)) (node (lf 5302214667) (lf 8855274924974350483510) (lf 5302214667) (lf 5302214667)) (node (lf 7584211049) (lf 1004418179181199434) (lf 7584211049) (lf 7584211049))) (node (node (lf 5435957261) (lf 1134996725959720976) (lf 8117477227315245695044) (lf 5435957261)) (node (lf 7583834153) (lf 113257751363608) (lf 7583834153) (lf 7583834153)) (node (lf 63227757748243) (lf 131949449314400) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389615723) (lf 120952453562376) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107144219) (lf 1135014320024813612) (lf 6107144219) (lf 6107144219)) (node (lf 30239992635415) (lf 1134992876326617116) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353243) (lf 1004396185324437524) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 9002893890470824935436) (lf 3219847) (lf 3219847))) (node (node (lf 999887088542466190) (lf 138551552344184) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 35738222026797) (lf 9297969755648862617644) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638257863) (lf 122607492366386) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 7453250307880231714852) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3342667) (lf 891802890870947876) (lf 286739)) (node (lf 1400995) (lf 702640714760290320) (lf 1400995) (lf 1400995)) (node (lf 532543) (lf 927836087681400876) (lf 532543) (lf 532543)) (node (lf 15638257833) (lf 1099000916973879352) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624254603) (lf 3539321) (lf 1044936275599523896) (lf 13624254603)) (node (lf 10994520700901422022666) (lf 981870486713761816) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5436383245) (lf 1135009369000771642) (lf 5436383245) (lf 5436383245)) (node (lf 16846332147) (lf 1044956066809110620) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 131952334995480) (lf 12013723795) (lf 12013723795)) (node (lf 133602945163411) (lf 756690507358601244) (lf 133602945163411) (lf 133602945163411)) (node (lf 1613973) (lf 114355585286152) (lf 1613973) (lf 1613973)) (node (lf 114852675792889672658288700) (lf 738667308729532428) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537050976269) (lf 1135014320695902262) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515577) (lf 8043591156435308150824) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 1004393987374891044) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 9002749779680795328532) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3293523) (lf 9002920925262728740900) (lf 872488965)) (node (lf 8412526040113757855906) (lf 7600833256674315042832) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 819754096281436212) (lf 1613893) (lf 1613893)) (node (lf 16175161517) (lf 891820484734795844) (lf 16175161517) (lf 16175161517))) (node (node (lf 95118293049483) (lf 107214597963811) (lf 7748569360841078079544) (lf 95118293049483)) (node (lf 24741897609229) (lf 819749693805658136) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 131948912230464) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724936103172250566708) (lf 828743699054886920) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10182836931263069331460) (lf 107212853477404) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 64324987412501) (lf 9297969746852769595420) (lf 64324987412501) (lf 64324987412501)) (node (lf 50033349713947) (lf 765688908842614796) (lf 50033349713947) (lf 50033349713947)) (node (lf 974943) (lf 7231889365801174908940) (lf 974943) (lf 974943))) (node (node (lf 121506572181645) (lf 10939727936) (lf 121506572181645) (lf 121506572181645)) (node (lf 66524279119897) (lf 92365419708456) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990851) (lf 990882084351082532) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 9002839851673342902292) (lf 3211559) (lf 3211559)))) (node (node (node (lf 882795696851353733) (lf 3440993) (lf 990883183661121574) (lf 882795696851353733)) (node (lf 8486322021408760414342) (lf 819734305072136208) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630405) (lf 927840487338524724) (lf 1630405) (lf 1630405)) (node (lf 7449960527) (lf 936857580520210502) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956871) (lf 927820693310300176) (lf 990902974870536252) (lf 9731956871)) (node (lf 11409866894) (lf 1080963973643681816) (lf 11409866894) (lf 11409866894)) (node (lf 6510223377) (lf 1080977168320561230) (lf 6510223377) (lf 6510223377)) (node (lf 16577880247) (lf 828760191729549320) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 1135014319756378152) (lf 12282159251) (lf 12282159251)) (node (lf 134702322573461) (lf 1080949679992602652) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810525) (lf 945832893937762316) (lf 1810525) (lf 1810525)) (node (lf 8658067553) (lf 882782497342455820) (lf 8658067553) (lf 8658067553))) (node (node (lf 778263) (lf 138551552344150) (lf 778263) (lf 778263)) (node (lf 67623924949035) (lf 92367030583336) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876133) (lf 1098969576328912934) (lf 1876133) (lf 1876133)) (node (lf 3227955) (lf 8117504222524730900500) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 8560172049193664806954) (lf 13745036271621)) (node (lf 57728185999397) (lf 1134986279256768528) (lf 57728185999397) (lf 57728185999397)) (node (lf 58829979607051) (lf 981884780365217846) (lf 58829979607051) (lf 58829979607051)) (node (lf 13577380161132323209296) (lf 1098989367538212938) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 114909770817677) (lf 94560953065496) (lf 8560280149878373056580) (lf 114909770817677)) (node (lf 1369155863667114024) (lf 119854821228568) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 12470512453668770955282) (lf 122606687084582) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255135803) (lf 990899676335603720) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107127819) (lf 981891933230809140) (lf 6107127819) (lf 6107127819)) (node (lf 93696104730989123407855638) (lf 6641602578033813061672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297944732) (lf 122605479100436) (lf 138553297944732) (lf 138553297944732)) (node (lf 3350935) (lf 8117477196528920117260) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 810727101253746704) (lf 4362346525) (lf 4362346525)) (node (lf 68723570860085) (lf 819749695953223724) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781959) (lf 1004413779524010034) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 8560054952304818077732) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 990882084149493796) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 6862945479326081286160) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575905) (lf 1135001672419557420) (lf 4362575905) (lf 4362575905)) (node (lf 1080992019110461608) (lf 122608834625596) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624500363) (lf 3391869) (lf 7674728341350577111096) (lf 13624500363)) (node (lf 12550774955) (lf 1134992876326060056) (lf 12550774955) (lf 12550774955)) (node (lf 1495239061718728716) (lf 9298140900131284402234) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16577880243) (lf 1099005860212703327) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 138551552344088) (lf 14161436819) (lf 14161436819)) (node (lf 8929061900174174208146) (lf 774704902110019612) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443285653) (lf 120952655151112) (lf 16443285653) (lf 16443285653)) (node (lf 16980599005) (lf 7674584201973245181964) (lf 16980599005) (lf 16980599005))) (node (node (lf 85835946946058649289785356) (lf 107214866743354) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 66524279136309) (lf 9297969753449839362088) (lf 66524279136309) (lf 66524279136309)) (node (lf 106994141370981130044981282) (lf 122606552842276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 8117333085738890510356) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 9002947946860493013028) (lf 1409392645)) (node (lf 1368103) (lf 8855211853688846254096) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 8855274923874838855732) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980517037) (lf 1004413780731969604) (lf 16980517037) (lf 16980517037))) (node (node (lf 95118293049477) (lf 13087014947) (lf 8560280143281303289912) (lf 95118293049477)) (node (lf 4094009357) (lf 94564442800152) (lf 4094009357) (lf 4094009357)) (node (lf 8191291231262545068174) (lf 1135026961187029056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980549861) (lf 90163980304392) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516339626117) (lf 1135014318951071772) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638464533) (lf 8855256896282189807644) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357895706) (lf 828739303625916428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105583) (lf 9002776796880513089548) (lf 2105583) (lf 2105583))) (node (node (lf 990879889489084556) (lf 113262784593998) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 66524279021593) (lf 927833887987056680) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876069) (lf 1099000915631702052) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 936830091722719252) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 8117477210822571278374) (lf 2617319431)) (node (lf 22542605918217) (lf 837748703581650960) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712325) (lf 1080962874132398132) (lf 1712325) (lf 1712325)) (node (lf 1974511) (lf 990900776048754758) (lf 1974511) (lf 1974511))) (node (node (lf 13892706443) (lf 981874338628845584) (lf 1044949469739221052) (lf 13892706443)) (node (lf 130853293572238) (lf 1080966172666970136) (lf 130853293572238) (lf 130853293572238)) (node (lf 16174948559) (lf 131948912312406) (lf 16174948559) (lf 16174948559)) (node (lf 70926621122665) (lf 882806686598234120) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 18143619751945) (lf 107213926957100) (lf 18143619751945) (lf 18143619751945)) (node (lf 828761849185206420) (lf 85768350122012) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8389369947) (lf 1004423672578670604) (lf 8389369947) (lf 8389369947)) (node (lf 8658034753) (lf 945832893065166860) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 1135026965952036954) (lf 1319055) (lf 1319055)) (node (lf 102816351084699) (lf 6715425585324827770924) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449944167) (lf 1004410480452206634) (lf 7449944167) (lf 7449944167)) (node (lf 3424567) (lf 747687702123823140) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740061028098951421958) (lf 3506545) (lf 9002839868166017318962) (lf 9740061028098951421958)) (node (lf 7046766601) (lf 9298140877041540218896) (lf 7046766601) (lf 7046766601)) (node (lf 1053962173398212802) (lf 1135007169977516086) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175145169) (lf 990906273606893648) (lf 16175145169) (lf 16175145169))) (node (node (lf 936836693155233932) (lf 107214463729688) (lf 8117504252211544850506) (lf 936836693155233932)) (node (lf 32439284441139) (lf 138546787385368) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970752647314) (lf 122605478772744) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980598971) (lf 1044949469739221000) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 98964100112436) (lf 12550643867) (lf 12550643867)) (node (lf 101717107957911) (lf 7600833269868454576168) (lf 101717107957911) (lf 101717107957911)) (node (lf 778327) (lf 1004411578487455764) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 8560226075896518934540) (lf 3293449) (lf 3293449))) (node (node (lf 6509830169) (lf 79171279847440) (lf 6509830169) (lf 6509830169)) (node (lf 35738221977645) (lf 819749698234925100) (lf 35738221977645) (lf 35738221977645)) (node (lf 1908841) (lf 1099000916571226162) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 7674647265562168016932) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 7453367401470543560740) (lf 1204359)) (node (lf 99517413531813) (lf 756683908678221840) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 94566053838892) (lf 565315) (lf 565315)) (node (lf 2056427) (lf 122609505796156) (lf 2056427) (lf 2056427))) (node (node (lf 24740957921293) (lf 3383707) (lf 9002893914660080746552) (lf 24740957921293)) (node (lf 12550758539) (lf 837761893560287256) (lf 12550758539) (lf 12550758539)) (node (lf 44535523139655) (lf 1080966173204283450) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 765688905285599240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29138736029715) (lf 878296495806578716) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339638579237) (lf 774704905868115996) (lf 31339638579237) (lf 31339638579237)) (node (lf 12617996332616565440534) (lf 134148203995144) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153060609606975708) (lf 9002749775282748817420) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663780156267462668) (lf 1135014320964337722) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 31339772715033) (lf 837761893963087912) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876163) (lf 1004411579561197604) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 9002812830075578630164) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 828753594928267302) (lf 4630683653)) (node (lf 11342766215) (lf 810727102059282448) (lf 11342766215) (lf 11342766215)) (node (lf 12027664488512300269574) (lf 98961818386484) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131957100675244) (lf 1004418178778546244) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 774704907479523466) (lf 878287698908119056) (lf 909834881834975292) (lf 774704907479523466)) (node (lf 11611234469) (lf 819754091852234776) (lf 11611234469) (lf 11611234469)) (node (lf 1712209) (lf 131949449314368) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 1044925280483049480) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 92369916002344) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 64325524299813) (lf 837755299040804892) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003542139035) (lf 882782499154460684) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056415) (lf 7231952416195958210572) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 1080977171206242382) (lf 270351) (lf 270351)) (node (lf 12416630964) (lf 92365419888680) (lf 12416630964) (lf 12416630964)) (node (lf 7852564549) (lf 122606687060006) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 1098959680723976212) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 7674674290458467172394) (lf 4765048839)) (node (lf 7046766631) (lf 1080943082922835984) (lf 7046766631) (lf 7046766631)) (node (lf 127557309087940) (lf 9298239976024551850036) (lf 127557309087940) (lf 127557309087940)) (node (lf 1958119) (lf 1099000917913403462) (lf 1958119) (lf 1958119))) (node (node (lf 1187857) (lf 1080953530431176720) (lf 1098999263142838332) (lf 1187857)) (node (lf 4362444817) (lf 6442975256) (lf 4362444817) (lf 4362444817)) (node (lf 131955422773392) (lf 1080983764853325914) (lf 131955422773392) (lf 131955422773392)) (node (lf 13872528070710259417144) (lf 990893079265738760) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1269787) (lf 1080958479508570156) (lf 1269787) (lf 1269787)) (node (lf 1098977826827436180) (lf 981870487116922908) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510321693) (lf 1099000914021089292) (lf 6510321693) (lf 6510321693)) (node (lf 17249050865) (lf 7453367388276404027404) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826971) (lf 138551552344160) (lf 1826971) (lf 1826971)) (node (lf 137451504287898) (lf 8043591158634331406380) (lf 137451504287898) (lf 137451504287898)) (node (lf 7449927751) (lf 936842187357421610) (lf 7449927751) (lf 7449927751)) (node (lf 3506491) (lf 8560036937906308562980) (lf 3506491) (lf 3506491)))) (node (node (node (lf 5033271307) (lf 3309941) (lf 7453367409167124955186) (lf 5033271307)) (node (lf 128105521160359) (lf 1080943083460100112) (lf 128105521160359) (lf 128105521160359)) (node (lf 8634058124478159274122) (lf 1080963973644025910) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255348851) (lf 1098992666073096272) (lf 8255348851) (lf 8255348851))) (node (node (lf 3422724115) (lf 10939269144) (lf 8117513262709334491216) (lf 3422724115)) (node (lf 102816619602099) (lf 6641584557038233780252) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728661) (lf 122607492284424) (lf 1728661) (lf 1728661)) (node (lf 16846250171) (lf 6272559594774731063308) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 100066497396790) (lf 12550627467) (lf 12550627467)) (node (lf 100617327796375) (lf 8855211866882985787432) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695248) (lf 1004417076045676564) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3457297) (lf 6567779561946705330196) (lf 3457297) (lf 3457297))) (node (node (lf 10805813393) (lf 6198808649475800924176) (lf 10805813393) (lf 10805813393)) (node (lf 68723839311917) (lf 8855274919476792344620) (lf 68723839311917) (lf 68723839311917)) (node (lf 66528037642281) (lf 891813887665029176) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 7231952429390097743908) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 8560118002699601379364) (lf 286725)) (node (lf 417827) (lf 702640711002193936) (lf 417827) (lf 417827)) (node (lf 68723570745373) (lf 1080958476085624876) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282196226605860028456) (lf 990893079467360312) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 9597722763) (lf 3424633) (lf 909828284765143096) (lf 9597722763)) (node (lf 127555698237606) (lf 837755296490422296) (lf 127555698237606) (lf 127555698237606)) (node (lf 5033730061) (lf 102261024358458) (lf 5033730061) (lf 5033730061)) (node (lf 8255332403) (lf 1044957723190165586) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 13086933016) (lf 10403094675) (lf 10403094675)) (node (lf 133602810945683) (lf 8043537106642709839900) (lf 133602810945683) (lf 133602810945683)) (node (lf 2007261) (lf 108858027065352) (lf 2007261) (lf 2007261)) (node (lf 68727329235005) (lf 6272631652368769122316) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537051025429) (lf 107214598307894) (lf 33537051025429) (lf 33537051025429)) (node (lf 1107986675685277846) (lf 810740296198815784) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 843877) (lf 1044957719029415956) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 7674584206371291693076) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3195219) (lf 9002893903664964468772) (lf 1597587)) (node (lf 99517413499013) (lf 6715389541134645952528) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 6863008549512073887796) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 127550328922172) (lf 16846250155) (lf 16846250155))) (node (node (lf 80999653353768227677749252) (lf 107212047671312) (lf 7674755362948341383224) (lf 80999653353768227677749252)) (node (lf 4094009387) (lf 92367030124568) (lf 4094009387) (lf 4094009387)) (node (lf 100949364644900102929465414) (lf 113257751363648) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13724936103172250681444) (lf 936825693675814920) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182836931263069331474) (lf 927848736091652124) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 64325524299827) (lf 810733701276532764) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626206978131) (lf 1004392886252634124) (lf 67626206978131) (lf 67626206978131)) (node (lf 1007727) (lf 6567806579146423091212) (lf 1007727) (lf 1007727))) (node (node (lf 88521223348365) (lf 131952334995520) (lf 88521223348365) (lf 88521223348365)) (node (lf 66524816023605) (lf 927833887450071080) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990891) (lf 1004417077119418404) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 7674674278363839266836) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 882796790993616934) (lf 11074183301)) (node (lf 15503646887) (lf 819734301314039824) (lf 15503646887) (lf 15503646887)) (node (lf 15503777927) (lf 1135006070465888308) (lf 15503777927) (lf 15503777927)) (node (lf 7584211051) (lf 1098986069003329604) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301723147) (lf 878304191582781456) (lf 1098986069003108412) (lf 5301723147)) (node (lf 16040419495) (lf 98964099989528) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412305) (lf 981897974907617358) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986896951) (lf 1044926379994693640) (lf 7986896951) (lf 7986896951))) (node (node (lf 3691175955) (lf 1080971124227833896) (lf 3691175955) (lf 3691175955)) (node (lf 134702591025331) (lf 85767678853148) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675162) (lf 1004413776973873164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 8117396131735627300876) (lf 2105473) (lf 2105473))) (node (node (lf 778267) (lf 13087014998) (lf 778267) (lf 778267)) (node (lf 33539064487979) (lf 981877085797302312) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638241445) (lf 1004417077253636134) (lf 15638241445) (lf 15638241445)) (node (lf 3244337) (lf 7674755343157132083220) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13356032135) (lf 3260777) (lf 990885382684377130) (lf 13356032135)) (node (lf 2751766537) (lf 927820696129224720) (lf 2751766537) (lf 2751766537)) (node (lf 7181393995) (lf 9297996782744185028662) (lf 7181393995) (lf 7181393995)) (node (lf 8657969257) (lf 990902975072010314) (lf 8657969257) (lf 8657969257))) (node (node (lf 5435957257) (lf 1135014318145765392) (lf 8560199085085080240196) (lf 5435957257)) (node (lf 7583637521) (lf 6443155480) (lf 7583637521) (lf 7583637521)) (node (lf 12470512453668972421186) (lf 1135039055815114848) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615707) (lf 127550328635400) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959644179) (lf 107214463828020) (lf 3959644179) (lf 3959644179)) (node (lf 65424633258023) (lf 1080949680529866780) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853149) (lf 1004400583371014164) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 7674737324360576057356) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 702640708586242064) (lf 1318945) (lf 1318945)) (node (lf 35738222026781) (lf 6863008545114027376684) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257831) (lf 1004410480989077554) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 7674611236765148987428) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 909817289648865316) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 9297861653864642740240) (lf 1466531) (lf 1466531)) (node (lf 516155) (lf 8855364991469339918380) (lf 516155) (lf 516155)) (node (lf 16175145189) (lf 107758515421244) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476787339) (lf 3187075) (lf 1098979471933276216) (lf 11476787339)) (node (lf 10994736881380184383522) (lf 85768349646872) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 6241787917) (lf 8043708259921224646714) (lf 6241787917) (lf 6241787917)) (node (lf 16443662547) (lf 1044957723861254236) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 131954482479128) (lf 14161207443) (lf 14161207443)) (node (lf 133603213598867) (lf 9297915703657241051164) (lf 133603213598867) (lf 133603213598867)) (node (lf 2007189) (lf 122609505796104) (lf 2007189) (lf 2007189)) (node (lf 14020102025499227422780) (lf 7231862344203410636812) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 51129237020685) (lf 107214866481210) (lf 51129237020685) (lf 51129237020685)) (node (lf 35737953558581) (lf 810740298346299432) (lf 35737953558581) (lf 35737953558581)) (node (lf 942183) (lf 1004396186398179364) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 6789149498030877360148) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3342675) (lf 7748569349845961801764) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 774698306516647952) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1459221259480481796) (lf 837768491032854580) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980467885) (lf 1004411581708681284) (lf 16980467885) (lf 16980467885))) (node (node (lf 86321394720901) (lf 13086752803) (lf 8117504242315940200504) (lf 86321394720901)) (node (lf 33538124898317) (lf 837764092583575576) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912858300615) (lf 8053768256) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980549875) (lf 747687700647411720) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339626131) (lf 1080953531236483100) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538930286629) (lf 6863008536317934354460) (lf 33538930286629) (lf 33538930286629)) (node (lf 67626072694811) (lf 1004396184787566604) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138689183988937637950) (lf 7674611223571009454092) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 720662262378037388) (lf 8053612608) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35737953443865) (lf 1080956277062369320) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990819) (lf 1004423674189283364) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 882786895388966932) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3473761) (lf 1044926379994873894) (lf 1105927)) (node (lf 1384489) (lf 9297978747454954586128) (lf 1384489) (lf 1384489)) (node (lf 15637995717) (lf 98964100268084) (lf 15637995717) (lf 15637995717)) (node (lf 16175194347) (lf 1004417079401119814) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187983) (lf 927831143100301328) (lf 1044946171204288572) (lf 1187983)) (node (lf 15973302438) (lf 100063611633688) (lf 15973302438) (lf 15973302438)) (node (lf 7583965201) (lf 1135020364117508174) (lf 7583965201) (lf 7583965201)) (node (lf 16577781943) (lf 945853783786012680) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 810742494416699427) (lf 12282159239) (lf 12282159239)) (node (lf 101716973625493) (lf 85769960554524) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321755) (lf 1004418175020449804) (lf 6510321755) (lf 6510321755)) (node (lf 8658067521) (lf 891789696731414540) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 119859854442586) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 94902964506261946789871642) (lf 1134999473396383784) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16443547813) (lf 1099000915765919782) (lf 16443547813) (lf 16443547813)) (node (lf 3326259) (lf 9002947938064399990804) (lf 3326259) (lf 3326259)))) (node (node (node (lf 22541666230281) (lf 3441009) (lf 8117477213021594533930) (lf 22541666230281)) (node (lf 57727112224777) (lf 981863890047156240) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385788735498) (lf 100062001102902) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194345) (lf 1099000918181838922) (lf 16175194345) (lf 16175194345))) (node (node (lf 87970662170764) (lf 94568939094040) (lf 9003056050843736145988) (lf 87970662170764)) (node (lf 1369155862324903952) (lf 1135026961187029016) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 16309248211) (lf 122608834625599) (lf 16309248211) (lf 16309248211)) (node (lf 16980599027) (lf 1098986069003108360) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 107214464090164) (lf 6107389979) (lf 6107389979)) (node (lf 93696104730989123407757334) (lf 6715389554328785485864) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 882786897200971796) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 8560199054298754662412) (lf 3178761) (lf 3178761))) (node (node (lf 6509830173) (lf 819734300642705424) (lf 6509830173) (lf 6509830173)) (node (lf 33539064438813) (lf 8043600165833586163756) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577781927) (lf 1004417078058942514) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 9002776810074652622884) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1044925280483246116) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 756683906530738192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8657575997) (lf 981879283209945132) (lf 8657575997) (lf 8657575997)) (node (lf 1925227) (lf 111057050353724) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7748515317645549535288) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 774711497837576216) (lf 11611234443) (lf 11611234443)) (node (lf 1495245659191197708) (lf 1080966172667281466) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 16846315731) (lf 1099005867393450088) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 756690501989851164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 774704903586414620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269451923604) (lf 122610311200776) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17249050869) (lf 7748371178268217606156) (lf 17249050869) (lf 17249050869))) (node (node (lf 85837127537679366701088780) (lf 1080966176089964602) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35737953558569) (lf 6863008542915004121128) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892581) (lf 882795693293994020) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 6789203541226405904404) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3539287) (lf 8560280132286187012132) (lf 2483134469)) (node (lf 10847144904496058220550) (lf 774698308798349328) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 47834057990151) (lf 837768494790950964) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980418733) (lf 936856481008582724) (lf 16980418733) (lf 16980418733))) (node (node (lf 6346382602072256233604) (lf 138551552344099) (lf 9003002001051137835064) (lf 6346382602072256233604)) (node (lf 33538124849165) (lf 1080958476085461016) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297806) (lf 131948912312384) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664461493) (lf 882795691481792520) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537312389) (lf 774711505823563816) (lf 10537312389) (lf 10537312389)) (node (lf 64325255864357) (lf 819740902141902876) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733439179) (lf 1004403881369075724) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105567) (lf 801717703512834060) (lf 2105567) (lf 2105567))) (node (node (lf 990878240020267148) (lf 981897981551394894) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101717107974313) (lf 927833888658145320) (lf 101717107974313) (lf 101717107974313)) (node (lf 7852597349) (lf 1004396186532397094) (lf 7852597349) (lf 7852597349)) (node (lf 3195179) (lf 945837291111677972) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 8560226090190170095654) (lf 4764803079)) (node (lf 57727112241189) (lf 9297996761853464100880) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638077637) (lf 98964100350004) (lf 15638077637) (lf 15638077637)) (node (lf 16040943823) (lf 1004423676470984774) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171591) (lf 89619862126608) (lf 1098992666072973372) (lf 1171591)) (node (lf 4362444841) (lf 102262634922008) (lf 4362444841) (lf 4362444841)) (node (lf 14027448465) (lf 8053850198) (lf 14027448465) (lf 14027448465)) (node (lf 66528306077753) (lf 891813885987192840) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31337759285257) (lf 981891932693938220) (lf 31337759285257) (lf 31337759285257)) (node (lf 1098979476296319140) (lf 1080949679992782876) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241869853) (lf 1044912086343999500) (lf 6241869853) (lf 6241869853)) (node (lf 8657969249) (lf 990868890009960460) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826977) (lf 131952334995552) (lf 1826977) (lf 1826977)) (node (lf 138001260109995) (lf 6862999537914772619308) (lf 138001260109995) (lf 138001260109995)) (node (lf 7986815079) (lf 1004411579963850794) (lf 7986815079) (lf 7986815079)) (node (lf 3506487) (lf 7231871364596804927524) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740061028098951421956) (lf 3178869) (lf 936846584397135922) (lf 9740061028098951421956)) (node (lf 57728185999369) (lf 1080943082923098128) (lf 57728185999369) (lf 57728185999369)) (node (lf 981897982089117834) (lf 100062001283126) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248952529) (lf 1004423677142073424) (lf 17248952529) (lf 17248952529))) (node (node (lf 114359947894926) (lf 107214597963800) (lf 9002947967751213940810) (lf 114359947894926)) (node (lf 63225878437907) (lf 131949449314328) (lf 63225878437907) (lf 63225878437907)) (node (lf 1810643) (lf 90166329114632) (lf 1810643) (lf 1810643)) (node (lf 16846315739) (lf 1098993765584617480) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 107214464286772) (lf 14698127515) (lf 14698127515)) (node (lf 135802102669491) (lf 774711500656181288) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 909808494965243924) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 9002947933666353479692) (lf 3326217) (lf 3326217))) (node (node (lf 4362346513) (lf 1080943082922508304) (lf 4362346513) (lf 4362346513)) (node (lf 35738221977629) (lf 9297978762848117375020) (lf 35738221977629) (lf 35738221977629)) (node (lf 66528037642343) (lf 122607895019576) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195205) (lf 8117369123332002562084) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3244369) (lf 7674728330355460833316) (lf 1597575)) (node (lf 95119098552453) (lf 8855193839290336739344) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 1135001672419639340) (lf 581699) (lf 581699)) (node (lf 1925323) (lf 115455096930364) (lf 1925323) (lf 1925323))) (node (node (lf 1946296333) (lf 3408255) (lf 7453376419664914595896) (lf 1946296333)) (node (lf 15772115115) (lf 92363272028184) (lf 15772115115) (lf 15772115115)) (node (lf 61028331806791) (lf 9298239979323086733370) (lf 61028331806791) (lf 61028331806791)) (node (lf 2007157) (lf 828739301008310280) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496389) (lf 878300893853155356) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339638579221) (lf 9297933718055750565916) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248672278) (lf 134155384815624) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1056887) (lf 6789149493632830849036) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736230924) (lf 113262784528448) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 66524279136297) (lf 837761895439482920) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876131) (lf 909817291058266148) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 828743699323617300) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 7231952430489609371686) (lf 4630814725)) (node (lf 15503532199) (lf 810727104206766096) (lf 15503532199) (lf 15503532199)) (node (lf 12027736546106338197510) (lf 981883680853590068) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 138554573144236) (lf 990899676537126980) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 774704907278172292) (lf 774708755769425936) (lf 936856480001851452) (lf 774704907278172292)) (node (lf 11611234445) (lf 837768490630152216) (lf 11611234445) (lf 11611234445)) (node (lf 6510223439) (lf 1135039055815114816) (lf 6510223439) (lf 6510223439)) (node (lf 8121147507) (lf 828753594659684360) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237015) (lf 107213658521640) (lf 1237015) (lf 1237015)) (node (lf 64325524299797) (lf 8855274910680699322396) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855819) (lf 1004410478438940684) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 7305739392490930634764) (lf 2023663) (lf 2023663))) (node (node (lf 778273) (lf 113262784872526) (lf 778273) (lf 778273)) (node (lf 101717040857256) (lf 1080956277062549544) (lf 101717040857256) (lf 101717040857256)) (node (lf 7852564517) (lf 882796792805621798) (lf 7852564517) (lf 7852564517)) (node (lf 3391789) (lf 7453367392674450538516) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 882798990016872490) (lf 11208351879)) (node (lf 31338833174537) (lf 79172890787856) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 1135006070466347060) (lf 1663051) (lf 1663051)) (node (lf 1958095) (lf 936859779543466058) (lf 1958095) (lf 1958095))) (node (node (lf 1140973577) (lf 1080943082922860560) (lf 1099005860212703292) (lf 1140973577)) (node (lf 7583834157) (lf 131948912050200) (lf 7583834157) (lf 7583834157)) (node (lf 1728595) (lf 119854821277786) (lf 1728595) (lf 1728595)) (node (lf 13872528070710125199416) (lf 1044936275599491080) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1946378259) (lf 1080971124496269356) (lf 1946378259) (lf 1946378259)) (node (lf 1098979476296204436) (lf 9298140883638609985564) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 68725987057693) (lf 738671709124853780) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249042672) (lf 7674728317161321299980) (lf 17249042672) (lf 17249042672))) (node (node (lf 1237135) (lf 131954482544752) (lf 1237135) (lf 1237135)) (node (lf 137451504222362) (lf 810742497369554988) (lf 137451504222362) (lf 137451504222362)) (node (lf 6912794663) (lf 1004423674591936554) (lf 6912794663) (lf 6912794663)) (node (lf 3522875) (lf 765702100633337892) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2885804043) (lf 3342709) (lf 9002947954557074407474) (lf 2885804043)) (node (lf 128105521160357) (lf 1134986279257047056) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436432453) (lf 100063611977782) (lf 5436432453) (lf 5436432453)) (node (lf 7852679251) (lf 1099000918584492112) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 4496818200) (lf 8560280156475442823248) (lf 5570207763)) (node (lf 100617462112403) (lf 6715371533333206204444) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443482323) (lf 122607894986760) (lf 16443482323) (lf 16443482323)) (node (lf 16846119099) (lf 6789068428839538032652) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 107214598045750) (lf 14698111115) (lf 14698111115)) (node (lf 135801968418983) (lf 774711502937882664) (lf 135801968418983) (lf 135801968418983)) (node (lf 12986944728738600452128) (lf 945837291984273428) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424531) (lf 6789140490831622602772) (lf 3424531) (lf 3424531))) (node (node (lf 10805805200) (lf 6346382602065745772560) (lf 10805805200) (lf 10805805200)) (node (lf 68723839311901) (lf 837764096744439852) (lf 68723839311901) (lf 68723839311901)) (node (lf 108807751488355205487820840) (lf 1004411580903374904) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162439) (lf 7305739405685070168100) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155655) (lf 3162443) (lf 9002839860469435924516) (lf 155655)) (node (lf 1351843) (lf 702640713149677584) (lf 1351843) (lf 1351843)) (node (lf 95509714830349899919687708) (lf 94566053576748) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 16175145191) (lf 1004423675531460664) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403029131) (lf 3449251) (lf 936849882932019256) (lf 10403029131)) (node (lf 127555698237604) (lf 85766202163224) (lf 127555698237604) (lf 127555698237604)) (node (lf 6241738765) (lf 1080966172667019322) (lf 6241738765) (lf 6241738765)) (node (lf 7718199347) (lf 1098993765584724050) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 119859854393368) (lf 12013707411) (lf 12013707411)) (node (lf 102816619585683) (lf 756690505747988508) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810581) (lf 122608834625544) (lf 1810581) (lf 1810581)) (node (lf 14020102025499227619420) (lf 6567779557548658819084) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 51129237069845) (lf 1080963977066709046) (lf 51129237069845) (lf 51129237069845)) (node (lf 1107986675685179542) (lf 7600869298665473605672) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 876645) (lf 1098959680724262932) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 8117306064141126238228) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3227987) (lf 7674755351953225105444) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 6862963493724590800912) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 819754092523339828) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 134148203995196) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720907) (lf 107212852977692) (lf 8117477220718175928376) (lf 86321394720907)) (node (lf 3020251149) (lf 1134999473395925016) (lf 3020251149) (lf 3020251149)) (node (lf 100948774286038799349235726) (lf 1135020364117164096) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724918087124272316468) (lf 990868890009567240) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182836929063844724740) (lf 107212853395484) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 29140480991253) (lf 8855247889082935050268) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398278171) (lf 747674510333100044) (lf 51133398278171) (lf 51133398278171)) (node (lf 1007711) (lf 6789167508031340363788) (lf 1007711) (lf 1007711))) (node (node (lf 121506840682645) (lf 131954482479168) (lf 121506840682645) (lf 121506840682645)) (node (lf 31339638497305) (lf 92364748619816) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925315) (lf 945846088077295652) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 8117396136133673811988) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 891803990382575654) (lf 13221666949)) (node (lf 15503515783) (lf 819734303461523472) (lf 15503515783) (lf 15503515783)) (node (lf 1035941177349128326) (lf 927840485727911988) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211047) (lf 1099000917779185732) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301723143) (lf 89619861864464) (lf 1098987168514752572) (lf 5301723143)) (node (lf 16040419471) (lf 837769590141796376) (lf 16040419471) (lf 16040419471)) (node (lf 62127843434513) (lf 1080977167783559246) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986798647) (lf 93462515236872) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838659603) (lf 92369916461096) (lf 5838659603) (lf 5838659603)) (node (lf 99517816152213) (lf 981870486714056732) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029609626) (lf 936825694683004940) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 8560117989505461846028) (lf 8658067577) (lf 8658067577))) (node (node (lf 188431) (lf 131954482479190) (lf 188431) (lf 188431)) (node (lf 67624059232307) (lf 9298140890235679752232) (lf 67624059232307) (lf 67624059232307)) (node (lf 2007269) (lf 1004418176765280294) (lf 2007269) (lf 2007269)) (node (lf 3326257) (lf 8117477200926966628372) (lf 3326257) (lf 3326257)))) (node (node (node (lf 891803995751956615) (lf 3309929) (lf 1044928579018129450) (lf 891803995751956615)) (node (lf 7046766629) (lf 79171280355344) (lf 7046766629) (lf 7046766629)) (node (lf 58829979639883) (lf 927841584031465526) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584161873) (lf 1004423676739420234) (lf 7584161873) (lf 7584161873))) (node (node (lf 82209907356971112272592904) (lf 107212852920344) (lf 8117504248913009967172) (lf 82209907356971112272592904)) (node (lf 7583834129) (lf 119853210615832) (lf 7583834129) (lf 7583834129)) (node (lf 12470404365078690807826) (lf 138546787582048) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615675) (lf 909834881834975240) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107127827) (lf 927848737702264884) (lf 6107127827) (lf 6107127827)) (node (lf 93694038668630720082395158) (lf 9298239962830412316700) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766813) (lf 1004403881905946644) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293443) (lf 8117459182130410602508) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 756683904919994384) (lf 2214830105) (lf 2214830105)) (node (lf 68723839311931) (lf 819749694476828716) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 1004411580500721714) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 7748398213060121411620) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 936838887815741476) (lf 1106053)) (node (lf 1351717) (lf 6346436645261274316816) (lf 1351717) (lf 1351717)) (node (lf 516151) (lf 94564443144236) (lf 516151) (lf 516151)) (node (lf 15638241449) (lf 122608700391484) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624270987) (lf 3219847) (lf 7305793459875714990136) (lf 13624270987)) (node (lf 10994736873683535806474) (lf 1080949679992307736) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6241689613) (lf 927843784262795322) (lf 6241689613) (lf 6241689613)) (node (lf 16443662515) (lf 1098999263142862940) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 10939727896) (lf 12013756563) (lf 12013756563)) (node (lf 6863008549520194945170) (lf 6641602571436743295004) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443482309) (lf 115455096930312) (lf 16443482309) (lf 16443482309)) (node (lf 14020102025498824769596) (lf 7305649320498383061004) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 51131384569877) (lf 107214866661434) (lf 51131384569877) (lf 51131384569877)) (node (lf 31339772813353) (lf 8855247895680004816936) (lf 31339772813353) (lf 31339772813353)) (node (lf 843843) (lf 1004400584444756004) (lf 843843) (lf 843843)) (node (lf 3490077) (lf 765693304540315668) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 8117504231320823922724) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 8043555114444149587984) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613957) (lf 837768492509249588) (lf 1613957) (lf 1613957)) (node (lf 16980517093) (lf 909834881834975295) (lf 16980517093) (lf 16980517093))) (node (node (lf 95117487743109) (lf 13086933027) (lf 8560226100085774745656) (lf 95117487743109)) (node (lf 4094009381) (lf 94562295316504) (lf 4094009381) (lf 4094009381)) (node (lf 113813078204559) (lf 119853210615872) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664576181) (lf 765702099425329160) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537312403) (lf 1080971123422527516) (lf 10537312403) (lf 10537312403)) (node (lf 33538930286613) (lf 819740898383806492) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961290) (lf 801717705861644300) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105595) (lf 8117333081340843999244) (lf 2105595) (lf 2105595))) (node (node (lf 8117288054694580748428) (lf 13087211584) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 66524816023593) (lf 92367030321192) (lf 66524816023593) (lf 66524816023593)) (node (lf 1597603) (lf 1044957720103157796) (lf 1597603) (lf 1597603)) (node (lf 3309863) (lf 891794094777925652) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 7453367402570055188518) (lf 1006706695)) (node (lf 2751782949) (lf 837748699823554576) (lf 2751782949) (lf 2751782949)) (node (lf 1712327) (lf 981883681256456244) (lf 1712327) (lf 1712327)) (node (lf 16175194343) (lf 945864779774967878) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892722831) (lf 927848735286345744) (lf 1098989367538040892) (lf 13892722831)) (node (lf 15973302414) (lf 102258876825624) (lf 15973302414) (lf 15973302414)) (node (lf 62128917192721) (lf 119853210615894) (lf 62128917192721) (lf 62128917192721)) (node (lf 135805928259766) (lf 1098976173398310920) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 100065692762246) (lf 810742495423397932) (lf 100065692762246) (lf 100065692762246)) (node (lf 134702591025317) (lf 1134992876326354972) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725987057755) (lf 990868890009985036) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034801) (lf 909804095509331980) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 1080983768276009050) (lf 1319067) (lf 1319067)) (node (lf 94905178124558541550665754) (lf 1080956277599633448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15369543845) (lf 122606955495466) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 8117513229723985657876) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061023700435124228) (lf 3457393) (lf 828760191998033970) (lf 9740061023700435124228)) (node (lf 3825541129) (lf 8855419019271705673744) (lf 3825541129) (lf 3825541129)) (node (lf 129207314800843) (lf 1080963973643763766) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194321) (lf 945870277333106768) (lf 16175194321) (lf 16175194321))) (node (node (lf 936836693155233932) (lf 94562496643096) (lf 8117477228414757322822) (lf 936836693155233932)) (node (lf 1369155863667081232) (lf 131948912312344) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 14698569875) (lf 76972189384712) (lf 14698569875) (lf 14698569875)) (node (lf 16980599019) (lf 990902974870536200) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 98964099989539) (lf 10537361555) (lf 10537361555)) (node (lf 93696104730988573316399126) (lf 6862963506918730334248) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 794719) (lf 1004410478975811604) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 7748569336651822268428) (lf 3211529) (lf 3211529))) (node (node (lf 2214797329) (lf 837748699420622864) (lf 2214797329) (lf 2214797329)) (node (lf 68723570860077) (lf 819749696624312364) (lf 68723570860077) (lf 68723570860077)) (node (lf 15503777959) (lf 1004423675128807474) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 6789203550022498926628) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1098968476816998436) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 7600815242275805528080) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 96718788228421268288241696) (lf 8855419034664868462636) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181262891) (lf 122609103093820) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3506557) (lf 8117450199120411656248) (lf 1155085)) (node (lf 15772000427) (lf 810740295393411096) (lf 15772000427) (lf 15772000427)) (node (lf 1495245659191148556) (lf 102262635233338) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 16846315699) (lf 666609712007053320) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 756690503801831452) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 774704904257503260) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 127550328922120) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249050845) (lf 8117306059743079727116) (lf 17249050845) (lf 17249050845))) (node (node (lf 85837127663781805736280084) (lf 1080971125435793466) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953558553) (lf 819747495453573160) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925349) (lf 1004410480049553444) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 801722101559345172) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 9003001990056021557284) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 9297933711458680799248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630151012359) (lf 9297996781644673400884) (lf 56630151012359) (lf 56630151012359)) (node (lf 138554573144292) (lf 1004417079266902084) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 702640716170477700) (lf 107212047581200) (lf 9003056044246666379320) (lf 702640716170477700)) (node (lf 11068316684945203691532) (lf 94566053412888) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8781650092566125265038) (lf 8053850176) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980549813) (lf 936838887815544840) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147990677) (lf 878296496611885096) (lf 12147990677) (lf 12147990677)) (node (lf 64325255864341) (lf 9297978754052024352796) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139083) (lf 76972189777932) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 7674647252368028483596) (lf 2056439) (lf 2056439))) (node (node (lf 990879889489035404) (lf 113260637192270) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 101717040857256) (lf 8855364989270316662824) (lf 101717040857256) (lf 101717040857256)) (node (lf 7047258181) (lf 1004400584578973734) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 990873288056471572) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 8560280133385698639910) (lf 2617368583)) (node (lf 3825541159) (lf 79170609086480) (lf 3825541159) (lf 3825541159)) (node (lf 1908933) (lf 1135006070466150452) (lf 1908933) (lf 1908933)) (node (lf 1958123) (lf 1044943972181205062) (lf 1958123) (lf 1958123))) (node (node (lf 13892706439) (lf 107212048171024) (lf 1044950569250865212) (lf 13892706439)) (node (lf 3020234769) (lf 1135009369000722456) (lf 3020234769) (lf 3020234769)) (node (lf 132505178595473) (lf 138546787385430) (lf 132505178595473) (lf 132505178595473)) (node (lf 13872528070710259515448) (lf 909828284765110280) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428900450345598996) (lf 94568939520044) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1098979476296319124) (lf 85769960734748) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725718605853) (lf 1044957718492545036) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969217) (lf 1044912086343712780) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269911) (lf 131954482479200) (lf 1269911) (lf 1269911)) (node (lf 102816283967642) (lf 810742495222071340) (lf 102816283967642) (lf 102816283967642)) (node (lf 7047274567) (lf 909820589593149482) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 7674593222366639472676) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3195253) (lf 990889780730888242) (lf 1138699)) (node (lf 101716168335525) (lf 79172891050000) (lf 101716168335525) (lf 101716168335525)) (node (lf 1053955576127045770) (lf 1080963973643943990) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1153054011731804368) (lf 1044949469739343952) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1204243) (lf 107214866432024) (lf 8117513259410799607882) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 138546787581976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728709) (lf 122606552645640) (lf 1728709) (lf 1728709)) (node (lf 16846315707) (lf 1044956066809085960) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 1135014320561684532) (lf 12550627475) (lf 12550627475)) (node (lf 101717107859607) (lf 8043555127638289121320) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827035) (lf 1004413777510744084) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 8560280119092047478796) (lf 3178765) (lf 3178765))) (node (node (lf 6509830161) (lf 79172890460176) (lf 6509830161) (lf 6509830161)) (node (lf 68723839311925) (lf 8043618180232095678508) (lf 68723839311925) (lf 68723839311925)) (node (lf 66527500754985) (lf 882806688410271800) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260741) (lf 9002812838871671652388) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3293521) (lf 7748515306650433257508) (lf 1204363)) (node (lf 125905692598437) (lf 756683910288834576) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 1080958476622889004) (lf 614467) (lf 614467)) (node (lf 1925291) (lf 122609640030268) (lf 1925291) (lf 1925291))) (node (node (lf 3020038157) (lf 3441023) (lf 7674737348549831868472) (lf 3020038157)) (node (lf 8633913990596238000266) (lf 92364748423192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523106831) (lf 1135009369001230394) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727597867123) (lf 76969840574472) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 29139004497941) (lf 878301993364799516) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864371) (lf 6862999529118679597084) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248573974) (lf 666609717040283660) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056879) (lf 747674507984289804) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 119859854393408) (lf 86322065875085) (lf 86322065875085)) (node (lf 66524279136281) (lf 837761896110571560) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925351) (lf 1004413778584485924) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 7231952420594004721684) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 7305739406784581795878) (lf 10000375941)) (node (lf 100616656707719) (lf 8855247882485865283600) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736550504384708614) (lf 98962489475124) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 138554170441900) (lf 1004423676336767044) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 774704907479523460) (lf 878300893047848976) (lf 945863679390810172) (lf 774704907479523460)) (node (lf 11611185293) (lf 98960341893144) (lf 11611185293) (lf 11611185293)) (node (lf 7583965263) (lf 138546787582016) (lf 7583965263) (lf 7583965263)) (node (lf 8121147495) (lf 91263491948552) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910035) (lf 107213658701864) (lf 1677910035) (lf 1677910035)) (node (lf 64324987297813) (lf 837755300651417628) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410684874907) (lf 891789698409218060) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023647) (lf 7453313345080875483148) (lf 2023647) (lf 2023647))) (node (node (lf 221207) (lf 1135020368882270286) (lf 221207) (lf 221207)) (node (lf 12416630952) (lf 92367030501416) (lf 12416630952) (lf 12416630952)) (node (lf 6778560549) (lf 1004410480183771174) (lf 6778560549) (lf 6778560549)) (node (lf 3440941) (lf 7674728321559367811092) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 891806189405831210) (lf 13355835527)) (node (lf 57728185999399) (lf 1134986279256588304) (lf 57728185999399) (lf 57728185999399)) (node (lf 6107553867) (lf 837769590544482358) (lf 6107553867) (lf 6107553867)) (node (lf 1974385) (lf 1004417079669555274) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 89619862323216) (lf 7453376426261984362564) (lf 1140957193)) (node (lf 7583670289) (lf 8053587992) (lf 7583670289) (lf 7583670289)) (node (lf 63228026216531) (lf 1135026961187078234) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056315) (lf 107756703416328) (lf 2056315) (lf 2056315))) (node (node (lf 1946378251) (lf 94568939716652) (lf 1946378251) (lf 1946378251)) (node (lf 1499191) (lf 1080949679992864796) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 1004392886789505044) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 8117450174931155845132) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 1135039058432458864) (lf 1826967) (lf 1826967)) (node (lf 1126002723126591642) (lf 8855247897879028072492) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16040927463) (lf 1098971775352168490) (lf 16040927463) (lf 16040927463)) (node (lf 3309885) (lf 7231889378995314442276) (lf 3309885) (lf 3309885)))) (node (node (node (lf 5033287691) (lf 3252619) (lf 9003001997752602951730) (lf 5033287691)) (node (lf 101166412513444) (lf 756690501989793816) (lf 101166412513444) (lf 101166412513444)) (node (lf 6241787979) (lf 1135007169977778230) (lf 6241787979) (lf 6241787979)) (node (lf 7852679219) (lf 990907373118521426) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 13086752792) (lf 9003002014245277368400) (lf 5570453523)) (node (lf 133602945179827) (lf 6862945485923151052828) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832787605) (lf 14965768200) (lf 14832787605) (lf 14832787605)) (node (lf 9298289549712696230074) (lf 666609714691473420) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373275) (lf 927848737836482614) (lf 14698373275) (lf 14698373275)) (node (lf 135801968320663) (lf 9297933724652820332584) (lf 135801968320663) (lf 135801968320663)) (node (lf 12987084341976450695200) (lf 1004418175557320724) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178773) (lf 738671706776043540) (lf 3178773) (lf 3178773))) (node (node (lf 303139) (lf 6641530507245635469328) (lf 303139) (lf 303139)) (node (lf 33538661785629) (lf 927836086473326636) (lf 33538661785629) (lf 33538661785629)) (node (lf 13282160193960349040680) (lf 1004413779926663224) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211591) (lf 7453313358275015016484) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p33541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15e425b424b8412092a14fc20b053d0c3e106830e8623083418844f3885213ca18ac20d06290c4e1068312888f10942234477884e11da23cc42708f115262bb85488a8b15dc2a245438aee150a2a3c5770a8d47862129208a397172c8f045af8416472a00ec5af003946de10391b6a45b114c078522b8ca619da8d2c0fb05ee4694094522982ae489e4258789910e1e223cac7950399489601d842ca44704a4910d1af0859487e07e91dea43b168435c4047808e04ea90dc7d51067214441947d3910e1f4a90cc29307ad485e3539215885a1fe443d521381f6477a908c78310f5483e314862f0b6148360be913aa4171d0c16481e2a41301942f78446a40f083437986ed0629481606a80d1004d10b620d842ca40715bc3ac857ea21705ec885520185ae0b6452d51ff8de2159c38d51fd819a45028fdc2070bca4664007824aa3f307ac1f28161032d1e460f68853032e1fc43c851f78de60f622c1c56f0b051936327864d0b6147d64258885910e221254cd1f523ee2a741cc8a98a3ef0ec41cf8b96a3eb0ecc1ce83af159147ce8f988e9076224f28f9c3b3075e23fa8f8c0b1036947be2f28612a35b173c8d651df883600ec09391af08592e665cc91dea3cb479449851eda3ae2d3459f83e3163547ae04e89f6a3d32b7c1f28ad4a3cf25244d783ad122147964d783e51331478e21386270b61475e8eb8c0707ca2ff28f0c041057e02fa00ec5a3003a092a3ddc7e30f752e668f083ad072e2e628f0cbaf073631c28efcacd154a0e5456f51dd862a009c14d817b07b9476e2f685e90e85476614983d885ef081417b51d787da0fe464451d58de60f6a8bbc75b22ed474e10385cb017e18b42d851d18bae01543008071239f219c3b9c8450ee5473637983dca397189c049829ea3931d1c351870a8463081c2e683490461471e2db8600a38b0b348e1c65b0cae16c28e0c20300f20a428dfc5b7085946f6246848b0902438a615c0e301ca3a7255dd115157646f461383b1185546f61cb839f18852aee88a8ac515760e6455f51bb808a04ea8dcc20301060a423fcc8450ff146de2e78049045d46d62e686b88f0721143c151b3808208a28d8c041046146be3fd87858fc61e128d6c049017d44662f79118a35717042f2822ca3531d3420b4ea9816202ac754805d004d469e894879ca34b1f243bf51a3884a15e422351a181060a3a3e4c88d0f91467e103834d008a08ba8cec11309e50dae207836aa3371dbc3fa51998b8a02fa02fc42500be03642235183884a15e48c18dc4a32f0dc488c5195804e44841858384a327010405f5191811611d28c7c849231b22543c6422d8dde1bb42d840bf840e08b205dc0bb002202fa8c5c08b08ed44661049118a313188c23b847300421bd42d8518782c614ca25ac57901b212d28c2c08b08f1460e0328446a3031bd42768544a2ff17048bec61d0c7503c606680f0a2f71fb4427c851109d45e601f9131004d45de3268742836f15dc37e8742836b06d40e781b6a2eb0cac07d8128a2e716e410b51718bba016c21f516f84a645b610a916b80de45a63cf876f911e1dba8b3c7f3085945963798742a2c720bc44d8786a2c309b410a515f8ec21fca8aec267054608523d9d15d0f651d963b288790d51457644687f2a2b719c43368742a2b31a5c37e8312a2af03f409451558b7a0cfc10c515383da07342bf87931136211a8a8c4210cfa03f4275514f825245363d1878190d61e028a5c1430d8245260ac86db228f1e2c4288888a28b074c0e882d10e7a0e1a8a1c61f0b62008c14f51418ca60b4289fc40f02821b0c1b686db227b1f3c44d8880a2771bc42a251398b8a08aa05ac089016944d62139134a26f44c409d51358c4e024c23b51338df60f62898c1050206078a897c207069a09dc114512b8f92223443a47a9a2561ea225ac65d096944462bc865d09713aa60cf81a50156078c0818209016e009c0cf81a51d510d2e106834b22211ec62bc84b48ed71dac3d84803908a200a403c4531e191ff644688068ec31d843fe5125800a000c1929124a25b1ff4895c88d10bd20464388810a25322343d948298eca20a2893c5d70879218630087638ec62182892c3c50cfe0be23ffc7630ffd1eae44787aa8f6b1eac44787b48f9722343d447b78f9621fc3db5123840e08c23bdc5d90c01190642688710ef518f632085970c7944860a6814b004d447e37881750a89447604f8494a237170433b511980ca092a448c7d91136224288bc343020e0c421c7c295059d0e361c783a5071a0e845cc438fa22e31c41c78baea22f0e4c1d48b96a22b445488b83ab07262b2288bd11518e20e4456f5115874a0e341d18acca2273d1406f8edaa223041c3478310a21f07440eb81b2a14f443c84b8485214d443e243848f21210c66887831920e20c94858431986620c6483e510fa0ea421c18f90d4a21b074c0ec81b2a16b42d419d9002a2070dc41dd421583fe085218dcfef0636440a882cf351e160ca47ac431ba20a405c18d9078a2171cbc14c83dc9fdf3fbc1988319065a3fda884c72f220f05cc1ed5105863e0cd47f85103a2063fbe882832506763fba882d007064241ca881cff920de0ca48464ef987460e944884ea980c2078a74bd1031d2e00ac0178ef89d2f440c75480351d2d440e016803300723a62880c1f9082d) (ReplayFast.packedGroup 6 0x9a95bc23305090f461f883d0a55b05040ac527182e64732628ca41255a310c16d8be124e2315462892ad18861d6452092b705b62f841708b9125821604424887912ea25c496180b325924b2c61a92a703a64b12965cc55255a310c3ac8a41256e0b6c5f092c10b020f9c373922ea59331549608653188625d44b881a3259230d414982cd07ba08f437b86fb24ed4b0e62a92c1188625d44b892c3259230d2961d2a703a64b0a964c759258f1b9c1f3870ca58b05cc90c92a70362041c90252c382e6486414992a7035a041c160804524094b062ac9270a57f1bdc1ed92bd8d261d0a95dc04522454ae63b1879ea54f05cc95352b783ea310a95ac6fb07b94ace3af879d04314ac6149913f03b24732957c16107ca0662628cb2918aa156c520809d03d24ab462187590b020b6c5f08c5124e318cc62e4c5197c221248c681e907fa49c40cc8c3502b6058c1498c510dfa0f72956ca4118b20b9c62152ab8aba1d2c2c052a985261cbc39983dd03b244fa953c293227e4a9639c83dca54705841e8c6e707a14a8606680f4a53f025c24a529d85623cb294dc1f90eb2160a94cc70d252f21e43f3529584724a4e1c381dd22814a4642c88310a3d4a3e2c1922702b14a361198282a5170b2c1688657053d4a2610b92878f4e1fea942c6eb08be14ca941c0af01e149fe066838b157649fc11c821d04fd4a0620b924102b149fe1c58abb04720b2c16882950e7a49f68908386a4f71bf42a452798c2219da93bc6310b6149d605780a9004d49ce36481490a3d49c60b0855d03da21248c6809d033149be894828ea4db00fc05b430d8dee05dc18683dea4b7033489fc293059d1b8e3a4855f02c61b9422f86e18e1a496c29944ab8c2245d221bd13f033105763a581ed0aba16044248879101e46344238815014649a40cc84950e1e1c9437186e50dc207040ae815f0d4e21d43fe879b0ebe11b421b84aaa4d7033c07a52698e961564933d22f0b0149962e5822aa4c705d42a352618c9212a292fc1d901dd49763728532a4b71f8c44b525982fe1bf42a352578fda49564278582a4a703341675251a31e0662927c0cd247549368bd8580a49705840cc523f8eb248fa924c08b0179491e0cc918f0b0149163788546a4871d7c3f952418f161fb291fc3ad0fe148f606682932477194c16752398cba0b3a91bc7850f3148d641487f6a4671b942985231a41a48be386920190f221228f9c84f2405479e3fc8796a3bb1eec3cc51bf90ae211a8d5c769108d46a63b38796a343170430941cd839a216a8c4c651096d461e2dd9216a2ef17048f7488d8dca22328bac6510ced45ce2ae920ca2df196c30951678ca60b328aec7dd10a5455608986990625454e43c870ea28712ec89fc09701e1449e10691dc9d5300fc75451018b76459a5ccc56f22a52a66017916e8aff1d442bf48a38416450a450c39f227d227e16a9200913b00c48df46ef8dde45da44dd1f323cd226654c8b98912b08248d54893881646a2447c617234122362b89186910f1074893487f80724552438c1ff22e521462139188908b00ec8ba483f8b724572108c1ff04210a36101828c8523080c148428f84060a3a236c41f08d916062b785808873107421c443f883a10fa1b6c40f06d908de1008236846b080411a436f881e0dba1b4c40f06d10d9e2078366842f07fc10b421383fe084a145c203051508660ff821885f3081417c47f18816440220bc40b082d13a621084e88877107421d443d883a10f2272c42109c9139e21084e68a6715c429944a98aea12a2297c5710a5d1e4e3f887928fdf1fc43f747dd8fe21f723ebc7f10fad073642881cc8f1f21443c7481390a2204a40cc85110311f8e428883e8f1721443c5400d8fc600323f0c7e30fc11f1e3f187c68f4f1f8c3d347758fc61dd23e6c7e30f991d9e4228766903f211440f482b908a20aa437c87110dd205e43888168f8321c43e04101910e0402418c887106121e644a88929073225441c480f912a203a3dec8950f79215e44d88568ed3226c3b44837913620da417c89b105d205644d88148fb3226c3ec47cf91361f3a435c86b10f1210e43f8842903b21fc40e47c590fe1f1240dc88f10351f0e44787c28f3722343cd475f911a1d7a411c88d10451cb6451872c90bb2274396485b91421cb242cc89f0e59215e44c872c8b2721642c9485590ae164a3cdc8550b251e6642e85928f2f216c2c941cd8f3207323c9c79b03991df63cb81cc8ed31e4c0e641018efa0402006c76900191d9e3b3800c8ebf1d7c006478d83da15bc2c08849112a1e340b0819711261b9c385884711361f6419583ce879b10341e643cf881a0f3a1e8c40d07a114c62b885308a3b15cc28e451b8ae6146a28fc5730a3d129e2ba84a6894b15d425244ab8aea12aa275c42109d548362b7857e8af715bc2bd457d8ade15f2904c5772419480e0fc9202a3f709e48fd513b8aee44ea8f1c20b23c5465e2f79196a363081c8d851b3840e46ca8dcc617237146462139190a33b1a648ce5185884e46128acc20d22b144e61039138a317109c8c55171883a45c28c0c5772301447e2b3911ea25f0114897422f840e08ba114c207045108ae103822a897315e425c45418aee150223dc42708f511d6213847488e7109c2395117841a445a259c579096512c62bc84b0896f)) (q (ReplayFast.packedGroup 6 0x1bc8e785fea75f199c2ff53ad8bae17fa9d5d19b08594ea601e928704294e9e018842d233601ba9d2c03d27054e8e40187968ecb1d9440051dd8c2e47748dc538980564e229d0c39f07622f9a9cfc5cd06a2448a9cec59f0c7d4e6e3e9877ca733167c31b53978cbe18ea9cac10706294e4e0a193112723451c0ab538f8cbe17fa9c6c61d23154d3e9a78b80a70b00f49c28216a71701540385169807205541349168a713037c03753878b4a1ae23bbc0df0ebe1ddc05253858f3e1d8c9ac5383a50e085a8f3d1e708594e0602a815500e14dfe3b185fea6fb01bc10a82df0bfd21c6017832910e14dee95c85fea6f309dc8cf5255a4aa1f529bbcaeb0a9a2bc24f6c9ed073227c28a6c0fb064e45329bac7670f494dce01c833302aa45329b8c61d23094dbe00c80b6a6db4a1c10c44398bae10e29b5c53523094da63ea878b02ad4d9e089869906294d9630e8636a6c7301c1cb8bf2a6c3049c90886a6a363172c15f91b0986f0f9461b535fa4364cba58fcb21163e0f9c595514d824e4534438535d8bae4d6e02a843ea6b3175c8e3535784321a9c9aac86b0f454d4e3648149265e4d4690d851ea69f4d3c1ca839b157d4d3e54b83971709462626b9188a69b0fdc449440d881a1b9c42b534b8f9e1f929a4c20b04120b3295ec69725794d1e51d84cb187d4d16373870ca6873e94858833f20010d6618281150d1a0d621c7c027240a0e3a9a0c09d03d2066299fc6ad0d66470a99ec2cf05a20a5c11e85b08b2720a42c9533b8d82050c28f52dd83ee030c96e8582a2d301c48b48216a6731b040a1875103e6055c3c387890f1620bc42588890a3e160c36d843109764b3a99bc17f0dfa151296cc74b25b1032606480cb004d4cd63668388a6671d2c2a78580a663153422f84bd21e54cbe364814906d94cb60a186c10a394cae178869d06b54ca62df842ca64f4c9c139826520094c9e76e82671d614c96425884d110a21bc36d87290cd51f5e2c1931b0fae214a8bcc089041645e2991c08901794c8622c8286a63f07b40b1855124a349449064111873e044298ec35905e20dba98dc39f02821b0c1b653198fa60d9a98bc54f15254c563729266a62707cc0ac53118d821b5a987c14102862faa088c14126150436088810d03c52d762ac855b0a9a2d72986c13703594c2e3a8928f83e64a3a984c00f003202f2983c1f107ee1d341d18416a60b4c1453b84bd14c94c1626584c119914c0e0b981e2a5ab035c32892d4a5ef05cc1ee46fb8e5e1bdc37d911b0b6112ae97b84ab260612fc6645303899212ae25592fba5f6338a665d30319c629ec2628ccaa6074c0c26784c719914c0e53b84c314c94c0632e80d9096d31560a48c54a5ff0d1c95d52fd862e4b6c18d52f7895612ec97b8be183f649aa255c4ab03f62f82255c75b25fa12ec25e84cb0956299297ec4bb14ee13042558cc8a5f712f466552f7a5ee29dc2648a7aa5f305cc8ea52f78996133467152f582e64b12979c29307b94bc606a824305a146ae2b781432356160a977c5c70d714bb6029823698bb197462e52eb85964ba60ee8388a5cf113c25c52e583da132495552e38dca1c32970c1590f161f5296fc5590abe2d828acc31322b21a642a252dd8952205c42652db820e0c3a96cd20d24021c2a396c7d70e594b0e2798514a4cf1d2c933523fa40a0b4291cc429084e150a62ec0d905a131660b981b098ab1b241b54c4d896a16bc5204c4b8a8e07643d847db8f1e1f6a3c6c55d0f19310e0ec854697231d8c42a4ac584720b34165873d15892ca61688ac583ba0e1a520c0d9247125c611985f30509057662a89711482310c562815d03f62ca41fe8b9118b905764b88a4102ba2f8625d92a097234b0c62c8ac518860fe43198be0958b25c45208ac5165207ec96c4ac5a5863164621815d0976313462e875b0ab62b1425e8c4b2406194442986770fde184491f8b90989b4b0c62c8c430eb2057425d855d25b2074c56284bd1896480c32884b710962124218883110f231340a1851f0e461c3296cc9711482057425d84bd24d6312a961d2c318a925c64b88c54a58713240ae4c51a402483261ac1d901e925c6265815d92e231440ae897383f64a820aecc5112e22ca40ae8c4312e62f841fc82d505ba2e4462c80cd0ca61d6c8a08677047209ec96c497382ba25cc3198c5892e731546288c4305c62e443ab92df16524b6c2ad8581231e4b0a4b7c5cd045505765948c5112e225cc4b78c5d186a2f8405184051ea218f40668653059e022430f80bd0c7e00a42d9815d18a930d65948c5d25ba31545948c5d18861d344b8855f21a24b6c2c0856b1092463496f809703324abc0ad8c350dfa0af41ee52df98a225c407852dd87fa310a96dc1eb18854b6655d9086a5af20c442552d5888612da760cef31d6e095476052d390722122968c78f0fd94a1e943842ca59f17cc22d52cd808a08ba965c739227d25c662884d912e14b2641788470b0549fe1218307004d25c662c8c5118860b745f080cd12e22ca44bac1fb016203b24b8cc5918860b745f082e3172231540fc875518a225d44b8855b0b022124429918d0fde4b0c93f92c10fe2073c1f283fd186a3174962c29323994b0e066897512e2025c9578c3524b60a4c39c82cb07ba08ec0bb9274a583033407643d182c20f420b8c16f02e2) (ReplayFast.packedGroup 6 0x197c30a8b910bf9140664684830a02390c28994468a0332342418501236234f42298d488a031cec39a871b191a120c4208577069a34b469e8d391ab634d428087050daa35342918ce09a5b172c15f863d0c7e187c69684d91bff04dc05d4c8da80e210439d87350aee35147338e1723620d441a6871b1cda37fc38286d519ce153467040b58976375473c8d2123620afc05a8c8d28224efe6c488410e7607540ed8341036235ac1ee93bf1acd50466c48d631b061cec0ed8d6507be35ac649c73b0e6a07540ed85770e0a0f140d8871b192532362bb8dd51a424dc46bb84bb016a358c15f80411b06172c39d81d503b608c46b283df036235ac1e294110c76167c2d280bd0aee15e400c801f234613cc6b98d7f0936148c64640b5857e01040ea81db03624a8405a4e798976172c3a0873b0e6a511430f82bb1c861c6c33b86389a5b076c39d83dd10821cd41a88347069a1c6ca248d2d1a72356c6988e791a6951263a08735057e19dc31e544783b61cec1ee88410e6a374c71f8d3d1c1e46c41a88347069a391c38d8de51bf239e638283c50daa327a6ead4071cf136d66ea91e11b6951163a081e1059d510e00f813a9533014c54c5441820e04eaa1ac0350b720ac4133821491471d040f088a3047a0b4273cce790a0e50d2a1bc5d9286d45862dc9160a87f187c14f543d8bb2175ca1dcd8b23c2366aa1acd77286a12146b7543588a612046bd53e3890a35da73cd3e31cf135862bc85d90bae35848f08d72a7c7142c9f1848f286950e62bc85d90bae370c8f08e48a86f014c1308234a86b121c7195433869a4aeaa18c5790bb2175ca15cdbf23c238b272dc5791b9a478472d541b820e0c4a9f1ce670a164f3e2428e3ea78f15e49d385ff01b6197c26d52a383fe080c1028dad1bba37bc2e582bb25fd3a562bc85d90bae3a366e491e11ca93a1630f86389cf3360c2438d769cd3148c9e74e4385764e7a6d7c5bf27c536162bb8579232134660d880ba9083346428288411d19355e2bb87190ad521064208e430906506a573c67d15ce455a68cc8411c86501c73484851aae120c7468e950b7615dc68c80311cf236146d784f51d0a19f407e92a30d521c049e3856aa54721047218d191d2a00c42dd92149cf3210472194071cd2120ca1548419cf221046ab8481283521062bb8579232239a423f85031d1920ee0f98751241a1f768fa86da8a6315dc8ab86a90947060c25140578cfe1e142dd841b0656211407d86a90d4e079c0b1940105f20bdc2ab853107e2050441d88410fa61f743c9931b00ae4a8aa17c56d0aee15e46678cc502924cb4063942d90621df2a15c5071d1950a60a181f30e9648a4906542780a61d7a9cec595273936be18b833f1b5d50962dd91dea84715dc2bc80930c4e11ea28cc68f0625128e380856a8943146428b84a309420732a10d22102451c7e38f8580818f0314063875ea83f221436d541da52e1c22908c577281d2bb635b871a95cf48443544a8b95165074573855d15d950762a8855715e536be8d88daea837501c7345419a81e14529cfc045273d39e62298e78a8231d0439a8676a7b7169431f486590d621929c1c5cb25991dee6ab85b71a7250449c193db1a4200ec21687f30ff61fd43e587850f4e1d8c3bd94172836356c2828d53031e04a4191832f1a6234d41dd91032831506e69c833d0daa085c69a8d2507820eec13b941986be34a49f48cf0a82f15dc07b80fd01f63534698869909e54f6e9c18d571a7216dc0ea81db0a0e143427d8d530366356c6a687050cfa4f6c21687f710d61aa419d83251a4a34c4a0ac10723754f6e0188cf0a707355c69c85b70e76077c0ea81db0e7e4e0c01e803b1a4a34849ed8351068e34d46ad83db070a1b5444c930d043647b29c1c3171aae504469c85b7270634d421687fb0fea1e143d38763042e1dec69286d51ab60d441a48d211a6203ec094818f0a0a354a9c1c317282234e42db93db27063492a09c7f908594f6e18b834d069e0d046908d5b1a6200ec33f80fb085a1fcc3fd87f70f921e149ed541184e633c2a07c4292339503619f8216a8171fd43b187fb0eea175c02a85ff05be01ba6a0cd4123c234a2a04c5cb2575501e2bb8579280b1874239477b8b6e15e49ac8d4123c21dec694470f8e961c3aa01c6fd02fe0f72567c3fd07e22b3aa00c6850dce0be29ffc5590dae47d490653fd89a612da98bd1f50dad2a2e5459317151945963ad9164a4bf073c92f53fb80b608d29f9c2b527e54fe619d82b504314fde3788540a7eb187c31d53f38672062c8a78218a7e3187423b53ef8c4e11e29f6c5d700aa10f29f5c37104954fa62ec92eca7cf175c30053e586e20c429f1c03d04314f8601a802f1d410a6614c817b07ad4f4607f832105f24f4410c47ad846a0bb43e287aca7bf007c05e53dd849e08523d5c7ab0f3d4f6e43582f9108a0fc435453d98ea6105c9ebd3cb0dad4f5600f80b8a7a716f433f821705ee4f463e4879ca79f03fc34384eaa79b187431f53cb8fde222a649cc93193215445a053c985f21f343cc53c78306488a9e2d2150d51015e100807d00ae00328cdd19b00e11dae3b587faa7871d7c3bf53c18f9608d29dfc6d523d94ef60aa91dea777006405c53b98026007c05b53b78daa1a9a9dac5d700aa17fc03784c708794ece2eb93aea763))) (q (q (ReplayFast.packedGroup 6 0x1f42b686a70d52453436986d1263650043e988590cc617fa381c5f309f6228a352c5792855146e9af851a8d331a1c17b84e9265e1b249a8458f81fa03ec2c78e510d3201fa2fbc3710771164613685b906664dcc00391688b1f15dc07b80fd09e63942295c5770cfa19fc728919d00fd148e9c784da818b16e41338e432572085a03ec5d90bae4efc06285d70bb217cc2918e5b00fa02d473c833b02373504709407d8bae17642918e5b0e0650c401880c519da17542c2858d0ada15dc195842d0fe61fec3fb88230f0a1dd4435807f2422394403e80fd09d2048c275818302c6460c2fb86a50e02155c2b58e9480fb17642eb85231cb60314195807f2422394438194310062161421687f31046163408d84eb02a6175c2ec87032862148c72d80c5067a046c03e8ced02a215b42ea858d0062161421687f310460cac03f92111ca213a428f88350f2614aca03943880ff15e46fe407d8062161421687f30b1e1644027875f00fa01fca1c94231b9d148e2eb85d90e0650c40188ced0baa16142c6858f0b2215b42bc850d1ac2141427c842d1d2a39443f980fd104613a427585230a4e50e4a1191a302a6054428f88350f26013c3af807d1b69468e2ec85d709f239442828e950b1a14346b080fd0e0650c40188585085a1fcc41184eb0a4e13a43fd87750f0a33b42ea856d024615448c185f715e1460e03a807103d20144027942d0a3d1c0e381844b0bae17648c185091cb5460e06285d7067a384a381c5f31bcd03162eb85d90be60314a1893bf0e06379e28588a28e0700b43814d0781fa13a409384eb0d4e1aa40a186d30dca4a42381c5d70bb20314a1884f71ca217642eb80c52862112c70987031cb6161467c85031d2933e60c7870515cd1c0e0628509286117461368216818b504401d85d70bb233e41c58ced0baa16142c6858f0b2217442b685790e06396c21687f30ff6208c3c28de723c2468c02693bf288a36dc90883451ca203f427584e923be04a43af81630286147c0a98d07018a50b26f3d4110076161467c85d70bb21c0c72d842d0ff61e9c3f987c9071617542c685d11b82460c9df94451bce1a3c1a2831102ba006c2fb824b042e09dc73c5445807610b43f988230f9203ec8ef82f702a20db43ea84f91066394428f84e8a3070d7c1b88de701f60bda381d41100764a2473c85d70bb233e42ea85d30b0a16342e892170da617dc3818dc12346113c8c1804d277e50f607293a68e0700ec21687f710d61aa490b838b19da15b42bc91e104ee1c0c42c87d3287a379c1b4834106e22e02a1ec03b085a1fcc3e480fb05ee4c6c8ef47038af247843818e1299db15e467691e119d54a262c2858d251150462eb85d90b0a16342f980b5114639e4286803d1cb64a2690b842d0bee4a229aad355042d37f66f391e11b6d33e62ec85d717ee33e490893bf1bfa00b472880fd282139462bc8dc723c239426fec5f31bfa228a683c579188e14142a88e9499f317642eb8bf71bfa358467c943d005a341aa1ecdfd1ac2175c2ec8bf719f2379c07d93bf282305542eb85d90b0a16349de812728621e0c284887b276e396a67cc5d90b0a15e48f08db719f2112c07d815523be50c29dfc5791a0e478467c4dfd8a1a17cc08b8c931cf217642eb8bf70b0a163472d86d50a1650c401e92169a8315e48f08dba97ef15e46fe91e11b711dee1368870876f15e46a040479b06228c1a1837125b6041c6ea873b03aa076c1ee83b717ee1dec69e81b3008d4ebe3e5876ca5470cec6dd52418b4a166431f43b7811200fc1a18107041a0dc488b85ab004e08ec1db4e798af250f26c1c74103c20b426bbc7751009358e1578e0e9a9314344514d2d8ef634f2646c2671081228e05a8dd5108234846af88a30b7214246b7803d085a1fd43b187fb0f4e171c6c1883f1ac5228e6c48841016a357c2dc8c8d1ade00f4451842c991b114c6c48d2d0aee375469093711aee107c42080b51abe16e40ff8d611af632346b785c91a9221543b18e438b72099c9d74d838b72358430f82bd04ce4e3c31d4d498aee375469093711aee1d0439a86150c2e358c15e86770c7532362bb937108fa35da451c7fb0f4e099c10b833b1ad521962bb8579011611ea05acc93108202d464688650a1e35bc2db84fd1afe10842e68d612362472c15f87190692093431e863f1aca197c30a82050d0e2e442ff48659926323405a88410e76076c43285cb2362472c15f834107b633cc45185031add228e6b282050af215dc8c88d77083e362469685b51ac21cec39f84f5113a1a6c3f988a30f36185c6b14d2d8aee19f433f8d7f281e3592432c8411926323405a8d891ace1b542da8d61008246c48e582bf062e09346968357242235fc33e85690c7a197c2fec6a710ca17f2696c73b03b602f40448d6b07ba47b2670d1e10509324e28380b4991b02d46ea85071a412fde3bd85111a7914061d1823182ae490420b40b59baa1cec0ea81db0aee02d42808d211b0601049b882bf1aee32341188d6507b606c46b580bd09f202246bf8d630a460f141528bf6991b375405a85011b12348415f91b10082360c39d81d503b606c46b580bd0112358c1ee93bf19263592280c5cb10821cec39a8c8d083e14046a98e95254646c48e582bf06a20d1c1a6824d0e363a446f78e070c7a18fc2da867f0daa) (ReplayFast.packedGroup 6 0x4fb4231875e808f14242f980b502a2015c27c804700fe38ec07e8d03005a0ef46fc815527021dc43c08127065e383a1dec0b5069e1b4c13b80411a7a045c0ea81db1c1e06b40c58afb06460ef41b88de482a3015c28482731a05015e2db858f0ef6015c0a8826b087e364c6928dd50066062c07e832f244510fe13a85b70be602d401d80fd087d054602b877b0b1e16dc2f98517016a00ec07e8151087f10b43fd878519fe10fc678451780ae1dec2c785f31a9216dc01d80fd085a1fec3c287a70d32364c692843f865e10fa0a8c03100fe16dc9d5938080af1dec2f980570a1a228c07e8151049a163c0238517068a17da28bc03b0b6e10b43fd8785049a099c28b834f0781145e6928d930a6210fa02bc05702a3054401e858f0b6e10b43fd87a70a2e50d4678451782a200f42db807f085a1fec3d3807d0fea1d8c2ff821500aa061e16f93a682a3163c03f85b7008e17cc0a88d251a6a02d41a78277007633c421687f30ff61fd43b087750ec621920a8c07f02a2061c67e443f831604a20c3c07d0b6e3754019842d0fea1d8c30085ff0e9e1fec3ba87f30ec21a7402a93ed276a10fc9d386492622030c2828889030e206424384a882a301fc03e85b71baa00cc21687f50ec618042ff874f0ff61dd43f988230ec21dec07e869d0ada21fc6748cf700aa4fb49c5843f274e19240a881530a2e4c44061888111161e4c42b852d0d0613aa43fc07f0b6e3754019842d0fea1d8c3fd87750fe61d842c78047069e09dc4328505091e3452432c07d0c0217fc3a781170d3a07540ed805527164ed421f815326222224282884f035e160c583811f17191dee2c7807f0b6e13e434e807d1a9a3754019842d0fe61fec3fa87610eea1d8c3bd88650c0217fc3a78d1100aa4e2c21f932d262221c6417888090cb13e41398d108ef73754019807f0b6e10b43fd87750ef609d4688477b80664e0468846998666085a2c7c07f0b1e219401d84f91a2216dc21687f50ec61fec3ba87f30ec201f402a8273276a4f1c738458f90ca1dec2c786990a0a36b234cc57726e2120c6cf458f8ef61a64133803b00fe16dc21687fb0f4e1e142bb93710b8e163c298868f0d721c6443882150672502c67f48719b3e120c6d6458f81fa04a410b81831aae163a432c5f31a911a662f98d49062e1dec2db803b01fa10b43fd87850f4e04a40c18d570d32085c2c7477ba39617cc05a803b0b6e10b48d887f50ec601f4126821b0bfe197c35b863c8da717341a78277045d1a963a8931e8d33099c2c7cdad031e364a298c5311b1e0ce46f14531864e0c8c6c9405784e633f2023c5f300ae228c6ea8d29016a362c27d8dc70b7207fc03f841d00fa1a946e6867d0a62142c6df858f085a1fcc28388230f36372430a88651b86011c7348db68a631a946e685f300ae228c05a8d8b0a6216e434c807e8d4b17cc02b8d488d3336e413586d5270a142c6df45318a1a4a8c6e640578d4a36fc2f9858f0b6e10b43fb886b0ff61e1402b8dc70d3237242828dcd0a620cf46dd45318cfa14c234cc6a51b7e120c34c46a588a6140c6e48dc508fe1a66a038dc280af015c27b8dbe80af01fc20e85f30b6e163c21687f710d61fec3c287f30f9215dc214919d1b6e081426e869919d615b427a84f91b923734195867f00ad1a662bb80fd01f6371ca078db68b1f00ec01e80b51b1514ae0ff887f234e223a1dbc4bf1769062640187a4830f381c68a811b805a4e0203fc07f0b6a396c2db887080ff4efc2f986d30ef602d4016807f0236396c28184f71ca2112c72a8e1302470cf467c411b8a1201fe03f8e5109f201fc728857902364784352841b277e22743fb886b0ff61fcc2f986d30ef602d4016812309ea372203fc6a5277e17cc369877b016a163c0c4807f076e061c72d43b78a0a1a9420d93bf113a1fcc03e818900fe0814343879b0c2a15e408d91e1104615dc6e48e6908e6370a0c4c5790236478435281890a0a372422784891b89062672d86d30ef64efc2f980b5031205545fb8341023615e48f086a52362501c1db84851b85062635285f30da61dec05a858f0a55046e352841b277e22743fb886b0ff61fcc2f986d30ef602d42c7802d0236396c0918e5509ea39440c3807f031214ae68391de831337049df85f30da61dec05a815517ee09dc1a085f6830f106c44e87f310461f2419593bd23be054434c41239cb61e143e486a50836163c08b8ced0ada15dc2a58515085213748ce852b00fe08141958057908a485c8ef86a905ee061c0c480570aba50ba08dcdc10d4a106c9df889d0ff61e143f985f30da61dec05a802d00fa173427c8e510a0a395408d815517ee09dc1a7822f0022048c1de837100fd048e41185770af208143438e690f36392430a847a8237163c091818f0235341e19e811a8ef715e4a1d46d39a82396c9df802f0b7217cc36985d10ef60cfc19a807f008e2fda369c6d31ca2350472d867d08424efc017826d0b7233b403e856d0be61e743d287a30f3e208c3c187f910d61d8c44e85ff0c021a9433186d10a16228c19f8d069a8317cc6a493bf0da63944210802f0b721424352889d0ff61e9c2e88339023521c628486a48e07469c8dc46d38da613e472d46d38aee10a48ce807f0e064efc13688710f4621ac194802f0b1e4f4c3cf87630f3a1f2433f85b919da)) (q (ReplayFast.packedGroup 6 0xf1ea5587570c7a172c2e0828304660a1c1c585c70b66475c96080970eae0e2c1dd8317078e306c55b8bf717e6160c0a0884b0f121f4c6768367022e0bc41ad43c78eae102c39c87330c86204c47588ef15562ac455986c30aea07e4a178583293e212c42388490bea1c6c3e9888510ae203c2a5836d06d21b5c33d8495028a0f1c23093c890271ce43998be917de302c98d87d510261c6c2a5849508be158c60a4be983e21ce439985831096212438d87d3101e152c98d8be9092a117c2b18beca3af073c0fd94b1288a306c58d942f239a475aa58cab3150250bc1f291cd155951160fd81cf03ca52c4a228bef26361f3c3f2841707ca47345fc54b1a85e160c42591cd0fa64c6c58883e517c952ae2e585c1050608cc6018aaf03e652aaa57c3f5285d52b62e585c1050619742e4946ca9572abc6018be717fe301c3aa84c30fad4f069e093aca95301548e793aca94f44c40a7537d996e4df463654a58e821cf41c494a387a6078aa50c6c3073e1b6aa4fc75526be160aa4ec759251d526e08781e2a2a7454c3f3549987ea5042a4bc02f1ca201548b554958ee601baa49c159228e1b5aa48c4c118194f0642f87cb27f519069e0879c81cf190407353fb8bba4feaa47c2f107b51f0e3e1879f042952360fd92c0a9170ff4449547f89862de20cec2dd28fd066e0cd81b90339522601c821482df1d04890930303c64a2c0b78243004d065e0df8196a71f15746ea918f033946ae9d5938f16f646ac51954878e961e32a42d1e100be0b2a67cc2dd05be2972614c7cb19f12b0ea42815d18520e7c5615485a90a0eac1c98acaa90b32041c88af4a907287450b94818986286aa3fcba509862eaaa3ecbb7097a2f22a3dd47905aa0ecc56e547995460ec45d6547780c2092aa3ad4751dba096c75e547584e60964821425784de095c7565473a67a0b5416c8cbaa50307c49405471811602e29d5d3ab113e0b7416f8a14994732d425e8ca2a8df3ab412d8ebaa8af0184a2b544781a2511a3d4c5d9286e1ea42ff546da3c2116a9a5c75303e24d2aa35ca63097a29d298bc6a3262e160aa34cbc924ae2eb29d5d3ab113e2872a33c7890fa622146b0815706561b5aa32c76d00dd518e05e80f0a8c31d1c35186d6a8bf1d440f98582a8bb0e2c1da8c1f17e22ad43a986c303e2105c3f487d3110a4c6c11982830be61b6aa2dcb6b05c62f5aa2cc3a316e145c637288568f6b1ed411a48038f5e200c8b8545786ee092aa2ac055274d4d2e98d934b082d514e1cc8aaaa8a3031c43a541f882e507c3f4544f83e2495aa26ca9505c62abaa25c3b107662dc2a24c7ef082d511e04482caa88b07ec58b543b823e50e69148582a8632abc17389e8a85f07e492b542d820e0c42951d2a3144550ae0ee80eca823480c8bdd17b0fe1495e3ac92570fe1473e8e7806ea803301c1718b7ca7fb197426d53f385ce28d28dfc6eb237d4fa608f9338a7c3049c5ec53d385ce28da9e8c25b01be4a429e3c239070d4efe5eb83ab155d4ede36186daa7570b6c16b8baca71f4e3c51482e3141d4e3e17282e716e14e168fa8582a7030ecc557537d8e9e1b0c436c66b0db622144365373819a0b2a9afc84d10de19aa9a8c6a3074a423299ecbcf05ba2eba98fcc0702ba0e8c55b531596e22dfc1f38b6ea5bb02e44b980bca5ab022405c52c9a78604a2957c7f911394aae0e781d901d94a8e1738bd6a52300c40299437275e01ba944c1fb03594a160a1928ea4ff1fcc912c7cb286d488e5d884051601485e1a083da845301141a68228a3bb07ec076443f81f610fa8d5c2e11809469e02993c10fe5468e39c82c507b146762cc859506e24fac00d83149d5308247545101883644028cac68727a146262db93bca307107c8ee438fa6920e3a8b4d1c326791bee39c86faa2c307cc8d5514f841a49fa8a6c5ab2329447e2da93b68a37052428d4e95807a4a2273cc54f262939a626292dc8f1b0fac3c64d358bbe34d2482c1ed12091b4e2a886d28ba316e42e8469980721a6272dc5b7244934a60b692848aff15bc2bf48a18ea222820a6c14d1a51394601791609c8709849f44e138ca24ff26fec03d27c137560f692aa913b106c44e488f8406223a3f8c7590fe1324e08b8c929b8f033c8c44dc589a64b526e1c577223d370615782a320c536fe00a80170c9936e602192489b6f4c9c13182711d7536d629a84789b17177c2f087429ac31b0c1b54d578526500a6a6c089010a0b3a6a4c1750a89350639e87390d36193269ac6190b8216c2694c23f070d341e1379326894f030c26284a699fb07ec06581e299f3176411a4cf18af2033c0f14ced83e2055a675c209084a17bc11649058aa24832481c903120a16c25fbc1f903e22bc2591c1ef03e629da43fc3e107ca2c92432c3e107ca2c8a313c6270126159c23c477b8caa16c229cc0910a7211e23b8c089053d1b4e0b1858e8bef07b40cb458f83da0662298c1eb255d14b63a893108a2f10743b0879b08c24fb2231ce6d2846378221fc67f05ed049e3a881f325924cb202bc2bd0171011e2f98d490a12015c0238d970b7213e471d80fd0072049c69e93f31c1d0ef634786b882a300e48a78216824f015c02385091b2e13e471d8151007203f42dc81ff00fe01f46818055024e1db43ce885f26f9049e03f80550aee4dc4719841d0ec2) (q (ReplayFast.packedGroup 6 0x8c2a25c657288f194c31d544580622ea29d0c2ff07054d8e9d0936292e315a40d849618d8e25c49db495f88b20a0a476c8ed11e216c24acc95f12c216c24abc95712b216c2a00c2ff07091b7636481490e721cf441887d30db94f26105820926e51c760f98c7b109620c43c486c10286147c9858157086a00b403746dd8a3a315426e82f10d351b6636e871d0db14efe36086daa723194c997c6571b6f051431d4d079a0e36da926c74b2499498e1f0942e882b07e41fa8414a4ab1f3c6b0524d8ab215ea8e4c84b1092221443c86d70e464722925c1f3028231aa914c3fb0762224a628cc5126891c2644288790e11475e1d8944e8e131a8c38451c784ce093c76251a38e964a3a8c7ceb904ce3bda8a9c747260e0fdc3519152a2c74efc1d883a515513bce1fe8b169aef09cc12c82651fb532be2b3926299474e4436b4c7b8ea2160a635d2290af90516329814498cf13d42a44c178ab602747b848efa31e23ba5fdc1490a392fb60a08789110a056413993b68f231e442c04bc3899e2f0a5f4c23905012f0e2618a2a975b07cc0f78a1a975301549ae8d7700dd1c2638487230dad2e467b986d51ee91cb620786c90e5a4cba577c2fb06b52b664fa82db15b92b2e8b18158959315741fe941095630ed41ae49ad898607cca4f48fd87324eda475c2390beb0ed4140416f822e14520a2c5f511d60b540a2816f2356033432e8bb7135a18f425d85c705aa2f243ac81f90e721ccc47e94690b060fe415988490e362c24407854b23fe125422f8bc2935b0b545e481f901ea07ec58483f911fa12f4a3448fda8f251ca475c16f0cba303460c814516f617d48d585cb0b82171c60f83af264e23ac25d863d16f6307c1d787390e662ad41e083bf289e1c6c47e809725824aac0fd8b1907ca2fec4d4c2fb23a923f62a581f90eb2160c424880f092a117c2b18c1691d7172c2e084bd082517d60b7865d194605bc65a816f028a17042e58bad0c7a3014a3987510e7a51ec56e932703e60f041df8583109246342fa88eb190e2ac45a580a30ab623ba475c2fb10e721cc8ea45f5980a0dc45588b4b0146156c47791a3190d104e209827304ce3ada0b7c16f05ba0514a0091ab0b8e19741718b7316f218f426181f911d6172c39c8733289a512c3629257109621243e9880f0e36152c2fa8af903f647fc9608b77012e23e622f84948beb0b74a00944d28960b8c39c873d07ea0f94a2d8b6f0bea0d541ed83bf10e7075c1c445f585e20bec5b6819d828235820b7c5f505b205148d588eb26e619740ce8bab0c7a44d45d7865d174a4dcc066859d0b36165c39c8741153a07cc362884b10921f4c8c6880f10e62c040fd92c1288e1dc4056930302e605bc8ea813d172e22641788d6090e7028c2ad8873092923ae0a291ab058a19742e388eb05ba0b8ca008b7316f218f4a2684c303f21ce4399944b289e1b1438d88490a96203c47c92c1012e125422f8b77280647fc47e48f9839e07ec47c48fd95f20f945b748f995f20f941ee8b6e91d705148d5865d0bea0b64a39819d175618f44758a9c91df07b41f6924a91d71d3c32e8ba5046603342ce859b0e721b1c0f98b970d8a21248c6880f11d62c040fd92c1015a029c0b748eb8146156c24a845d10e7117c5d488eb02b605fc2c783ed173517d60a2865d0b8e190c5b8940117fe300c2fd874f098619ac439884f0c7a19745ff84c30e721ccc2fa854b0e35104e81882651de50f1e1f9942e828b05141e385cb0b820a0c11c865d082618f23ebc3f9164d104e2e585c1050608cc143838b0b922ac48f08412882b156c20a478d8eb2105692687f08827116c25d878d10da23bc1fc8413082a2d945af87d7151d23bea178aef2696338a436ccbb15ba32d440cc7510d8d1e366378acb18f62ccc1fc944e828b19742e585c1050605142e484db28d91b1e0f987d68d8b1d542c145f58eaa15ea24bc7550f1911863a7886c828b17042e4865d0b960a0c143838b04720f1c16e946d097608cc12685b30c860eec31e88ef028a2b7c4d689a9194a32dc0a081f308c22ac45a644618eaa028c2ad85811096212442687d3101e21bc1b68497092a19ac36286c7238e11845c84145862e12ec16e85c70b66190c40c88f911fa2b6456d85f52582025c5588a8703da0512558c5c70e721ccc342c5690e3505162ba86c30e9e103c0a245f58aea23f447c86c30e9e103c0f281fb150e028c0a2c55b0b02212c4238849109a1f4c42b918d101e21bc1b68369092a19ac0df81450d0a11842fa858f07da4f2240cc701062e12ec16f82dd26361f5440c8ab10e66190c0dd81f303ce32845a484a923fe117c6574ab18d864c6c3e788810e9e1b5c3e9840f0b66190c3eb8ca10aea216433d814126361f543c5815902ae00b436187cf11021d3c36b88330d5232a443d851f086a5252477c5c70e721ccc5648c6718e231b43a781f30b06212440788ef2582025c38d854b092a117c2b18c6a91df073c0fd8b2f0146156c24a845d08be31ac475c5630a8d0f1e1e385cb0b820a0c32e85c909b61974a3643c7878e301460c87590b96170414182c904720b141198287071619742e38739183e23ac25d863d23ae4b0404b8be9156923ae60280f50776073c0fd945d16320f941ee8bfa878f52b425d85cb0b820a0c11c82c50cba0f1a409d255265d) (ReplayFast.packedGroup 6 0x27acaa04497819a25d220acbf70baa19743299391199a105453d8ccb13d61d5c8bd441582ba08e49b98289052610541d18af515c62bc42618496882b0574a7b8bf7082a4b7c64f91432ad1333611c939104360ed413f45d58baa0eec32993912a86087c2e08286964703344ba9390882b339c5b48ccd0eb212f420a45d58cba194c9c887390baa27dc53d8a5d199629f44f68b230eae45ec9728a5329630a4c97b52e5a96229da8bdca7d14ee54ac505858107fa45ea300c7ef0fe117569c8821b0cba194c150824d0c860334ab78adf196e31c465f82e9197632943a581410f8e130c43489752a862d342d985c125ca5544143884b109a08cc1c587d310de0db433585d50c0155be06693c92722086c32e86530e7225d4aa1859b0b82554414382c504760e2c160809724ea55ac59f8c9eaad705dc1ee550b82f2542a63dc5dd18f5327e5fb8c9f0e9a4b7c44987ed109e1e3cab5858109924bea64fcce716d2327cab6c7f10ab64b44298556b96c214c464b54c1a982244259fd56b07ce0ff459f556b96d20f9464f55698e9a224c3f687e5109e1f642c08b6107a2325aab3c5c70779559624290a4a7974f2c9a653178ea24c5a9ebd3d7298d4e163a893850a59558e5278a5eaac328f452189ff159228ea1e7cd61037e0f3a923c1f7013a491aa30c3e523ad4f2e9e59460aabf30ac7a080df1db1557610582070581556e52f8403147545860b19160846f016c11b52e181ca4b822fac21b0e721d0439983b52a3a54fc69a91db0be9556609b81b4aa9b1664aa151738e8e45ca527d54d140a0fc4527489191220f42aabc6af06b5544639c87330d5e1c6c39e83032a221a6aaaac3e907d62d3aaa9c78510d15546141828504360eeaa91c7532a45553e1438377050555361f383fd1405552e2608cc6aa930ce47e6554791025182aa2c08707b9550e30c8636968f153c5a3554187ee495aa9fc6192a7b18d42d8528d90f21c1a363c751251a1b1aa9dd49b004d498e52e926314a5039e0738580990f473464347dd8ea21f72a9cd3b9295927ae4f5953914ba0eac4f8553987460e944fb49eb82ba28ec1d889eaa9cf0beca7383daaa6f1b0c1cc80ca9497045c1ae49ed949627b41d8839f1489292e52e89f7072e292aa9ad53507ee0ff44ff5535941a0fd452155338ea61d3c52d553187fa5362a97c2ff0d3554b633388a0a6df003c9b7552b94ee29f42ae8a0aaa5306cc28381acaa4f42c47d2833d210d54965438399150523d6a66839911e9548e3a38cb8a98326bc1cb89889edb120c2478f6c8beb086c2fa4c7b80b61eb2631c1f318f604444298b3318de53046314c518aba3142a90c2fb0531547e2e38636aa3b1abc17f8354a9371d04085949a892f05745788a9115ee125c56a551b8eae105aa8cc753082d545e5a48c8507e232e283ed07d064240caa8ad00f20ea0ca486a551389f21512a88c71909fe0d6aa87c7390e66158c576436782820d9aa86c45b0bce111a3e5c7cb1c85542e2778548aa13033c2594c339866310464383e91695507e3a887531969032e3a9941e80cf032c033550780aa00bc8b65505805e45ac10855038d821b0c63b550183f207b40f98a86a8570744a155073864641caa7fccbd16960fc4643506fa11a3e74195906e99672d3c2a88cb2a9fb05348a654fb8d8220e24b2c9651df205741d888f292cb25944d783ab11fd2d061f083f507ee2d02a5ac1d1296953e656d81e7169108c60a18230995b0afc0784813997632dc6568b4d18e21d540f6881298eb1b0c63a535187ee4d420c9c1eb07ea531c9688192a9ef0fd41fb8b68965b0fd41f08b2ca9eb0fd41f08b3ea9e7043c93a85ab062130cea798b2707ca30caa79c3f507c22cf2310c62108ed46d634791b4a9e3021c04281e2a9df132c25e8a16a893512441a54ed833e02f2a75d2d31a5130d60e78c34a9d30bec8ea94e783ae0e12a72c5030e35538e4d184bd133937066e0900f054a3f92a70c50509ea3502a6fc1d907bd53760f983ab10b9536e3a38559241953661d8855b282122464489344a37f15bc8df890490bb1a8c3a8885ca9af15440b18b98a9ab10a499b89d2a48f156c92354d38032035494554d183da0584362915d079952ae32994aaa76f17cc9db51078606441aa27c565289d533e357869a92c30e7c4b0546782821b0ca3354cd91fe0e7c4be54cb8be60a0a3eecc7b0d821f72a64c54b0a294bae1058209041a4baaa63c1eb07ea105aa62c7190c7d530e104820704fd53063f783e50fe152fe0fb84c50b0552661d29498832f047c1fa8196907315d469486eb1071065e0f384170fd21fb43c4878f032d52f61d1815ca9771ce4399871aa973464c07854b795922c42a36c74b023e51b2a5ac1dd01e947d61d893070d464f5a4b0c1f318f647d44b054b38ea207cc2b78c7b285e50e442381850ed125863a88960a3931d1c8e44195822e06528e4c1ed239152c61f3942ea8db1574a3654ad807e04eaa55c6190c7151ee0b9947985f60f6aa39c209041a0e0a8e4c403239151b60f3920d109621243c4918d032f065c0ab51c98aba1a8c42ed1c9241920e641c885ca8d300bc8b58e508ef7186431d46598cb21deaa2ec30307b5516e2018b12a89f13b46a4544da28e33b2118c1f104614e861da8239274150ee0a081f3072250ea118c11f07ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2e7c5dd8bc108161d3ca7d494595124e4416082c52aba4aac31a819322f60d0c94482f1051203c425d8293077e0bfc8e18945123224f449c894307ca53428bdca892856064c39e8389077d45ae2dc805518e145765b88b7d07322db28a1cb71152a0ec45be4c6ba8fe2dca5abc1f318d529965328b56a1972dc4a178b78a1770f148ca5055a01212148064ef7a4124fc2761cec31d72095477b502ba06a09847ec4fd783162b9a544c653151135de6bb91c728dd2a2635b8fd70326472c39c873315113fb6815888f1fd93f5e99782bd26e61adc0c987390e663f5c38d50519b5e16fc01e92869faf472c7eb4fdb84860efa7ebc507199b33341df4ecd81fa5092762c5bb20713b0639c873329c93afe13295049d5b0ebc1ce8be699bb0af49b94cd186ba33361b8835a84bf1ce439e85e9049654bc8e1425199a2094475d8ead04be3ac2128cccd04d609447624ccd999a3b72668ccd104ea09741348fda99a333447e882612009334613682532085333612a8ebc999709849484cb18cfa19fc7664c7584a631d2655c01327bd329633e86a8993332647728eb304aa3afa64ccc99202a09847e94c9984a609b48264c7d97562c1c1f28b9e8cab19548c2950898f33b0463c826104da3f5a63cd03104a6415263ac05318e300bc8b5821698d30834a9d4beb8076461a5abcb5716912cc602a805320a117562ea8b3096c34d8c5574b57990a0fb46014b35840e08840134983a6c6514c55b441593061052598d50129f126b63608bea93070ec4a9246c78d8e53024bec1630aa217da47fc99d11fe269c4d689a292bf1ce4399834f0e3523e639c873d299d064e30c8653032623d610d82230c75064e0c9939105820b144af80f088c3194c321846111ea1f74a4f8caa91eb4df465a44618ca6190c47a949f08c21b0463a48f58ea6540c06586db1112213c2c18b5f0fa30f9464a4193a792197432d80db012e4e4410d80af01520af49b98233047208ec8a18b31097611640c946c791ea0ec4a664193850e0e2c0c987d111fe268c363897c8fa31adc39c87330e36152ca87850706b60bc43e89203109621243e9880f11f225fe361836891f325fc47c89828fa326e44e68909130a117c98d8495101e1f42598c5ab004a108c212821b186a116c8e6827b062a1adc1aa4ae9a63631a2436c86d18dd2a3635b8a898e362a0e283835c94cb299459d83e3162d29c66688c7915d20e5c36e4a6587f20f945fc4a53805a055a46fcb3518aa2d5a0a4c7d311be2a0c54481491ac1237e3e98831033a4cec59847b9951e067459945f58bea122423f90ba8beb432c23e90c08bab54040f881eb151912ae25583e707fa2cea255cc9907ca2d8a226c293060647da20acb35072e2a420c9d391082a064c52e8497196e194c65d865d194a130c3aa8adf03e64e445a6844d02ba047c255823926e60a4c644816107d2156c3c844ab95be05743298cbb0cba32942618755287631c2226ccb70ca632ec32e8ca509861d5456f81f3135626bc32d93910e721ccc10d85d52a7e1c6ca88854b19121604423950f106e34a46584193882a1974329939117ee064c25592f5092e29ec47088df14ca29dc5298757089a17540ae89eb24c5175632d86af2a7d113639c87330e3647fc2a58a7129d616020c9c4150cba194c9c8844d0326238453b8ccb141617540ae89eb295d175639e92eb0be9064e11c939126e617540c984bb057a03c22ead39104724dcc066838b228a33740764193a72208e49b98293199a0574a7a82890e7a2fdc32985d516c22bc46718c97023e1d5ca8d81610fca064c3ec8097079a0bc4a1583888bab4e4411c9373052633348ae444d97ee105432e8653089a238446f8a77199627b4505933f0baa52bc0ae45d5941619743298ccb14ee237c470865b27221ce4399821b0e3654fc2a595110f1a0f94529444d882a197432b865327220a8412687390baa05741dd8abb18fa12ec07892fb2316199c66e917b29ea0afc82c8ed1210a422c7fc888f005e1ee489487730f3a01bc10a80550b7e420c226908099bb0b1415c827e98fb175455d815d019a2fdc32993910e723374165823318fa45ee06682cb04764f248e691d929e64aaa63ed4f522ba2bc46718c7d192e546c0a082f326321fa28aec15d29ea50ba66ec5d507764e441628c9b857609fa2eac0cd2792197432d93910436326c2ea84bb250603c405482bd059608ec8a189d9199312f44de4c9ba722086c06693c90cb60e2ca60953f0d5e0d541828c9b05960b0411d927499370b1413f45d5a722086c9e48bf70cba196c32987390e6617545b08ce313b233243ab953f2a221abc64b871b07ca152c20b87ed0fc634a4a878cdc8bab4e4410d80cd27922fdc32e865b0e721d642ea82cb058208ec04b80af0152326c8a1893113324794ab651438e721cf4013953f0d5e0c141ad8c9f82121a6a64dd56b2806009c4e889bd0a9a117c2c08aed892a203c42445d5a7220a4c162875927922fdc39c87332aa217cc30785d50fe21fb442785810a962bb22eac7590ca61ce4399864323ca470c357871b0a961604426886f0cd62d941f28c9a882b197432993910baa08e420a8a5d196e32fc65d8ca5019a4dcc261828905263224591897516992c8e6ea915d07a110562ea865d0ca62fdc20a8ccd02ba2c8c53b8ccb14fa) (ReplayFast.packedGroup 6 0x1de2648c5710ae615bc66747799c1a4bdc2b9856f1922303c1f78cd6814b00cc2ba856f05420aec6e88e0d0cce038c03c818b09a21de4052518581b6134274ac59f0c75360619b911e84a715d42b780e504e613441298604852315d42b780e50522394267ac5c902ca33d46c04e878aea15bc333943501c60a426c0ce0d0b96365419d8d0101ca170472085cb1b2a17443d2881f0aea15bc8c24cf582ca3a1c67a85b30b9612246d5803d1be239fc27d8d81067e3a526bec5750ae615bc6604cf59afa05942d992351be200c42e58cf4a46b35f42e584f51b4d35f674381650b2e16cc01e8df1091611f46be833b067e48d470ece1526d638726becd7d054216cc49e53ff81b6461633384d09afb11f42d9803d1be2165c8c2863d27fe500405d81ab1afa0cfc01e8e959d2a0312a00c5b3007a37c427a8d4aa7ff197c2d9803d0aea15bc06d93fea30b11f401e85b30aea15bc8c280db0cce4ffe268881b0fea10b28c2d1851a8615a405d51858b6600f46f88597230a352c69b853506764d7c69582a9127946169b591851b8602ea743c1650b823a1a91acd4b09fe347a6becd7526d635f2743cd171d0e12247454e878b6600c46f884f51d0537c621692351b0f19f42b8857309c905960b28d870ae215cc6f88e450076122c244847d1ab23a3c735861d2316022c9b58e8701fa139c41487f7085a16fc6d891b1057e472c02088f5017201cc05e4df188ae3a4c0b28d8709ee3a1c6f8880110524f529f7c08501161ec221cc5750ae610e29eac5710ae603f42734df18ae6112c68d935d1cb1372e3b0935c90c7015421d481d8f4e39420b2c1650a163912129c81d10c505961298db10b7e346c0b28e5900aa122c244847d1ab23a3c735803f0356022c13293d482cb094c6d88d1b02ca372c0328425041200f42df848b091211f46ac8e8f1cd600fc0d5808b26e24924013853505420af40838e871c4e377c85d8df08523134440e87a084a70114245848908fa35647478e6b057e06ac92441658b7e094c029943c810344a4040829102ca1d7a17bc68705ed4f762df93dca7bf00ac03753d5805e02f405b82a101b645b29d0c0490b9e448a28fc6c525ae147a9bec7550b011e360fc878ca6db08cc16852778c5649da9b1c61f0c7d4d7e04993eea237051488d535780264f5298cc6532282498e93182cc8fb705841e887db26814bee2de9356a5cb03541255287a26a4a1c23b46958d2a1a443a152a3a7e244d4943c0d1059d0bae158943504ce1e843e282eaa4c7034414f47c38f860baa90ac68b0d121d0a905c12f026a4812904c12d026648124bec3fd12f9474e3f487ed1062213c99d94bf275a44b444351c784360d725f0c62d2a791bbeaa9812880eb1d6c37787430de24612039c4d717c1000603a800100e546fe2f58742a36b2ebc50f82e7179d465610482d2a20f4a8c5ef505794f60b6c60f502b980e33e465d4f698c4611ca790c6070c1a08b2095c54b0afd011e0238840824b04ac0018124994f07042544aff87ce2bfa641c5c90c6d2d0e5a18c8307e2329a5cdcb0117620fc45cd4b6787ce2d9a255c4ab2a2d3b0e3a8952299c70d248da4caf8e9e507a64ac347282931ae365940098c71b2c9d0419d873e06722e8c02f0ba12e7e37a944e972b1bdc8834afd8de232ba250c5750941145e2eb851695a71d1c9ff4ac78e320d72544c48f09123d02226c44d238529c62e0863a92eb120c7b4495f98d62dea4a2d0551e1524f601e936c84ab3c8478682551ec11aae2dd803b242a1aaa47fc50706b521b62e580be876f51f426483b6803b0074544881389b203c23bcc81b0ef11ee61d78af088c33b0c815826d04a6415a12fc3e515a500765449391127a2bf411292ab285603c425d84d50e720aec1ee825f11fe064c10386350e6611842a5871b0d5e0072230c193272224f431a8afd040e0aec54480f109aa097c112942b172a4aac25d873907ba23fc3998643019a00749b980ed12ea1abc11981e50e36543c27a88f905e2118420582e3173e15f43dc884a88c3204c43685fb08c11ee63e986af08160b8c3ac8a710f722bd41b38c808f73190c23095030f7209cc8df836918c62b1a47fc193172a190c39e8385128a0d1c47f928905c632544eb425f8e724e4457e82bb15124aac1ee80f109aa12eca1582070c6a24f40c986430e7a0e2c1a78341233e257c1df83892512152c121950f09ea097c47f840b05c632545cf48ff935e23fc2fd89a6992b0b8ca17899707ca24ba57ec193272218d48b7893d15122bf25cfcce3192a331c66d8cd3283e53ea57ec2c1058a35da4a2c73d15f924f60c99391128a08948e38a8928562e5435b893c972b1cf444c889b15fb50041c385e923a524f639c873327221c6c2a58a89128a03c415d92ab07ba471c26a84bb28561864113820703261d04321873d0cb603349b9920b12ea08cc0f28b952a1e141c1ab82f1127a16c4a008b9f0afa212c3e98367172e2bf4a17493d929224f48ca8942a38f4e444a28227040e2a240c9834f0682467c4af82bb23ee03c4955942b2512471a00ed373003a470a5cacaa114fe2a7454d83e5285d2bf65ca83e515f9471e25d873d077e0e2412184f504be252449e894311d2465648c94611271251635b87390e661c6c4a28a82a2f71d549af8580973f2eac5e48bcb176a)) (q (ReplayFast.packedGroup 6 0x424c240909096c3122cab2498393062d82646c5bf0b7242625cfc5b71d8929be2e086370b3e165c3094a638b52167431b48dd8416465246cc2fd07011ed639c83da8e431d4c0a1944d277d1c263f4888510621e241d882e70ea24cec0a193bf0a5a0b8498985b500aa474a147cd15051e36b45cf80b5005a1ed438488410e4212ec3a081e10e6a07542bb85790cee03d4333827301ca298c46c88dd00de29bc3b6875f08d232325cfd4071cce1c8425d828f1b5a07840ef81d50e7e2e7c8e580f504f209f468a80e51c0e0e1c4f64b9f8e4212046a947219cea114c71f828f1b5a116405a803b108216dc21687f710d6270c6e480471d221c846c08e0704ee2e7c646d4071ccd2e7e1478dad090a472c6a949c38e8207849b64897857621b222ac20300f21d7a147c28f108216e464689c308aa199c73a47278992302a22ac28f191a210422a87270af2136c68a80db0f6a51a2147c28f08ae38fa22ac28f1c7e11542dc84571081115632f828f1c7e1c9c44b89c31082115473a8d15005e1ed410a87a50ee6039403749c38e4e01f42ff88690f4e394468a489784ca3452147c28f13862e7c44b86731ce92e7e4e1865f1a2a16fc3938841191a01f49bd8e50938734543da85bf007a0a3c3938579112e39d426d80db04ca45b244bc5770af211f48c88e66851f34546a9872704ca037c1478e55292e2104a038e67090a38fc24084551ce90a3e13287b5006a1c9c2bc91e11b92225c7339423051e377244bd3cf0902112473a47b58af2014c02a8e8c8f1f16f49aa8ca48e4f0abc711470981fa03ec38447218cfe19f4384cdef24223a02320c4c926f9162e3a683a511261fa438487e68b0f19f427545498b924d92147c0790a92161c2c287b5051d152610a85490f3a162c937456d8b7209b472892b927cd15263208214879f2a8c584811f171d0bce1c982f30d861b9caa387cf0fb20f3a2a3c55d03da4b6225bc65b0e8506ce0fd80b1036510de3268676837b07b4928417982fa05e200acd7d002a06f4648872f09f2141499b8d490e2a15bc255857316a610dc66b44af8e164a5ca8c41c5896212bc3d841bd802a15c42b9856f0976333c4e289c3037a071466b86ad0de21acc32c8c4b08de16c425b856f0ae600540e28cd70ae2333c0de86f103b2544a0e2c5730ade07146698701099a299c06785490ade15cc0e287010ae2333c00a846f2a3d07160de856f0ae6270c4e28571199e00542e381c516a62e7c0ba85470ada04dc0d886510976074c25b456d8b8e2e7c38086b88a8f1be42d8846f0a8d07162b78573038a06f421bc55f1c4106f62b785730ae2333c2b1856519ae2d4c0de81c587fa32a20dec0150ade15cc2b88ccf0ac6159421b86510ada2d4c66b850f0a96270c34e8727038a06f439084bb0e16225c3c793410332299c24584811b8e45d471885e3014910de2b9856f0ae2333c2b28b530ac6335c00a854b0d3a1c9c39084bb19a613343838a67112e1e3c0e281bd0ae615bc65483fd086d1a36345868d1a91310e0bf86fd07b515b62b6921495cb286c2668bc88a9312ec3d885490ca2550a052c4270b8e02922a4c5c7002905e60bc8026895f0764257854890574a6420b472ba5a2105a0b2c4b109661ce4621402182fe49ea00ac82b002a33d40b285750ae215cc2b784bb138a333c66089c300421ce432c84ed0e5615240ec84b2804315cc2b78cd515ca15d4660882b002a12ec3d881d300411be637a86f90b6134ae32887b0905720ac00a84bb1afa4c04228844b1d16122472044b7888212da010c5730ade32a42b9856f09760ec401080e524d6299a49ec0cf096d20ae6be84bb02ca0054648853526021cae22584511a2e390474180310d2316ec6f841cb812211e2010c72b037a072c3909148802b008400a42918c3618742a040a58c3a16c2010c5750ae615bc25d844b2602330200ac0a502ca16d400a847d0042122c2448291057e022c34882bf054224f46d5882b1c4124f615f861d05424dac70e8da710570cec49e46918b6a15d42b78df11b0e00a401e803b104a36ac6ae881b0356199c8c280b6852316d46a884f51a9637c403ac03119dd0086010848b1a85008615082bf1b3a385419d9050802b05942da8cf50976122c244847d0042005473280750c3e38542da8dd7052213d4730464fa5fe35d2148cdf11b0e00f401d882d1b3a35d43e692ff224a37a203ac63b0ca618fc31d875b0be619da00ac5b50ada109c30e9371231618ec31f86510eb60a4400a80291be201d432786950b6217ac980464f8ac639fa010c56d1a86354430e863b0c7e1d6c38087131a6e193c01086910ca61d0a348c6790d221a4c6a58d2f064a361c354882b10f5193e3ad856d0c9e1d0c2f58d7d096e023c2b184788043109c8f185b11a560084103820d1b6a348c6978d4b007a0aa485d4291a492022c8c58073017102962f98cf5052234ec05284bb090238c430e88218c76202631f87798eb6094e9c88676814b0a4469d81650b6a33d42ba856f1a0203843338e8704e6094c2688d950daa20840528df70eea35b49bc93df00a636f2148c77905420afc6ca8667052234023bcccf50ef218ec31f875b0be612ec915446d8aea15c4041861708d91de62ba85710ade185430d861d0c3e38c46e8808308da202440d877927fe02ea3bccc9115fa) (ReplayFast.packedGroup 6 0x2daa51fce7f147d0b9670382e505c627c251fcc41197628fa73fce7f14760b945c24e7f85c60b9c5084e7587f22832733cbaf17420f9c5e84e5585260b0270ed1c30b62187c167437b86f6528a551ce1d1545327630c861f24a52d9e5bc8b7115f22b245bf4b3da9fe2d9c59e83fd19392d9e1f28b669c7f52445194e2198ba18847104e318b2e4e1a5dbcbb7098a2f22711c12d06b5388689a82cc9c3b27d41708adc9c0f279c54e82e7154537c662984cb147d32ee1708b8e94f746d453d82e505c6297253dca7b05c232ea67cd02b20ae33e49f94def98ba44d2645c40319153776a85856a8c4716943114dd5934a0b944634dd19a9a02e26e3c4c11769309e2dd85b7216d2fde33f82f8967342bc2458f46963f3c24245900095eb1d6c33b4aeb9a9a02f2571c18501f204a256ac7310e7a19da566d43f011a0b42565c263121f16fc9d248918e324d9241eca4123c1205e0a18acb26751f6e06682d08dc3117c37047bd8c3e0af43b8439d873a309a092d2210249188e14b91c488f3188c29b84788e1f14dc7b4470d84960174167458f904613aa26bc49927d911be194833b067e3e5a193c46f064e0ce483c446f9f760c847cd43cd84720b421b7c6fd28f10d660a0939b033906660b083f10331083e1cb92ac833709b4a4b4193963e2d04aaa8b38827b1704339863681e7064c09e80f315ea2b7c16e8ab724b6066c8f4820e833703cc57a813d15be0b7455b8193019a0b441718aa504722bc40cd84c90f1a156c107c497152104f607983cd15e903ce09e8ab715be0b6c4fb819301e61d6c26c8dc6827b18cc079caf715e22b7c07989f705b62adc09e8a910aba0ff410780d915c613146ea8849231a47ac1ac420f8aba064c167913f05121f6c56a413d95be03cc4fb82db156e2bdc09e80f313ee2bc406c8ae3098a2b7c1708aa505b62adc1738af517ee2bdc3a58dd10ab2160430888530fde083c0ae8ddd269a08e41c58284841f07840ec81931222243c10d8283050e08f41c587f124ee19d41f392bf15a904f65fb8af1032644fc56a86e707ce132c93440f381e62a440fd80cd027a12ec07a413d95ee2bc42ac8adf027a064c1fd83e7156e496c56a413d81e62a445788adf17ee2bdc73c8aeb02ea03340fd857703c604f40c982d104660b3c3a5858124ce212c39186df0dce1f4c56a8293156e0b545528239159a523c1b740f3841e2bd426c80f2841f2bdc56f83fd15e215740c980cd059e0a243a582dd09ad03ce0798af715be2bc40c980cd059e2fdc40b80f1041e0af455b846f097a2b8a107cadf07fa03c404b8193019a0b4411c8acd0aba0b3c14482330e9637c43c68dd5271e2adc1c58abb1096212408b87d3231a1ef443c858f037e1c3415b870f0e46083c34e931c902f2bdc56f83fd15e215740c980cd059e0a243a58aa505aa135e55b925b11222b52079caf715be0ff45788183019a2fdc07980f5097649a2079c193019a0b3c1688adf15ee1b9c3728ad515d60a4c2bb817f156e078c16e82d500c22bd45528239029e15dc009810d0042492407984d722691bae95e83148a67166431b419383262bc2226c635089914c638d83838b8e18ea0ddc45f0dd605b46948533107a06ec40b84a8832714c457b838303262b7a298c65315ea0f343298af50a622a941718ade8a63194c57a865d15c6130c9c88def152237c49b98dd510a61fbc424918d0aba07b411c8adf07fa224c6ee853104360b026f8c28905262c8c56a4defa722194c57a865d15c6130c39c94b115be2b545fb819307ce1b9c9334383a722194c57a8af107062a4456f82e7092e27da1c1c65d15c6194c57a84c30eaa07b42c0884710a61f643f78383079b27dc1738ade87074e443298af50e7a007456f815d05c60fd4a8d9115154a0e2c11c8ac507060a2414982f115aa05841e641938ca62bd417389f705c62a949c88af10cba2b8c2618def26e608e42ac8af70326057455d8497295e2a426f7caf127220a546f7855915ed37be32e8af127e2156c9bb8afd152137760ae8abb2699374657885590e961604424887915be1d2c2ac82e715ea18c4488890f1ba24b1c56a4dd18ca652c495482930df61bdc33b85e52389371e16a86770c222a92237cadf03f62a44578855d08de375416e884915ea203c26b84b508ba1b86051849488df2bc40fd8a910aba2b7c1fc8759019e12ec3d8845d08de2bac0b186e50dc111be3808adf03f62a4457881e5054211bc2648af51b8e1fb4a4582d507162a94308863f1b93172c1434dc783f62a44578855d23e62b7a6abc23907811b4e33e80fd26c1183e2de93f88337132456f81f91b8e4df4426886f109246340cd453195be025c058841506b314c43698ad51aae2baa0cdcadf11322aec16e8ab704361d5c1c5819b050e13542f98ae30c9219aa0cdc89915be243c55d86c70716104416e8c3501e252d455b8097043602c4066828704fe1054307823b033645a493a811706b1371e56f8abb0a96156c9bb841502ea04dc6dec1fb036136d602a82590bba01bc9d792ec8f27103c0a087929b5b132473c4dab8a9a117c299c58125a614ca6aec25d04c21b6a6a9c6f728b93456265924699eb1d249a243eb8b6e4e9a179c3eb05e533561a183c085ef03fc17b4cd38c3a11e2660d4a703c52d865b08f3b1e8211f479f4b6196c2))) (q (q (ReplayFast.packedGroup 6 0x151c385c52d1395151e444888b109e1fbc482841729aa0f944cd428d8d3a0a34282809903f21c2c2a388e705f20ec45694547884e10a41fe8ac90aba151c1d886df0dca1504483470b884e10a449883fd0aba151c36f86e50a82274217cc6c1124d0a36146869d0a0a15644aa82f90e16480c04c470ba2ea1d2c424885310f21fbc38581f301320fec91487b713a11c2e8ba89070dca21f43854955a2ea045c3a591f112aa241c45b86e503ee305a4aac11723e21d2c212842703e648344258853110a1fbc4aa84bb131e07640b984b3260a02641d8951926222d024c7c4bb23e2109421381b103a60264259930507624c4459149558e9607cc90688530fde212443c811722ea263c0d8895503a602644e887b707ce4a9c4cc498f8e9607cc906884910f245d40b9899092ab07cc0d881d301320ec4a8c938507ce4a9c4c742f9a2ea1d2c2d5859b0b4e168c4768c3712a90a36282828d026e0be42ac8fb692834e4c4e042f990fa372c8ba869d062e0be44a04d698762026217cc1b5084e10a42ac8fcf1f8e35a47cc82b90d0e0be47c94dcb862e338c43e85591ad3108c7e090511f0d25063a585ab0b36169c2d188ed12aa07cc372854f182d21f61fd8098851b143414645478a8e4b640f988e6851b1d2c212842708520a347d88faf1ad23ed47db855d037a239c91c854103e6056c0ec86df0e7212e449384a112490a363a5869d10fa0a344a088e7125230de0f986e5182f4834946884892831d2c34e81ed080a48344258849110a21e438387230dca27444aa86d712820ecc483494188463f0418b8941121e086c7c3487d884e10a4010887d12420ff404c4b4187ce263a591c8d1098a26ca4d8c0cf0971264638386e70dca26424d7c649134f46544dc49a3898619248bd488d890a433a43ec3e701311f3622f888c8f6f1b943a6870a8d4f102c04c42f78b7619fc17b87cd10fa1a9a17cc0ff078a0be43db91b8933f05cc1eb499d83fe00d403d92b2931b276c2a989cc92a7030c8ca8966924730dc5a048c9803a2322456c01d24a5225e339863a8dc7372c3f946838b764e9a11bc5dd046d155e25e89668377109421381ba88df1094213918483771354a844099a32a11bc0dd899d124626c42ab89a701321a0c4c686e7097e3da44d14683813206ec23789b10aae269c8ca899d1246109c21480210dc6267a04cc557013211bc0dd89b11246166c1f88405131a254caa1925a8aaf06ec04c846f1362248c2ab83f1080a263491e89528aaf11bc04c81bb1246268c0f6924f051226c421384290aae2c8c4c680211cf2267a2abd19529c50a360de8557126506ee4d7828d0e2e46544ce8099002e109ca71845f0376269c329924f09b218cc33b8611112e43244a982af204d06ee8ca899d08be538c146871308de248c4d1855103da026406685ab004a166c2d380170cbe19243aa86410c7606ec424898d101e496c14991d9092a00741658311012e08e411782c0851b11bc4918163134615440f69195133a22b404c859b0b4e10642118425084e10a4a71845f2662438c87b90ef09b2269c31d86490eaa0a848bd81bb1b5616dc2eb898d0d061ba4149879920da1eec14649af933e129e2b184a6919308e4188446f813207ec23780b1258111be04c846f109b07ec26c92a088df166c2d3863a864f11bc193481186f2092a406c73d05991f0e0c1856a8e3f050c4e245578aae276a2edc9d713ba4e144e345578aa2274a253c42708524fda175c6e71ed106f60de85570aba27320dec92b0a9e24a204cc9a3119246544ce84c1084e10a40fb82eb0a9602644cf8021131a06f44d8874b0b0221248c684a7033302740cc41bd8852109c04c899f004226348e98dc3124626bc3a881bd0c66254a253c56512450266175854b119207dc8ca899d0982474c06188ad0832117c38f84950922027c04c89530c6626c43a593330dca211c4248815106e21e425384a90a5e1c1c2ed864b0cfa16ec8f3471f901a204440a884d0e3e12a2175c8c9232a26748e980230846005c2138c1705d602e405b9175133e153422f90e30542197c33982bf21f240a42db8267007a1f0a175d195133a130432f84270ce648844cf854d08be3dac87c809d013e0bac491895320520aec915d10d247548862138429004245d491c8541131a248c0ec86f1247626c41448b22982f23242608023002e109c998899f22ea248c05b8c16a3e704dc28a51eb85f60d528f1c21b1ca9474e4d388c905be254c8ca899d0c92131c21184251346136c0fb875523c647ac4d8855923a547ae8ca899d0852370c97a899f131a47a62a681baa3c723240fb8649098e108c21289230ab6474e967917aa36b0fc49a251958cba109421380d9097146460eb81d10361461632884b0a2eb05d491c511181b244428b6c6c107624cb443886d6a293450c5b35125a232317285dd35116d542de6118ac9163530de1fe81929683064c5a08c36a15342c4819832d21a93fde7bd833b064d3dee7fb8f8b064a3dea7fbc323067a3fda82bc7170e261d0a815c5c71c393e6e7a39099090a42a212dd01504b63f4a0dec1610ab60fb405181bc9ed315740f692669d8b14f428a46198c32186c3a14e9182820e7c9894e8d959227ea743c3ab17093a062ca93989cff16fc9d44e07a7221f6a57ac65315e932ee5eb8a2305c2) (ReplayFast.packedGroup 6 0x222c3f787f1121105ae1d383b302b903e60f994da80d311bc492400b801603e44958069139a059e2b2917480d303e4005892b026e276c4ec89090a4226340cc892b01322424034816701624aac94441678b36169c31f406983721a74290898d1ad215c44ed871f0d4e22cc18b841911ae05a40de82e11286086c1ad8ab105e226140ce83590faa059c0b5878b0fc605640ab802d00d24f0c0e141c18b56009410d82c106b62ac418a83d307aa4bca0dec8d70b56166c2d385a305b6255a0cccd690dca06643a386d7251a220a0dcc1f10131066636089c481f3002c07c89da82d3030c4d340f9801602641fe874d03d6157c48489d90762105c3f3887901f246d44c940f9884e10a401092e31399002e211842708520a3421a800b030603e40cc80210ad6145408b816913a254c404c419981f210d4005855d0e9607b4906884910f202641fe94d9268a26620cacb99028627220b4c55d0e9607b49068849231a25f404c40f9886a002c146855d0e9607b49068849231a060c2118427085203e445b8199013a23dc01089070ad6058c0ca851481f303e40b2c1bb120103e62ae874b03da48344248879108e20dc3ec842708521f34483802111ee0fc41e88cf50512493c486400b886a1d2c14685ab0b36169c21185a30852002c47381370a2a152c2b289070dca465448084bd08be15ec4238815106e34a492e88f7038206e404c9261121a03e445b923d11da0fec93440f981321d2c2bd8849101e447417088f111d20a4c10d929f0581002e21a828d084610a40058931026e14542a5856513a227240f9874b241a211c40a86e5028603e43949195137a12f46d5845f194d03e63a5920d109620c428e84df01f204fe8ca89bc81f31d2c9068847106e205442587d30dca0c5c2d5859b0b4e168c25e8dab08be34a40e0815b1332498404c89dd01f2136447082db12b2486417882fb13121b1c1b540f98846109c87a8fc517d64382005c1f3086a1d2c146856f08461094213842900161e1c3c4882f1096517c90684bb0a96145409b82f9037a00840b28921124a103424e933b124d002e0f984350e960a3418b841908461094213842902d235a411a81370a2a152c2b2920d1096211c442883700161af435f86c1115e270407c86d90d4204fc9898157005a070c3bf87810ec21e6c3fb8465085a4d6c86f41c38252455c0b3923281f31c8c0f9874b241a212443c86d10e0d002e0f9874b241a212c44288310846109c36d80f9000a002c1008205116222bc0a1942926764c4c094877f0f021d843fb93ed113a117c83d904f06e2424207cc74b03e6483442588850dae1a8434f86db108e20dc418841903861c942e9813f2626055c01681bf265a2704919852f01f2119491b8128837f00b42e980fd22ae1dfc3b088230f3613a432593ed267504fe20c81bf028604fc4e0923324ba13a4232859283871d2c0f9920d1096221436d86d7108e20dc418884f0ade070c2fb849102b207240a185168bef07cc3a5920d108e15bc0ab94290392145e8b889c083874cb44e086e52466070c42d4491805a1a7c4258831109e1064211842701fa455c3bf87810ec2208c3fb858709d22274372933b10b601549f68e2f08d21d7a11ac1f30e96106421184250852229c17c892702864c4c0ab8117005a14542a5920d1096211c4188885102a4cec99685f70dae1b6c2eb805501fa1a848ab85f30efe116c3b088230f361d7c25d88870b0e11ac063864b095105a636381f30e96108c21482350a2a152c906884b110a05a474881590286260211ac117026e055c0a0891e82d307cc3a583170fa605a411a814129424c6c0ab826100a600b48ab8c290efd08d63a581690bee20c40f98317084610a448f88ab026e14542a5920d1092203c11a80fd005a04a43bf87810ec2208c3fb84e9267614b49df8e5b0d424fb428b84bd092117de340869f0dad08d6a14898082d31f4c41881f3062e4cb40b48157028226020b4c1f30e9615bc2118429022e00b428a854b241a211c429823501f204a43bf87c902d227040b689810d8606745fb86d682d3106421384290042159449088a7123e05a4a13931a846b20dc2a5802d084e10a491989c10042159449082f9123e103436d819d0f264c6c2e980fb009e098411a81290f061eba21ac28d1226278c0f987510f6e152c906884b108e1e2441888850bee24cc2b289d31316244c2a381f313c6272c99684e1086a02641d88a532625262e49981370a8e1d4418b816d1336272c996899113160bec1ab838b076a4c4c9df8273129526462a3875103e60e7c74894a10e16055c4c7c02d116b16d457345f7884e10a42fb816302c2274c010899a8bef244c0f989e30ea21edc2a5920d109622144188789108e0a342fb8119023a10d6489854713c61d440f988b50ade10644e5933b232a02644df840b076210d43b49313277e030c063827328c917de0f987510a964834424918d10961e242a381570bee0e2c1d9839f1296262c283835d06ae086c17d896307da266a3dbc9130a8e278c0f9828d084610a428a8117026e24cc3db895590961e2443ecd6902ad151e0a189ca851b1a74146891313c607cc3a885470a0a45d44e9887d0a9a483243ec84b110a35a43854547851a278c489869d126614142a380988f6f1d440f9855b2419151e3a881f30762)) (q (ReplayFast.packedGroup 6 0x4ae417932d09be4cec360870101321d4c1d886d70db609cc2da86a910ee1d8c9d682e711ad047602c800b0276050c0cc8573023a02640cb86b70b56166c01185a70846168c00b842908160ec467681170a2a152c49588d7016e058c0b4806d0f2a250c8c6934107f207044ab411d80b2002c09d86b702860664360859b0b4e108c214801d1ad20264205875319da045c28a854b037626e408e89d7135e20e44c9925b0c750476011801709b218cca314059801604ec35b814303320484360870108461094214875103e6016406d81bb023a35a40ac8157022e14542a5857f109620c4442932d26761b5c36d84df00aa17cc2da816f08b61aa425d887b0ee609cc38e411d83e61d440a185730f0e1e24417884b265a4cec2bf945f120a149c3538925093e1df2034d2270afd016609d81990242002c0f987510286016408b80691ad250e2034c11d00d222ea08ec1f30ea2050c4aa890480b307cc3a886b7028615cc21184290a2a152c2bf884b10624cec0958059023a12ec21284270182127c25984cb119d04ae42587d3108e22ec353812b0ed2030c8ca89248257056c0b6892123aa26a4178819d123d01660f984230d6e10a428a854b0afe212c418932d09c2137c3a8814300b2047635394d680b307cc21186b7085214542a5857f109620c499d8701037a22946b4805903e6050c360841902564e143ee811d0b6a05bca2886a8837b07cc2bf884b10624cec02c8701018635a49c287dd02df16d43b288868277050c0cc81210016129c353891d027625ac45f896d0ea2254ca6b413b8242066400b802502762474360814303ce06f44b681270ea222a4353800b0e0210640dd896712ca04ac0b793850fba047408c85630cfa16d44b586a928a2535a0ccc1210016059c4798965033206f64b681bd099622fa0dec4bb12da109421395090aad066600581670ad225b40b7c143084610a43a881f3270a50e434e816e82cf15a421184290d6e47ca090c31702ce259409089090b56166c2d385a302ca02641e3819911d9059626584bd02ca22da0ccc00b0c66243404c82e7092e22da0b3c12102ce0c5c0128423002e10a409d88e70a2a1a74360831712ca02643a993d682cf0484005854b0ad2239c4849499013104860a183ab062e1b0400580990ea607c411881bd07e606fc425816702420f040cc81c312320b8c497419981320fcc0cc81c925ea2574171893683330c5c2cd8017045e0f841f985ab004a0c4c4a889391fde0b8428681988243002c04c8753075608c4360814303e206f40df884b02ce0f841f9812103860724319895083931d6c01180170de605cc38d850d0c6606d46de80b8838718cc48d41bf87561e244428157067a1b5a0dec1f10ea60eac2118429082e14043f487ed022e221442786d70d3a14540b3c54b0ad2480c4954121813207c43a983ab0016048425d81bf02ce105ca1787e928ce26120b3c753075608c40f88143062e1b041f081c902ce33b46518787064a49520b3c14307560cf41919311227a3582090c12101321d4c1d5823103e2050c18b86c10ae6002c211842508b617cc39080cb277e452c08b83f307c20c8c44087cf033a07240b381bd0a0a070a0dec0e5037a06ec61a8dbd125e24ac2618924837b02642058239228a06f445d41c98b560094188891f25f225e2090c0990ea60eac0f88143062e1b041dd81bf03861a7428293112726524c444888b024220cc3f7933b082e0ce41af8423084a059c22d80e504f609f46da8fd909123f520e1c0990ea60eac118800b084610a40b381c30a2a15a449784c91255070e04c81f10ea6050c1d58317004a005c08b813b0a021c841f983e10cce257497a8996837f026425d8166837b06c40ad81730ed2254406e8199a3e223120b3c35f0ea60eac11881f10816050c36085730016109c0de8239033245b4988939329264e144448881024224ac4d7883310ae059c2b4933b05ce27346da85290a4a414a0ccc1f10ea616ac2cd85a70846168c214869d033224ac2b48515022e14041f983e112ae4bd44c9419983e21d4c1d58198837b07c43a983ab13ae176c0ccd439067a475a095c42308521d440f98ca302ae1a743c48515109604aa034c4bb099e1314034892e832f079c0f788ba801706640de8963001625dc4f189130756151c2d5859b0d720094211842901321d4c0cb81f1126606fc28a81170a020f844cd81730366239417382e113c2252c32994b10526486439b82cd0622440c94a41bf83e20eac2a3854b13b650442bf884b0f1222140ab833d0e1506f6005819912ee278c48983ab0a8e16ac2cd86b9084610a404c875303e20fcc20b85010fda045c42785150a96480c4ed41b98dc622720ccc1bd03323be404c4199837a16ac2cd800b0d72066448880990e9a06e20ccc1bd0b56166c00586b90e8e1a8c04c83f7037e1b0498891f5033106fe2d5859b0b4e168c48183f70d461d1c211842923ea065c0f8872305f212bc0b3854b0a2a045c2a98940837b002c47980990016057445486a7076225b456481bd123a212c42781670f1220c4442896b0dca153c4b4856f0e8e106436081430a5a50a499693bf10b64c4c350869f037d06f6901854f159225ac0b3891c83734c1c3f6884f032e24c40b389d913a2153c9014197804a108c00b84290306065c09d94c88333) (q (ReplayFast.packedGroup 6 0x148e245db800a3aa22e9c005112908b6002822c8b6300148904027800a009a2d6c0050b6116ae2d582a3253916ae7f282a71e25169e0a1949c8b471ce433b449f83da127a2cdc74d258d164e01e93dc84631d4c11844658b5a1192212c5ad084915fe2f58446879b194c1e6457b806a183a2abc5bf173d15460a588d8802b00546bc4547802a38d2297c0151a1514a600a8e768a4f00547394525802a380228ec0151bb5145e00a8da28a0300546a344e1802a397226fc0151cdd130e00a8e7a8967005472544af800a0d8c90244a7881652ca1cdc39b17d912960f68790893f1d2c628449d8726519a248c03d220111be32a893c84630ec411844658d9653f2226c74d23e910d6201946c886709b4a3444298ae61cb2213c20323051096365914c884709b48b5441983ce45ca1f1c3e12aa90e5e1cb934a87a31d4c47e43cb94825212067c0cf0f6106ce2b381b283df517c1cf81ef10950f269ba85d086cb005470c43638412082c9b9836307a2109c26d436386ca0d8c9e484190792131421388da86c70d941e583d1041a082410593c92692459c165873d0c861ce446d80c103b24bac1ef8755118e0d8c16e88bc86c7231c0fc88c3118215bc1f1840f041a0824105907520c60d8c82443e3918e230c466842307ce5574471938d15fa47a446943cb8796109449d83cb26921cf4975897b06ca0f2c105820922ce26943aa94c3040e08241c588fb1356517c4258283110a4eda1e5c36507960b9c1e1875907a20f24213842907ce0f941f189df125a55749a4938d0c862bf48f489ce88534d2439e92eb130e50bc1cb890a87970b9c106820904164d248b382cb0e72537c4ca43c987a20824105916713750d9621389d52792235417389a086c70f241e5836306ca0732213c2090416459a212c2090416459c9e4842511b60b844d24425a7920b8c6ea441987a2109420c88d4884b0f4426784c7136d108e46388c307ca22e220cc4c311990f8e4ad89a507c626521e8c0d90cba23721e3cf0b054e3f721ccc2a305623ca21b5c4c90f190be686d9013065241da17bc32b1fe10b96106820b23ed0a3632b82d2846b001422641ef8d8605043c487d3110a055c0ce86d7022e4caa0e4d3bf10e24cea0e1c08b24d9070602a85dd04b21eb20dec66f0cea48520ddc03b284106e60e981d9036106666588ecf0d0e3bd20cbc3f1188906567a890d1031a3eca073c1ed0ab6132c04e80e682df0b94551416d8b8218da0b4c5bb0859059e0fd952882cb44fc0ec921882b7092c8fe4159857648ea012c559004904fe18f82f68277086c13f41218cfa4bea08cc6c307321b5a050d0a71e89026639b871a80b343ac7b0848721c9009696392012405002e89693e6800b0264002802511c2244400584a713a216ac2cd85a70b46102c08c805902b225644ec8759232a26f406192f5014224c208cc005027e001401288e101862764262840b000a244400584a713a21d64a17896502ce27248b08930804b00144ec811901320094a17813b11350096002802513ba02642d5859b0b4e168c02c8159247a2562012c00513b2026408c891103e6002c2d580250b36169c2d1812112b20b8c4a4813b24ae0564149925b23ee23249b94159800a002c4cc91e507c2059c0ae413b80161b1c4b28239025700743ed412185ba026208ec43309c246a208cc005084a109c25d9509199102860b1855103290166002800b07e60fe40ae81671261008e0f99438800b008c002800b094e16ac2cd85a70846168c2128903138207cc02c89c70142116c2f9854d232a268c4d940a183e6129c4e0811d0ad2249c2a684bb28be21244078847102a271c0f98119232a027405089b30c92117c4d184a9094a17ec04c81c717520ec4985411d8a9a271c2118425084e46544d984db08be268c06d8eef21de438c2fd94448233153424a845f232a26ca02cc0230b4e168c002859b0b56240c0f9800b094e27043a880590a9615a490689271096211c0b18885102a046425d84d909a623444d980c308be36ac39284a8823307cc3a88423084a11bc22d89b30be6184425e8dab127e1c8c1d986da80b3129c4e0842700b211bc99889b280b3108c212842709a611644d9854d08be43bc8718eef037243e2011c0051389005e2b48514800b002c2538425084e04840cc800511e6241c4738119106e24242a880591092203c00b801d02ca008c4d88900804716ac2cd85a70b461b8469488ed24b623da00bc8e7116e027445b84a7120e239c2d5859b0046169c2d180170d4a02dc08e88ed01320f9417088f723c623a208ec3f90131046600584a7120e211c48480598ea22412002c1990016129c2118429028604ec35b80051252079c02c8787108e046428a811710f90466253854b0afe273202cc00b094e06640028929024220bc02c91951369016699684a7139a1c0425e8d690ea2079c0a19439270a1f7408c85870b6a208c43a8ca4800b001402c8121001635a404c81430d8215cc380875303e20564a49881722961e1c3c485b5105e4cb426f8ca510ea175c2058419232a22cc3cd86e910b2192c4dc400580b20484360857300161c0420c811d0f0e1e2c4178889265a4cec26f80550256036c6b4809908161d4c36b86db04e616d42eb816f0d5221d443d88770ee61d8c03793ad000a19243cd86e910b5) (ReplayFast.packedGroup 6 0xa242318d5b0eef34740c5803300f63a2407e842110b60c5c427888b04ee373410082b30eed222e8db84851c8d21c642d831704fa0aec89c47979116185e43880b5067a1e5c69c88951b9e080c30b489590b60c5c3a081e1057246cc417c27705a1185e2bb885b107e2254a078871016a0cf43cb8d391c3e03f433e8421108216d403e86170f3233fc016884f001a020c6c28e168f2f15dc42d883f112a503c43880b5067a387c07e867d084221042da807d0066226c6e7820300f2185c3cb8767109e33fa30bc5770af2185c417489b90e202d419e83171136383c15d93a0913721c405a833d2846221a44ac3291bc60cf46b24871862e171442d827d045e01048db8871067a383c69c85770af25014443c4851c2d21c618b85c510b609f41178041107e46dc2bb85791ade3484a0293e290b721c418b874103c221f47058df506760cf46c88d67016a216c168432b803e0a7a194c32906460c84438832510fa36246d9888719250ca6194832b111721f4714432985e20ca2443ce0b0e5236ca441c19b0a0e0a3a194c8711bea35ac44183291b261ca405a48838a1a35aa438c38b03be1cfc4388385222921c64418871110e171418b874103c2222c13c822b045e004c89f85189117077c1c5873f1115220e1c5873f03be220c119888b870e4452441c871062e221c4418337066235ac42d8dba910721c444383171b9a216c4418d88910f21c405a833710fa220e1978e2890e321c443ec19b0a0a0a3a438c8711b660cc46c94871866a0cb471448038656484a038c275005a01c408d880290b3382c42c8d8890b7171413c92cc90b3055468e485590aa00ec0188cf290ab35bc0168d0286530ca471483211be520fe3948c92824b00ec092432986520cec6f148398cfa19fc6d492111b1d1c2e22785f083f307e4360870a905f501470b480380a601fa3f1d39d04951f660a180228edf116442041af8b4a166431d419ba80e066c3b781af1c66122422c8e5e8edf120c0d7819b08fe14c622c8e36835f115c0cdd4070fb2152c39d87350af2066c23f8487090606bc71b8d2d09b6036c681844f1c5a01543b78dd30c3e0af4298863c8edf2104139841f0aee080c041882f1b2e02d415f85cb005a18ec03785a50eda1d7c07b80fd09e638ea0d7d407033606bc229847f1a1906be2848de71082501c0cd847f09ee114c0168e7d1ce216d40918e1a833721043ec8579033638cc24485b71cbe136c06d8d0904e6332ca2a807e8337114c72f819b0c3e37641018615108201f4684844b0a12142c27b8e491cda228c731841d0b6a19f401688550ffe1d8c3b782732769066e42087d90af206bc3f184db0892392468480db03c207542e4863b0542066c6cf82bf01d91f8e3338e5e835f3424420807d0fb206bc6cf85b904da17fc43487a71ca20a842e7c5c90c7506be3ec80b51926173c2a581e103aa076c31d82bf1a8a03b40d780df031a28223ecc83f0e821cd433b87d90af215dc40184730fc61f642bc8577100611cc41f848f10723512427c05300aa01fa41cc8410b6e15e42bb847300fa197c2a584d91072367c133803d0bfe504c433483f8fb215e42bb880308e6115c71984890ce6397a417c02f054620fc0cd879d244a01fa3ecc1e103aa1f6426c80f48fb320bc33984870fb2152c41786731072210403e84830cbe114c6818d9704ca16e42ff88690f4e358c728483983aa076c64982bf1a3120be241847f0e821cd44178e3690672f343518bca905f115c33b48038c3e078491d47ed801e4eea3f1c4531c651f662298d2c8fab19f433f8e3b2422379229bc5371d891f360f883972a6e08cca6547b7959e2a141f38a868aa323ac11c8c630442088c2a886570df11eb63648bfa8f2b0f9ca0847938ab21e32394c5c50e51002e9ae827500151b4e19b81550da513a607e84e88f2316fc01e93c48f0f500c18a47838ab2154c62745818ca2134c93c43e1899e4e1211bc141028608da1b7c17f06dd01ce2b483e1174e2eec3ac81f90f062ee40398bb30f22286425e854d0b02211c41b8d29173a05cc6de40738f262dd45d38791143201cc3c34791974e1e4c3c8478382ea2e9c3c98b750ad20f846de87828f271e4c3198bbc8f2715a41f091f114320b9c5d343e197762a7c5d38bbf07621e4c94d88530fde0f8409b8b888f2712f45d98793099628623c9c07309922ef217bc2f7202d035e06b802687c31fc41f983e116ea4bd45ce479185b62dd23c3c2dd17791e0e16d8a188ed3131ca4040578112015a3b2c2670b7200bc396c05501ca473c9d9472984fa467a392c08b008602e46dc85c90c3a01cc31d443da74610f2391c0fd09d51c7e1da91368e3b2cbc5438b4912c22d32302c08729d908de40182368c07199c07280010eea21a42c2c6050b0a180a2f3c5e7237d1c2e1d293ca800b001470e4707800a40aa37dc00517c11be6002923e8c47001431146e9800a1be20bcc00502f110de00284368dc700149054171800a05c2370c00524111b6e002927c8db3001479046c7800a49da35fc00518d11af60028b348cb3001432c46a7800a5382352c0051a811a860028d348d3f001499f438f800a0e3a064c00501911a1e00291688d0300148bc4657800a470a32ac0050df51936002914e8c97001493a460f800a483a2fbc0050c9917ae00291268bbb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13ae023905686f7011c1bd44e9808e3302267c0470dd512de02384b68947011ca7844a1808e1a5223dc0472429118e0238cfc88ab011c6c543c9808e4592147c0472579081602393028403011c340410d808e04320ffc047257d078e02391da83c3011c2ed41d5808e456a0cdc0472261058e023874281df011c0f140e183d60f9439591f8816b3bbc773848f1d45022e045872527e101ee023819f226d01e62678bb480e319f43c8404780e202d4023888b1b2d011e03880b519ee01e469281ff108211446cd80551106357c20d802b19d2011c0cd828f03c207542bc850509ea36cc6d485bb107205a407e921f17d61fcc3fd87f708aa054c411878510d6363427484eb22ae3294a11845902c61b943a38d9f1b4a03bc03d84a101c2232c3af41ff9106357c215802b08f502d610080b503360a3c0ff82050a0e228a102c457110635ba0ffc201005e07fc03c804703360a3c2bb8579280a222c69e8e33083e01ec28284f51c8e38ec2de80fd040a210442783c8840b15e42bb94051c66107c02384511c5a0154158899c8403066c14782010a06340a03cc07903360a3c2818d0300e233dc100c04719fe08043d282af1b5d080601e807d8ff24ca203cc20503360a3c2818071008e01e4420807d1c6e01fc6d2407d80e2081423180791082213c03e819b051e140c023888310aa228c23d81ff0b721744100879d0f4a1e9c411841f03360a3c28284f51c8e38ec3ea80fd09d61e64235876688f7011c0cd828f0aee365c2db850509ea22746d98da90ff61fdc41c80fd0f0a21ac35484a3025101e603c819b051e140c29885bf1106011c287847b08b235ec291806d121d148e023819b051e487c73884fd242239f42e68dec8a1f114402a84591c9911ee02385bf04ca31c2231cd8503360a3c28180711a1238cc6cf8e5f0ede08062df8047109e09b463880db040108166c2819b051e140c0388047040a34247198d9f0b7e118c420807d109e09b42e88c710f3e13349bf4463840a361468480711b3e011c2288e4900aa039475f82af1c2d081625d819b051e140c03887410e6a15e4102867708b647846bb8283076d08160cd828f0a0601c4228847d1a06365c7168055008e03946b18ebe840316fc023857900fa09b42e8879f0ec6148a0efc35f077d076e2cc8612816b011c132890e80ff09b4487407180e2066c27a828e80e3076c0388e0303360a3c2bb804710fa076c0388e0b0cfa140c6fc85bb0a0e21540b487f710d61aa4380847b1acd01c6102819b051e140c100807f10fa077c42080b504ea01c455287750daa1fec44e8e4683bf01fc22c91cb10fa066c147850309ea141c1028463040201fc0f081d501de077c07089e713ee0ebc4f841df808e348469e8d5b282e077a231c0471af639f47388ecd1c6d08160cd828f0a0e140c42a84f5040221f40ed804702aa216405a8d6f1afe11442dd867d1ae601548c383b3274e11640728d7a840321f468e82011082324c36a887d1a3a066c147850309ea2154688867d0a1d080643e8d1d00fe011c0cd828f03c207542bc850309ea141c42a8d031a2233cc2dd80fd0cfa11648ef850f01ea34341d983b1142a2eac2628ba483bf16ec9de407f80fe09e46c1407f90fa011c0cd828f108202d403f86d50a0613d430b407f816a21f40ef821b03360a3c100815515be2adc03f8e2907f20fec548856915ed01fe0ed80b5040205540168841049a16d48e892b700fd0806420807d016a21f40ef8223043609340238d1d0b6a080403f841d08c633ec102867f0bf9118e420887d1a3a16d403e80b5049a0bc4231867d1b02218443b4201908221f468e85b500fa02d40ef82230436093402382010e76118c210867d0bfb36042fe88750f3618549cb473b8cfe0d8421f912b1b01077e0cd828f09ea140c43e81db008e077c39f815d15760e1c13c8841016a1b5430bcd1d1c8e3a2407e91888a33354c2d641db83b607843a0882e88f703f43fd87850f8604a20edc47b016a210441f819b051e15dc2bc94052396140c42a8d2d03b613d428c889d0ff61e1444385790aee5014023818b025203f42428e628a33121468441db83aa076c0d6884110aa34b4707818b008e066c14785770ad6141427a87011c8e22d471d447ba39611ec0ea883f03b606b41a0834f0b8a081c28c45cd8b76200a28cc19b051e1cec0ef873f0aee0efc27a83890d3617948f785ad0c5215aa287c0471a06461c68e447b83c244e43a082bb059d118e2bb8cfb281e344203cc4591b49011e43e804700f236cc71483391106362203cc079008e364c19f88831ad501e6023833b067a01e2194c037085901e64418d5e808f0ca40cd828f0c2e011c27e92111be5011e30b832903360a3c03c8df30b9a33ec2318841008e11ec2878de488f7098403e889488c7216c194831704fa46dc1178de5008234c42bb8579280a12146f540798c2e216c18b873b03b615dc2bc846307ba01e413e85c5236e08bc008801300820c4c28c85a51ab6391c23d84851cd901e623187970c2e066c14785770af2210405a887100f2501428787771cd901e605a8033108221f47448de11a3a391c21080fd040601e44279243113921c630b88709117066c281828e90e30c5c43e91b11ab5118e3cb861710e2210405a888b08c522568d3889c9117270c0234463912a) (ReplayFast.packedGroup 6 0x53bc419433fa6ae243c18b831107820e1a062c30715ea0a8c03e861f055e0a8431f85b30b8e172444580c51dca430c86990dd005e0cfc9b88521091243649b590d70cfa10b4a1e87f3000e163a19fd0d3218611f486640c595ea187c31f85c90586222c2e385b30cbe126c85e8edf005e1cb485c91e1093242f476f80e5005e4314044876501ea07ec05e803f1f5a0cfc2c8803918e203143d287a30f42001c2c6881f10d61f140a884d10d522b241774765a18a3b7c05d92d5030600fc7d6833f02a2001c638449b95ea187c31f85c908b62bd430f863f0f7a194c33b888b0b8e16642d9872f0cbe0e649b8817f09360f6a34cc33f121d126e161803d0112126c06d80f503f602f4655803f121e10b418b87fb0fea4f943e3876305de16141d28609a11a0cfc7ce449b807a02ec9ab92d5007e243c21683170ff64f9418887a706f606a434c4399896a4782158c5f5112901f618386530546187c15882af06c60a8403e91fd2632450462e8f1f0536076412783990b8219c4339860903fe16b42f085e3036e11d424d8a1705b62e921ccc2af056201f478f824f060e3d5c2dc865f0f523a7a03ec3070ca60a8c30f82b1055e0d8c150807d0b8219c42f285ad08f60a3c2508f59220a3d4c31f87011d3e00bc132878e80fb0c1c03e84d901e201f615782b11eae0c1c1cc8af5055e0ac474f82af05620c1c32f807d08a63d2a2e6c62f0eb606f4388879080fb00bc2dc826705620abc03e4399855e0ac47ab826705460b0c183861f054217341cc83cd050e18fc2e48765121e3d2a2e6c5b904ce0c1c32f82a30c3e0ac415782a10c7e17247a5803d00fb113c7a693ad00fa219a1ccc2af05623d5c13382a30c3e0a847a88e9f01ca288450a8a1f143618fc2e385591eb21b54a08430787320334151861f05420c1c1e7cdb705a10c1e151861f054229c41518399019a036c30f82af0542221c3de830704760a1c1e780eb0c7617340d785c70b9221dc8618edf218a3eb419f84231147113c85c4877849a226c1e980ef021621da44dc327121d0f3e11e824d01121ef4066861f06c630d407a81fb0c7a1c048ea81af0c7602f465586950e0e16cc01493e5062e085c3d1886b121e42f486190c5018a163435443078546221c3de8399019a187c15782a1060e18f4075863b111616542e383cf03ae51dc1bd91d4879f0224150820501de02f41e9803f064e0d6c5c282dd171d0c1e04487bd058a033430f8c3501ea07ec445863d23aa0c1c31d80bd261216542e385c9007e4fac86190bd06ba3eb433383ce860f30d48ea888b019a03d40fd8363085616fc01e845b223217bc8cb830706120df44d48707295a13ac48793290ff61e9c34cc69909121cee39d90d48d333edc34c9088912b434424190c89117099c1328ee4910f0e6415882af1eae03c42dc82670732036c151861f05620abc150863b0b923d2c74f844f28aa3d323b2c5990b8e3d643b2910487330a8c30f82a114e20e6243ec71508f50e6615083990546022442c87bd0c3e0abc43e863d0c7646ac44f81af01764d5c96a92f90b660a1c141802927ca0c5c10b879f0ec6243c8618edf089e42e49d682df0845220e31384b909b521f615083990546022442c82af10fa430c85e82670b72199c76f80e50f5228748228239149227d452d87cd19f121f643e8283275521f6150839905464eac143824d0f7a18f40d780bb26ae4be443bd3e510ab0c5c48743998546187c1508a710546187c15882af054221541cc82af05623d5c151861f054218ec2e38f591d3e113c7a684910ec24fb424c84da87330abc15882a30c3e0a847a8839910ab173c7a54765867e445c77f439988fa122431e8f4f1eaa158c9af42a385460abc1cc8a41271a4184150876510aa194c92786731a9a370442c847d20b921563b285c10542215442dcc9d0c7521563b285c1055e0e6452082a30542216c82e84db10a9216e42c877b1a9921566e082a3055e0e64520938d10a91d96157839914824e3415182a120ce099c3b2865f0ca6493c6a6885920ba216c7638877089e417a43bc5b9275a21c6957886690b70a8c15788551b81216602180b890ab11f4830476585421d9464e8db724a51d9652084db054246ac520876523c20a0a427c1ff0b5a17841e4863e908b170415093f5078d210623d85ac907f16542cf8808878f0f1c15282b31e0920e680482a51fbd20be80a82b31e31200e13985b70f511d9615182af1b82419c763876520bd1f5602985d92761126e7a78f4d09363d423e1c337202d1e6636a8f588f2f128c05c479183c616b2304c3630c121704338877783fe16b23b7c3010946009a0bcc1790a891d9e37485408e87042c0a7474186660cdc81940398b7a00e4a06473f9096480a39dc33f1f651cd61478310884f19f4213472ba2aa4964a07472782ee009a392c6d5223e09c443b87630b09118e23193088e3f088c10d863e8dd7052c08a46e587f2311217bc32705ee3dfa0bdc29b02f64a9416746958b920012340c4af05a50186030805d01dd10fe2da842c83bf1f240ef843e8c330f4c0774617897e1c9a309c845235e05a22fec6b10e0d179e06c8e128bb71d44a5091471d21174619f90508b9b03ac100457981de05c42914577871a4d3a023c0470e3d14c602385e6837b011c0de4523808e44da287c0470c31)) (q (ReplayFast.packedGroup 6 0x4c24334803f040a0f4c1bd42059ef60d6c3eb8c40815b0334056817325f2081432680610e8519a616e805b0d32013c26a80eb09760334150932f059e327431d85c70c7a353401c80bd19564c2401f87bd012e17541bd817f07a63dec1ad8b21187e30e461e855b0d8a117c576437ba3aa0b66077837b029d013e02d8699019a0a8499782cf0f7a327431d85950c7a06bc01c8c3523aa014402781239d723ad42448eb6809f0a8402d932f035e18f434c8c9d0c7616542e385c108b6033416787bd186a475407a81fb1a9a02f401f8051009e00a421885b3046600e416c9021204a408c7c0812304e6063c5478b0902aa08e45aa851b16650b66150863d0d32327431d85c700b6033499782cf0f7a1bcc38d874501ea07ec6a680bd007e00a40f285c10b66036c01c81cd0912104c7c29033031e0cf40918b5f151e2c245938b65024e07bc11c8c76839b40d481b8f8704e60cf444e93a70ff6001c3c287c7025207261fc82ee80a313ac1be86ce809f016c150932f1a9a1a6406680f503f602f401f8029193a18ec2e0845b086207942e385b30c7a1c0401c8051009e3aec3338eb680a340743339022809f0b6428b80db039236848188f8520661994331833d02d21aac9d387fb0fee1b44028804f0f0a21ac57186a90cf607320e4c2dd099219a43338b4915b63e2481c8ca907fe05540e486aa8f5700fc1e346998542016c9ab80bb0d3212ec1b1863d265e06bc8d58d4d047a08e405c803f067e0b0c3de870702e61bcc97c831119f2113c441871b036207943d5874505b60b7c6378cb503de2b723d5d5330f560b7452289f103de29623d5ca75149207bc4fa4777a7223532396ca05080a297a34cc05b05424cbc6a680b900b61cb43de83c30c3e0a849978d4d10b200e400980290eee02ec0d7863d0c76060c38092f90b6617048d5889f08b608e42188311062e1a6420387df0ff210b48118eb5203a199c0728a5a8d330b6c16e86988eef016c39687bd0c3e0a241508233012e00e4759900f056e03943df87d3017618f431d92f90b820bc48d5901504720a1c333838b14920d9c4fa472d9b820a8402d932f14824e3401c8d4d10b220e43968765854a11f47f1472da71a120623e900c87df1d047c243c7a722374219fca4109b5061e66683c080b70fbc02d8039078e187c15084d90c761704417833f030e3c2a19fc0390542016c1f784d9078e187c31d85c1105e172406d82b320123acc139833f089e402a1f7c0f100b50abe91183f907f62c3207fc301004d016e01c805b05660abc07f84571e1903fe01c805b05660abc2e083c70c3e0d8c74c80310902194c33886070b5a19e423d84a1051e3c6c78a8f070b7603fc19281690fe61fdc3e4886b17ee0fbc354448180722114157c05b056600e478c82af030f3a6415988070566113c78780550bae16dc1398871030e17fa157c03900b60acc7898e991e32199c1e3861f05420abc240872d1e1a200c78142af855e116a396c039078e0b14161805b05663c4c74c80e51e3209cc333861f06c60a8421880650bde120478691e1189a1ec434c8af50caa0c1c11c848926be3c5c0bf83db0e8615940fe80ee8d3308cc50e8a69050e08e41c593531491163e90d927289030a84157430794420fec50a405b8072016c2e083c70c3e0a84183863b04b717041b18653228219c498c860703b21dda02dc039060e3f4c12d8f0b078e187c15090150902163c80593fb00b61ebc3b993891d65163e224900927a23aca240d00f09160abc804430780720f1c30f82a1060e170444b858f0072403c78583c7260244d4240900c8b1f114418344d782fe4602183c039078e3c2c30f836305424054759827301be00ac18390090b920abc31d865f0b22405c2da94a90892402a183ceb301be4054139833f060e402a19fc42b00560154037876d20aa1d8426b9134860f122c227900e855f172441042a3a7220b4210bc80305be332a062cd57077501f60a780ee80730d8c15082a30c3e0c1c329807d0f7a00e42e08671018a45040ec884e818b19cc33885c10f7a194c30f83630bca16b40ff8c3502e602ea01cc2a300fa02243de83070c3e0abc15080c51116126c19f91fd228202ec9ab92d503b2074c014803f03620c9c10b904521863b7c8628fad286e1eac01c42178542187c8a081d903a606c410b83278b8e531210bd141055e222c150858f0cea194c0ec81ff0cbe187c1b18217062e1a6419383110c7e16b436683c88d3316fc33a865303b207fc32f859511360f540b1831106ea017c21687f50ec64eb42c290c70daa420a10bc5bf042e1e7c3b1844f275a17fc2ec90468937136442c433f85420d8c151861f060e031403e8591055e222c19f90c3218a197c26c92d5007e126c7d645918b8e173431f449b8b7200e43cf8763275a228a19fc2af05420a8c03e8089018a222c18386750f7a194c30f8363067e18fc2e683c90bda16b414792f9017a00fc44d433f89360cfa2c7d0dd0d323ee224dc30709b2031219fc5c7060e166415182af054201f4062888b0cea194c9ab92d5007e1ef444d83d502c60df442a8310818b0a8c03e80890f7a0c1c329865f0c3e0abc1508af50cee1cc439780c523fa450462e885903b207741ed863f0b6616642e38c990506126c19f90450f523b7a24dcee5209a434c86e80e518ea) (ReplayFast.packedGroup 6 0x28c002863f079227fc43e869320dd0b76111823900020a840dd85cb224600a49d08277049a2aec15980010b960b5415082b11e8e3a7479d861f0b6e208426991e11e7a502c44e422384720a840dd80010b9609dc16a805b05ba4fd415841bb847a0004110827705aa016c15081bb07220f1c32f865309a619d41e692a3059e0ac40ec81dd095e0f3c38f861b1bba088c1539061090e4192111cf5704463a7a1e7c3630c1e128414781310229088e0008223062e0a8438f861b2a1637747aa8a8b02aa3bfc9cf92ff1eb23cd433f8724878f000411183c6872308e4000822304ee0b5402d82a11042187c15889ed07220a9c06f8ec6837708f4000822104460b5402d836305420a9415981bb078e194c26992a3079e0f341678f3103b212bc1e9860f10fa47348f686d51e650f4e38f861b07ba542c6ee8a6516ba3cba1e6c6750ca608f4111827706c60f321e7c6750ca608f4000822304ee0d8c15082b1079b0b0c30f80050c7e1644147822d0e36141c1ab43c786c60a840d78005060f036426d41bb847a0004111827706c60a8441085a50c3e001415881d903762bd418343919d3e3d4407289ec860f000415282b308220e441838e9b01ca3cb2183c23b047a0d8c15082c3060e05ec6268a6523da2d0c26285fd17210c1e18386bc87230f3c396437f8f323d5a0ddc2a5056610447988f2d0cce06ea158c2b1054a0acc7934307a87e013e0bb804e85bb2b0c18382dd05be29141c88a3a860f0c1c16e8ad8860f27c416f8adc85df0a3c1be82d98a1e16b216ac2a10002016c15bc041078d0ac679c82a720b10a762b586e918cd0a2676381551f1d07362fa82b1217906ee0dd8b4a80b70a84000805b09b207262e5885a837710141f68c871979016e07882a112e6016c0a9d39124a5013e14e804e80b70a8400080412645013e1b182230a3100e60a081f725c24c6a000c05b0542013c3298d4d000247f442c804f0002459c01c82a10c3e096c0a98eb320123f4c10b901482a70a8402781530ca600048fe914103a6016c8b387bd0c3e096c6bb8283017607646a680b9007e06c42b483270a9612ec027800123fa0c1c16d8bab176207dc2be840110962e143e9835d06b60bec1c582f1172e31545d3415380020a8402791670c3e096c8a0845b107e017a000c04f00b60a8400081498086194c6a6849b25b9048e0d481a301dd001e15782d505ae1cb2000c05b009e00e415080010b8219cc2f28671000e02ec09180d905864e346e0883900721d9424041238ca60d8c91d80050f7a05cc0ff400786c603341e980048003016c02786531a9a197c01c82a1000202e401f800702463acc80490151efe16dc139844f02a6402a091c04f00b60a843298d4d000202e401f865f00720a940918149058620e47578feb1fc23de42db827302a74eb443387f91cb5052602d804f000e134c9c686750542000405d86531a9a02e401f800f26ae0d8c91d861f0f7a16440b981ff03760b6c16b8149035203bc0a9816307aa0d6c7fb814f2a9e2e120ddc2a1017605cc0ff9357029206a407781530792058c1ea835b1fee28ec1fd8a4282a70dfc0a74149a4b24b0a091c44f000f0a8402d80010176060c02786531a9a02e401f80290cbe025c01c883f0cee116c3a2805f2476048c144861f1d6640248079015056e3dfc40480e50b6e09cc3e085c70fd6405c0b493a70ff61fd400387850f8e1d8c09481bb05de16141d58153082d048e02786530cee116c150805b000202ec6a680b9007e00a40079357046600e491d861f0f7a20240b991090b66171c326812305b605240d482d8829307241e181830291072680e80e51d69052621687fb0fc20524819902f1f0a0cf4382840682930394334412388b62bd418383cd050e0e2c09181a90e8603ba091c4310a2a137409183fb148a146c52b4123949a146c535400180b6013c3298d4d0cbe025c01c83630542036c066924f09b2327461a80f505121ef441f867708b620240f281fb0caa1d142d985990b8e02f41ed8029007e19340918eb320120adc80b8f7f0f8205a43f587fb0eea1f1c00082ef02aa105a091c45b0c9a0bc402d82a1009e194c6a680bd007e00a4655843115ea197c01c82af079a0c4418b81230a9615ac27a852123c212640e4842d0fe605244119033205a45447c241c9a04a407c7c0867d0e4620b43c287c70392455a0a4c65f0ff61fd43e3881b05de052439f84d08247016c150804f0ca6353405e803f005200e40e681228cd3122475c464d849a465c68341498fa6197c15782ef079a0fe4208814911bd073622d8431009e2bd432f80390a2a137433481cd085a19343fd841320663e143c293a7067a063c00381288cd308cc81290211f021c1419e818f169e2d6459584110a36334459b464d891207321e9c653249e30d40ff87bc879f0fec73a437b840a2162027c04f06c60a841bd81af23560a0c2e0863b0c3e17721bdc0cd193a0f3a027c2a10d32013c102cc9d0b9d01462289300809f1a6406680db00b600e41508c9d265e06bc31e863b059e16542d985c10b8e1ef40278eb32012405480b803104e60814a54900b089e30d480791d500a21224809420580723acc13980310cce403c227900b281610fa027c05b0d320334150932f059e1ef464e863b0b8e18f46a68039009e03ac05680bd1956))) (q (q (ReplayFast.packedGroup 6 0x2abc5f38c070e8a1d6c0f98c090736213442584191625051626c824d028a2bd430380f1186a52d4231815a828b1b5c42685d500020e548fe8233028a17cc422886b110e21c445086c10e422c440c7883a908b504442288590aba308a0a2c001072a09341df8145264d1b5e426800110ee1b5a44bc3fd285d22562e594b8872b0eb41ca8aaa8daf00045598c1b17de0e5c11991fc86d31b0c3e9888506d20c9436b488796360ff461148779de63072438cb1507fa304a435cab907fa2a0242dc3f707ea2c72135c85b04d640541348ee484d709ac13a8eb290b7422c7fc826d1da121660f580cb2a6e26b242acbd717c62b24587484f9d5a301c1ca8bf2875f0ebc60383ad156d0ebe1d79380804b2de45b88b6f0e960092422cb1b2a6e2c4241cc5b50fa920ce87391bd1ebd20be8098ee304da436215acf17055a3fa2154c2b505523cba04ac1d7012a16c2410c3ff16420fec595481f8a9a156c58247f78ab21fda40dd0831da23fe4211908a855741947aa82ab2025204676d90b304da400a230c74b2461095663c8461091a122412a4807891a11fc2448f5a90072f042aa8b068fef157c583416b82d61fdc1d083a915bd1fde0ae83b3075e2afa1ceca89215a122c7a2438d871a0e723f1c5b1077d1f5613087d48da700b436947b98f722b6a2bbca97153a0e94552439d8aee05741d7839c8fc3178436747d78f6e2a4a3e4c2410f7d1f1e8d880f08dcb101437247c188f60a3c1ad43ff87e60ffc2008b4e8f7f18a4317822d09891ebe3ad801d0ced1e663ad862f086d1d0606491dc87df0fbc3a083351f991dd61c883848ecb05049b4931a8e7f37f43c7472d8b8218fa392d2e922811c2e1c883888d7b047c0ae43d388f60f4a355c4ed0ad517162e291928d3310d41ef46858a1e18ea33dc5b30c0b00fc30246698262009a32acf41214a121c856464d8aba2d1a31cc47d1ed5043608684f28c274d9c28a460f8b8e38c431c4603894602f22fac47b25dd096e00c825a8b471cbc2d145b381d603a407744c58722058a02ec2cd059e017426245998ad613d40104585995652b2061c0c301cd1466789890f1eb913465868bb1154e2f44a6c8bcc898b078c12544a182c6078c1c8824a89334b5c996448183fa0efc1bb80ee886b186c37b85ac880f13640fe43ed90621f4c99d8ae887a7128428a43cf8796116a005c6d500150f36298805e878f172c9fa43918d9a1b2c2d642dd8992132ca3542d5959a0b32159c61f0b59096e00f814e842f045425741df94fa29dc21a8a0a839b54b440c41458b9602fe64e863e809f013c7a8409b806216dca54408d8c7e1bb42d6404fa1a2121c864400797223d02000c0010542013c9328001009e0a84046800705aa02fc9d591670c3e096a046c007009e0a8400082d5017e4eac8b39141011a07648d683630b96077ca1f861f1aa616b40e6834105f622640a282b30136422c81d8ed1199642020a2ce9d1e3a3d1c10b8f3a817f0d8c06682d1028a195c05f801125164aac6a942db825a032216bc71b0e6e17c411642b18a1e13ac31f42a78e1608b2152c6cf09d5013e00380010542013c14ec5c50c224e449fa82cc85131164078404f809e001c14280010b960a8400383630512459c0d785dc8513000415085cb2246004c00880070c3e50fc410863b0c7e19d43379141079207648ea83750e6903ee1538f50809f001c07d9167000e03ec00082a10c3e08841b186530df24c64180822106c6459c8a086f9159a076402781cda3aa4e7207dc0010442001c1b182a127220b4437c81d9059a06ec566830123a9016e367850e800f0004150805b01f6171413c91fb0bca02fc8c980112756001c2e2836303be07343658004839b0d8c0ef867303aa48ec32a943e800f000407d82790bca0a842e280bf008a46b489c91fb00b60d8c9d5866d0ce619c4177828906ae11ec3078707014a001c0ec829d03990a2600080fb0b8a0a8413c805b275619c405f800f0446075428785d30c7d03ee00082a1051203ec16a805b0b9621b40ef822b001e00440098045036a0b5c9d5923b05620a94a1f873728f61f8a16bc86d001e172c11191ab0563194c91d84eb26c50a2600085cb01f60b541b182a1047a077c00282890ca60ac43ad822d10fa1a12158c2d501f6000411e83630b960a840ef93db00090a9e07180df1dc10a261b180010b960a840ef81af0009077e1b181d903a606b437094088377172c74240fb83be06ec02d93ab0ca6000415091ad05aa172c436822b001e004c02282a5000e1f8c12280fb054e026c31f861f05620a24833827113cd03ee18b85cb1eae3ce474f8f4b1dfe0b5c1a48f3501f6462216bcf391dfe05547ab827306c60d5c1bf82ef0c0619d47a842a58ca60d8c3148af50eb616441ab828f0b5a17b412283c9099d077e00082a1225e06ec02d93ab0ca646b416a85cb10da08ac007801100520c5c1a7834104460a940ef82a705ae18fc27583c9287e4174247906485af187c287905d0cea122c831409b85b60b5c04d8b0083bf3d5c74f8f4b1dfe3d6479a889d03be1fca152d3ab05420a94159800709d60f24a1f8efb1e663cac7928f2f031e184a111c5ed102106ee0dd822305ba0e4411c8aba8723194c11e8001054206ec2e591230022502413b82d500b60d8c1588f391da20b0c30f943f01be) (ReplayFast.packedGroup 6 0x4bc1c742599da6096481e47d7a9de371c50d47b78f6e1f5c57083e515ad242e59f890a8bb70d7485d43cd9cfe4202146ce9d1e8e09b47844257a3c20f34146424f8bb6093c12b492d88aa16b2495c391070d24a6051809f13f50b4e32e80d905a51c362f2870c924f058c29886ce924b00c401d8eaa92430764169491fa3960d7246dc0550d0519a609c866890e30cec843481390262eaa304c6091ff10eb6085831287430eb41d088da873b21c41ce9092923b13342648a3c923719642584727899e553418a429b87b20f6c14d8726821b15ac08685149217242c64483f1197d2466a90872707ad240e903871a91bf0cecaa4473b8e76403a403c4cd2a95136626c88071206237a486c90d2045244e26484bf188d244608585ea85ef3fdc17b490da1da4394835852b1f85242e59f8b4c92130bfcaab49078e2a1c4426249058eba143a481c48f12e916562ca921c92031cf416748fd8e7a1f6a47dc4bd181923de15e88bc91e7042c01348f1817e18f2476c6850c7923a635b835c91cf45048d5457984120ddc2bc48e58de611523a4c749154123865c188e117191d263a48a7e91a344d4050d0a7014223442418f3e8e932a5c54d9487154d10a600088e4875b2f5c55483ad16d5042e087810b01dd0e9e3a4864908510e861d383a1155d23961338e7e86170c2c1c448e39c62547a470cb93093e2bea46fcf5d090e438246ecae50996132450e48dba8b22a5246cc32506763fca46ad39109d515de62984bd189105ae0b5857711aa235e1d894bc91ab3a1c5d748d3a7ea164a468d0a71e75233e3fb84d0919b43447b8818b1f95232e89293009193007427548b78ace06d214bc297116d231e52085af2221213e427915c83b716840ed48c5a222136a461ccb50e9a3392460c2c10c3e05b23b4d12d26b101e6a418bb729061da403c48bf8cae0b4245ecc9d24a6007431b48bba5e20e3a342c5c70e2a1a12440c245110114fe29f84809173165474a48b7848a16b245ad51f0c3e0b02299c5a50a652206161870690ab0dc414788a68ea71d4c42a9021090e3c3242ac483090a3c5a3a9cf112036123c814469586c61a520e4c0bf039115461da8550800b0d8c002470786c61c1a37cc0011d7d136625d84d887ff0ffc42a443f807610fa08cc753023108d617282348def1d4c8b64687a6921be2311c5970c4517761b186868b270d8c2ee42e980020ba2176c00105d906ee37b888082f70aec0dd40d181a205ea2bfc0010b25018e031857e916718bc31483630b591ea63a7932486b3103c1ac408184060202253c3b1094d070600081c084c309843d448b1804a2dfa457c001075d229e31883630d8e17dc2f848a19672426219cc33906763eaa1d7c3af22850fbe1f793428807228420183f707fa2c92445c33b064a3fd2409c81307460e84550481395820eb45c6478b91163acc1399014817f204c3c580be8f731ee445347758eea08241c048ab891a12247a5480789b243cc7b8848521cd136640384d891533b6413290008f731ee41d683b3196d229e5d58bcb07622a82452cb1f1ff5228e8008e7f2125100e61f8403169122865b18cb907ea315a44fcee304e6436236dd4730db522768478c7b207921c61ce8871091a3cea44dd003121e425a444cff904ca3b42443c6c31075220618183d890ff3b6c13990b290b7422c1398ed090b3216c42c4877a26a0b02438c39d212d0fa64388877187e0fa4642487790fe0fd46184871969221fc59d485b97360ff41f28ba290b32c3457f8b00908b2bcc56d8ad10dce1d32415c48701691d363a6882a906731fc3e68ce68f9f1d34a0e88928f931ba434d47af87d2317a309c61306b51e2e15e924e8a7714ec2b54197832e30b21f1c3e319151de6633856a8daf15642ad8b4e8c731d2c917924c89b320cc8de863881f30fdc5bf40bf817e000426c80f90c22450a07cc4d90c2202fc00080f916da24d426c86d70c0e216a07cc001017e2a545be80f916e207c426c85f30dae05041e89537111222043c587cf02ae067408b82f106462dac35b83568e43458c98f44d98dae13643bc46d7a3fa02fc00086d7130608e48a146d78dae02fc00084d90c2221da36bd1fd019a4f2405f800109b23274920939d0c7e1a5436b823910ed1b5e2e584d923fa03e422d8287223103e626c80f88b1f1d6c10487c884a7215439040f9a3fa03e43ad858f04f6094a2c7d1fd01f208241e087af10b20efa07cd1fd01f203121f6c239077503e68fe838b0002221c13b83b504f603c44b9814908b610c442686d7113647f4119838b0002163c60483ed109603e22c7c845072e4c6c2c78870913742dc6034887871602fc000887792e62d9a435cafd1829216e9c887bf8eb61efa42cc01d0eb6181c3df484d909a2aca42ac85b28b6302224fc3f1093d21365578ab915922a022c5c3f70b152116a5b8bf48e4321545ee46d79806306c5f784190f99176e1278eb104b23f4220cc8771805093e127826504c63af20a2c09108e902fe05f81450ca613643ad86770c0e0d8c3df40bf8ca602fa1cdc2fd0781056e5ee815d27c22aa205fc15b0b8202fa1cad1cb01e1056e12684d901e2472c6bb8001075e4c9c0a28371186a168c9278d4d07b650fa0a2c15b0be605140008aaf17ce301c60188a104b2176a0add391028a000426c86771806)) (q (ReplayFast.packedGroup 6 0x23ca123c63504160d0c09c81310a0e13ec06994bb013212e44c6935f08e2091c01344ed8416187c31a879709b60af415d83bb07820e441418241220608b437d869b09f613c427a84ed0096034ca5d935f12f90cfe19f93730fce19ac19f8e81016202bc3e782bf0e4a0f3c07480eb0a663a0492987070e720d6c668891129361e1c08680608e4b1f9c74083cf0cd60cfc1b180e901d6066c325823b1fb50cfe3f3833f1d020f3a19fc33f0e491fae05580b3004d1f9e31a87e70b43168422d47e78e4a18d43e788bd067f0cfc4c847cf8cd60afc3e6c0c50f9904360ec81cf021916cea569539020604142d947cd85060f02392ca4126e6136a335c98913020b042e588bc8b3750bc2ea87572a361fa43f287e70fd620c443c886f0cd61c9442288330b361f3464b47258a96145426e872525be1f3c56887cd8f9a31823e7c6e7081a1b443e74991907a116a2d0c83d0b410b7652080d785ba035a2d0c5930b420f2a4c6c6fb045a1a6a4c5d4bb254613624c4c9810582086c1df82250b96290418582451309252606f851885330a644a4498784720a0a4c2c4db079d260616085cb101925f697384da92c325841f4497b8ad206d24bcc04526f2248a4bbcc952376040c1c4470baace38c438583ba842f0b2c0ec81dd042d25d6002896d83b2074c0d6480d87820eec10e827706172034185496b93e60b9c56d4969825e04d43a04945a0963b8c8608ccb21b1248e166859305961cf439c84af020e327a3e5c4af059d0c2e2c982cb03ba0c2c257476ba5820cfa1f1d01520a2430a194c94507c640547e990091d66390c3b5832887c737f42de87ca832f500c2794193832e064c49183e292c73adc8288ee8834f069c48e41979246065c0c9480792ba258c4a844bf9f7e39fc7c240d7900e298425f946a81a7034c06b49678446143a4b2c19112b9258e4b1901d091e3c4a4b1ce7f067643a24b0c4c918651f2e10a8e7f0f3a430c82287cb1dbd2576873895b9cfe40ba4acc30923ed207e1b1850709d6242432b47978d5a1adc26d87970775200e40f8802928b3c2c73f8f4a8e771cec4a290c50f1e42fa376c6ed01322564484861292b313ec1a1869a92af50641ad49558e6617c204cc73101311b26a818c810d923362446cef72809222e0f186fa8e771cec44585d112891cee4468f58834f1ceca8a41a1834e0684077495388aa46824a8d0bd1cfe403a4a4c5b1071116f62ab85bd0b7243b248ed00f20a242f210cc7531bfa36bc10c85b900b122ae20288ab091e42f2417c82f11bf404c73f90c091b343ac7bb848521f122960ba8542874f32e46508c6d196a0e9c65448a186c606ec1eb865712410c862fd87a885f30c8417c488b9dfe12147d843298aae0ca23eac48503163e0a3d6c5c70c5a1a7c48347978cb2241a298c6ad0e2214c437d4795806e3c4a39dc8d920f90c864459037064241fa392cc7f0f5a335a0e5c61d03951a5e34b873a8da724746f8469791be40cc19e8f848c4b06943cb460d82ba2f745e98961155110665c18afb07ca2e12195c62507aa0cac26744059e963d442448f5487f72c0404e8a14866f0cdc20c43f99462027458b4337866e32e42028b48866f0fec1fc8b62863f3b4406f8f38863b0c7419b831f1f2d0c767dd831d20f1176e76f80df1e9503ee07d85d981c6039474f4539851e0d5224ac6d50b6a1b4a21fc61f22cd0fce06f8eea84b3113c45340f987e62dac07c8b70846f1d2c60b41c1944228541f38a1283630d8c0d881c1046e0a1444c862b0c620e449494237838206c41b186111132181c306866d0ce218ac3638391098a1a5c39241c1846e0a140e04237836207fe30888ae838322bc0d8c65f03fe51d40d88495046e0a8422781c1087e3b4c12c8f3a887f16dc21f8ebd27823b5221fc5b7087e037c1308f1c887f00c42db809b0faa40fa0e0cedd20863d1c85180df038108de0ff81b1092a134c25d9475050a02fc2278001141e2de45be8a950ea2459c30f913501420c9c29c8f471d3a3cec78e8f3d1e9208dc93f843f004514e606f8ed3090a3b5a24ad475050a02fc2d1955f073a2d8450d854b0c3a14e400085d9141e18cc15d8a2107ba1e5450a41b1a2ce07fc14291cb012e51d405f861f057a015c3de80bb007e31748a081730fae074c0008a0f16f22df45b98b7103ee1d442c18849101e06c42a58327092a176c22f8b7f0ace2dda0ffc60703fe459a3cac7951425227650d89fb1442127c50941ff8b8219cc1b1861f0b5a07fc6f78b6083ff19c433682bd159a07fc0ec9140903b20749d6479f942a286c7468a2084b3037c12c4763aa6a556c502425984b2227220ac415165e2a1c1cf8b4c8bb3094432f88a1114a16e42ec8dfd042902560ee80948bff28a451a83b113d117663cf87630bfe176481e904109163c72047c08f01dd1ece147847b06ad10063d991b887e710045d883f31725250e4a4895112862b6a4a8c3ab074632da0a2d1cd280605124a5c1d12a5118663a18618864b0c9419e8f949293057461f83b11581250e1d28af0928313bc6a4440188020fec5c2493f83ee07b44f2493d8a0e14141ae493ba6a22dfa434d0991da609b47fd46b38d5a1acc2d6481d903a21a236dc0b301561b6a49cc1fd094602da49bc653117524ce1aa939506b9098e131826f1d6d24c603286da925f) (q (ReplayFast.packedGroup 6 0x172431b861f2a860b341bc82368aaf114c03c430b80f2016c1df83630782155c2e4862d072210bc2fe82bb06820c2c12285e28bfb3344484835b0cae0bf434345e389ee263211bc9050c6d016e03c85c9046e261c1dd805b06b100ce10981290f021e8c1088033206616d481842139f9a3e143c78fc88067178c1098f1300663e122f1c211201e3c4c7c2902d1fae40ca1c7d0ff21f61e3c8174195829e065202dc23b047a0eec03c85c9046e155c217838f0c6e14cc3ae805a871f0d6c1b186fb060a3b041c745e186b612e416045bd985e219461d459b88ae01e2097c12f03c115f604c898c8aaf142c03c4531a976550a25fc3630a664d94257c91b01ad128e1498192893f16f42ab90250b6a408a205cf83111e3de21cdc18f097d0dae8198e7f21d10c3638a85308597164c18682ca86b3086c141407d8c3e0b3203cc07900fa05b41b18a6f04f6188a184c55519bd0b7616e82f3947a290c4ff849f14710b760ef85fd0e4a283450082f31405085e1848298830b12bc10b414f831e0644780407d830a01f403c814f015202bc1b1917723421f8c2f180670c960efc1cd9334816b0b7405a882b09063a8216ec2650ea5061603c827b00fa33740a7c079051201f603e807905ba053c39482bf036a1c4c38b8952829f01e416e85c122de45dc0c2807905ba46842f085c122de13ac0a742dd80fa0b7405982bd00f217041b1860b0df609f413d82cb06160eec35783051c450b7603c862d00fa0d8c305827b12f61acc2b486e329760b420c0c6e112d901f60c0807d00f217048b792b0830301e413d807d06c618b42e0860b0df6060416e82bd03760eea16ec07900fa09f472a418187220c24439407d83020aec03c807d0b82097e8bb916f0599060603e83630c5a01e42e08181072245dc8b784eb029e061615e82cc829f01e48bb82c1029e37bc26d84d8830301f41df414fa2ee317203ec36300f2182c13e862d00fa0c5c0a782bd2a721acc22c82dd0d2d053e03e831700f2182c13e83630c5a1acc0a781810b360bda0a7c36300f2182c03e862d0d6609f413d824d0542141c22c814f100d060613e827b0e32030434b814f98ba035a03ec07904fa17cc150838b00fa0ed42ea86d302ba053c61983e90f521b120a7c459123901f603e83ba8183317426d407d86c601e430586fb04fa1abc37682a100f20d8c30586fb06d60af49b793b903fa1abc13e827b049a17cc1c5854b0e2e158c03e95570f82053c17884a308b21144648818101de030452086430baa035c48e8963097e2cc434186f9030a0d6412f840b0fa232d2205c6c90afa20ec205884a84bf097c56e4359a93e0b9c65b8c6d06b225aa37cc6f916be2d943ee8b548df3527c1738b488d071be480e8683206501f69b793b924da021c042807c89ff29049c6436b86c601e430586fb0d5e09f4376807904fa0d8c305827b049a17cc150838b0a9613fc1a1845908a24c0406b891d097e146429b818b0ef20daa27fc6fb2aae04c409c84ff11f21a1a3bcca0b140e221c500436b93e627944f789f513e20f941b5473b9dda037c7b142eb95f62e345c982eb17051c968e48a6b27d227e2257c59309e20b2e25782ca83bf077c4fb47078476009a381cb0716064ce453f46dd8c2649644ab466384e6099c75c41ef83e607ba31ccc25157a206461842f985f218e433146d1a6ca25f2335cec901be3cba31cc0df0c71198e77590511d7118e678b8f7708523d7a2feca79148e0bcc528459ba2aa1452276cf7101be3bc2205cc810dba3362200c2bd009612e21ccc39908b50e9e1d38f811f223ef43818212874f39fc2168f7908023e0a11ac23525610cfe520935f22210ca632e84c4846f0aec10d880c80f30cfc03c8237074e0a54149820b057a091c30f82bb0542547c31b83bf06be0f042058d7710b20ca2205d19d08f10e9e31a82930c3e0aec10583bf0f5a0e441e088c9003a1bb414b87da848f4aac4b49288846f01e419f82bd01e21354123861f2a3e0aec14184bb2556125c1498295047608e42ea9135050608cc126820b05420e2c1dd83170cd23a5c3098d7d0a9613d43bc86df046e0f8c20588c3074e198c2cd440b8c721cea11bc5d5167a12ac48587b70eaa1b143d481cd108e198c27682370da2215c206840b18bd13b66328c7307ca2cda123c33f05760a0c03c82c50c6a0aec141820b019a496c14a823b0472177412383ba88f30d6c7ed8668848f21f433486ed0e2e1f0203cc4ed067e0aec23c82c51aee0a0c32e80790526091c15e82a112a20f040e083170a6f25244b144eda7fa11e612384ed0eba116c19f82bd0576082c1508293052a14dc2208443096a036462e80c50bfa19a43e08cd10c2611e44934537a3c20a0c6bb82d1078201e40ec81d3261a21644a844ed867e13b4123861f2a3e024c9b282bb04160a4c7108537233a0efc97880c50cd20d6a29bc33f09da024c710935f048e187ca8f85331d02082c11d8239077619a43ae86cf0a6e058a09ac135125d13b622788c4848f18d419f861f057a0aec105824708b613b435b866b05060efc1c88c5d103e262a335c6b70c6a0aec2f791e1058a0b0c25a8005227e4d7c2b186ec89db0cfc15d87cc848f18d419f861f0416136c3cb84ed18ba113c26d82bd0576091c025897b06b633440fe83bf0973082c161823b052a) (ReplayFast.packedGroup 6 0x1c408991aa854707cc49f411380e20ccc03881130b9618ec30e912300264fd43bd8109035e0bdc55d83bb062241bc89989610632136c06c82a285ef01c408985cb27ea06bc17b82770b250bde03881130b9618f431d861d2246004c9fa877b035e0bdc8e6831304720e040ee82a285ef01c408985cb0c7618743bd81d9054725f43d880d72a4e072e00087208227044c038833300e2172431d861d035e0d8c229844b095e1a5a0cbcf3b121e3c22089c0710666042403882f704be440c1dd825f05ee0dd41b981af0c7a07f4089819709d614546f7872a832f0b1ca5283ac82270bdc0d781cb0a2a455408981968397097c17b837511aa18f2047c1cb011e334a084c07106660424151803f00e206bc31e8057236249c4a0d831b034a00fc9ab80b9010a06aca5d87ed077615e434042a380e246ac0848071054646c417b833285474d5c8d881af0c7a0c44189927105464fd21d4c56925850e961d284c9099628ca1d2ca31099a3062154c5831805042603891ab00e20e94154810907520cca1f7c287079b261c1dd43a98c7a0264887940906360eec11c8388874b01c431e8109035e506c93891ab00e24fd42e081af285a0dfea0489868667000488342a980e215a431e42a38b82261a09ac2a90555042603881af12da04242e5863b0b3e0012084c1090776042403891ab04be1b4c03880010c19042608483c100e225b411c82a2821301c48d58071158a4fd42e08be880e3016c0848071026e04d20f0c60b03b708f41404135821201c41ae82bf12f604248e3835d044a172c1ab836306fd042602d81090a6601c409a82bb0b9618dc30d92f7057e0784a0d83a51482076a0f0c5331d0225d209ac07103c20e9408486d3026a188c19982bd1482136c85890870e0a42b2199ca3f0a663a04886869526420e7209ac0710aca07843698071074a0ccc0848a3f0c461e0c1d490ad09b6197462e823b02690ea60d5878083c30ccc084853300e20c6ca0d8107285a0a4c16092f703c21cdc36d4339a0260cd486d433382120e9412f86d3147e1cfc15e878084bf097c19983390f863dfa19cc331065e3e2a12fc6090672401c19e8f7c8213016c08482bb14820afc03892f5074a25ec9c186f925b6076e26d80d72abe421c82d907106320f1451c410984be01c497a863506c6076c51f86f925b60ea415e81ab007e248c0f0823d021215f21d4c07104be076c1d282c10a1628fc990839d0c4e2d820edc25f00e20e9497a831b25fa4554a0d86930df2370c0ed8d0711ba05bc26d865d14820cfc27582bd26be1124050430b816617f212fc3a504be1b4c39f82bd06150e960b586f915750c2e4bd807084bf01c43d48a41057a25ea10fc451050905be3c390a906620cd48074071843e01c42e582bb02de46dc520825f09b616820b7c0710b96087c02d8363044a05bc1ab830b06ff14cc2f182fd0c710c2e02d816f06ae01c411282bb057e172c10f83631482097c26d80d706fe22647d28ed9215e421caaf8a7b000e062c185437f85fa0bfc376416f80e2089415d82bf0b96087c28581fd12461dac8f7899080e3087c02d807102de0f343d48a6f06ba29ec52082bd094618241bf83a507520fea1e6c21f00b601c41ae8a3e82df01c410f863503fa016c1ae816b0f2e237451f831b0f520fbc229835d0e7e0af4149865d01b2042c02588bb061d01c610f805b0542142c038816f0a0e29bca9c816b09f60a3446e84d111464cdc26d844f067d0a364088869091e0a320b7c63500e2142c10f805b022e0a843bc879711ba05ac51f8a7b02de0f3438183e9295e4ce45d3407180b60d54285821f054201c417d865b0a0e29bc39244d190b213443fb90888e4b341c42c84d10fee20ba32dc3630cb501c602d8355020e01c43ae87790e4d01c602d821f0c6a1f34380835511320c5c285823526ce341c28381390f1e01c4392848f11351f368f7916f03b624cc149892123991e5e68391ef049d1e1e854887120011bb631a86398cae22ea10fc05b0df2087a1e6c3cd1ff112e685a9088843f12e402d86ed043e0afc15d821d1576290426d80d71e8218e418c8c952a4d18e655d908702ba18e47d2818b0e3a27fc1738b268c73416c84394412376248c838810504660f141eb86388ddb07f425c805b0f0e0c6c3cb87a91482036414986ec8f53136c06b83ee8f2f54e472a92fc8f0f12e455d824d00b60a8436993210e66228a39fc2a1058229049c684db214a3e94800905b0a5642c2399c457050d0cce199832d066a3eea25cc05b0df2086c02d84b9238e1e1c1aa47259ff6425439f909a8973086c02d83630972547437d860b0e4912e602d91c704360d540839207151a04e439981fd0f1e12e4160478fa6de1d0c49c478784361e0429981070e5249b225cc4b90d0d01c67848f491e7601c47a14707852a1c1a3c0c8c1050d0c7618e906e8ef30344149926d05811ca606883148cb718d431683912a3a1bec32d824516511c9612082808df32b1411c8c9a8ba33e9485890010ba2424a376c10b061d0c262af83088d93558c5278a5507ca2832118ca0d14be27e41188a7c8d070dd428746239486316c1738c448bfb353416781b9016d178e31b8e810a66188c972800480b701e422b805a849306ec48c82490b590c2e13989fa846f034c32c87b080b701e4185805b077e))))) (q (q (q (ReplayFast.packedGroup 6 0x114c0d88159057e0af405980ab271a127c6838197025e17f20cbc18302d60f040d181ab0aca06a4030825f004e057454b8b8717122e345c580f72672117c0a88ffe82b3114c00b84d30ce612ec015816b078205640da938311a20b020acc16b0782141c4b68159029b097c6838a97170a2e245088b8d032e037c2d340d393d6043204dc96d16c2384ca02402b802e184404d84530b462b5427b844b085e142c281865f00560e2c1dd80d3021a053415f954f1271053607180fb0326100c99b8b5c821b17543b1956103be04342c58a590dae2172086c23114d5034e00b865f0c22026c281850b085e112c22984f715aa168c01583bb036a0afc4c3402b849a0a1c15f81b501a6557c3b18f3921163b448469083005616d4a5440d386c62aec4f58943029a038c0bc8b5c8137034c00b86110c5618c41b184a3043a0aec15f84f101360e2c13b83bb072212bc2d182f301f6064ca018217021a0f72179c76305e622ac4a242f38ec6152c2b5940305e6077c26d84ec895f18c431583910cea19bc22784d10be2229c26383d2813713c425182bf0576087400b8611049a197c120809b089e557c3b190872102122c79c409b81360c7c0c98403280615ac5ae84ae81371d8c840908b1da2026c84142418c220a14315863106c62aec4f582410d8e119428c845b01f647840c9910b0b01146633a866f09a613140e78851012913c625182bf0576034c249801689db29644f9915314f1136ea0889f114ba537452f44d18cea19bc2278854899b420479c84852109131e2b586ab0f91118e05980ab02e2009c27886ea81a7005c31884a3057625e406940e381c613b2082c5590a9a29ca081c4631dc5034e25182bf0576141c00b862b0c6248ac8dd8c95020a040c3ba83d71576034a25cd081091e3ce2257cedb2142425c85991130135128e00b83ef8c220fba249c96d2475118e06f8f5488931d543ec44438fae254219cc4b906720cc4196903684d705ac0c9826b09a110f65c18b9307ce2e1220ac6ad0e221c544454409a1e23bc4817856d21f90cfe314833e87f7118c3f643f3a5fa097a0c0c36303010c262ad8308828b44d40a241b382ea06ca1d6c363117d0ea61b18550872715944a042b384160aca08ec42102390e3e1048590815b029c056437f883a10f21b4c39306d10cfe10485cc85df08343b741cf841a0bba03dc1cf00f50b9617286fa86570c0c14d43198c8a191c3cd431198124f4c61042c78c16116c2f78282856b00cc39c82c7293617aa0d3c1a7073103fe1ad804b01fd0aae71f8bc31462131c60542a38546160a09ac135056a0aaa17bc85901f6227204ac391012906460858191031e3bf216ec2d105aa07648ea42a987e63d7a129c9e9144a1d9451a418d84a6063441042138022510a0d3c5af01264cdc23a802708864c020cac19511990636372825282173e74844818d1e71038e07280e31d4d0426228828681a70b740c9831e80e31dd40eb894a802f01c48d580d3002e0424038810b11ea187428581370176069a04ac0950709053e0008982821701c408580bb002e142c069814f22fe069e28384d8829f042c126810911d6000403880170176142c0698109062e0e944c188a30686053c109851912ca069a109c507002d053e5898b1905ce27f2085c109026e005a06bc555162d034e03891ab08b201c426d80d30b964fd452040d380e2042422784db002e0a1c1a1833f1886231a00bc071002e46aa027d357017649c418a40338656058a00bc01700e206bc17b801700e206bc1bf810906b6005c1da824d062e01c445c863d0e0206bc1b180d30b92112c229863b27ea187448d80d7009e02ec74b85ab0d2a07648e6831526ce00ca027c35b24e20c549ab897a806703dc2818213071e013c0c7803281a704241ad8017076a0e2c03881af0c7a0d8c24f80d3050608cc085845b00ca0b1416180d90132478425a8c4d01264d7c30c83c3060206dc0f281fd004e1d140c181b50052025c1ad82f1062e1c0425a845d000233e41d2814e821701c4084835b002e0ed40d7863d089e136c08580bb03fa012c161823b118e1bcc488410b89b6113c25d82330c3e04241ad82f1002e0ed41c5831700e218f438081830216025c3b8805707860b0c32e9111067e00a4441845d23fe31643a281e5029e33e212dca3118320b9c601414f8002096c0a782a884b7000411b8a3105ce306211bc583285e2124204880f0fbe1fe42168492829f212c3e9897f00022f9a085c8b7067d036638b8713124d034e03888b91482261200bc071235601c4084835d0b964fd40d7801704f2164a00bc07102120d742e5863b0c3a0d8c31e93f5035e005c281844b08a6026448d80d701a602ec027865501b2260c20a814f01463dc206cc22106c602549e340d3917208840d795590172021434a401782120d740388357002e08842e5863b0c3a1dec0d781fd01a6136c670845a81a7034c06c810a81a70d8c11b80d312f9005e038863d02120d742e593f524e20d5c12d9367002d096e2e5863b0c3a18f457e81af05fa0ea2084c071235601c408483328227023c12d8cd2821301c4089810906220c640d7837f8b8209ec469431980e20424089831106fe0eea188c4fb0a0e50240d783630636506ca2093370022334c14385c108b21144257816e85ef172c13b88d28227) (ReplayFast.packedGroup 6 0x56600880e30a121ac403885c71d0229bc097c2b3079d0436398895481f70acc16640e3802201c42e39543060e1b4204dc01100e2142403c408785fa24da038c0110a1200442868505013601c4308801125de021c14382bb057e08740da8241021a06f4aaf40718022026c977868b0d12171c1de85950a0a021c31581b103aa06f408291d9079e446415e82bb00e2341c081409b8022021c1b186b10d8e181c04d821b03b5026e1b180110d621b1c30385c70bee0c5c282850d09f2021c31581b10bde17b422d867509a6078c071809b06a6341c07d82bd025e0bec0db8899113605361858112825f06c4150812f114a056207dc2c12ab20f5408140e386c6004435886c70c0e141431585c705760d248e582252ab2038c621824901f5038e12280e2810f0044286814d0022171c1de92ef010e18440b285a306c6142428283bb032e05e438581d7232246040894179849a0e2c150836304ee08fc0d1810d022605e44a880e51dbe39fc75941978b8e0ef4977824d07160a841b181970e16075c8c883db021a064c86888df057e17620cbc24d07160a841b18277047e20bc4ae81a3032e100a0d1c4630369065e265810c82f31a3426b819282cb053400886750cde17d20a6c0870c220d641b180110d621b1c11e80878022143404383c080571fdc0158b0c810f00441b180870c0e19c4336847b0d8d045627e8114810f00441a28087029a267c15e8505036905360a6808700220d141b186b1020a1b1c2f78505077e464499a414d810e00441a7862b06c6134c04d86b10d8e0d141a784f90a0a0efc8c888a5025e4cd2043c011068a021c0a685a323b1053604380110cde0d140b2411386122d745b1855316b5039e2b58084810f039c008834f00220a841b186b10d8e04142f784411aee112c04341058a12116a073c0110c56171c1b186b1077e0e4412c80110d620d8c12286c68137462c43b4011802218cc00b40958d921e2a023d18f04ca09cc06f8f1880230d8c00b809b0c0e1b1c336845708a219c40088047044a18ac38f91cb057618c407384c505fe1bd408280950bce5012082c363002e18c431584c50dea004415d871f23960d341e984930ad5039e3869166813700440238225002e18ac38f82bb0c620d8c04d80e7037617dca0191cb01f6267c18087ca81f722641df81fd0ad6044c07d879f1006444a07dc56b10fe0414545955f00da114c4158e9c81cf026c00b862b0022011c38f91cb029a038e1df889901c6216c36484ab12161edc61580e700da071c98540e785c2039a071c89d10b20c7a04dc011008e089415d80170c5618c41b1839101360bec12482988137004400b8047044a18ac38f91cb06c6053404d8103032e168c07181a309ee05e45ae830901f505e62a281790a8202446e28476834718c415d85a081f712ac07d8a0681c7227c07186c8832f005c3158011008e18c415d82250136068c1b183910cea19bc229844f07a61b1c12288a68207065c081409b802e18c431580470576053428185a10ad60d8c1c886750cde113c262809b048a1ba2073c90b0f6e3b0c036928501ce2d120d1c363068e13ec09886a50f95065e42c88ce8207227442c8102829b004400b862b008e1c7c8e582bb026e124a023c011002e0d8c023835d06b6053430886070d8e0bfc1df414d8022011c1ae814d032e2bbc1df4197832e0534008804706b60d7400b862b0c620a841b183bf0722334417f84d11aee229c3638859089611042214197829a0044023835b06ba0c5c00b862b0c620a841b183bf0722334417f84d105fa35dc45386c70896111422087d7088607043f58536829b0044023835b002e0d64558814d0a0610bc0cb81fd0f1e17820cbc1b5057a194c2fe4105820a29b42a98a78829b0044023835906b6005c0a681fd032e116c16384010795065e1b186750cde1f040cb414d80220d6400b8363029a2e540cbc23d0d8d053655883590c261594097845b058e0e649af83ca825f18ac33a866f0f821b1c37f81e2810b02d43a9826711b1011e00880170c5618c41b180470c22181c338866d0d8e04e40988085086a0c0c26283bf06a9021633686710a1618c4042408790b2110a042c14d06aa06c40e784ce808f142c00882a1026e04e409782bd24da021c02383d72a421e3a023c50724da021c27d81c30a8602149b781fd02b2011c2408d7710b2200c4174047808e13a20acc2870e4904be0088137026204e4283850b05820a4c1608011002e0a841b1812f0e4a053649b83be825f1c1c1ac40d398d60a5a05bc133025a24da055d2df16d2156c673409b82c617c4374402b8ab62f32008c02b002e0a841e0816b0136034c008955f057e0af4a9c825f0156140c22b842f04d6168caa280b6815717449a384cb05c22e32008c0170136034c015816b078218c425d867309a6114c00882bf0b66341c12f8a97170a2e4c5c6815d2a622bea008c31f032602ac0a682bb045e500c008856b19a60282055c50709f6084c050933708e9026e015816b0782005c1b1812f01360afc15e80b301560564285845704be168c683815d25ee284454b8b8517122e4c5c6843d175a1c244494159836220f422d86070cda1c3436382430849026e0b583c10136140c28581b4813706c41ce8b610a0e15949af883d013504be01583c1002e0d8c337867309a6)) (q (ReplayFast.packedGroup 6 0x4dca0a8c02d107105360788453017e01e40e4413f835e22e4152412f8a6624ca081ccaf179e1d545e540fb86c204fa02cc8d91eda016207bd0fd1de243c4211902e804f082403280268123024423b40ed922615da06bc0d7182903961f28b50818b185c47d8c18812f192c07640938c9a32ca03ed31502c901c638c80168013004400480710126183c1dd80970e221c542e38363272201f4262409786f21a12038c0930d6e01c2049c009002d01c60048094808f0ffc0c640098126011c004875b0b021844038828323c2116c337858f077501c6049804700121d6c2c0862f0c220044891800f00e219bca864071808e00243ad80930c5e0d8c308827700e218a426283ba8127011c1da80090eb61604317861106c61adc049828323c2116c33780970e360a0c1b1823d0459025e283871303c60532049c04700121d6c35b862f0c2200441b1822104ee0d04038871b0d4e0b4406a810280e31cdc39c82a70b4500260238611001219d422d8731002201c41dd898724824e742e582770c7e0acc891861d001e004c2238d2b03b207741c492b5062501c60048675008e1844008836300e213ec2838033027204c414181a7018101c602383b50c22002433a845b08621cbc3a2801124824e74126838b00e20a0c060823300ca0e64097861f01260a7c22e935f093e0f0c18b8363000203140c1856518b235241c9955903ca13740138097005203dc07d80e502b2132c60d8817181d03ee1b5895d12a21c1460e8237181103de512851b145903161b180bb01fd01c60089241273a011c2e5822104ee0d0415981848013004492080470c220d8c004911b086d0026023861100221604227800900660a0c11985070a1a01c406240ab817600fc3124071800200cc08b84bb07160ed409b8343017617544268253261e0be40558ec30eca008c5f740338b9650ca004c66f00120eec4c39241273a172c13b80fa801300249ce9241076a1b3c33780330506143c0b1838f0a2a1b7429e84728067143c38f400989ea14149ce9241076a1b3c18b866f049a0e2c0008179093e0a0c28781630e1e01c40c185650dfe0f0c1ad803301ee1fb40d4874305de00a41d38197121a00240d09024801308440a8879d001203f4894828b20d1068680c901f20363f7c2eb8426832f243c21687f30ff644a43c2812922ae00241458fe681ef0d6c180804b0f9501c69ce92410d9e19bc0b186df0002152c18b84bb0176101c29d85d5109a15ac2cc8e9700960184987852106b60ad43e580f7032e01c42ed91ed066e3b0c5ab928f01be068439d40718d9201c20d0cf0d1eb614ac79541978002243c21687f30ff644a441187851fda102c2c3812920221f5478a41798b960ac20b2c00116e22dfc3c98b78811f00045b540858b461c6a02fd23b25ca0b32023c0850ca6017c023801106c6023c0b285c724821ae2047c05f008e023c3ad86af0cee181c459410385360b52047c36300be05e430386710206171c047884082f3017c00881790b8e4e7492082b30b2505e6023845b00be00442f79241025f171c09741658eb619dc30387bf0771056655984cb13d1017e02f836302b2181c33687bf077d056602f862f0c52011c0088808829b1f0436782d881cf16d4130405f81ce017c081c011087e1cb2073c05f0ce219b404780110e59023e30f850f06f21c3202fc3c100be04dc073804700be0efc22d80110a2a05349ce955906b633443f682fb088e1ef4169405f81ce004402f82290686011c0fe83bf00220d8c05d808f020632648a489290809040e12a8102811f116c1bb91e1073211e4238808e82070abc8a4405f81ce145402383bf08b600449ce80bb00be040c0a6d241273a21b42e5800f002636fc31f844709e6187430d8c4a80bf011c0fe83bf08b60ddc1cc805f0a7e023a081c35b05f6040a038c071146d039e1df801101ce0534283835b19a20bec0088d77000222c20a6d241273a21b42e591cb233e36fc159896d059d039e00883bf008e039c47f837105f6004405d81039aee0bda073d241273a21b42e5800f1b7e18fc30e861b08b613d422381c50ad5034630d8926816b1b3425b4095802218f2023c0112356011c3378675002202ec227845923960d8c1df83c1016a0254314862f0f7e241c1c88cd10be1025605a83c1077e49049ce80950b8e0d1431f82b30c36143c1ec837905a902d609b83c0812b0f041df91cb19a20d6c34182fb2631011e0238085802246aa023c047089e116433783bf0c5e18a41b187bf072209142f84047802218f40a6845909a619bc0ac92a300220d8c02381b5221a45041df83c1048604cc096802701a2000404288b0808f0e2c023925901ce044c3cf875311b210a415440478206025405a804682b30f042828011273a4a8c0ac81812282515c0d08ccc82b3141c2cc83bf19a20b520a6c0110c7a0044436800f0b9619d431f861f12ce459a071c41b083a437a060c2c7079d026e13188a880e311843a68a5880230d8c00880710136030431685c70d66105435681e10576164a060c07100221c54388863312a601c4319801106c6105418680c10209026e038801106c61adc3d683ba80e3026c008807111c5026e008809b00e2171c28484f90a1a14140718159049a086c0848165057a0a841b18e812a864d9425f8767029a25720b2c21b1169) (ReplayFast.packedGroup 6 0x4fe38b81c702761c4c0f180bf0a0e075c3bd813f039e0d5c0ea8239045507561ab81d483af172c56381d584be000400641c78276009c0e388c90781071e1bc83be8277381c09d82bb26e504ee38987170276075431a83630c5a075c0e3856901b6093c5418cdd02d650ac160892b05260fcc0edc4191035075e05f895283ab02fc28180788277009c142827f027611643e341c7838e087c0e381d7089e07520ebc50708a2113c0e384310ad202fc0b585d501e251d48e5825f02ba2e2454b8b8d171e050c36084c90a3d07561ca893c838f02fc0e2801d004e2324227844b0a0e01e409f8375112a0d6a0e2c0270781070e0358357001b05745ee800d17b1070696591d8837f023438d863e811b186c04641bd8afe48943ce41bb80aa4f7a0dbc5b904da20720d4c207044e089414a8425052d069e15f8088834702fc0084177a45a004200fc02704ee086c00f4139827201e20b9c75b2355057e05f84570011056e703800116de2dc40a9861f0ee20b0c07891dd0976011c5bc83e5075e50ba098c6e707e23da208ec4350566073c1ef4111a72219dc05f80011a9a126c05d84bb126a002426981b116e64e3408e859f0b2e187c088805f02e6073c34c411da72219dc05f91cb0002353424d80b9007e00240d8838f06ba097c5b5411196f22dbc5b8802525362dfc4238afd106e2ddc2a68d2880df14340da406b863a0c948398faa8047125c00840218e7a1a14a5d400d955207cc3a8894f129a1b040a1806b17be458c264945f02b6147c9c292850fba008c42385d70b6a19f402a85fb005a03f440a8837018e1db43bf887500de455c652855d00424fb41bf880510020034414815f0e4611ac92e402189ba15bc4a686491cd2103422e8bd500422f6c23484670239031e07e802d0bae1d8441183190f364fb43918467018e12a2035c721022202fc511865f155201ac5eb4111817e132c511406b8286169c06e84a700d606a2024c55f0ab63072022c75b0b861c44314866d10fa24b200fc5cb003e512c16a401f803e012402285cb06c604440d8813111420d5c74286af0cae0b72098c01f009204440d88349002d04462e583410262228200fc5cb0596187ca2385cb0596187c436868702ee007c8ea871e8113172c1b191cb236201040d181110f7a187c04486f3034e04ac05c41a7847608f419585ac834701042e594ab1a9a18f405f80b8822301048d885cb115a4d5ca2587ca81cf19cc53840d984663172023ca81008e2c6406c89fd05ce2c4a06cc1a301ce4e443ed823304720362073c04716322be41718b12808f011c58d406b8286039c3a581f30b06212c418933b110a049c36092850fba1f64296931700d616d49d680fd0ddd039e03683b32345011e0d18b1307622c5c05f89fd0cbe069c58e874b03e6160c17091d710962be402388850c220ea458880d907a204440738118834f2c4c0d18b1b034e2c5c3808b1503534a6c425942f0eb207cc0a186c1024e4e143ee85a70fb206fc4c741a787622c6a0d1cb170992132c58c80bf13f9068630e838280d307cc0348156831b06ac2d94185830a2a52060c4bb018106165bd8b7912be11220b2c0790c7905361f4949f186504ce2d688e50ee104c615d8131026646b409cc0bf001104ce15d83c682630aec2e593f504ee09f430f82bb017e450498c81d9026203842d19216826302fc15d93a1001103d6481835a81c3114c00440d995022c5c5888819163503263a881ee81832db45be8a9503de2de2053ccd11c0d01ee3a8814c804f01ec013828880f70d8c03d802701b20eec0538277048e23f44bb40a7879a01ee01380f101b20d8c013807b025a04cc3a0407b800203640138165017e18f400e88b9035e04c41b1813901920d341a183b5062e045c126838b0fb61a5492992ab046647542d785072556036c92280590432069c3d080d70f8a0bb4174866501c22f945fe8bf9039a2ab2033d3910f95009e01380d900ce01ec06c80bf031a01e415e85110a62494a03dc9730b09019e013836301b200fc07480eb0b6601ec07780a70b620eea013c02704f6381c0c2802704f6036405494b506c619a42288066804f03640138185069a0d8c01f80f503f602f4044850b018103d601f94b501ea0b6c3014027830a036401f80a906b204c4013819b8a16116a0c2c45901b203a4075834d076a0a0c0c2860500c213a20c2c28301d203ac0cd83630476192a06cc0d9017e06140cbcc9d14e1061605f859a829b1d5460f40d9829a261c1dd80ff12e603fc078814d01fe06140cb81a3003a0ed4126838b017e0a0c11981a1195606bc394837b08b6036422d8431186a02fc00081a70352031425a8cd3227613740db84c917e2146c60841b797de146c60741a9873625720d3c001017e2c6458d8b111502073458b41a3832e00740c283b5062e03fc0a681a1017e06bc655824d0e520dec22d80d9000225441f188df0cce30642ad8b18834302fc31a88f6832f061407f814d017e18f407882830476033410680bf0c960c142ee818d8b9201e20c2c14d06b505e6281845a81ff05344c383bb029a06140bc801d076a059414180bf035e0d6c1b180cd0476494c00f8729062a03fc0758618803f007c180943e830b059405f820482f323c40b2c0bf0aad05662a581b481af156c06b414d84ee381c0a682b904ee))) (q (q (ReplayFast.packedGroup 6 0x19f42fc802d018e51920ddc4c50e69066e11e819a833f011c0f581e91451044600f9264804b067c0d880bf0fda341c0dd939d049600040888b71141e2dfc5bc87310e5e132c012879329ce03e20ddcd070eb604420cfc13b2355066e93183ac832f172c2e48009050d064e0f8820e832342b487f84090daa43f20c6c61f0126004431f4187859a0f245664185833a0464178869d02b505ee35786b50b5905be104816e82f30044045416f898a0ee20adc15b06b501e600480bf00f105b614983d703b207020b3c2790b89056e00f835682a7108407e92c8829b00040234145889e0d9209fc0bf0c75007e09f834f003d04fe09f8009002246b209fc0bf027e01e603c813a827f472c916413b8126054a062c0c5017e030207fc0bf01fd007638c801c825f16dc9d6410d84121052085ce0711cd015e049805681c7107c0714093817e024a07fc093117903ce2e3890681af07b42ad80a311de1902069c0e10ced02b64948047013a283a049c0f3012602b43ed813b297502b605682bd2856024c08582bb021a18d4079861f058a114c26a8079250e034c00e80a081a7082c44c80d302d502b600080ad008e4e4408584bb01e6187c0e48a71021a035c97883bf109e341c5b88a9516f22db4a57855b2496292c5b540d78126042c0e4810d0c3e29c445c80ff255603349c882d1000202b402385cf0976092c06b8d0716e22de41d7815b295e26a45b540d78c3e29c445c9391000202b411193eb09d647542d7924501ae0164331815a81ff03fc049410b812603c407fc0f30065024e31e82bd01e2187c31e8c8300f205ec0798293012604bc079817b01260d7415e92c1052a082c8a282430cd1024e15e92ab25820a4c30f8c83097605ec05680f3032603fc8a2823908b2341c47087490636097c283941b02160ce48c088130746024a07fc2930c3e12ec0bd80ad01e60fcc07f819305d60e34444410d81e6009c990410b8972422207fc16d050d03de0c8810b1e8a062c7d340ad81ee03cc07f948d03f61ef405694bb0fb503fe2b480f7892e18f2079c5c727ea171c30f820b2a3e1ab420a80cd0759033e32c80ce81db17249e6406781e20042009c6290c5e18cc308880900261d6c31480bf06c618bc07680090c6619bc0d880f3047a019a079c50701e5004e3ad85810c5202fc31780ed001218cc30880f722464aec00981b123c2116c337838f0b1e1cd455d8001038503de31780bf0c2203b400493210c5218cc40440f38e261ecc3c840ed8a12140c22980858eb6184404240d781ae011a033c3630d6606fa030c2bf01760d8c15f91b1034a067c370812d068e00fc030820100cd018603094d30f6a1a1a060c0c1146212f451540c18982132c60540bd8a9a154c5e640a780820d72048ce7f1d623ff446d9006811f023c75890051ff64a447e8408f991a39fc7698a992079022601980890122023c078408981120d041a18027030e381a044c089003a00cc00080ed075e02f42e591ad014e028205ec3af01320d7428580bd0de6539c38d87451a0e030407840bd851a056a047c0332556007407680bf035e00cc0b3872b08a6145464a942d011e261c0b580a08123007430e807309aa0244a02888d028a13bc8ac40a7817e45f2047c02719a9022607681c900d501ce01980f080d7009c143403381da01cc044806b011e00cc07f91ca811f02fc044806b117201cc0138e0728ae19ec0c3408980e6007407680bf004e472c04480790c6a52ec1b183bf0896142c1e08cd112120b5c08686fa811352d461a80ed017e22e41fd8089088e02fc102845a811352d461a8073004e472c00e94bb19e24fbc0fd80bd077e0f0401f80a680e70074a5d80ed017e01ac0398c35296a02241438d0711720fec0798cf127de07ec05e803f011d03ce076801d017e036c9c683b7088e49140b7819b01ee36f4401408980d60222039c06b01da007404484d529760a1c68380f3007e01cc09b8aea80e7045c05f858502d601cc000818481e70a1c047c35d04be023a035c01d00d503b600e80ed051201ae15e94bb24a5007609d806b01e6116400e40f38e261c5c05f827b12a50076035801d01db02fc0cb401d8e2e01ac2e0813b0e26078c1b18563017e0a8437d91ef049a09e4941801d01e230d415e80a9239a119455d83f308a211bc0768503114501ae09d83630e2e1c4c0e3813f0c5a18d4035817901e632b414340f3a3c20ca488c406b86c61c4c38b813b03c604fc37d81c7046615a405f80db09aa01ac00e814d050e478468380f3057a063412f815d171a206c5c78a97083207344ac8b8081e70b0414982c11a0e0b14147831b03b5007600e853880d7158c26a940506c61c4c38b813b03c604fc37d86350c5a071c2b48701057e0aec95591cd115a141c0a684bb0cf217542a580bf01b601ac227815d0a0603ca0a6cabb047205aa079c4cd18660fa42de864106424e143ee85b50d5221ec3b987f901e6249421640f39da6423c0dd8f3a80d712ec035873d0c86113c119942b0baa152c05f80db0a0613d434d80f3278e05ac266814d03ae309c0ea8ed7039e42720ebcf9f067a426a0eacc27090a3a7479e81cf84e65152079c2f115760c3c009822f099a2aec2ea80bf18660fa40a686650c82212c3e981cf06d20d9c07941cf965a1ebc38e406b86c60a3c2628abb00d5) (ReplayFast.packedGroup 6 0x3bc0d2891e8077008c0178dff003e00bc0ad890906e6048c070802f06c6005c3ad87990db21c6a01bc02f00461fb2017d48d016204ea00ac9e90d860e7c0a0875103e628a401780150f121f4c442849d0326055c0ce836d023252846ae8053005a19fc2da86a9292a21ea00aca29005e28dc01d8a2f0de200dc2a5835f10964a6c9c884bb002a1d6c0b1871b0cee1a243f0403b9452153401bc39f02821d440f9920300d2212c08b87d3110a12740c28a22805f1b0c1cf8ac9089a011c5118137005e28bc2a7920310961f4c4428184805f0e7c564804702ea159401b8545005e13745168499240500de00186c3073e0504207875103e61b7c37e8a2707ce475c3f892812a6e4f641cb87e90fca1e2442b81570cc20542017cac9008e15940ba854509ba28b437b932d0e0a180441a401594660aac06c81cc80174e448d5817301a5000e00584510016000c22c84b28017000c00a84b30016114c715400b8006005472b800b0852366200ac0150896113c2a34015889e14a400584290a2d002e001800b00d600dc2a3400b8016141407e80e501ce00ec001801500ea00ba00ac52506ca149c00a85b7024901d607e80e70b6e00ec0018075089e35c47088dfb024b0554197818f0249039e00180e681fb000c682844f0a5d03a630e813f28e100ee01d801f2361039e72b844f0a5101d601d803f001601849cf835101d603a40588522800701ac00180751c72039c6d385bf0286343a073c03b057e062203ac4f90015000e0358003001601d42868d6c80eb4f5441287ff000606fc680400380061fcc3b08074800715c42b980e709ce139400185890859039e41287ff00eb06fc03a84590a5d028e00881a0807700ec09e80a3026a04a407e80e7001503f601d80fd090a03946ba818b1c2904f62b7813d0ae62d4a09ac13d025200ec09a80bf09a615d42b78b51013a298209ac1590542002c0d0813482b304a40ac84d51af9056609e803b0ade00441fc413d81ca06d42b885730ade1594667413581fa00ec242848f1cc904a601d80fd0016171c0948719090a13849b2861d017e0044193412981fa10ac0e340fd81fa00ec2b9856f02522d4c6be84d5013a299a094c0fd025215c42b9856f199e35f42b384d509a60252094c12901ca056471e412988a603f6035854681cf171c0d9889081cb14340054075887206fc68b403b801600ec2868d1e8077002c01d882927aa13e46a5403b8f4600ec0358d3b0b7e01d46a1861d0016140400081890afe52246938267021a04f46aa403b801613e46a593d5104e210c416878501fa03946a8806b1a7600ec2b8856f1a4634dc0c7856102521c041918ce31a5d0396282800a80eb002c03a85051aa101d603584831a7501ae284800a806f113c715402f889e394a005c0e5005e01ac0e1817703aa002c03a8037090a073c3488e610c3a45fc31d8e830b96369c2278e4f08721d8424840759a9601d4348400b81ca00bc03581c302ee039c0ea85bb0ae6075c0048d3308b2113c6aa8d3f001633ba073c0e500d6070c0bb802f03aa16ec2ba85710ade072430e81cf0c76172c24780e7012613546628c0b0a6a04d2073c61d089e039c2b98009038214d47458e531a26002c70241cf8aea15bc05f81b309a6027c53041c981ca070c0bb802f03aa072407281c302ee121401b806b0c7a38540b487f30ff644a43d3857b1b3a172c31d93f50c2a375c15691c1039e0f140238de90316193a0eac501006e1a4426f84f5091e149a0e1c0e50ae2114c22b844b0a5212cc21c88011052142c00a915109ee137a0bbc54700d603942ba85730ade11642278e411c5634042da800b1bee038401384d502222ed41368d9480d701ac017817680d700bc0358066828b16ec0b491870fea1634430406b8386076c072803708b204e40ef81d51c4a01ac0a28e1083bf382403581de83ab078407281db038600dc22c833103aa13d43488e8283ab078407281c304e21b540ea844f03ca13d472741e59b0e19f44118875223d07860e181db01ca1214247845902723a2c7028e6504e21b540ea8e53095a15d42b98cc283bf113c6fd41c3827237dc70684110aea15bc0e1801083b7116401781391a6634ec0728d5504e21b540ea844f1a7d07563b48438838f1404293848f0a8d070e26a8ca080d705a48af8438805f075400881d5057e071c2ba856f005e070c03584d5198e2ed41718ca083871164017c1d5057e0a840e180e50a3a145c1b2833b0a5e099401782110f3a1ff423684ff09c1075e2ba856f09aa000460541d5838e18f401981c7038618f427f80010176073e2b8856f10d5072600081b2838f070c05f8011000215d42b78a411815070e15e8189800215cc2b78c0e81cb346c261818903863a4c0728db1087220143d380011ca1070e22c84c281cb130c00080e5036715d42b780bf09a6004460540e58b96130c2ba85710ade070c15d8011024e389c6629403191e071c9b281b301ca32820e3c2bf1ab239ac24284871c8a140c74741c38b964fd46ef863b0c3a39ac000846d10161eec44741c18ae215bc60a8a6d05be336a0dfc5750ae6218a0c4c44f1cb1050e000803d0aea15cc1328055042a062421d412789aa0042063c1f302861b043a786c50a3e4a3c425884700aa221440a81430d8207cc28f81270e9e4c443ee87d9251e)) (q (ReplayFast.packedGroup 6 0x27404f804680bf090c0d4405785921cf41048243070a074402b405d9d6239fc76940578296025a021c6110009010600480f080770004004844b0076019c9c880c501da12c201dc0010a061424004803b01e2019c1d2403b810a00b631980048013140c01d806908ae010c22584530082142c02b8179002213dc8c280bb0172060c02580770012017414391b1062e017c82d909f1db242ac1018055005a054a02fc0010181017622b8453008213dc01d81790b46472c03484571a0e1504225845300760174034850908ae142c02f8061001a00a2020c509002e00ee05f80690a12115c22585c90076140c02080330c6e298c2a4845309ee246c15082bf0e660a440378d07076e0642034c06900da172407f406f92e6044a036c0690a120712034c04300d2004405c406980221dda030c0bd00d22f1a02fcfcb215a43ec77890fd092a43fa02ec7d7230a2372028c0710129013e2e08dc8808302fc0198532807702fc019863c8053004405d400980123e9401484531f3d00a60048fa508b23ea4755803b1dfa00247d280df04e60fac02a80288077069c7be8eab00763ea413685bf050e00040de80051f1a0af400580db2a0e20f47d0403b801211647d24029889e3e82005c011000900260058f9f08ae0022012c04f0c7900260058f9f09760022005c00b005200040124029897600a415f806680530a847558f7d011e39fa012cf7d08fa12247d18fa70c3a0c9c12f90508017122c77e804108fa3e8c15f85cb01d1002675580011f523e94333844b1f4206dc7be85031f4e123423f8efd1f460afc04540058276002401291ab06c64e44314862f000a1efc1228391030d0016012800b272200948d58629000a134c9438001109e18bc030817306c6114c0d880a1067e1c4c02e81e309420acc0078507051e21b44748050804b00148d58001004a011c0148c0718122dc45148aaf0e8e01b42698c0301862ffa014c001008e0ebc00284bb005228dc44b803a805300041709148804b00041d780050976002401283c100524994683402981f2432a012c005235619d409b8317001246ac00284d3030600041d784bb2722034c920939d2546114c0d880250e6e1b3ca3d835f06fa01f40378d07014221b428284f50052017c1398f9a80bf3b2c7558199234900968d5939101a64e7400283630a1e16b41c785cb06b9002622c8005a3560d8c002800902e62bd436c845480134e74002c00523560d8c9c8800100be1efc00480ed096a0302004c0090049017e002800111960302028c0011976499418d4025a356009433881730e5e1cc40028001107e490406288cb189a317452088810566172ca738d0719762dc449d8b7c804b46ac9c880010cee009400680bb08ae0144951805e804b46ac9c88677000a0004396861f14820302002c005004a057c8d54005804a46ac1b193910002170433880050136021c0b39199235a1794007808d0942187402fc3af16c100160128001000a003405d80ad075e3d02002c001141e2dc40fa91ab0ce217042f9836327221cb49ce92410a1e187c00286bb0b26017c0ec83af16fa047498a80ca804b46ac00085a315ea0ebc05390af1db209cc507955f0292069c01240a7800204441e083bf08262dc45be8a9522922de48eb947b2629023e132826f1ef9021e12681b1235a093a02dc0930b55012e0d1814f0096072c1d4805a80eb1b84002405b834622ba025c3630716184422b81b100ea22640b581ff009608943298243126e05c40d4814b05fa016c0dc82ce809718441c5816b03fe226403a84570096021c1a940758c2205ac44c80b703fd0146269805080df472c0708d0680d7024c9294019803224c2034c5591781018605f8633009d016e08a815a809f003405d404b8166012a017c251011d008e6008c03180e28a41f08c04801b003438c806f005e003402d804f00460d8c030804502d614240124061805e016c1e040458e221c54022895280b71adc006404f805e008c00686b712dd00be011800d0e3200bc9cf81a7036900be02d800d0e32008c017804f03ba02ac0dc404f80b6013c030405b801a1c64886805b00c3240400687110e2a008c9c8816280b7003438c910f036a171c01783630c3e016c347834b056603cc1c885130bd200241c3405b801a1c4438a802306c64be402d869f02c5016e30f85c70e7a1a240cd82b2809f00342e387110e2a008c1b187bd0c3e4be434782b3026608f405a8281068a0eea001c0030ef900de1738c10801b00bc00b8013006e00341b186e2806f0034011802f0f5600dc006802f007f142c0044037805e008c01b923b235500de01b8023001a00bc1b1861f007e1bcc97c810723564e440b9862f037500fe0008037004600342d7850b074215a4050403b94620b845bc400d8002008c01b83a1001a4994017836323564e440b981490c5218bc3f683c1036200ec012400d8046000401b9265005e06d44b687130e2e46ac9c8810b0c5218bc0b7825f001900de09b803712f500ee2e984a0806f00dc01f804106ba010c0178008806f15a409b815b0076007c01b802f00c2016c02b81af009d0186319875b26ae03d201dc037005e247c03081ab025a0d54903871b0eb6005a01bc03706c61b8401b81d303b225c201bc03b006e00fc053403786c600dc01d817100d215a409b919080d3) (q (ReplayFast.packedGroup 6 0x6c9cf40279e0200447a081551d49007e00e80111e82006478983ab15950076752801d00223d040aa8f01003e3dcc7528f131e8200647a8832d00fd007e00a8f411e2609a401e8611003e016c00b401f802a3dd47a08f13066a006403384fb1edd00760088ea51e8209bc00e8ea51e820554780801f1eea3d0400c850709f63dc47b7802d04f23c8c07d8f371ea20d1c64a841106621c140068c44803f3a947ba8f41003e3dcc00c8031028a0cc47a8401d9d4a00447a081550a1a3c0200ccf5d0a163d7478085091eba3dd422b801d00323dba00ec4f71eb900667b98ea5092a00447a040138c7a000e004801b004e02fc32f8011005219cc337867500160934143804f00320004017801d0056012c02c80470026063431f80490c2a067c2ff80e300020aa4030866b0b6e353c7b38ea71ed6080c04180550bae04bc06e803110be219c89487610f361d7c040877323724d7417a84e3028e000c08d8100805f004c00881b1003600440279241056217b411c86ce8057187401b40298036010c013845a803f007c7b94027804e11040058451005202fc0cb818d079500a61b180110c5e1d6c314844b004e19440d8806519d616042504027889600448f081b0803f3d0413a8ea4800b006c00f80010022424c00280258472260a00fc005003e0a74008827e803f00140088284803b028430e839d003600149c8804f0c7619d42c092a28013140c03784530a16002400d806c802b003c00a80950c22002a00ac01d06c60112008c0790036004400a800d003e17241b1939d248201d434a81d903a605240d6401f8036007c00883ef0015005600d8011017e03840088079002a00fc05f80290a0600ec03640158022002c3ad8025272249e2008c00f00220052005c00f001500962298078803b18440078011004a184400e860b0a0a115c00783630022116431e817b0c3a136200ec00f00224e4422b8611001e0044307801d001a1c541b185050c16010405d80218396028200ec45700f1006e008800f801e02fc00d80210c79006e00780bf0b8e00ac013801b001e13e4150850509aa00e403b80db0d6e0434446828502d6028415f802e8037006c00780bf007201dc1b1845b0b8e024c186875d0a66547c9b280cf0c36095a00dc00f017e00e403b845b0b8e009c049863d117206bc03488ed034218ec3bd8715001a033c03191e100be0e0422386b700364c24189925f2399003e05f800f003a1724015400f803a02fc007802baa8601aa007c00f089e00cc2e580bf003a3a040158077004e0a1c150809301b6341c9b988990496024402e804d213210cc7fd402b801e172c0198027012600ac03580cd00ae090c16080af015203ac35f402b80ee172c0138033050e0074150825101b600bc0b5802b06ba47ac49e813710b220ba007c077004e00d405f801d1d02116c0388447001e1cf403540718b9601dc0198027050e116c88c82a101b6226401740358126290200ec01d297601aa019c0bf0c7a003405f863d0066009c038807300f6053c044803480f702fc22984d50c7a009c00e8001008e028444684fb01ed01ce05f80730c79009e03e807b004d01f601c813880f701dc03d836300fa04e4229830d020901f603d80bf00431c64010806a803f007c9d0407b817e18f4284813880ef01dc144803300ee0d8c35686a100d501de478806b00ee170405f954280ef01ac00e862d06c652ec2ef86b280e3007404c402d801600ae0158497000900ae015854b00e201dc4018bab00f6286c01682e7179101ee0028aa103ce024c05f8bc917561d5c550803d0f7201ec03e8127186901ee5d5913b239a01ec63e944880fb02fc5e48bab0eae2a840bf817d18fa105c3f4883100f64fdc89a862124a501ee26e932d177501de58380718ab600b453f8b090992002c58180db1612245448b8b01007a0ec40634027804e001200cc0bf056d003e007801880bf1694068404188f6029201ecbcb007a01dc02080bf00e2287a01ec07b14f6017c03e8b7d00ee2c2c5d78085046a05b4962815d007a0f0408792ab07ea52b47ce4085871605ac44c94e90d9a1b2c172407d80f64cf202fcba100f62f3c03b8b0b00be035c5be405f975e01dc585816100f6040c5e783e500fa287c264855b094a1e3408b803d07162264456812b00be23a203ec07b020601dc68a8b0a80f718cc0008b7c80ef001403b849714f501de03b800d17a22ebc03d804b0f2501ee5d78bd1128e399c1fb816d254e057418080d50fd6060203bc0770996287a03bc0bf09922f3a038c00501b60042020cbcf16162ebc5e88bcb154a0ff40f584c91b5a1e4c0988bc511ae22641b78ba0807b2a9435e8b0a8073114c0204037802618fa01ad42b0709008e011803d006a3d72011c7952039005609d8cf902760054199802300f601c200ac001027602141c58005076a007c03e8037002a04ec0008039019208cc62e82aa806f000403b8a24804704ec1c5808500021a8c01181f9006e28b2011ca2903ee008a03ec00128622ad203dc005002601f462e800d071604ec00083330556021403d80470546214c3f794c718022abc08f87d8810b000412d407d87da001201cc039019101de5f382e717e101c6000831080df12ec01d406d836a06540a640698b52167431d4067807a048201fc03f017e03c4034816480c3) (ReplayFast.packedGroup 3 0x2002400b8013001a002c126801b0006004400a800f00324c840038005091e256a00bc0090036004c0018011002e1adc38c91b1003a008200bc003002d004e00d8012801f003c028401d801e028a00cc00f0749005e0078016802b003c05d40078032005478985bf0856008c0038001003a3d94005824d042a1e943b9938b1d49007600580150022042200ac01b002a002c00882851e82000401240158022005413c800322ed005600c8f411d4a00c40038f2304ba014c8cd8019002a3dd4752803102d1001e0088027000603c40038015002d001e00f801d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33541 : (runProg 6 (evenMask 217) (s33541,get4 s33541 0) p33541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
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
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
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
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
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
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h24 h38 h68 h87 h88 h94 h96 h100 h102 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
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
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s33541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,Z7231,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4755,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1518,(R (R Z5367 u96 96) u107 107),Z1518,Z1518⟩,⟨(R Z2671 u36 36),Z6467,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z211 1),Z3858,(R Z7633 u94 94),(R u1 Z211 1)⟩,⟨(R Z1018 u88 88),(R Z4905 u76 76),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u38 Z1928 38),(R Z5650 u124 124),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2926 49),Z6660,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z429,(R Z4092 u76 76),Z429,Z429⟩,⟨Z1267,(R Z5062 u96 96),Z1267,Z1267⟩,⟨(R u106 Z2171 106),(R Z5991 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3177,Z6894,Z3177,Z3177⟩⟩,⟨⟨Z669,(R Z4448 u107 107),Z669,Z669⟩,⟨(R Z1388 u95 95),Z5222,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2478,Z6155,Z2478,Z2478⟩,⟨Z3417,Z7043,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,Z7253,(R u65 Z29 65)⟩,⟨Z904,Z4783,Z904,Z904⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5416,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6519 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u38 Z265 38),Z3885,Z7656,(R u38 Z265 38)⟩,⟨Z1076,(R (R Z4933 u76 76) u112 112),Z1076,Z1076⟩,⟨Z1989,(R (R Z5728 u96 96) u112 112),Z1989,Z1989⟩,⟨Z2976,(R Z6721 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z473,Z4144,Z473,Z473⟩,⟨Z1293,(R Z5104 u96 96),Z1293,Z1293⟩,⟨Z2295,Z6032,Z2295,Z2295⟩,⟨(R u63 Z3235 63),Z6922,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z704,(R (R Z4538 u96 96) u112 112),Z704,Z704⟩,⟨Z1405,(R Z5256 u124 124),Z1405,Z1405⟩,⟨(R u113 Z2531 113),Z6205,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,Z7109,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,Z7336,(R u65 Z67 65)⟩,⟨Z952,(R Z4824 u124 124),Z952,Z952⟩,⟨(R u100 Z1797 100),(R Z5539 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6559,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨Z300,Z3998,(R Z7693 u94 94),Z300⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z4975 u76 76) u112 112),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u38 Z2034 38),(R (R Z5824 u107 107) u112 112),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3024 63),(R Z6772 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4236,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1316,Z5137,Z1316,Z1316⟩,⟨Z2342,Z6068,Z2342,Z2342⟩,⟨(R u127 Z3260 127),Z6975,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4676 u107 107),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z5303 u112 112),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6260,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3531,Z7133,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R Z7436 u94 94),(R u65 Z128 65)⟩,⟨Z980,(R Z4879 u112 112),Z980,Z980⟩,⟨(R u38 Z1874 38),(R Z5594 u112 112),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2865,Z6607,Z2865,Z2865⟩⟩,⟨⟨Z366,(R Z4044 u124 124),Z7741,Z366⟩,⟨(R u24 Z1199 24),(R (R Z5011 u76 76) u96 96),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2096,(R Z5868 u124 124),Z2096,Z2096⟩,⟨(R u63 Z3125 63),(R (R Z6832 u68 68) u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4308 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1343,(R (R Z5188 u112 112) u124 124),Z1343,Z1343⟩,⟨(R Z2371 u42 42),Z6108,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3318,Z6998,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z755 79),Z4728,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1501,(R Z5338 u124 124),Z1501,Z1501⟩,⟨(R u113 Z2622 113),Z6348,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3604,Z7193,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R Z7238 u94 94),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4765,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1525,(R Z5372 u96 96),Z1525,Z1525⟩,⟨Z2680,Z6483,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R Z7639 u94 94),(R u65 Z226 65)⟩,⟨Z1023,(R (R Z4915 u76 76) u107 107),Z1023,Z1023⟩,⟨(R u38 Z1935 38),(R (R Z5661 u96 96) u124 124),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2940 113),Z6672,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4108 u76 76) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1274,Z5070,Z1274,Z1274⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6000 u68 68),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3199 u54 54),Z6905,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z684,(R Z4464 u124 124),Z684,Z684⟩,⟨(R Z1393 u95 95),(R Z5229 u107 107),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2511 49),Z6168,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,Z7050,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3703,Z7268,Z35⟩,⟨Z911,(R Z4788 u96 96),Z911,Z911⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5518,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 Z2781 118),(R Z6532 u94 94),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z276,Z3918,Z7664,Z276⟩,⟨Z1081,(R Z4938 u76 76),Z1081,Z1081⟩,⟨Z2001,(R (R (R Z5739 u96 96) u107 107) u112 112),Z2001,Z2001⟩,⟨(R Z2990 u42 42),(R Z6731 u68 68),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z484 u42 42),Z4172,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1297,(R Z5113 u124 124),Z1297,Z1297⟩,⟨Z2312,Z6040,Z2312,Z2312⟩,⟨(R u63 Z3241 63),(R Z6935 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z712,(R (R Z4545 u96 96) u124 124),Z712,Z712⟩,⟨Z1409,(R Z5263 u96 96),Z1409,Z1409⟩,⟨(R u113 Z2536 113),Z6212,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,Z7115,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R Z7346 u94 94),(R u65 Z71 65)⟩,⟨Z963,Z4835,Z963,Z963⟩,⟨(R u100 Z1845 100),Z5563,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z2814 63),Z6572,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4008 u96 96),(R Z7705 u94 94),(R u79 Z328 79)⟩,⟨(R u87 Z1174 87),(R (R Z4980 u76 76) u96 96),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u38 Z2044 38),(R (R Z5833 u112 112) u124 124),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3037 63),(R Z6789 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4248 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1323,(R (R Z5144 u96 96) u112 112),Z1323,Z1323⟩,⟨Z2347,Z6076,Z2347,Z2347⟩,⟨(R u63 Z3266 63),Z6981,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4688 u107 107) u124 124),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1464,(R Z5307 u112 112),Z1464,Z1464⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6280,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3553,Z7152,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z146,Z3800,Z7447,Z146⟩,⟨Z984,(R Z4891 u107 107),Z984,Z984⟩,⟨Z1886,(R (R Z5602 u96 96) u107 107),Z1886,Z1886⟩,⟨(R u24 Z2879 24),Z6620,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨Z383,(R Z4056 u76 76),Z7753,Z383⟩,⟨(R u24 (R Z1203 u23 23) 24),(R Z5048 u76 76),(R u24 (R Z1203 u23 23) 24),(R u24 (R Z1203 u23 23) 24)⟩,⟨(R Z2107 u42 42),Z5886,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3138 63),(R Z6841 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4400 u107 107),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1363,(R Z5192 u124 124),Z1363,Z1363⟩,⟨(R u106 Z2393 106),(R Z6125 u94 94),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3327,Z7009,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z760 15),(R Z4735 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1506,Z5344,Z1506,Z1506⟩,⟨(R u113 Z2633 113),Z6419,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3616,Z7198,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R Z7242 u94 94),(R u65 Z20 65)⟩,⟨Z885,Z4770,Z885,Z885⟩,⟨(R u24 Z1617 24),(R Z5405 u107 107),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u100 Z2692 100),(R Z6499 u94 94),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3873,Z7644,(R u65 Z238 65)⟩,⟨Z1048,(R (R Z4919 u76 76) u124 124),Z1048,Z1048⟩,⟨(R (R u38 Z1945 38) u54 54),(R (R Z5694 u107 107) u112 112),(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u113 Z2952 113),Z6700,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4116 u76 76) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1285,Z5075,Z1285,Z1285⟩,⟨(R u106 Z2180 106),(R Z6008 u68 68),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u118 Z3208 118),Z6909,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z691,Z4496,Z691,Z691⟩,⟨Z1397,(R Z5233 u124 124),Z1397,Z1397⟩,⟨(R u49 Z2517 49),Z6188,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3458,Z7072,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,Z7275,(R u1 Z39 1)⟩,⟨Z915,(R Z4795 u112 112),Z915,Z915⟩,⟨Z1765,(R Z5528 u112 112),Z1765,Z1765⟩,⟨(R u118 Z2792 118),Z6539,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨Z287,Z3954,Z7672,Z287⟩,⟨(R u24 Z1088 24),(R Z4944 u76 76),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2024,(R (R Z5745 u96 96) u124 124),Z2024,Z2024⟩,⟨(R u106 Z3001 106),(R Z6752 u68 68),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4184 u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1301,(R Z5121 u107 107),Z1301,Z1301⟩,⟨Z2318,Z6052,Z2318,Z2318⟩,⟨(R u127 Z3249 127),Z6943,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4552 u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1413,(R Z5267 u96 96),Z1413,Z1413⟩,⟨(R u113 Z2540 113),Z6231,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,(R Z7120 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,Z7363,(R u1 Z90 1)⟩,⟨Z972,(R Z4845 u112 112),Z972,Z972⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5579 u124 124),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2840 127),Z6580,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z4028 u107 107),(R Z7714 u94 94),(R u87 (R u79 Z340 79) 87)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R Z4998 u76 76) u112 112),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R Z2055 u36 36),(R Z5854 u107 107),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3073,(R (R Z6818 u68 68) u94 94),Z3073,Z3073⟩⟩,⟨⟨Z567,Z4268,Z567,Z567⟩,⟨Z1334,(R Z5168 u112 112),Z1334,Z1334⟩,⟨Z2352,Z6087,Z2352,Z2352⟩,⟨(R u63 Z3270 63),(R Z6985 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4704 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1471,(R Z5312 u124 124),Z1471,Z1471⟩,⟨Z2594,Z6311,Z2594,Z2594⟩,⟨Z3574,Z7176,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3830,Z7571,(R Z165 u36 36)⟩,⟨(R u24 Z988 24),(R Z4896 u124 124),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1912,(R (R Z5606 u96 96) u124 124),Z1912,Z1912⟩,⟨(R u118 Z2896 118),Z6632,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4060 u76 76),Z7778,(R (R Z402 u68 68) u88 88)⟩,⟨Z1235,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1235,Z1235⟩,⟨(R u106 Z2119 106),(R Z5956 u68 68),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3153 127),(R Z6865 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4414 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1369,(R Z5197 u96 96),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6135,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3355,Z7018,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4740 u76 76) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1510,Z5349,Z1510,Z1510⟩,⟨Z2645,Z6447,Z2645,Z2645⟩,⟨Z3620,(R Z7216 u94 94),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,Z7248,(R u65 Z24 65)⟩,⟨Z889,(R Z4778 u107 107),Z889,Z889⟩,⟨Z1659,(R Z5412 u112 112),Z1659,Z1659⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6507 u94 94),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u38 Z260 38),Z3880,Z7649,(R u38 Z260 38)⟩,⟨Z1057,(R Z4924 u76 76),Z1057,Z1057⟩,⟨Z1977,(R Z5704 u112 112),Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z6714 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z460,Z4124,Z460,Z460⟩,⟨Z1289,Z5085,Z1289,Z1289⟩,⟨Z2204,(R Z6020 u68 68),Z2204,Z2204⟩,⟨(R u118 Z3220 118),Z6914,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z695,(R Z4508 u124 124),Z695,Z695⟩,⟨Z1401,(R Z5245 u124 124),Z1401,Z1401⟩,⟨(R u113 Z2527 113),Z6199,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,Z7103,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,Z7291,(R u1 Z43 1)⟩,⟨(R u87 Z948 87),Z4814,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z1786 u36 36),(R Z5534 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 Z2801 118),Z6547,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R Z296 u102 102),Z3978,(R Z7688 u94 94),(R Z296 u102 102)⟩,⟨Z1108,(R Z4951 u76 76),Z1108,Z1108⟩,⟨Z2029,(R (R Z5749 u96 96) u112 112),Z2029,Z2029⟩,⟨(R Z3013 u124 124),(R Z6760 u68 68),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u106 Z505 106),Z4208,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1305,(R Z5127 u96 96),Z1305,Z1305⟩,⟨Z2330,(R Z6060 u94 94),Z2330,Z2330⟩,⟨(R u127 Z3254 127),(R Z6971 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4636 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5298 u107 107),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u49 Z2545 49),Z6248,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3524,(R Z7125 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3771,(R Z7423 u94 94),(R u1 Z101 1)⟩,⟨(R u24 Z976 24),(R (R Z4855 u96 96) u112 112),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5584 u124 124),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u127 Z2849 127),Z6599,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z4037,(R Z7727 u94 94),(R u87 (R u79 Z346 79) 87)⟩,⟨(R u24 Z1195 24),(R (R Z5004 u76 76) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u100 Z2075 100),(R (R Z5860 u107 107) u124 124),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z3095 u44 44),(R Z6822 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4300 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1338,(R Z5182 u107 107),Z1338,Z1338⟩,⟨(R u38 Z2362 38),Z6099,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3274 63),(R Z6991 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4716 u112 112) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5334 u107 107),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2598 49),Z6320,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3589,Z7184,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3847,(R Z7587 u94 94),(R u1 Z200 1)⟩,⟨Z1000,(R Z4900 u112 112),Z1000,Z1000⟩,⟨(R Z1922 u102 102),Z5644,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2912,Z6644,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4077 u76 76) u96 96),Z7812,(R u1 Z411 1)⟩,⟨Z1260,Z5057,Z1260,Z1260⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5968 u68 68),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3164 127),Z6884,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4424,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1376,(R Z5204 u112 112),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6143,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3373,Z7038,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z768 15),(R Z4750 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1514,(R Z5359 u112 112),Z1514,Z1514⟩,⟨Z2658,Z6456,Z2658,Z2658⟩,⟨Z3639,(R Z7227 u94 94),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,Z7234,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4756,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1519,(R (R Z5369 u96 96) u112 112),Z1519,Z1519⟩,⟨(R Z2672 u36 36),Z6472,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3859,(R Z7634 u94 94),(R u1 Z213 1)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z4908 u76 76),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R u38 Z1929 38),(R Z5655 u96 96),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2929 49),Z6663,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4098 u76 76) u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1268,(R Z5067 u107 107),Z1268,Z1268⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5992 u68 68),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3184,Z6901,Z3184,Z3184⟩⟩,⟨⟨Z671,Z4452,Z671,Z671⟩,⟨(R Z1389 u95 95),Z5223,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2479 u44 44),Z6156,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3418,Z7045,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3697,Z7254,(R u65 Z30 65)⟩,⟨Z905,Z4785,Z905,Z905⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5417 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6520 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3886,Z7657,(R u38 Z267 38)⟩,⟨(R u24 Z1077 24),(R Z4934 u76 76),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1990,(R Z5729 u96 96),Z1990,Z1990⟩,⟨Z2978,(R Z6723 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R Z481 u42 42),(R Z4148 u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1294,(R Z5109 u107 107),Z1294,Z1294⟩,⟨Z2300,Z6035,Z2300,Z2300⟩,⟨(R u63 Z3237 63),Z6925,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z706,(R (R Z4540 u96 96) u112 112),Z706,Z706⟩,⟨Z1406,Z5257,Z1406,Z1406⟩,⟨(R u113 Z2532 113),Z6207,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,Z7110,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3745,Z7340,(R u65 Z68 65)⟩,⟨(R u87 Z960 87),Z4825,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u100 Z1798 100),(R (R Z5540 u96 96) u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2806,Z6560,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z4002,(R Z7694 u94 94),(R u15 Z309 15)⟩,⟨(R u87 Z1167 87),(R Z4976 u76 76),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2038,(R (R Z5826 u107 107) u124 124),Z2038,Z2038⟩,⟨(R u63 Z3025 63),(R Z6775 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4240 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1317,(R Z5140 u96 96),Z1317,Z1317⟩,⟨Z2343,Z6071,Z2343,Z2343⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6976,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4678 u107 107) u112 112),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1447,Z5304,Z1447,Z1447⟩,⟨(R u113 Z2569 113),Z6264,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3546,Z7134,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3795,(R Z7437 u94 94),(R u65 Z129 65)⟩,⟨(R u24 Z981 24),Z4880,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1875 38),Z5595,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u24 Z2866 24),Z6608,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u24 Z369 24),Z4046,Z7744,(R u24 Z369 24)⟩,⟨(R u24 Z1200 24),(R (R Z5034 u76 76) u124 124),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2099,(R (R Z5869 u112 112) u124 124),Z2099,Z2099⟩,⟨(R u63 Z3126 63),(R (R Z6835 u68 68) u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4312,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1355,(R Z5189 u112 112),Z1355,Z1355⟩,⟨(R u106 Z2380 106),Z6112,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3320,Z7000,Z3320,Z3320⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4732 u124 124),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1502,Z5339,Z1502,Z1502⟩,⟨(R u113 Z2623 113),(R Z6408 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3613,Z7194,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R Z7239 u94 94),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4766 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5393 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2683 100),Z6492,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R Z7640 u94 94),(R u65 Z227 65)⟩,⟨(R Z1044 u23 23),(R Z4916 u76 76),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u38 Z1937 38),(R Z5662 u96 96),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2943 113),Z6691,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4110 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1277,(R Z5071 u124 124),Z1277,Z1277⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6003 u68 68),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3200,(R Z6906 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z688,Z4468,Z688,Z688⟩,⟨Z1394,Z5230,Z1394,Z1394⟩,⟨(R u49 Z2514 49),Z6172,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3437,Z7052,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3704,Z7271,(R u1 Z36 1)⟩,⟨Z912,Z4791,Z912,Z912⟩,⟨Z1712,(R Z5519 u124 124),Z1712,Z1712⟩,⟨(R u118 Z2783 118),Z6535,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z281,Z3922,Z7667,Z281⟩,⟨Z1082,(R Z4939 u76 76),Z1082,Z1082⟩,⟨Z2002,(R (R Z5740 u96 96) u107 107),Z2002,Z2002⟩,⟨(R Z2991 u42 42),(R Z6736 u68 68),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4176 u112 112),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1298,Z5114,Z1298,Z1298⟩,⟨Z2313,Z6043,Z2313,Z2313⟩,⟨(R u63 Z3242 63),Z6936,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z715,(R (R Z4546 u96 96) u124 124),Z715,Z715⟩,⟨Z1410,(R (R Z5264 u96 96) u112 112),Z1410,Z1410⟩,⟨(R u113 Z2537 113),Z6219,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,Z7117,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3760,(R Z7349 u94 94),(R Z87 u68 68)⟩,⟨Z967,(R Z4836 u124 124),Z967,Z967⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5564 u124 124),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2820 63),Z6575,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4017,(R Z7708 u94 94),(R u79 Z331 79)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z4988 u76 76),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R u38 Z2045 38),(R Z5835 u124 124),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3057 127),(R Z6806 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4252,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1324,(R Z5145 u96 96),Z1324,Z1324⟩,⟨Z2348,Z6079,Z2348,Z2348⟩,⟨(R u63 Z3267 63),(R Z6982 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4692 u107 107),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1465,(R (R Z5308 u112 112) u124 124),Z1465,Z1465⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6291,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3557,Z7154,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z152,Z3823,Z7450,Z152⟩,⟨Z985,(R Z4893 u107 107),Z985,Z985⟩,⟨Z1891,(R Z5603 u96 96),Z1891,Z1891⟩,⟨(R Z2880 u54 54),Z6627,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z394,(R Z4057 u76 76),Z7763,Z394⟩,⟨(R u24 (R Z1204 u23 23) 24),(R (R Z5049 u76 76) u124 124),(R u24 (R Z1204 u23 23) 24),(R u24 (R Z1204 u23 23) 24)⟩,⟨(R Z2108 u42 42),Z5890,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3140 63),(R Z6844 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4404,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1364,Z5194,Z1364,Z1364⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6128 u94 94),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3328,Z7012,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z761 15),(R Z4737 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1507,(R Z5346 u107 107),Z1507,Z1507⟩,⟨(R u113 Z2634 113),Z6420,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3617,Z7199,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R Z7244 u94 94),(R u65 Z21 65)⟩,⟨Z886,Z4772,Z886,Z886⟩,⟨(R u24 Z1620 24),(R Z5407 u107 107),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R Z2695 u124 124),(R Z6500 u94 94),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,Z7645,(R u65 Z239 65)⟩,⟨(R u87 Z1051 87),(R Z4920 u76 76),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R u38 Z1947 38) u54 54),Z5701,(R (R u38 Z1947 38) u54 54),(R (R u38 Z1947 38) u54 54)⟩,⟨(R u113 Z2953 113),Z6707,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4120 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1286,(R Z5077 u96 96),Z1286,Z1286⟩,⟨(R u106 Z2182 106),(R Z6015 u68 68),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u118 Z3211 118),Z6910,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z692,(R Z4500 u112 112),Z692,Z692⟩,⟨Z1398,Z5234,Z1398,Z1398⟩,⟨(R u49 Z2524 49),(R Z6192 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,Z7078,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,Z7277,(R u1 Z40 1)⟩,⟨Z917,Z4796,Z917,Z917⟩,⟨Z1782,Z5529,Z1782,Z1782⟩,⟨(R u118 Z2794 118),Z6540,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨Z290,(R Z3958 u112 112),Z7682,Z290⟩,⟨(R u24 Z1090 24),(R (R Z4948 u76 76) u112 112),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2025,(R Z5746 u96 96),Z2025,Z2025⟩,⟨(R u106 Z3008 106),(R (R Z6753 u68 68) u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z502,Z4188,Z502,Z502⟩,⟨Z1302,Z5124,Z1302,Z1302⟩,⟨Z2319,Z6055,Z2319,Z2319⟩,⟨(R u127 Z3250 127),Z6945,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4628 u107 107),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1414,(R Z5286 u107 107),Z1414,Z1414⟩,⟨Z2541,Z6232,Z2541,Z2541⟩,⟨Z3517,(R Z7121 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,Z7373,(R u1 Z91 1)⟩,⟨Z973,(R Z4847 u124 124),Z973,Z973⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5581 u112 112),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u127 (R u87 Z2841 87) 127),Z6587,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4030,(R Z7715 u94 94),(R u79 Z341 79)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z4999 u76 76),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u100 Z2062 100),(R (R Z5857 u107 107) u112 112),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3082,(R Z6819 u68 68),Z3082,Z3082⟩⟩,⟨⟨Z576,(R Z4272 u96 96),Z576,Z576⟩,⟨(R Z1335 u94 94),(R (R Z5179 u107 107) u112 112),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u38 Z2356 38),Z6088,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3271 63),(R Z6986 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4708,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1490,Z5327,Z1490,Z1490⟩,⟨(R u49 Z2595 49),Z6312,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3575,(R Z7177 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3831,Z7577,(R Z166 u36 36)⟩,⟨(R u24 Z989 24),Z4897,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z1918 u102 102),(R Z5607 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 Z2897 118),Z6639,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4068 u76 76),Z7799,(R Z403 u88 88)⟩,⟨Z1236,(R (R Z5053 u76 76) u112 112),Z1236,Z1236⟩,⟨(R Z2135 u107 107),(R Z5960 u68 68),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3154 127),(R Z6866 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4415 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1370,Z5200,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6136,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3357,Z7019,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4747 u76 76) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1511,(R Z5350 u124 124),Z1511,Z1511⟩,⟨Z2647,Z6448,Z2647,Z2647⟩,⟨Z3632,Z7220,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,Z7249,(R u65 Z25 65)⟩,⟨Z901,(R Z4780 u112 112),Z901,Z901⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5413 u112 112) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6508 u94 94),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z261,Z3881,Z7651,Z261⟩,⟨(R u87 Z1063 87),(R Z4925 u76 76),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1978,(R Z5705 u124 124),Z1978,Z1978⟩,⟨Z2961,(R Z6716 u68 68),Z2961,Z2961⟩⟩,⟨⟨Z462,Z4128,Z462,Z462⟩,⟨Z1290,(R Z5086 u124 124),Z1290,Z1290⟩,⟨(R Z2211 u44 44),(R Z6027 u68 68),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3226 u94 94),Z6916,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z696,Z4512,Z696,Z696⟩,⟨Z1402,(R Z5247 u96 96),Z1402,Z1402⟩,⟨(R u113 Z2528 113),Z6200,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,Z7106,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R Z7332 u94 94),(R u1 Z44 1)⟩,⟨(R u87 Z949 87),(R Z4815 u96 96),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R Z1787 u36 36),(R (R Z5536 u96 96) u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6548,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨(R Z297 u102 102),Z3980,(R Z7689 u94 94),(R Z297 u102 102)⟩,⟨(R u118 Z1109 118),(R Z4966 u76 76),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2030,(R (R Z5750 u96 96) u124 124),Z2030,Z2030⟩,⟨Z3018,(R Z6761 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z506 u76 76),(R Z4210 u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1306,(R Z5134 u112 112),Z1306,Z1306⟩,⟨Z2331,Z6063,Z2331,Z2331⟩,⟨(R u127 Z3255 127),Z6972,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4638,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z5299 u107 107) u112 112),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2549 49),(R Z6252 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3525,(R Z7127 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,Z7427,(R u1 Z104 1)⟩,⟨(R u24 Z977 24),(R Z4856 u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u100 (R Z1867 u68 68) 100),Z5585,(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6600,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z353,Z4038,(R Z7729 u94 94),Z353⟩,⟨(R u24 Z1196 24),(R (R (R Z5008 u76 76) u96 96) u112 112),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5863 u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z3096 u44 44),(R Z6825 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z618,Z4302,Z618,Z618⟩,⟨(R Z1339 u94 94),(R Z5183 u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u38 Z2363 38),Z6100,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3292 127),Z6993,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4720 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5335,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2606 49),Z6323,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3595,Z7185,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3848,Z7589,(R u1 Z201 1)⟩,⟨Z1005,(R Z4901 u124 124),Z1005,Z1005⟩,⟨Z1923,(R Z5647 u112 112),Z1923,Z1923⟩,⟨(R u49 Z2917 49),Z6651,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4078 u76 76) u96 96),Z7819,(R u1 Z414 1)⟩,⟨Z1262,Z5059,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5980 u68 68),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3165 127),Z6886,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4426 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1381,Z5205,Z1381,Z1381⟩,⟨(R Z2475 u44 44),Z6144,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3395,Z7040,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z786 79),Z4751,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1515,Z5360,Z1515,Z1515⟩,⟨Z2665,Z6459,Z2665,Z2665⟩,⟨Z3641,Z7228,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,Z7235,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4757 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1520,(R Z5370 u96 96),Z1520,Z1520⟩,⟨(R Z2673 u36 36),Z6479,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R Z7635 u94 94),(R u65 Z221 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4909 u76 76),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u38 Z1931 38),(R (R Z5659 u96 96) u112 112),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2930 49),Z6664,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4100 u76 76) u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1271,Z5068,Z1271,Z1271⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5995 u68 68),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3196,Z6902,Z3196,Z3196⟩⟩,⟨⟨Z677,(R Z4456 u112 112),Z677,Z677⟩,⟨(R Z1390 u95 95),(R Z5224 u96 96),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u49 Z2509 49),Z6160,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,Z7046,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3699,Z7256,(R u65 Z32 65)⟩,⟨Z907,Z4786,Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5509,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6523 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z268,Z3894,Z7660,Z268⟩,⟨(R u24 Z1078 24),(R (R Z4935 u76 76) u124 124),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z1998,(R (R Z5730 u96 96) u124 124),Z1998,Z1998⟩,⟨(R Z2986 u42 42),(R Z6724 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z482 u42 42),Z4160,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1295,(R Z5111 u112 112),Z1295,Z1295⟩,⟨Z2301,Z6036,Z2301,Z2301⟩,⟨(R u63 Z3238 63),Z6933,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z708,(R Z4542 u96 96),Z708,Z708⟩,⟨Z1407,(R Z5260 u96 96),Z1407,Z1407⟩,⟨(R u113 Z2534 113),Z6208,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,Z7111,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R Z7343 u94 94),(R u65 Z69 65)⟩,⟨(R u87 Z961 87),(R Z4827 u96 96),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u100 Z1801 100),(R Z5541 u96 96),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u63 Z2808 63),Z6567,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4004,(R Z7696 u94 94),(R u15 Z315 15)⟩,⟨(R u87 Z1168 87),(R (R Z4977 u76 76) u124 124),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2039,(R Z5828 u112 112),Z2039,Z2039⟩,⟨(R u63 Z3031 63),(R Z6776 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4244,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1318,(R (R Z5142 u96 96) u107 107),Z1318,Z1318⟩,⟨Z2344,Z6072,Z2344,Z2344⟩,⟨Z3264,Z6978,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4680 u107 107) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1452,(R Z5305 u124 124),Z1452,Z1452⟩,⟨(R u113 Z2571 113),Z6268,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3547,Z7145,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3797,(R Z7440 u94 94),(R u65 Z130 65)⟩,⟨(R u24 Z982 24),(R Z4881 u124 124),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u38 Z1879 38),Z5597,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u24 Z2877 24),Z6615,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u24 Z372 24),Z4048,Z7745,(R u24 Z372 24)⟩,⟨(R u24 Z1201 24),(R (R (R Z5043 u76 76) u107 107) u112 112),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2104 u42 42),(R Z5870 u112 112),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3127 63),(R (R Z6836 u68 68) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4380 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1356,(R Z5190 u124 124),Z1356,Z1356⟩,⟨(R u106 Z2381 106),Z6120,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3324,Z7002,Z3324,Z3324⟩⟩,⟨⟨Z758,(R Z4733 u76 76),Z758,Z758⟩,⟨Z1503,Z5340,Z1503,Z1503⟩,⟨(R u113 Z2624 113),Z6412,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3614,Z7195,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R Z7240 u94 94),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4767,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5394,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2685 100),(R Z6495 u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R Z7642 u94 94),(R u65 Z232 65)⟩,⟨(R Z1045 u23 23),(R (R Z4917 u76 76) u112 112),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨(R u38 Z1939 38),Z5682,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2946 113),Z6692,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4112 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1280,Z5072,Z1280,Z1280⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6004 u68 68),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3201 u54 54),Z6907,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z689,(R Z4472 u96 96),Z689,Z689⟩,⟨Z1395,(R Z5231 u112 112),Z1395,Z1395⟩,⟨(R u49 Z2515 49),Z6176,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,Z7056,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,Z7272,(R u1 Z37 1)⟩,⟨Z913,(R Z4793 u107 107),Z913,Z913⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5521 u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u118 Z2788 118),Z6536,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z284,(R Z3930 u96 96),Z7669,Z284⟩,⟨Z1084,(R Z4940 u76 76),Z1084,Z1084⟩,⟨Z2004,(R (R (R Z5741 u96 96) u107 107) u124 124),Z2004,Z2004⟩,⟨(R u106 Z2997 106),(R Z6748 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z491,Z4178,Z491,Z491⟩,⟨Z1299,Z5115,Z1299,Z1299⟩,⟨Z2314,Z6044,Z2314,Z2314⟩,⟨(R u63 Z3247 63),Z6939,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4547 u96 96) u124 124),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1411,(R Z5265 u96 96),Z1411,Z1411⟩,⟨(R u113 Z2538 113),Z6220,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3501,(R Z7118 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3761,(R Z7350 u94 94),Z88⟩,⟨Z970,Z4837,Z970,Z970⟩,⟨(R u100 Z1847 100),(R (R Z5575 u107 107) u124 124),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2834 127),Z6576,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4018,(R Z7709 u94 94),(R u87 (R u79 Z334 79) 87)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R Z4989 u76 76) u124 124),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u38 Z2046 38),(R Z5837 u124 124),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3062 127),(R Z6812 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4257,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1328,(R (R Z5146 u96 96) u124 124),Z1328,Z1328⟩,⟨(R u38 Z2350 38),Z6080,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3268 63),(R Z6983 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4696 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1468,(R Z5309 u112 112),Z1468,Z1468⟩,⟨(R u113 Z2576 113),Z6292,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3561,Z7157,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z158,Z3828,Z7464,Z158⟩,⟨Z986,(R Z4894 u112 112),Z986,Z986⟩,⟨Z1897,(R (R Z5604 u96 96) u112 112),Z1897,Z1897⟩,⟨(R u118 Z2886 118),Z6628,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4058 u76 76),Z7767,(R (R Z400 u68 68) u88 88)⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z5050 u76 76),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨(R u106 Z2115 106),Z5918,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3151 127),(R Z6847 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4408 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1366,Z5195,Z1366,Z1366⟩,⟨Z2401,Z6131,Z2401,Z2401⟩,⟨Z3351,Z7013,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z762 15),(R Z4738 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1508,Z5347,Z1508,Z1508⟩,⟨(R u113 Z2635 113),Z6424,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3618,Z7201,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R Z7245 u94 94),(R u65 Z22 65)⟩,⟨Z887,(R Z4773 u96 96),Z887,Z887⟩,⟨(R u24 Z1621 24),(R Z5408 u112 112),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2700,(R Z6503 u94 94),Z2700,Z2700⟩⟩,⟨⟨Z244,Z3875,Z7646,Z244⟩,⟨(R u87 Z1052 87),(R Z4921 u76 76),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R (R u38 Z1948 38) u54 54),(R Z5702 u112 112),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u113 Z2955 113),Z6708,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,Z4121,Z455,Z455⟩,⟨Z1287,(R Z5082 u107 107),Z1287,Z1287⟩,⟨(R u106 Z2187 106),(R Z6016 u68 68),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u118 Z3214 118),Z6911,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z693,Z4502,Z693,Z693⟩,⟨Z1399,Z5235,Z1399,Z1399⟩,⟨(R u113 Z2525 113),Z6195,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3462,Z7095,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,Z7287,(R u1 Z41 1)⟩,⟨(R Z940 u23 23),(R Z4797 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1783,(R Z5530 u124 124),Z1783,Z1783⟩,⟨(R u118 Z2797 118),Z6543,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z294,Z3970,Z7684,Z294⟩,⟨Z1093,(R Z4949 u76 76),Z1093,Z1093⟩,⟨Z2027,(R (R Z5747 u96 96) u112 112),Z2027,Z2027⟩,⟨Z3009,(R Z6754 u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u106 Z503 106),Z4190,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1303,(R Z5125 u124 124),Z1303,Z1303⟩,⟨Z2326,Z6056,Z2326,Z2326⟩,⟨(R u127 Z3251 127),(R Z6960 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4632,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1422,(R Z5288 u112 112),Z1422,Z1422⟩,⟨(R u49 Z2543 49),Z6236,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3519,(R Z7122 u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,Z7380,(R u1 Z92 1)⟩,⟨Z974,Z4848,Z974,Z974⟩,⟨(R u100 Z1856 100),(R (R Z5582 u112 112) u124 124),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u127 Z2846 127),Z6588,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z4034 u112 112),(R Z7717 u94 94),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u24 Z1193 24),(R (R Z5000 u76 76) u124 124),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u100 Z2063 100),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z3086,(R Z6820 u68 68),Z3086,Z3086⟩⟩,⟨⟨Z579,Z4296,Z579,Z579⟩,⟨(R Z1336 u94 94),(R Z5180 u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u38 Z2357 38),Z6091,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3272 63),(R Z6988 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4710 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1491,Z5328,Z1491,Z1491⟩,⟨(R u49 Z2596 49),Z6316,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3578,Z7178,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3842,(R Z7581 u94 94),(R Z167 u36 36)⟩,⟨Z990,(R Z4898 u112 112),Z990,Z990⟩,⟨(R Z1919 u102 102),(R (R Z5639 u107 107) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 Z2899 118),Z6640,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4072 u76 76),Z7802,(R (R Z404 u68 68) u88 88)⟩,⟨Z1254,(R (R Z5054 u76 76) u124 124),Z1254,Z1254⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5963 u68 68),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3162 127),(R Z6873 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4416 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1371,(R Z5202 u107 107),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6139,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3359,Z7021,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z766 15),(R Z4748 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1512,Z5351,Z1512,Z1512⟩,⟨Z2652,(R Z6452 u94 94),Z2652,Z2652⟩,⟨Z3633,Z7223,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3691,Z7250,(R u65 Z27 65)⟩,⟨Z902,Z4781,Z902,Z902⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5414 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6511 u94 94),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u38 Z262 38),Z3882,Z7652,(R u38 Z262 38)⟩,⟨(R u87 Z1064 87),(R (R Z4926 u76 76) u96 96),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1983,Z5706,Z1983,Z1983⟩,⟨Z2965,(R Z6719 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z470,Z4136,Z470,Z470⟩,⟨Z1291,Z5087,Z1291,Z1291⟩,⟨(R Z2212 u44 44),(R Z6028 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3233 63),Z6920,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z697,(R Z4524 u96 96),Z697,Z697⟩,⟨Z1403,(R Z5252 u107 107),Z1403,Z1403⟩,⟨(R u113 Z2529 113),Z6203,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,(R Z7107 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,Z7333,(R u1 Z45 1)⟩,⟨(R u87 Z950 87),(R Z4822 u112 112),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z1788 u36 36),(R Z5537 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6555,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨(R Z298 u102 102),Z3986,(R Z7690 u94 94),(R Z298 u102 102)⟩,⟨(R u118 Z1112 118),(R Z4967 u76 76),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R u38 Z2032 38),(R Z5751 u96 96),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3019 63),(R Z6767 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z512,(R Z4212 u96 96),Z512,Z512⟩,⟨Z1307,Z5135,Z1307,Z1307⟩,⟨Z2338,Z6064,Z2338,Z2338⟩,⟨(R u127 Z3257 127),Z6973,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4644 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1444 u76 76) u124 124),(R Z5300 u107 107),(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R u49 Z2550 49),Z6255,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3528,Z7129,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R Z7434 u94 94),(R u65 Z126 65)⟩,⟨Z978,(R (R Z4857 u96 96) u124 124),Z978,Z978⟩,⟨Z1871,(R Z5586 u124 124),Z1871,Z1871⟩,⟨(R u127 (R u87 Z2852 87) 127),Z6603,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u24 Z359 24),Z4039,(R Z7731 u94 94),(R u24 Z359 24)⟩,⟨(R u24 Z1197 24),(R (R Z5009 u76 76) u96 96),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2083,(R (R Z5864 u112 112) u124 124),Z2083,Z2083⟩,⟨(R Z3097 u44 44),(R Z6826 u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z619 15),Z4304,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1340 u94 94),Z5186,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2364,Z6103,Z2364,Z2364⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z6994,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4724 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5336 u112 112),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2610 49),Z6336,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3596,(R Z7191 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3849,Z7617,(R u1 Z206 1)⟩,⟨Z1011,(R Z4903 u124 124),Z1011,Z1011⟩,⟨(R u38 Z1925 38),(R (R Z5648 u112 112) u124 124),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2920 49),Z6652,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4079 u76 76) u96 96),Z7827,(R u1 Z415 1)⟩,⟨Z1264,Z5060,Z1264,Z1264⟩,⟨(R u106 Z2168 106),(R Z5984 u68 68),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3166 127),Z6889,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4428 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1382,(R Z5206 u124 124),Z1382,Z1382⟩,⟨(R Z2476 u44 44),Z6147,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3405,Z7041,Z3405,Z3405⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z4752,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1516,(R Z5361 u124 124),Z1516,Z1516⟩,⟨Z2669,Z6460,Z2669,Z2669⟩,⟨Z3642,Z7229,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3661,Z7237,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4764 u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1523,(R (R Z5371 u96 96) u124 124),Z1523,Z1523⟩,⟨(R u100 Z2679 100),Z6480,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R Z7636 u94 94),(R u65 Z225 65)⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R Z4910 u76 76) u96 96),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨(R u38 Z1933 38),(R Z5660 u96 96),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2932 49),Z6671,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4104 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1273,(R Z5069 u112 112),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5996 u68 68),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z3198 u54 54),Z6904,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z678,Z4458,Z678,Z678⟩,⟨(R Z1392 u95 95),Z5227,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2510 49),Z6167,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3432,Z7049,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3701,Z7265,(R u65 Z34 65)⟩,⟨Z908,Z4787,Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5510 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6531 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z275,Z3902,Z7663,Z275⟩,⟨(R u24 Z1079 24),(R Z4936 u76 76),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1999,(R Z5731 u96 96),Z1999,Z1999⟩,⟨(R Z2989 u42 42),(R Z6727 u68 68),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4168 u107 107),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1296,Z5112,Z1296,Z1296⟩,⟨Z2302,Z6039,Z2302,Z2302⟩,⟨(R u63 Z3239 63),Z6934,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z710,(R Z4544 u96 96),Z710,Z710⟩,⟨Z1408,(R (R Z5262 u96 96) u107 107),Z1408,Z1408⟩,⟨(R u113 Z2535 113),Z6211,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,Z7114,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R Z7344 u94 94),(R u65 Z70 65)⟩,⟨(R u87 Z962 87),(R Z4834 u112 112),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R Z1817 u107 107),(R Z5562 u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2811 63),Z6568,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4006 u96 96),(R Z7704 u94 94),(R u15 Z318 15)⟩,⟨(R u87 Z1171 87),(R Z4979 u76 76),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2040,(R Z5832 u112 112),Z2040,Z2040⟩,⟨(R u63 Z3036 63),(R (R Z6782 u68 68) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4246 u124 124),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1322,(R Z5143 u96 96),Z1322,Z1322⟩,⟨Z2345,Z6075,Z2345,Z2345⟩,⟨(R u63 Z3265 63),Z6979,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4684 u107 107),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1454,Z5306,Z1454,Z1454⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6272,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3551,Z7148,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3799,(R Z7441 u94 94),(R Z139 u68 68)⟩,⟨(R u24 Z983 24),(R (R Z4890 u107 107) u112 112),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1885,(R Z5600 u96 96),Z1885,Z1885⟩,⟨(R u24 Z2878 24),Z6616,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z375,(R Z4052 u76 76),Z7750,Z375⟩,⟨(R u24 Z1202 24),(R (R Z5047 u76 76) u112 112),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2105 u42 42),(R (R Z5871 u112 112) u124 124),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3128 63),(R Z6840 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z631 15),Z4392,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1362,Z5191,Z1362,Z1362⟩,⟨Z2384,Z6124,Z2384,Z2384⟩,⟨Z3325,Z7005,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),(R Z4734 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1504,(R Z5341 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2632 113),Z6416,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3615,Z7196,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R Z7241 u94 94),(R u65 Z19 65)⟩,⟨Z864,Z4768,Z864,Z864⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5404 u107 107) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2689 100),(R Z6496 u94 94),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,Z7643,(R u65 Z233 65)⟩,⟨(R Z1046 u23 23),(R Z4918 u76 76),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u38 Z1942 38),(R Z5683 u112 112),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2947 113),Z6699,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4114 u76 76) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1282,Z5074,Z1282,Z1282⟩,⟨(R u106 Z2179 106),(R Z6007 u68 68),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3203 u54 54),Z6908,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z690,(R Z4492 u107 107),Z690,Z690⟩,⟨Z1396,Z5232,Z1396,Z1396⟩,⟨(R u49 Z2516 49),Z6184,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3456,(R Z7071 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,Z7274,(R u1 Z38 1)⟩,⟨Z914,Z4794,Z914,Z914⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z5526 u107 107),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u118 Z2790 118),Z6537,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z285,(R Z3950 u107 107),Z7670,Z285⟩,⟨(R u24 Z1087 24),(R (R Z4941 u76 76) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2016,(R (R Z5743 u96 96) u112 112),Z2016,Z2016⟩,⟨Z2998,(R Z6749 u68 68),Z2998,Z2998⟩⟩,⟨⟨(R u106 Z492 106),Z4180,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1300,(R Z5116 u96 96),Z1300,Z1300⟩,⟨Z2316,Z6051,Z2316,Z2316⟩,⟨(R u127 Z3248 127),Z6942,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z719,(R (R Z4548 u96 96) u124 124),Z719,Z719⟩,⟨Z1412,(R (R Z5266 u96 96) u124 124),Z1412,Z1412⟩,⟨(R u113 Z2539 113),Z6224,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3505,(R Z7119 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,Z7354,(R u1 Z89 1)⟩,⟨(R u24 Z971 24),(R Z4838 u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5577 u112 112),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u127 Z2837 127),Z6579,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4020,(R Z7711 u94 94),(R u79 Z335 79)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R Z4991 u76 76) u96 96),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2050,(R (R Z5853 u107 107) u112 112),Z2050,Z2050⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6817 u68 68),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4259,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1329,(R Z5147 u96 96),Z1329,Z1329⟩,⟨Z2351,Z6085,Z2351,Z2351⟩,⟨(R u63 Z3269 63),(R Z6984 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4698,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1470,(R Z5310 u124 124),Z1470,Z1470⟩,⟨(R u113 Z2577 113),(R Z6308 u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3572,Z7159,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3829,(R Z7567 u94 94),(R Z164 u36 36)⟩,⟨(R u24 Z987 24),Z4895,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1911,(R Z5605 u96 96),Z1911,Z1911⟩,⟨(R u118 Z2888 118),Z6631,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R Z401 u68 68),(R Z4059 u76 76),Z7772,(R Z401 u68 68)⟩,⟨(R u24 (R Z1207 u23 23) 24),(R (R Z5051 u76 76) u112 112),(R u24 (R Z1207 u23 23) 24),(R u24 (R Z1207 u23 23) 24)⟩,⟨(R u106 Z2116 106),(R Z5955 u68 68),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3152 127),(R Z6859 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4413 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1367,Z5196,Z1367,Z1367⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6132,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3352,Z7016,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z763 15),(R Z4739 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1509,(R Z5348 u112 112),Z1509,Z1509⟩,⟨(R u113 Z2636 113),Z6436,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3619,Z7215,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R Z7247 u94 94),(R u65 Z23 65)⟩,⟨Z888,Z4776,Z888,Z888⟩,⟨Z1629,Z5409,Z1629,Z1629⟩,⟨(R u49 Z2719 49),(R Z6504 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z3878,Z7648,Z247⟩,⟨(R u87 Z1053 87),(R Z4923 u76 76),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R (R u38 Z1950 38) u54 54),(R (R Z5703 u112 112) u124 124),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u113 Z2956 113),(R Z6713 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,Z4123,Z459,Z459⟩,⟨Z1288,(R Z5084 u112 112),Z1288,Z1288⟩,⟨Z2203,(R Z6019 u68 68),Z2203,Z2203⟩,⟨(R u118 Z3217 118),Z6913,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z694,Z4504,Z694,Z694⟩,⟨Z1400,(R Z5236 u96 96),Z1400,Z1400⟩,⟨(R u113 Z2526 113),Z6196,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3463,(R Z7096 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,Z7289,(R u1 Z42 1)⟩,⟨Z941,Z4798,Z941,Z941⟩,⟨Z1784,Z5531,Z1784,Z1784⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6544,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R Z295 u102 102),(R Z3976 u76 76),Z7686,(R Z295 u102 102)⟩,⟨(R Z1101 u54 54),(R (R Z4950 u76 76) u124 124),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2028,(R (R (R Z5748 u96 96) u112 112) u124 124),Z2028,Z2028⟩,⟨(R u106 Z3010 106),(R Z6757 u68 68),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z504 106),Z4192,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1304,Z5126,Z1304,Z1304⟩,⟨Z2329,(R Z6059 u94 94),Z2329,Z2329⟩,⟨(R u127 Z3253 127),Z6964,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4634 u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1441 u76 76) u96 96),Z5289,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u49 Z2544 49),Z6244,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3521,(R Z7124 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,Z7392,(R u1 Z100 1)⟩,⟨(R u24 Z975 24),(R (R Z4853 u96 96) u107 107),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5583 u112 112),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6591,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4036 u112 112),(R Z7720 u94 94),(R u79 Z344 79)⟩,⟨(R u24 Z1194 24),(R Z5001 u76 76),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2066,(R (R Z5859 u107 107) u112 112),Z2066,Z2066⟩,⟨(R Z3094 u44 44),(R Z6821 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4298 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1337 u94 94),(R (R Z5181 u107 107) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2358,Z6092,Z2358,Z2358⟩,⟨(R u63 Z3273 63),(R Z6989 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4712 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5329 u96 96),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2597 49),Z6319,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3579,Z7181,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z194,Z3843,(R Z7584 u94 94),Z194⟩,⟨Z998,(R (R Z4899 u112 112) u124 124),Z998,Z998⟩,⟨(R Z1920 u102 102),(R Z5640 u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2910 u88 88),Z6643,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z406,(R Z4076 u76 76),Z7804,Z406⟩,⟨Z1259,(R (R Z5056 u76 76) u124 124),Z1259,Z1259⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5964 u68 68),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3163 127),(R Z6878 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4420,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1375,Z5203,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6140,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,Z7031,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4749 u76 76) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1513,Z5358,Z1513,Z1513⟩,⟨Z2656,Z6455,Z2656,Z2656⟩,⟨Z3637,Z7226,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3694,Z7251,(R u65 Z28 65)⟩,⟨Z903,(R Z4782 u124 124),Z903,Z903⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5415 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6512 u94 94),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u38 Z263 38),Z3883,Z7653,(R u38 Z263 38)⟩,⟨Z1074,(R (R Z4931 u76 76) u107 107),Z1074,Z1074⟩,⟨Z1984,(R Z5707 u124 124),Z1984,Z1984⟩,⟨Z2966,(R (R Z6720 u68 68) u94 94),Z2966,Z2966⟩⟩,⟨⟨Z471,Z4140,Z471,Z471⟩,⟨Z1292,Z5103,Z1292,Z1292⟩,⟨(R Z2214 u44 44),Z6031,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3234 63),(R Z6921 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,(R Z4536 u96 96),Z702,Z702⟩,⟨Z1404,(R Z5254 u112 112),Z1404,Z1404⟩,⟨(R u113 Z2530 113),Z6204,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,Z7108,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,Z7334,(R u65 Z66 65)⟩,⟨Z951,Z4823,Z951,Z951⟩,⟨(R Z1789 u36 36),(R (R Z5538 u96 96) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6556,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R Z299 u102 102),Z3996,(R Z7691 u94 94),(R Z299 u102 102)⟩,⟨(R u118 Z1121 118),(R (R Z4968 u76 76) u96 96),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u38 Z2033 38),(R (R Z5752 u96 96) u124 124),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z3023 63),(R (R Z6768 u68 68) u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4232 u107 107),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1308,(R Z5136 u124 124),Z1308,Z1308⟩,⟨Z2339,Z6067,Z2339,Z2339⟩,⟨(R u127 Z3258 127),Z6974,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4648,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z5301 u107 107) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2551 49),Z6256,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3530,Z7130,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R Z7435 u94 94),(R u65 Z127 65)⟩,⟨Z979,(R Z4858 u96 96),Z979,Z979⟩,⟨(R u38 Z1873 38),(R Z5587 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2859,Z6604,Z2859,Z2859⟩⟩,⟨⟨(R u24 Z365 24),(R Z4042 u124 124),Z7733,(R u24 Z365 24)⟩,⟨(R u24 Z1198 24),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2095,(R Z5865 u112 112),Z2095,Z2095⟩,⟨Z3124,(R (R Z6829 u68 68) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z620 15),(R Z4306 u124 124),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1341,(R Z5187 u112 112),Z1341,Z1341⟩,⟨(R u38 Z2368 38),Z6104,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3317,Z6997,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),Z4726,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1499 u95 95),Z5337,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2621 113),Z6347,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3603,Z7192,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3854,Z7629,(R u1 Z207 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4904 u76 76),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u38 Z1926 38),(R Z5649 u112 112),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2921 49),Z6659,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4080 u76 76) u96 96),Z7829,(R u1 Z426 1)⟩,⟨Z1265,Z5061,Z1265,Z1265⟩,⟨(R u106 Z2169 106),(R (R Z5988 u68 68) u94 94),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3175,(R Z6890 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z660 79),Z4440,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1387,Z5207,Z1387,Z1387⟩,⟨(R Z2477 u44 44),Z6148,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3412,(R Z7042 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4754,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1517,(R Z5365 u96 96),Z1517,Z1517⟩,⟨(R Z2670 u36 36),Z6464,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3644,Z7230,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33541 ok33541)
