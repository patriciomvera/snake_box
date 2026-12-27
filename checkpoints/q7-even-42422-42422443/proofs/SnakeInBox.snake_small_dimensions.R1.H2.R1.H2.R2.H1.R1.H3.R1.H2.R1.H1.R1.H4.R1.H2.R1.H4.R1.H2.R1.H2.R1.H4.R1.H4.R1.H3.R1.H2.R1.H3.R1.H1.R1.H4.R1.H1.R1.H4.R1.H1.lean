import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s32479 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 14093746258) (lf 57349)) (node (lf 1035927981061849222) (lf 918820091528314908) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033618231379) (lf 1044909887320743944) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 1099005860212703244) (lf 7852679251) (lf 7852679251))) (node (node (lf 1138699) (lf 3506545) (lf 1138699) (lf 1138699)) (node (lf 31339772796967) (lf 109964048269376) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 122607894986794) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528070710259515496) (lf 891803990382395428) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182836931262867980292) (lf 13691543628) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564735) (lf 8855274923874838855732) (lf 1564735) (lf 1564735)) (node (lf 1585337444088922144) (lf 74769206706184) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105591) (lf 107763280150566) (lf 2105591) (lf 2105591))) (node (node (lf 14832378013) (lf 100065222246416) (lf 14832378013) (lf 14832378013)) (node (lf 57729259986953) (lf 9150548936441364922432) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 8117513223126915891208) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326229) (lf 107764488110136) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3277139) (lf 1335435) (lf 1335435)) (node (lf 1071961176664227982) (lf 9298167905236374257692) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056095482002) (lf 115461539381260) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867123) (lf 9002758786880050085908) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887797112474236461060) (lf 3416479) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 9076653868811560468630) (lf 131954818023496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294605) (lf 12819300408) (lf 51133398294605) (lf 51133398294605)) (node (lf 17249018089) (lf 909824986230177828) (lf 17249018089) (lf 17249018089))) (node (node (lf 1499287) (lf 918833290969448500) (lf 1499287) (lf 1499287)) (node (lf 1581217) (lf 9298059832039456702516) (lf 1581217) (lf 1581217)) (node (lf 1876131) (lf 7748299118475156291592) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 1098976173398310954) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269911) (lf 7896017190651223769104) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 1135017065582329928) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 2818867212) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 12348915768) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3293533) (lf 13221666949) (lf 13221666949)) (node (lf 133602810945683) (lf 109963242962996) (lf 133602810945683) (lf 133602810945683)) (node (lf 12618104422856248672278) (lf 1004418175557320724) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028083) (lf 101165002326036) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7600842263877932630150) (lf 819744752043212816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953526453) (lf 14630469716) (lf 12953526453) (lf 12953526453)) (node (lf 105181121531399715726983244) (lf 1004418178778546244) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980598971) (lf 945863679390810148) (lf 16980598971) (lf 16980598971))) (node (node (lf 1515681) (lf 1008911880586788928) (lf 1515681) (lf 1515681)) (node (lf 125907840344261) (lf 8855301946572114755638) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 882780298319052808) (lf 7315693605) (lf 7315693605)) (node (lf 17248952545) (lf 16375513130) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319069) (lf 100066027552796) (lf 1319069) (lf 1319069)) (node (lf 8634004080183119200394) (lf 8855446073854818779212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788193594314408012) (lf 828760191729549324) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3391797) (lf 909834884116725828) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864341) (lf 119858981978166) (lf 64325255864341) (lf 64325255864341)) (node (lf 2040023) (lf 115461539381284) (lf 2040023) (lf 2040023)) (node (lf 7986798647) (lf 111060607123476) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 927831143905607708) (lf 10134659219) (lf 10134659219)) (node (lf 12953542813) (lf 138554572243056) (lf 12953542813) (lf 12953542813)) (node (lf 1135028616763637916) (lf 14765514844) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 16980599029) (lf 884772) (lf 16980599029) (lf 16980599029))) (node (node (lf 12550627467) (lf 119857706909780) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 918836584202731578) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 9002839845076273135624) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 8560181060790966075442) (lf 3326217) (lf 3326217))) (node (node (lf 1315106070263537698) (lf 8264952078723155656732) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 13758972100) (lf 9298276029010826690656) (lf 13758972100) (lf 13758972100)) (node (lf 16040911055) (lf 13288128524) (lf 16040911055) (lf 16040911055)) (node (lf 3375425) (lf 115462009143366) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 90119) (lf 3244363) (lf 134155183489116) (lf 90119)) (node (lf 10994736881380318601250) (lf 9150503880653881835548) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 50033618214931) (lf 122606686879756) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 891794094777729044) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033517067) (lf 3342709) (lf 5033517067) (lf 5033517067)) (node (lf 65424633258023) (lf 117660629778496) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 1826858) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259417144) (lf 97859890659364) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 83418980840616371454885892) (lf 1335380) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516143) (lf 7896071253637961613364) (lf 516143) (lf 516143)) (node (lf 843877) (lf 9126903816) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 9002902911963730853926) (lf 2056439) (lf 2056439))) (node (node (lf 270359) (lf 112159850332176) (lf 270359) (lf 270359)) (node (lf 128106595147973) (lf 9298167925027583557696) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803303) (lf 9003056017858387312648) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 882806689282687032) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 1581201) (lf 102266258800686) (lf 1581201) (lf 1581201)) (node (lf 64327135158341) (lf 134155384815628) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 945837291111530516) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301739535) (lf 3383707) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023607) (lf 13690896460) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398229021) (lf 1004418177973239864) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445854497302812360888) (lf 97863783039012) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429905047) (lf 1080962877555081268) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 8043699249423435006004) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 9002677715489687502856) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 891820483057057834) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237135) (lf 7527136352371890192400) (lf 1237135) (lf 1237135)) (node (lf 99740291179273090748661770) (lf 9298276015816687157320) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 108856349065228) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 9002956965054864048184) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1543577607) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 117659824472116) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134423) (lf 122606686879780) (lf 14430134423) (lf 14430134423)) (node (lf 136905641205941) (lf 9002839851673342902292) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1224988445433233416) (lf 927831143100301328) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1531963) (lf 16912449620) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 13288333382) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 1098986069003108388) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378259) (lf 109956800512035) (lf 1946378259) (lf 1946378259)) (node (lf 1026932878649893058) (lf 8265060179407863906358) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443580645) (lf 6789203534629336137736) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 8117396152626348228658) (lf 3162371) (lf 3162371))) (node (node (lf 1581217) (lf 112160655638556) (lf 1581217) (lf 1581217)) (node (lf 51132458688581) (lf 8265105228598277226574) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211051) (lf 891813885987192844) (lf 7584211051) (lf 7584211051)) (node (lf 3522871) (lf 13154222148) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133315338247) (lf 3178861) (lf 40133315338247) (lf 40133315338247)) (node (lf 11363716797751741415444) (lf 138550679928886) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2040009) (lf 14966161444) (lf 2040009) (lf 2040009)) (node (lf 16712130775) (lf 9932996628) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 12013723795) (lf 12013723795)) (node (lf 16980074677) (lf 810743596075876398) (lf 16980074677) (lf 16980074677)) (node (lf 778331) (lf 15570108511) (lf 778331) (lf 778331)) (node (lf 17249050845) (lf 1098993765584617508) (lf 17249050845) (lf 17249050845))) (node (node (lf 1286173) (lf 1117012562409111619) (lf 1286173) (lf 1286173)) (node (lf 127008023060679) (lf 9150485886046581620800) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 8117450172732132589576) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 9002920932959310135346) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 7379562406379015110684) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 122608834625599) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 111057922768908) (lf 1974385) (lf 1974385)) (node (lf 3506497) (lf 134153707094086) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 8560280157574954451026) (lf 1106053)) (node (lf 25841409253391) (lf 981870486714220572) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438002440724053245970) (lf 122607894986764) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 81371108507668) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559947) (lf 3424633) (lf 15944059559947) (lf 15944059559947)) (node (lf 135802102669491) (lf 136352327729216) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 1004411580500721714) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130793) (lf 344100) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537312389) (lf 15033172035) (lf 10537312389) (lf 10537312389)) (node (lf 1564847) (lf 9298023803242437673012) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 6124985639985762959368) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 127554489745446) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 123154966773776) (lf 188431) (lf 188431)) (node (lf 128106595147913) (lf 7896125307828606435400) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 882786895388639244) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490079) (lf 8117459206319666413624) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 113261375242286) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 1004400583371014164) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528305913909) (lf 7305712375291212873748) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956871) (lf 3539327) (lf 9731956871) (lf 9731956871)) (node (lf 11511308769138242404404) (lf 136353133035596) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 53332555767837) (lf 1098983324787834936) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615707) (lf 945857082320945188) (lf 8389615707) (lf 8389615707))) (node (node (lf 1515671) (lf 918836589504331834) (lf 1515671) (lf 1515671)) (node (lf 1663171) (lf 8265069185507607035956) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 891787497707962376) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657838145) (lf 13288128554) (lf 8657838145) (lf 8657838145))) (node (node (lf 8191210140627507527822) (lf 900799095949033488) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129206509478091) (lf 981896874993287244) (lf 129206509478091) (lf 129206509478091)) (node (lf 137454927306954) (lf 120952453365772) (lf 137454927306954) (lf 137454927306954)) (node (lf 3359023) (lf 1098979471933669432) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 31339638579237) (lf 136351522422836) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211661586583) (lf 122607894986788) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117027414004498612) (lf 8117450179329202356244) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9731956873) (lf 1080953530431176720) (lf 9731956873) (lf 9731956873)) (node (lf 11585104751532957843482) (lf 138552827412566) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 139103322218701) (lf 13557555274) (lf 139103322218701) (lf 139103322218701)) (node (lf 68727732084845) (lf 1044943972181000228) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959644179) (lf 112161125466188) (lf 3959644179) (lf 3959644179)) (node (lf 1026932878448541828) (lf 8855446061760190873654) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449944167) (lf 8117369107938839773192) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 7305793456577180106802) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 119857237147676) (lf 1335331) (lf 1335331)) (node (lf 51132458688525) (lf 1117012562409111636) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449927727) (lf 891820483057057804) (lf 7449927727) (lf 7449927727)) (node (lf 3326265) (lf 9002956971651933814852) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1188989884648439812) (lf 3309933) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12148170901) (lf 113262180548666) (lf 12148170901) (lf 12148170901)) (node (lf 51133398278171) (lf 1004410480183771174) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577781975) (lf 9002956945263654748180) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 12080144436) (lf 14161436819) (lf 14161436819)) (node (lf 12953493661) (lf 9150449847353957941294) (lf 12953493661) (lf 12953493661)) (node (lf 1827035) (lf 884831) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 127550597431332) (lf 1056887) (lf 1056887))) (node (node (lf 10478164982626875818004) (lf 1135039058432458864) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8486466157489772093634) (lf 9298077853035035983936) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9076870068535266164902) (lf 891787500258377736) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440913) (lf 11946262578) (lf 3440913) (lf 3440913))) (node (node (lf 10846928735012479320070) (lf 9150449837458353291292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 131405532717255) (lf 1004393985495842824) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723052) (lf 15570108428) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3195205) (lf 115462277578826) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 9003056064037875679324) (lf 1138823)) (node (lf 11745419407) (lf 8265105201110486532124) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970954113218) (lf 111063492804620) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315699) (lf 91269397528596) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7010591510958326464662) (lf 13422461000) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817045) (lf 1099000916571226162) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018101) (lf 134148203560996) (lf 17249018101) (lf 17249018101))) (node (node (lf 1237015) (lf 16644333688) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705568800) (lf 7896107282434980642868) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892581) (lf 7231790284410349322248) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 9003056034351061729318) (lf 1958079) (lf 1958079))) (node (node (lf 1319063) (lf 7084360451406527102992) (lf 1319063) (lf 1319063)) (node (lf 15638012041) (lf 9298077857433082495048) (lf 15638012041) (lf 15638012041)) (node (lf 1080992019110461640) (lf 1044916484389896204) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227941) (lf 9002920936257845018680) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 4630683653) (lf 4630683653)) (node (lf 92487031301390908245950482) (lf 138550143057966) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544200348022960848916) (lf 1004413777510744084) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 112434676557187077582258228) (lf 801722104780570644) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13892706443) (lf 113260637044803) (lf 13892706443) (lf 13892706443)) (node (lf 136901614297269) (lf 131955220676686) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718556749) (lf 13153894463) (lf 68725718556749) (lf 68725718556749)) (node (lf 8255135803) (lf 1098979471933243428) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220745) (lf 918841539252813888) (lf 1220745) (lf 1220745)) (node (lf 97926090784102505085681668) (lf 837769591886659638) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 1044909887320260616) (lf 7047258181) (lf 7047258181)) (node (lf 17249050817) (lf 14093533226) (lf 17249050817) (lf 17249050817))) (node (node (lf 6509830173) (lf 963849490866536464) (lf 6509830173) (lf 6509830173)) (node (lf 129206375243915) (lf 1135019264605585484) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727060930637) (lf 1098969576328445964) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162419) (lf 891820485607211076) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355786375) (lf 3260771) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 109963377180726) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711950551) (lf 516132) (lf 16711950551) (lf 16711950551)) (node (lf 8121147479) (lf 108861583835156) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 10469531676) (lf 1812111379) (lf 1812111379)) (node (lf 138001260109979) (lf 131956428636256) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520908) (lf 1004423676739420234) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 14020102025499227619420) (lf 111057922768932) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12550643867) (lf 981897979403911246) (lf 12550643867) (lf 12550643867)) (node (lf 47834057990151) (lf 8265006138411358617658) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986798663) (lf 7305739390291907379208) (lf 7986798663) (lf 7986798663)) (node (lf 3178761) (lf 9002893911361545863218) (lf 3178761) (lf 3178761))) (node (node (lf 417827) (lf 138548935098396) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 9298276023513268551766) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194319) (lf 990899676335603724) (lf 16175194319) (lf 16175194319)) (node (lf 3473723) (lf 1044942872938086468) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9731907717) (lf 3408241) (lf 9731907717) (lf 9731907717)) (node (lf 16443187381) (lf 123157785346106) (lf 16443187381) (lf 16443187381)) (node (lf 104576584825608357357961242) (lf 14966636582) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 9003056024455457079316) (lf 2039929) (lf 2039929))) (node (node (lf 46731190509587) (lf 12886237248) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482909) (lf 819754093865517108) (lf 1482909) (lf 1482909)) (node (lf 1585337444088922204) (lf 16376389748) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 974959) (lf 97867675353126) (lf 974959) (lf 974959))) (node (node (lf 10537361557) (lf 8264843985735028801552) (lf 10537361557) (lf 10537361557)) (node (lf 8486466157489704943750) (lf 1008911876090396736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755017) (lf 120955406614536) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178773) (lf 990889781804892210) (lf 3178773) (lf 3178773))) (node (node (lf 100617059360903) (lf 900805693018800156) (lf 100617059360903) (lf 100617059360903)) (node (lf 999912930287337614) (lf 1004411577682149384) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17248952553) (lf 1044956066809085964) (lf 17248952553) (lf 17248952553)) (node (lf 3342661) (lf 134153975529546) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 134154512400466) (lf 90117)) (node (lf 8486322024707295297670) (lf 7896125283639350624284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 63227757764691) (lf 1099000913752653832) (lf 63227757764691) (lf 63227757764691)) (node (lf 7852679219) (lf 81366679322644) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885787659) (lf 3539313) (lf 2885787659) (lf 2885787659)) (node (lf 31339772796951) (lf 112163071557696) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003542139083) (lf 122608700391466) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445950943288) (lf 11140382756) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182981046450943836164) (lf 13690830915) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 532543) (lf 7379562419573154644020) (lf 532543) (lf 532543)) (node (lf 17248821469) (lf 828737101985054728) (lf 17248821469) (lf 17248821469)) (node (lf 2105583) (lf 7748515307749944885286) (lf 2105583) (lf 2105583))) (node (node (lf 14832345237) (lf 102264245534736) (lf 14832345237) (lf 14832345237)) (node (lf 57729259970569) (lf 8265123235300205346880) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 9002956938666584981512) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375389) (lf 7748515317645549535288) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3293523) (lf 1335443) (lf 1335443)) (node (lf 1581231) (lf 9298275991627431346204) (lf 1581231) (lf 1581231)) (node (lf 51132995625029) (lf 122609640030220) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306159701) (lf 801722100888190996) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 136352864600136) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 12348809272) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956185273) (lf 11945787428) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1761431) (lf 927840490224205876) (lf 1761431) (lf 1761431)) (node (lf 2105537) (lf 7600977391653600460852) (lf 2105537) (lf 2105537)) (node (lf 1925351) (lf 8117233999950018412552) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 882806686598234154) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269903) (lf 8043591143241168617488) (lf 1269903) (lf 1269903)) (node (lf 50033081278475) (lf 8265123239698251857992) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449976939) (lf 97859890610188) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 134152767569976) (lf 3211559) (lf 3211559)))) (node (node (node (lf 107762072748165) (lf 3342685) (lf 107762072748165) (lf 107762072748165)) (node (lf 102816619585683) (lf 112162266251316) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248573974) (lf 1004423673115541524) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641320629) (lf 7748461254658811691028) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187857) (lf 837759150552727568) (lf 1187857) (lf 1187857)) (node (lf 16711622837) (lf 15033172052) (lf 16711622837) (lf 16711622837)) (node (lf 105180088500219139439820828) (lf 1044942878508122180) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16846315739) (lf 990899676335603748) (lf 16846315739) (lf 16846315739))) (node (node (lf 1515657) (lf 1080969474624847936) (lf 1515657) (lf 1515657)) (node (lf 112713432342661) (lf 9150449851752004452406) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 891787497708011528) (lf 7852564549) (lf 7852564549)) (node (lf 17248952513) (lf 1099005860212703274) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805813393) (lf 102265050841116) (lf 10805813393) (lf 10805813393)) (node (lf 8634058123378647646346) (lf 9150593979034708475980) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429788191944845590604) (lf 11945787404) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3424565) (lf 115461874925636) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 123157516910646) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711950537) (lf 122609640030244) (lf 16711950537) (lf 16711950537)) (node (lf 7986667575) (lf 115458653700116) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 981874339434151964) (lf 10403094675) (lf 10403094675)) (node (lf 16980123835) (lf 138555109113976) (lf 16980123835) (lf 16980123835)) (node (lf 1135030266232406172) (lf 14764728412) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 16980599005) (lf 16375513124) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698111115) (lf 131952334995540) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 7527172407557188288576) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 7305793433487435923464) (lf 15638257863) (lf 15638257863)) (node (lf 3178765) (lf 9002902918560800620594) (lf 3178765) (lf 3178765))) (node (node (lf 1315106069256880132) (lf 8855247889082935050268) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14765629642) (lf 9298276037806919712880) (lf 14765629642) (lf 14765629642)) (node (lf 16040911023) (lf 1044943972181000204) (lf 16040911023) (lf 16040911023)) (node (lf 3408193) (lf 120959567364166) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3260747) (lf 15570141288) (lf 155655)) (node (lf 10994736874783047434250) (lf 9298077833243826683932) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63227757748243) (lf 12818137100) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577896691) (lf 9932406804) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 65424633159703) (lf 119859653066816) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407855771) (lf 134155384815658) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872528070710125199416) (lf 101158828195876) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10182981059645553156100) (lf 14362632278) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1581247) (lf 8043645206227906461748) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 1044909887320064008) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 111061815083046) (lf 2056431) (lf 2056431))) (node (node (lf 270351) (lf 113259361976336) (lf 270351) (lf 270351)) (node (lf 110514274869385) (lf 9298239982621621616704) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 81366276538380) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522845) (lf 9002893914660080746552) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3490133) (lf 1409359877) (lf 1409359877)) (node (lf 1974465) (lf 105564793733166) (lf 1974465) (lf 1974465)) (node (lf 46734814781461) (lf 105013292859412) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867061) (lf 1098959680723828756) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154239495) (lf 3408255) (lf 3154239495) (lf 3154239495)) (node (lf 66524816023605) (lf 117661435084876) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605853) (lf 1044940129259290680) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 882806686598234148) (lf 2056315) (lf 2056315))) (node (node (lf 10134659209) (lf 1080962874132160564) (lf 10134659209) (lf 10134659209)) (node (lf 680003) (lf 8265060178308352278580) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 801715503818375176) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 13153894442) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564823) (lf 864770298930003984) (lf 1564823) (lf 1564823)) (node (lf 99740291233316286277107722) (lf 927853679062138956) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 111055640756236) (lf 7181262891) (lf 7181262891)) (node (lf 3195179) (lf 9003002001051137835064) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 8929061900174174208146) (lf 119858847760436) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16577650887) (lf 14965620772) (lf 16577650887) (lf 16577650887)) (node (lf 1135043461982863588) (lf 7305793440084505690132) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224996691971784716) (lf 89619862028304) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 32439015923739) (lf 123159664394326) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890977949) (lf 14966898758) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846119099) (lf 909835981346619428) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946378251) (lf 1080973872671359048) (lf 1946378251) (lf 1946378251)) (node (lf 918844288368394372) (lf 9150503894947532996662) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241477) (lf 7231925392399170682888) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 8560118010396182773810) (lf 3187075) (lf 3187075))) (node (node (lf 1843361) (lf 113260167282716) (lf 1843361) (lf 1843361)) (node (lf 59928551710789) (lf 8265123242996786741326) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211047) (lf 12348489740) (lf 7584211047) (lf 7584211047)) (node (lf 3178809) (lf 134153572876356) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1188959098322862084) (lf 3195245) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416622771) (lf 105565599039546) (lf 12416622771) (lf 12416622771)) (node (lf 136354475983048) (lf 134155384815652) (lf 136354475983048) (lf 136354475983048)) (node (lf 16712130743) (lf 134150351650836) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 11678277678) (lf 14161207443) (lf 14161207443)) (node (lf 1532061) (lf 8264952088618760306734) (lf 1532061) (lf 1532061)) (node (lf 778327) (lf 15571083368) (lf 778327) (lf 778327)) (node (lf 16980549853) (lf 1044956066809085988) (lf 16980549853) (lf 16980549853))) (node (node (lf 15944730714125) (lf 1135026963804553306) (lf 15944730714125) (lf 15944730714125)) (node (lf 118210990497927) (lf 918839882737614912) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 882780301003620360) (lf 16577781959) (lf 16577781959)) (node (lf 3326221) (lf 115460666966066) (lf 3326221) (lf 3326221))) (node (node (lf 30239724199943) (lf 864776895999770652) (lf 30239724199943) (lf 30239724199943)) (node (lf 12322848423038629232654) (lf 105012487356424) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129856946281) (lf 1098989367538040844) (lf 62129856946281) (lf 62129856946281)) (node (lf 3522881) (lf 9003002008747719229510) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 9003002015344788996178) (lf 1138821)) (node (lf 61026049810471) (lf 1008892084881096732) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020455122562727954) (lf 107764957872140) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 1098959680723779604) (lf 16577880275) (lf 16577880275))) (node (node (lf 42332338626571) (lf 3449251) (lf 42332338626571) (lf 42332338626571)) (node (lf 135802102669479) (lf 138551351017536) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 11946156082) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775456441) (lf 115454224187428) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12147990677) (lf 16107044899) (lf 12147990677) (lf 12147990677)) (node (lf 1581121) (lf 7527172400960118521908) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 666607514460258312) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 11140956198) (lf 2023647) (lf 2023647))) (node (node (lf 778263) (lf 131951059927056) (lf 778263) (lf 778263)) (node (lf 15638012101) (lf 8043699260418551283784) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899593) (lf 9932275724) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522847) (lf 8560181064089500958776) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 32439284441139) (lf 11677630510) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045589) (lf 860288693830090772) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329300533) (lf 97866467393556) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11745239183) (lf 1335363) (lf 11745239183) (lf 11745239183)) (node (lf 1405189058262908980) (lf 138552156323916) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 68725987057741) (lf 1099000916973879352) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615675) (lf 990893079265738788) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805747849) (lf 927843788759089210) (lf 10805747849) (lf 10805747849)) (node (lf 1728707) (lf 1008905279020630068) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 9127100424) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 1044943972181000234) (lf 17249050873) (lf 17249050873))) (node (node (lf 1318945) (lf 9150485859658302554128) (lf 1318945) (lf 1318945)) (node (lf 113813212455051) (lf 1008918473160163404) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930667) (lf 7248052236) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457327) (lf 108864805060676) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 31339638579221) (lf 138550545711156) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164759) (lf 107764957872164) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041812513980596) (lf 8560172037099036901396) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 87970662170760) (lf 1134996725959720976) (lf 87970662170760) (lf 87970662170760)) (node (lf 12550824091) (lf 123159932829786) (lf 12550824091) (lf 12550824091)) (node (lf 123709890863261) (lf 13556768842) (lf 123709890863261) (lf 123709890863261)) (node (lf 68727732019293) (lf 108858899480612) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6107389979) (lf 981896879892283468) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 7527136375461634375738) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 8560090965708674318344) (lf 7986815079) (lf 7986815079)) (node (lf 3293443) (lf 107764085456946) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 123155772080156) (lf 303139) (lf 303139)) (node (lf 59928551710733) (lf 1135026961187029076) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 909834881834975244) (lf 7449731119) (lf 7449731119)) (node (lf 3359035) (lf 8560280149878373056580) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188989885118226438) (lf 3342701) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 16443154611) (lf 12482936890) (lf 16443154611) (lf 16443154611)) (node (lf 67626206978123) (lf 1004411579695415334) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577781943) (lf 990873289130475540) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 12215148598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980123829) (lf 8265060175009817395246) (lf 16980123829) (lf 16980123829)) (node (lf 1827031) (lf 1826924) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 1099005860212703268) (lf 1056879) (lf 1056879))) (node (node (lf 10478164982626875817996) (lf 85771570872336) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 7896134315035445444742) (lf 8855365002464456196160) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 9002902895471056437256) (lf 1908841) (lf 1908841)) (node (lf 3457297) (lf 134152364916786) (lf 3457297) (lf 3457297))) (node (node (lf 10847144912193109418018) (lf 9298023790048298139676) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 113813078204559) (lf 860288693024784392) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200723048) (lf 884748) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3227973) (lf 120959835799626) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3539279) (lf 1099005860212736104) (lf 1204359)) (node (lf 16040452263) (lf 8265123215508996046876) (lf 16040452263) (lf 16040452263)) (node (lf 981902380672499858) (lf 1564684) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16309182643) (lf 7748380189865518874644) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887797105876965343236) (lf 3219847) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653869361651925158) (lf 117661166649416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555817037) (lf 1004410481391730744) (lf 53332555817037) (lf 53332555817037)) (node (lf 16712114409) (lf 828760191729549348) (lf 16712114409) (lf 16712114409))) (node (node (lf 5838921751) (lf 16912769148) (lf 5838921751) (lf 5838921751)) (node (lf 1441222253865320480) (lf 8043681235024925491252) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1925349) (lf 7305577260705321746440) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 1098969576329019430) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319055) (lf 7379508356586416799760) (lf 1319055) (lf 1319055)) (node (lf 1044945627757707400) (lf 1008916274136907848) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020816129425608) (lf 81371108376588) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260709) (lf 115461069619256) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3178845) (lf 4630814725) (lf 4630814725)) (node (lf 102816619602099) (lf 100067638165556) (lf 102816619602099) (lf 102816619602099)) (node (lf 12544308438262509879316) (lf 12819005460) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 112434528969722038816768052) (lf 9002812830075578630164) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745222791) (lf 734172510832263184) (lf 11745222791) (lf 11745222791)) (node (lf 12953526455) (lf 136353267253326) (lf 12953526455) (lf 12953526455)) (node (lf 51132995575837) (lf 13154902084) (lf 51132995575837) (lf 51132995575837)) (node (lf 16980599027) (lf 891820483057057828) (lf 16980599027) (lf 16980599027))) (node (node (lf 1515669) (lf 927847087293972544) (lf 1515669) (lf 1515669)) (node (lf 97926681079912863791333380) (lf 8264979114614571089974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 74774038741000) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 14764703786) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346513) (lf 1116971880478834704) (lf 4362346513) (lf 4362346513)) (node (lf 129207314800843) (lf 8265105227498765598796) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630988) (lf 101158828195852) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3195187) (lf 9002902928456405270596) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412501) (lf 112162400469046) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843415) (lf 1564708) (lf 1843415) (lf 1843415)) (node (lf 8121147447) (lf 8117459186528457113620) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 810737553593761820) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998078618) (lf 136354475212896) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008927827197264028) (lf 1099000918181838922) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 14020102025499227553884) (lf 14093533220) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14698127515) (lf 1008919577168183374) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768226848834) (lf 9150449853951027707962) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798631) (lf 101164197019656) (lf 7986798631) (lf 7986798631)) (node (lf 3211529) (lf 7453376416366379712562) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 7084360458003596869660) (lf 1368227) (lf 1368227)) (node (lf 59929625468941) (lf 9298167939321234718810) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194287) (lf 1044942872669356044) (lf 16175194287) (lf 16175194287)) (node (lf 3506491) (lf 9003056050843736145988) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13490004101) (lf 3441009) (lf 13490004101) (lf 13490004101)) (node (lf 16443154581) (lf 131953878499386) (lf 16443154581) (lf 16443154581)) (node (lf 104576584825608357357895706) (lf 1004418176765280294) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440393833) (lf 1098959680724369428) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46732801122323) (lf 12885450816) (lf 46732801122323) (lf 46732801122323)) (node (lf 2072757) (lf 7084387492795500675124) (lf 2072757) (lf 2072757)) (node (lf 1585320401457348640) (lf 1099000918718709842) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 974943) (lf 101166210285606) (lf 974943) (lf 974943))) (node (node (lf 121506572230805) (lf 8855139796094808195088) (lf 121506572230805) (lf 121506572230805)) (node (lf 1646665) (lf 1135012667535818816) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 127552476479496) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195157) (lf 9003056040948131495986) (lf 3195157) (lf 3195157))) (node (node (lf 819750800901554310) (lf 8043681221830785957916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071978770998050958) (lf 12818907144) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541480) (lf 120953527566348) (lf 140753663541480) (lf 140753663541480)) (node (lf 3162439) (lf 990902975944425546) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 127558113624156) (lf 155653)) (node (lf 32438747488267) (lf 8043699236229295472668) (lf 32438747488267) (lf 32438747488267)) (node (lf 47834460741651) (lf 105013292728332) (lf 47834460741651) (lf 47834460741651)) (node (lf 7986896979) (lf 828743699055018004) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033271307) (lf 3277173) (lf 5033271307) (lf 5033271307)) (node (lf 65424767508531) (lf 113262583201856) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510733373595) (lf 1564714) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710259515448) (lf 91266713174052) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182981059645553156114) (lf 13691805772) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 516155) (lf 7527136372163099492404) (lf 516155) (lf 516155)) (node (lf 15101304993) (lf 882780298318807048) (lf 15101304993) (lf 15101304993)) (node (lf 2105567) (lf 9002893904764476096550) (lf 2105567) (lf 2105567))) (node (node (lf 990879889489084564) (lf 105562780467216) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1477237857281687560) (lf 9298140903429819285568) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 13282196226605860044872) (lf 9003001974662858768392) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3391773) (lf 8117450199120411656248) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433745) (lf 98967723868206) (lf 1433745) (lf 1433745)) (node (lf 64327672045651) (lf 120959097602060) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329415253) (lf 882786895388819476) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1140973579) (lf 3539325) (lf 1140973579) (lf 1140973579)) (node (lf 35737953558581) (lf 138551887888456) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398294557) (lf 14966784056) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018041) (lf 990889780730806308) (lf 17249018041) (lf 17249018041))) (node (node (lf 12282159251) (lf 981883685752750132) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 918833285667848244) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 8559955857719852957704) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 12348489770) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564827) (lf 8855247882485865283600) (lf 1564827) (lf 1564827)) (node (lf 58829174300683) (lf 9150593976835685220424) (lf 58829174300683) (lf 58829174300683)) (node (lf 8255283307) (lf 101158828146700) (lf 8255283307) (lf 8255283307)) (node (lf 3309863) (lf 8117513249515194957880) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 6863008549520194945170) (lf 113261777895476) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134471) (lf 122605479493652) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028069) (lf 8117396136133673811988) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9346855575561) (lf 864780748316999696) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711688377) (lf 16107044948) (lf 16711688377) (lf 16711688377)) (node (lf 105181121531399715726917660) (lf 107764958199876) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16846315707) (lf 1044942872669356068) (lf 16846315707) (lf 16846315707))) (node (node (lf 828750302433935496) (lf 1116998268757762112) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 125907571875973) (lf 9298023804341949300790) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564517) (lf 9127149576) (lf 7852564517) (lf 7852564517)) (node (lf 17248821441) (lf 7231952437086679138354) (lf 17248821441) (lf 17248821441))) (node (node (lf 15100813469) (lf 105563585773596) (lf 15100813469) (lf 15100813469)) (node (lf 8634058124478159274122) (lf 9298167931624653324364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314358860) (lf 990889780730806284) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3359031) (lf 120959433146436) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11363716797751741530132) (lf 131953610063926) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1843401) (lf 122610311200804) (lf 1843401) (lf 1843401)) (node (lf 16712130803) (lf 120956211920916) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013707411) (lf 1008895937198424092) (lf 12013707411) (lf 12013707411)) (node (lf 1532085) (lf 7084360467899201519662) (lf 1532085) (lf 1532085)) (node (lf 1826911) (lf 14967079004) (lf 1826911) (lf 1826911)) (node (lf 141304224719069) (lf 990907372917112868) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 138549404860500) (lf 14698373275) (lf 14698373275)) (node (lf 118211393167559) (lf 900825484228100160) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257831) (lf 107761266884616) (lf 15638257831) (lf 15638257831)) (node (lf 3244301) (lf 111062620389426) (lf 3244301) (lf 3244301))) (node (node (lf 10773348927598900822020) (lf 9297969746852769595420) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120960038027460) (lf 12818571276) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040714415) (lf 13556596748) (lf 16040714415) (lf 16040714415)) (node (lf 3440961) (lf 127556637229126) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3293515) (lf 134155988795496) (lf 155659)) (node (lf 10994736881380117200906) (lf 8265069172313467502620) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020456222141603906) (lf 105015306240012) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 945837291111481364) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624369291) (lf 3375481) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407855638) (lf 123158187999296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 1004403883919212594) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554793) (lf 108856349114404) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312403) (lf 14631067738) (lf 10537312403) (lf 10537312403)) (node (lf 1564859) (lf 8265006135112823734324) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 1098953083653816328) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 9002920926362240368678) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 9664364560) (lf 221207) (lf 221207)) (node (lf 15638012103) (lf 9298276011418640646208) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 747678904554258444) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359007) (lf 108863999754296) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (node (lf 1974417) (lf 109962840309806) (lf 1974417) (lf 1974417)) (node (lf 64327135158293) (lf 122605478903828) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306045013) (lf 6789203541226405904404) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301985295) (lf 3473791) (lf 5301985295) (lf 5301985295)) (node (lf 1405158271937331252) (lf 123158993305676) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332555767885) (lf 105015709368376) (lf 53332555767885) (lf 53332555767885)) (node (lf 8389615731) (lf 891813885987192868) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237141) (lf 1135006073083625524) (lf 1237141) (lf 1237141)) (node (lf 1614019) (lf 8855355988668131672116) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 828737101985251336) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 1044942872669356074) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826967) (lf 8265006115321614434320) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 8265069198701746569292) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 294924) (lf 16040943819) (lf 16040943819)) (node (lf 3309867) (lf 1044936275868319800) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (node (lf 8929061901273685835922) (lf 123157382692916) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430036119) (lf 122607492284452) (lf 14430036119) (lf 14430036119)) (node (lf 9298276040563618513076) (lf 107762072190996) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224996691971784712) (lf 981874338628845584) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 67623924949035) (lf 131955757547606) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766861) (lf 1004418178912763974) (lf 139103053766861) (lf 139103053766861)) (node (lf 9298289549712696230074) (lf 13288128548) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 927853684363739212) (lf 3959660571) (lf 3959660571)) (node (lf 8412634141899923931268) (lf 1135007169977679926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 7305712368694143107080) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 828760195219259442) (lf 3195139) (lf 3195139))) (node (node (lf 15100813457) (lf 10469670940) (lf 15100813457) (lf 15100813457)) (node (lf 42336231399437) (lf 981902372551442516) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 1044936275599491084) (lf 7584211023) (lf 7584211023)) (node (lf 3211577) (lf 8117513256112264724548) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9740205138888510980100) (lf 3244397) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101716973740181) (lf 109963645616186) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 1004400584578973734) (lf 1794139) (lf 1794139)) (node (lf 16577880279) (lf 8117513229723985657876) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 12080021539) (lf 12013756563) (lf 12013756563)) (node (lf 2072763) (lf 819750795330633774) (lf 2072763) (lf 2072763)) (node (lf 778319) (lf 884799) (lf 778319) (lf 778319)) (node (lf 1153060609606975708) (lf 120953527566372) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 18143888187405) (lf 1080987066810892384) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 8265060184905422045248) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 9002893888271801679880) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 120958225186866) (lf 3375377) (lf 3375377))) (node (node (lf 56628540203047) (lf 8043645193033766928412) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879339945998) (lf 122604673400840) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 70926084186217) (lf 14093533196) (lf 70926084186217) (lf 70926084186217)) (node (lf 3547567) (lf 1044943972449714246) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 9003056058540317540434) (lf 1204357)) (node (lf 11142328850567594852366) (lf 1116978477548601372) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222074355730) (lf 108864469516300) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 747678904822841364) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559941) (lf 3506553) (lf 15944059559941) (lf 15944059559941)) (node (lf 100617327796375) (lf 112163608428616) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 14966734898) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130745) (lf 120952453414948) (lf 16712130745) (lf 16712130745))) (node (node (lf 12147925125) (lf 16107462768) (lf 12147925125) (lf 12147925125)) (node (lf 1441187619047669792) (lf 7600959377255090946100) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 942147) (lf 6567707497755597504520) (lf 942147) (lf 942147)) (node (lf 2023615) (lf 134151559610406) (lf 2023615) (lf 2023615))) (node (node (lf 86441664369572614215221262) (lf 136349106503696) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490495625) (lf 8265060189303468556360) (lf 13490495625) (lf 13490495625)) (node (lf 136905372803273) (lf 945837291111350284) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178789) (lf 9002902921859335503928) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 63225878437907) (lf 123156980039726) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135043605) (lf 1004403881905946644) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 7748434233061047418900) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892722831) (lf 105564055560256) (lf 13892722831) (lf 13892722831)) (node (lf 1405189058732695604) (lf 13825114190) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 53332555702301) (lf 1004411581708681284) (lf 53332555702301) (lf 53332555702301)) (node (lf 8255332443) (lf 1044936275599491108) (lf 8255332443) (lf 8255332443))) (node (node (lf 1319061) (lf 1080966176089964602) (lf 1319061) (lf 1319061)) (node (lf 1613893) (lf 8855446060660679245876) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 945830694041714696) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 1098987168514752554) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214830097) (lf 918813494458548240) (lf 2214830097) (lf 2214830097)) (node (lf 129207314784459) (lf 1080976068271833164) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722712141) (lf 134148203511820) (lf 62129722712141) (lf 62129722712141)) (node (lf 3506479) (lf 7748524331441874059332) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864371) (lf 102266795671606) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 122608700391460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982748852) (lf 882786898073387028) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1204243) (lf 10469269532) (lf 1204243) (lf 1204243)) (node (lf 16845856947) (lf 131956025983066) (lf 16845856947) (lf 16845856947)) (node (lf 139103322218653) (lf 14966931530) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889558125) (lf 1098987168514752548) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361555) (lf 1080976071694614604) (lf 10537361555) (lf 10537361555)) (node (lf 47834058006599) (lf 864793388674187322) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 9002812823478508863496) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 8560172053591711318066) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 131951865233436) (lf 319523) (lf 319523)) (node (lf 59929625468997) (lf 1135030259721961556) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 13153894412) (lf 16175194347) (lf 16175194347)) (node (lf 3391803) (lf 990899677409542212) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188989885118226436) (lf 3285391) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 134702322573461) (lf 117660227125306) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398212635) (lf 11140587558) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577650871) (lf 9003001981259928535060) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 12483584058) (lf 1220629) (lf 1220629)) (node (lf 1581213) (lf 7379517383576880857140) (lf 1581213) (lf 1581213)) (node (lf 1827023) (lf 16376127604) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 134148204101668) (lf 1007735) (lf 1007735))) (node (node (lf 10478164980977407000588) (lf 6641530507245635469328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8486430125394151096454) (lf 9150512907644345892928) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 111059801817096) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490065) (lf 9002956961756329164850) (lf 3490065) (lf 3490065))) (node (node (lf 10847144907794593103878) (lf 7527172387765978988572) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131405532717199) (lf 1004403881100640264) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657395039200706664) (lf 16375513100) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3260741) (lf 127556905664586) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3162451) (lf 1335431) (lf 1335431)) (node (lf 16040452239) (lf 9298140883638609985564) (lf 16040452239) (lf 16040452239)) (node (lf 1089988771729391762) (lf 778252) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9224480056519836713138) (lf 8560036929110215540756) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887797112474236461066) (lf 3375485) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 9076653869361651925142) (lf 119860189937736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 1004411580903374904) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641238713) (lf 882803388063301668) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1237139) (lf 16912449603) (lf 1237139) (lf 1237139)) (node (lf 1581241) (lf 8265042163909842763828) (lf 1581241) (lf 1581241)) (node (lf 1990885) (lf 7453151213295266594824) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 828760191729549354) (lf 2105473) (lf 2105473))) (node (node (lf 1564833) (lf 7527082309176361648144) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 1080973869248577608) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465800) (lf 1098959680723648524) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3309861) (lf 120958627840056) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3244381) (lf 10000343173) (lf 10000343173)) (node (lf 100617462112403) (lf 102266661453876) (lf 100617462112403) (lf 100617462112403)) (node (lf 12544308438262509764628) (lf 9932890132) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 112434676543674628493180980) (lf 7231952420594004721684) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892706439) (lf 10939924496) (lf 13892706439) (lf 13892706439)) (node (lf 136902151184567) (lf 138552290541646) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718556701) (lf 13154115652) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 909834881834975268) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416458889) (lf 105564055699520) (lf 12416458889) (lf 12416458889)) (node (lf 97926681115941660810297348) (lf 7527136373262611120182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 1098953083654012936) (lf 7852630117) (lf 7852630117)) (node (lf 17249018081) (lf 15570108458) (lf 17249018081) (lf 17249018081))) (node (node (lf 6509830161) (lf 95667980976156) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478226456770) (lf 8265123241897275113548) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429788193594314408036) (lf 344076) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277107) (lf 111063828348996) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 31339638464533) (lf 12214501430) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711868617) (lf 778276) (lf 16711868617) (lf 16711868617)) (node (lf 7986896983) (lf 8560181044298291658772) (lf 7986896983) (lf 7986896983))) (node (node (lf 5570207763) (lf 864780749122306076) (lf 5570207763) (lf 5570207763)) (node (lf 12953542837) (lf 138553498501216) (lf 12953542837) (lf 12953542837)) (node (lf 1135030266232520860) (lf 14093639762) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14020102025498824900700) (lf 14764703780) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 12550627475) (lf 1080977171206242382) (lf 12550627475) (lf 12550627475)) (node (lf 98530627489893313900199942) (lf 8265042167208377647162) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 8117396129536604045320) (lf 6912794663) (lf 6912794663)) (node (lf 3227913) (lf 108863597101106) (lf 3227913) (lf 3227913))) (node (node (lf 1466531) (lf 7379508363183486566428) (lf 1466531) (lf 1466531)) (node (lf 121509793849541) (lf 9298276025712291807322) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943823) (lf 107759387836428) (lf 16040943823) (lf 16040943823)) (node (lf 3522875) (lf 1098986069003436100) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13490069641) (lf 3457393) (lf 13490069641) (lf 13490069641)) (node (lf 1098979476296319124) (lf 136351925076026) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733439179) (lf 1099000915765919782) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528440295481) (lf 91262283989028) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 29139004465157) (lf 13423108168) (lf 29139004465157) (lf 29139004465157)) (node (lf 2072733) (lf 7527109350565335220276) (lf 2072733) (lf 2072733)) (node (lf 12987084341976450695200) (lf 134155384815724) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 7748461264554416341030) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14832345243) (lf 95667175669776) (lf 14832345243) (lf 14832345243)) (node (lf 57729259987013) (lf 8265105220901695832128) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 9127690248) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277077) (lf 1098976173398786098) (lf 3277077) (lf 3277077))) (node (node (lf 1035927981531652258) (lf 8265042150715703230492) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998018190) (lf 9127583752) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 1098999263142838284) (lf 1990771) (lf 1990771)) (node (lf 3227975) (lf 120960372670546) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 14764834908) (lf 286725)) (node (lf 58827831894059) (lf 8265060165114212745244) (lf 58827831894059) (lf 58827831894059)) (node (lf 63228026216531) (lf 14965571596) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896947) (lf 882786895388770324) (lf 7986896947) (lf 7986896947))) (node (node (lf 2885902347) (lf 3309941) (lf 2885902347) (lf 2885902347)) (node (lf 65424767508503) (lf 12885590080) (lf 65424767508503) (lf 65424767508503)) (node (lf 138003407855819) (lf 778282) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872496543863466164280) (lf 1098969576328445988) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182981059645083369476) (lf 13825761358) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516151) (lf 864790090139303988) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 891787497707765768) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105535) (lf 108862791794726) (lf 2105535) (lf 2105535))) (node (node (lf 270363) (lf 109960827043856) (lf 270363) (lf 270363)) (node (lf 13490512069) (lf 8855446067257749012544) (lf 13490512069) (lf 13490512069)) (node (lf 13282196226605860028488) (lf 1044909887589253128) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3473693) (lf 8560172056890246201400) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 1974447) (lf 100067235512366) (lf 1974447) (lf 1974447)) (node (lf 51132995624981) (lf 134153237331980) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329415221) (lf 9932455956) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3154255887) (lf 3359103) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136309) (lf 113263388508236) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605901) (lf 945860937456959544) (lf 68725718605901) (lf 68725718605901)) (node (lf 16712016057) (lf 1044932977064558628) (lf 16712016057) (lf 16712016057))) (node (node (lf 12282159239) (lf 1080962874132037667) (lf 12282159239) (lf 12282159239)) (node (lf 581699) (lf 7896125296833490157620) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 666607518889443336) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 1098979471933243434) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 9297969740255699828752) (lf 1826971) (lf 1826971)) (node (lf 99739700883462732043010058) (lf 9150666034429723279432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742795) (lf 107756703219724) (lf 7315742795) (lf 7315742795)) (node (lf 3326247) (lf 8560235107285029503032) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1006706695) (lf 1006706695)) (node (lf 8929061901273753084066) (lf 12080283700) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16577650899) (lf 1099000914557960212) (lf 16577650899) (lf 16577650899)) (node (lf 139104933028021) (lf 8560117993903508357140) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 18143082815497) (lf 918823943845543952) (lf 18143082815497) (lf 18143082815497)) (node (lf 1116998273120780468) (lf 16643981396) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709890977997) (lf 1099000917779185732) (lf 123709890977997) (lf 123709890977997)) (node (lf 16846250203) (lf 107759387836452) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 1135012670153392192) (lf 1269787) (lf 1269787)) (node (lf 125907840311429) (lf 918834385179476022) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778560549) (lf 1044909887320309768) (lf 6778560549) (lf 6778560549)) (node (lf 9482761497348356702400) (lf 101167015591986) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1319057) (lf 109961632350236) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 9298276018015710412876) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 882806686598234124) (lf 1957999) (lf 1957999)) (node (lf 3424567) (lf 127556503011396) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 11363716796102272647188) (lf 136351656640566) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2040033) (lf 127556167467044) (lf 2040033) (lf 2040033)) (node (lf 16712130791) (lf 127553281785876) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 1080953531236483100) (lf 14161191059) (lf 14161191059)) (node (lf 12550840477) (lf 7527082325669036064814) (lf 12550840477) (lf 12550840477)) (node (lf 794719) (lf 15570821224) (lf 794719) (lf 794719)) (node (lf 17249050869) (lf 115455969345572) (lf 17249050869) (lf 17249050869))) (node (node (lf 8043618171440365453450) (lf 1080983768276009050) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007486189767) (lf 8265042170506912530496) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911047) (lf 7748515291257270468616) (lf 16040911047) (lf 16040911047)) (node (lf 3260685) (lf 8560199075189475590194) (lf 3260685) (lf 3260685))) (node (node (lf 10773348927598900822020) (lf 819740899725983772) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14765629636) (lf 122606687084582) (lf 14765629636) (lf 14765629636)) (node (lf 8855513644349823500462) (lf 990902974870536204) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473729) (lf 13288439878) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 16375513196) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 963856087936303132) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 105015708942348) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 1044916484390027284) (lf 16443662547) (lf 16443662547))) (node (node (lf 111061010333835) (lf 3408249) (lf 111061010333835) (lf 111061010333835)) (node (lf 101717107957927) (lf 131954281152576) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 1004410480989077554) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130805) (lf 111055640805412) (lf 16712130805) (lf 16712130805))) (node (node (lf 12147925139) (lf 15033720928) (lf 12147925139) (lf 12147925139)) (node (lf 1564855) (lf 8855301945472603127860) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 666607514057605128) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 120957419880486) (lf 2056383) (lf 2056383))) (node (node (lf 221199) (lf 117657408552976) (lf 221199) (lf 221199)) (node (lf 13490512009) (lf 918844280784126024) (lf 13490512009) (lf 13490512009)) (node (lf 136905372803301) (lf 801722100888010764) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440927) (lf 7748524324844804292664) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 131954281660560) (lf 112161863598126) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045637) (lf 1004393986301149204) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306044981) (lf 7231925398996240449556) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9731956875) (lf 3506559) (lf 9731956875) (lf 9731956875)) (node (lf 11511308769138242404404) (lf 131955086458956) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 68725987057749) (lf 122607895412792) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615723) (lf 12348489764) (lf 8389615723) (lf 8389615723))) (node (node (lf 1237129) (lf 864793393975787578) (lf 1237129) (lf 1237129)) (node (lf 1630403) (lf 9298077846437966217268) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 882780298319003656) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 1098986069003108394) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564815) (lf 7527172381168909221904) (lf 1564815) (lf 1564815)) (node (lf 120410416455883) (lf 963882476215369804) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250187) (lf 115454224138252) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 9003056044246666379320) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617434119) (lf 3490145) (lf 2617434119) (lf 2617434119)) (node (lf 1482805) (lf 131953475846196) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 105015708942372) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863540) (lf 7748515297854340235284) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1224996691971768328) (lf 1008895936393117712) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11585104751532957909018) (lf 136353804124246) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 121510733389981) (lf 1099000917913403462) (lf 121510733389981) (lf 121510733389981)) (node (lf 2072701) (lf 990900775847247908) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 112155823800355) (lf 6107144219) (lf 6107144219)) (node (lf 1026930679425286276) (lf 8265105215404137693238) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 97865662087176) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 9002839868166017318962) (lf 3219847) (lf 3219847))) (node (node (lf 15101075617) (lf 117658213859356) (lf 15101075617) (lf 15101075617)) (node (lf 59929625469003) (lf 1008926169741606996) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584210991) (lf 1098979471933243404) (lf 7584210991) (lf 7584210991)) (node (lf 3277113) (lf 8560235113882099269700) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9740205138888510980100) (lf 3260781) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134702591025331) (lf 112162668904506) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398278219) (lf 1004403883113906214) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880247) (lf 8560235087493820203028) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 12080930868) (lf 14161240211) (lf 14161240211)) (node (lf 1581237) (lf 8855301942174068244526) (lf 1581237) (lf 1581237)) (node (lf 1843423) (lf 1564780) (lf 1843423) (lf 1843423)) (node (lf 1056891) (lf 1098999263142838308) (lf 1056891) (lf 1056891))) (node (node (lf 51129237020685) (lf 1135030262339436640) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486173319) (lf 9150503900445091135552) (lf 127007486173319) (lf 127007486173319)) (node (lf 15503777959) (lf 108860778528776) (lf 15503777959) (lf 15503777959)) (node (lf 3408145) (lf 127555295051826) (lf 3408145) (lf 3408145))) (node (node (lf 56628540137479) (lf 8265006121918684200988) (lf 56628540137479) (lf 56628540137479)) (node (lf 12322920488879339913230) (lf 122604673597448) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657386792662171752) (lf 14764703756) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3178821) (lf 9003056051943247773766) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 1044956067077619804) (lf 1335429)) (node (lf 11142328850567594819598) (lf 1134992876326518812) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361344659) (lf 122608834625548) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315731) (lf 7231871355800711905300) (lf 16846315731) (lf 16846315731))) (node (node (lf 42333143965709) (lf 3539321) (lf 42333143965709) (lf 42333143965709)) (node (lf 135801968418983) (lf 113263120072776) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 1004418177570586674) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 7248101412) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 810733704834072708) (lf 16107044931) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1441222253865320504) (lf 900818887158333492) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 106994141370981130044981282) (lf 6789068426640514777096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 9002956955159259398182) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 138548129792016) (lf 1319067) (lf 1319067)) (node (lf 128106595131529) (lf 9150503904843137646664) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621465828) (lf 990873288056143884) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195173) (lf 111063023042616) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 92484965266054652776169490) (lf 136351119769646) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12544308438262509879364) (lf 1004411578487455764) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 112434676557187077582389300) (lf 8560090972305744085012) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745222795) (lf 112161125400643) (lf 11745222795) (lf 11745222795)) (node (lf 12416639157) (lf 123159127523406) (lf 12416639157) (lf 12416639157)) (node (lf 68725987057693) (lf 1004413780731969604) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255332411) (lf 101162317971492) (lf 8255332411) (lf 8255332411))) (node (node (lf 12416360585) (lf 918839888039215168) (lf 12416360585) (lf 12416360585)) (node (lf 46734412161093) (lf 9298239976024551850036) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 990866690986508296) (lf 7852597349) (lf 7852597349)) (node (lf 17249050849) (lf 13556596778) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362346525) (lf 8265060158517142978576) (lf 4362346525) (lf 4362346525)) (node (lf 120410282221707) (lf 1117004865827668044) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930661) (lf 11140382732) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522863) (lf 8117459212916736180292) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 11208302727) (lf 11208302727)) (node (lf 29140480991253) (lf 105565330604086) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101255881) (lf 122608834625572) (lf 15101255881) (lf 15101255881)) (node (lf 2023543) (lf 9002893894868871446548) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 10940022812) (lf 1543675923) (lf 1543675923)) (node (lf 16845856923) (lf 136354072559706) (lf 16845856923) (lf 16845856923)) (node (lf 139103053652125) (lf 1004418179181199434) (lf 139103053652125) (lf 139103053652125)) (node (lf 68727329366109) (lf 13556596772) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 1135019267223158860) (lf 10537361547) (lf 10537361547)) (node (lf 56630687948871) (lf 8043645209526441345082) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274535) (lf 7231952413996934955016) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 882803390747803698) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 136349911810076) (lf 352291) (lf 352291)) (node (lf 51132458639373) (lf 8265123247394833252438) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 945863679390810124) (lf 16175194343) (lf 16175194343)) (node (lf 3440955) (lf 9003002007648207601732) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9731907719) (lf 3375473) (lf 9731907719) (lf 9731907719)) (node (lf 12416622741) (lf 119859250413626) (lf 12416622741) (lf 12416622741)) (node (lf 104575551798932480008470554) (lf 12819152934) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9150697582724241866934) (lf 1044916484659019796) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29139004465171) (lf 12885426211) (lf 29139004465171) (lf 29139004465171)) (node (lf 2072769) (lf 7527091336166825705524) (lf 2072769) (lf 2072769)) (node (lf 1843297) (lf 16375513183) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 1098969576328478758) (lf 1007727) (lf 1007727))) (node (node (lf 10478164982626875768844) (lf 702640712344371216) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8486466154191170060422) (lf 981890277923520576) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243913) (lf 115457848393736) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522833) (lf 8560280139982768406578) (lf 3522833) (lf 3522833))) (node (node (lf 10847144912192639614982) (lf 7600959364060951412764) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1071978770998051014) (lf 1004410478170505224) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194345) (lf 1098993765584617484) (lf 16175194345) (lf 16175194345)) (node (lf 3293509) (lf 13556875338) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3227987) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 9150593952646429409308) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089990970752647314) (lf 1826828) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2007157) (lf 747678909252026388) (lf 2007157) (lf 2007157))) (node (node (lf 9887797112474035109892) (lf 3391869) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076653869361651826838) (lf 123158724870216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 1004413779926663224) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712114361) (lf 891810587452260388) (lf 16712114361) (lf 16712114361))) (node (node (lf 1237127) (lf 864790095440904244) (lf 1237127) (lf 1237127)) (node (lf 17248559289) (lf 8855337974269622157364) (lf 17248559289) (lf 17248559289)) (node (lf 1876163) (lf 81372987424776) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 11945787434) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826977) (lf 810727103401459728) (lf 1826977) (lf 1826977)) (node (lf 50033081294923) (lf 1117002666804412488) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621449416) (lf 91262015537164) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326245) (lf 127555697705016) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3277149) (lf 13221568645) (lf 13221568645)) (node (lf 133602945179827) (lf 105565196386356) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 14966489108) (lf 1761367) (lf 1761367)) (node (lf 112434676557187076642734132) (lf 7305739396888977145876) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13892968591) (lf 810737552788455440) (lf 13892968591) (lf 13892968591)) (node (lf 16711622839) (lf 14362001492) (lf 16711622839) (lf 16711622839)) (node (lf 68725718491165) (lf 14966882372) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599003) (lf 13153894436) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319049) (lf 981890282822516800) (lf 1319049) (lf 1319049)) (node (lf 97926681115943859833552900) (lf 864791189650931766) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 91268592222216) (lf 7315693637) (lf 7315693637)) (node (lf 17249018049) (lf 884778) (lf 17249018049) (lf 17249018049))) (node (node (lf 6510092321) (lf 98966515908636) (lf 6510092321) (lf 6510092321)) (node (lf 8043708269824413548682) (lf 9298140910026889052236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429734148749317144652) (lf 134148203560972) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3309875) (lf 8117477227315245695044) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864357) (lf 117659958689846) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761481) (lf 1826852) (lf 1761481) (lf 1761481)) (node (lf 7986896951) (lf 9002902902068126203924) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570453523) (lf 918823944650850332) (lf 5570453523) (lf 5570453523)) (node (lf 1581243) (lf 136355548954736) (lf 1581243) (lf 1581243)) (node (lf 9298167940976811278492) (lf 14966997074) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139105067245789) (lf 15570108452) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111123) (lf 1135020366734786638) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 9150485882748046737466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 8560117987306438590472) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 8117459203021131530290) (lf 3293449) (lf 3293449))) (node (node (lf 1315079680977813508) (lf 810733700471226396) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 120960038027460) (lf 9298240000213807661152) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040943791) (lf 1098986069003108364) (lf 16040943791) (lf 16040943791)) (node (lf 3350935) (lf 111063962566726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900799099506311300) (lf 3482023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1499191) (lf 138550948364346) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 105015708942378) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528306077753) (lf 801731996492808228) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801187861) (lf 13690830883) (lf 46732801187861) (lf 46732801187861)) (node (lf 1135012671697354908) (lf 837768492375031860) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 12987084341976450695200) (lf 666607512983797768) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 9002839861568947552294) (lf 2105595) (lf 2105595))) (node (node (lf 10805813397) (lf 98965710602256) (lf 10805813397) (lf 10805813397)) (node (lf 40136939708425) (lf 8855401031261475225664) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860044900) (lf 134149546344456) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293461) (lf 7305793459875714990136) (lf 3293461) (lf 3293461))) (node (node (lf 1035923583015338118) (lf 9150485866255372320796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 14966390792) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 127550597431308) (lf 7986913395) (lf 7986913395)) (node (lf 3260743) (lf 127557442535506) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p32479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0619883c087870cc41e1441f8666107a24ac4f1092912462788490891f13c4247449389e2124a813c331204d141e2778506a27f0cbc89f513b857e44ea880c333220142760ee909ca0fb0c3c83e5153808240f2326c5490c9945462b781fea29f12bc894514d82f206c26c0cd810679452e06e8f16a29315242cb85250c9920c642888308f8f224c3e351478c76221e19e87f7110d388606d8f169c37386c71051458efe221a8a1c05b017607fa8a0c56d0aca1aa210fc71b043e06c289fc0630ade0de289ec1dd0d821aec12640bb817602dc012433d864a0cf289dc30f0cd6048414e4f0389ce1cc427e441d8666107270dd13b1c3610d4781513b885a10a470b5139896244a289bc1b7226b05340b84fcd885a3f32899c435085a3f3a898c163015e06c2897c72909d6449c2008833106a22a44508847105a13f40c48440a25b1ca42589119225706e442981710f171fb43c55129837e443a893c1530d72100423c5125838e0512280c4e70a010d3e01f834ea24713cc277846aa24315942cd511f8bae1754298511d861e048414c511b909622464498890a233139c0dc84b109f9445e2b28596a22b1ee43f750139cea3f5c2159012a2271c0438486ec9e2f0c9401c81071b020cf220ec61b083938867108f1708563c12888cc4719f610ac663441d81e21072887c4e70e6213f4851831a88ef053c2008476a21b065c0d08144a217117c20c51098b52020c28b820b10ba1ebe3ef87ae86a30f741a85107833e06b40a2510581ce107a881c0570401440627884f3083143fe2b685690e3508e60ec8238a1fb07040a250fb8666039c20e50f98666107282bc555009a160c6fdc07110ca1d7e422875e9bd3048414f4de783b615940fe47b1a0ae1ec22adc0a7042d0a262ad86070512377628b81f70eae21726ecc71f0c561b622f1c5390b05177e2f185df0a610ce619283389ba7075c041820c8793374c1e48dd9079637ea1e4cdd31bce0f246ee4de7879e374e6f48de707aa374a87bd0510ec543d639086d89fab0f441e68fd4a1e700d487750f183ae022410650ef8a7e0cfa876c3d90a7e16a419281d7010600d410687a9067d1fde42287f6a1d7037401b8263085a41ac874d065020d1dfe422877ea1cf17e42fb871aa1cb1bac3274d818ff21e063ef87809ad336046c284291ad1438e29185250d9940b62b7902ca1c303fc0b850df8e8a141a86ec5cf0612029c10a50db8e4a0c6286cc4e70e5a13fa86bc5410b52075c04181e7041643568288794a1a71af4399871a8d470cbc27a84f306f11a4e34986a30e354346044820a8f7322643dc50cf838e433605a80d2a197432c7e48543201d432e29e853f1f9510860788420851b0c1c14650c9805e0cec03690c78eb61fc280ec30320394316017833aa1870cbc02e80bf06f14306147902ca17f056c0ab83bea17b22a43d850bb833a06bc06950b9909242de45087848d7b1af435d853083ff076c0ff502d83b640b2856d0b51f9242b47de50b5a16a0f341e58df2a16b3fdc1ec8de4a167152434e8596a163063c06550af829e11ea856c3d307963752855c5cf0be50fee27a80bf07f542a66b28d7d07b23422853d0a71f920f5c6f950a787aa0f6c6ea50a59bde401c1ec8fc4a1471fa4427c851109d428635c8153059d427e278830d0d961c6a84ec61b01e2092284dc60b0a62199c32850878a2e421c2e141e58a76079284cc55d00a20d8284bc1c701a542560f1909380de42463cb875b91361d6a847c04d00e142364368798a1171b5c1ed85c2a1131d2c3f7508790d2226442a50858dae10cc31e41e183a607820f3c1d30066079a841c5a70b7d42062d485bea0ff0cec2e190798fe621b6445886c8f5341e43d4507d8cea04a414e507b83a6079a403c80720f322643f7507782de027a83ac019002601fa839c133025606c2838c543007210d419f506f8c321b2c125506d885a0374084506b8a8a098c0f350698656180406e8412a0cf0424832c79b0efb21d43be4697813e201c44c87628d1b1a3434b871aa0c705bc1ed80a0a0c31afc24845c58d221a8438d45c18b8a142c2e0505f8b4e0f3c2e1505d865a0e4c1a74007800e001482e40e181c603840d843fb8bca0fea1a5c32d069540a60ee8275205141763018238a0b7048415b81448f4f13d41fd47578eae1e9a400c8451001410e82187a8a0b31bf42f988a720af22a443b50559132201a3fdc32d06a11d2e3a587faa0a71fec44c885ea07b0cb481e505191321ea2827c01f022d41262d490489043001c00185a904151f463ab87d08ea31d4441048618aaa0d7a3a7c74f10c11ef63a887bca09b00a40178dd4a0970cb41a747a38f46226c3dd504990d2170a823c5c3208b201c821c89910d1410639085f2a07f226c3d1503d8a9a0d4281dc02d005236b2406c0e5022d1d563aa880c8f571e8c44d87aaa0731c9c34247a191321e8281bc5570b0540d60738116a06721343b9c87f0ee540c609381250049047e08f811d004940be05380cca05b018c100465589e20ebc1fd431b86060c6a327c6550a3a193a815d02b05560a94533502b95220a9c52b502981ca1844124502782ae056c1e15025885e108c7d441e383a6078a811c05b00be06c2810d01f204200a40168d8aa043407c687803319fd407e0158031006e340280ec1bf0631) (ReplayFast.packedGroup 6 0x183c87d4813906a204a901c8770be148062a68650a3ff1dac43951fd873e20441f6466d8cda1c6a8fdc39f23f3174c1f651f78c2a1c6a8fac5d3042947ce2c191f18e9e1e5a8f7c6030f2547b63aa878ea3d71d243ca907aa3d305340b951e7836a174485751e5814e032a8f1c711044147863919158a3bf053435982d0a3bb1d0428351db8a9a412a8ecc72523af0c6c36d91d5910a1f8a402c805109946ae08891aaa3a720bc221516da2da17c2435c74f10d547461ce83eca39f1cdc268916ea39b063c8d951cba0f647263cf87f8a38f40cc28051c5a17a1db28e1c1a90289470635c839f08f546fe818829ea37b02b41f751bb836e12dc88750958d961252330c14902e11746359814d060a12dc39181b909ce211c42487d3216e221416882cf02e205cc36d86d9212a020c2d4860301b6025c2df886920a21ee43c9820b047219842e88856a373048414e517b8b9a45ea8dbc0a907de0e042f951b5814e46ce18d9181019546562dc8721097e053c358839f0db6465423d51b190661e0a8d7c6db0f171e2c452515d82e6457406551ad82a611ea8d5c10d004946a62b291a780ae07fa898d13122b142c68588172a34b176c2fd51a38aca07fa8d0c7250635467e0ad8492a33b17341f6519b8ade0cba8ccc1a301a5465e0a784ab0d6211ea8cac7df1145464e03e90cea32313448c5518f8a8245548c6d08d0b85462e0e585068de70ebc1fd45f5910217ca2f7c5f50de617ba8c4c1b7230f1cbc18d51858db61bdc2f8518381520c6c06691818eea1fa28bfc1bf0e620c6c8b5c7e9109e140226ac4d522d545f6398831aa2f702a41f651798a92166a8bbc87d0be545d60b990b922b145ce35f8492a2e317341aa83ee91071fac441516f839a141a8b6d1610a0145ae0e28506a2d3015403f5167829e1ac48b2c40108f1458e8ac9161909e22028afc565220545763b98786a28f1d443fa51438d6211e2898c6db225f22144245127a2ae442e81980cca21316a46e990f38f5e1e42877c3e707c20ebc26e405580a601540d850eb801e1e3a86fc19510b1436e06585f10eee220a868c543228d43262ec85faa18b02a406650af8e4612dc8ac50a781e2186c12550a58022006c08b50958db214f436d421f8622087a845c1d722114216199910aa0ff0c9483f506b8cb244ba6f4c30f1bd10a260ea8288a0af0e0482b5063864a4322817c02d21293f560ed914288ef13a423b44fd8e5213f2458c03120c522be29e9084915b14f484548aba14e4292454c4f12261229e274912691430f4c7ea489f87b243ca1a8c33106a1156e184855a913713bc86f48998606436a449c1d321d5222e19290ee90ff0c9486248618b564342428c4e9215d21161938860906f00dc83541e583a6079211bc1d9046d077e0e981de842b0c2410a420983ae0822106c1d70419082e0eb820a875b0ca41d647ed837640ba1adc32706b50d86193836083ef07540fb41f383aa07ca0fac1d503e907c60ea81f0842f0c2410b43a986520ea218cc30306310c5e1818316862b0c0c18a433b864a0cea19fc325067d1046195841086bb0c9c1ae435f864e0d7a1b1c32706c51036195840c882b0cac20a440f8656103a23dc4e908f50fb627683ec8f1b1fb43c647eb8fda1faa3eec7ed0fb91f263f687c88f6f1fb43db47778fda1dda0cac851032920ae428882a8f1321443c4481990a220623efc851106d1dd642887748f3f1f7c3cf476b8fbe1daa3b0c7df0ec1003e422800e908321144204769908a1da2411c845104521f643f887c902f21fc40b480590fe20123d9c87f0f6520a644988288f87224c3e1482f912620ba442c8a1113d20d64508834904f228441347d591421f523e0c8a10f81215e45488568ea722a43a94833915220ca408c8a910211f4e45487d28f8b22a43e2487590ea221241fc875107d1f3e43a87ce907b222c41e4809911620223b2c88b0ec91f3644d87cc8f2722643c9474991321d2240ec89910391bf645686fc90bb22c437e485b91561bf242cc8af0df9215e45386fc8a2f216428b485590ae145a3c9c8550a2d1e4642e85168f1f216c28b41958f2206523c6c79303291e163c781948ea71e340ca400f8ea6003a3a6c74d001d1d263a4800e89ff06e427384ff109222843c2814d02e2227c35986d9108e22a43e9825b059d456e02087fa859f0c1416742d1860a0b4223cc4e908f111062758440888713ac22143eb89da0faa1f7c4ed07dd0e9e19483a687570ca41d544138656104a8acc4e709f913e627384f889f7139c27d4f03837e3c0a1a7c32d069d41862789060a207076c881510586664412860c56f2181455e0de90d8a03b1cc480e50f18b5643c285fc331217d108630d8420a0e30c9483851558a82079a837c1dd20dd428618290a0a1330c9c84c448d8a964172110c31104410d36196834c883713c42464349865a0d221e2c33107890efe19883be877b0cc41de43f989ea0fe21fbc4f507ed0ff627a83fc85370c3c14d429f861e0a7a150c30f05411066199841885b70c3416d420183b608020fec1db03f9080e0ed8202848b0774122424983ba09221bbc333083507ee0ed81fa865f0cbc1bb445589e6115214cc30f05310a76187829c849b0774126424783ba091a125c1dd04950de6197837886eb0cbc1ba4371865e0dc21b9c32f06e5)) (q (ReplayFast.packedGroup 6 0x31dc186830f06222be457f939315d108de06d82570a8e00ec2158431086a30846128c270c1e08dc60783ad84f21a7c872423798ee0a0483d87950f421ee482a8239046e144c28881f303ee0814022804b00a22fac60a838f088a0dcc20c83e908da11f41d68c18a72f06dc90a5395807631dc0ea883701b643a29c9c2050a8e00ec19281d503d647aa9c8c0df0c12104a9c7c0db02014e3614082b2a7171b3c2e153898f3a1dfc08053878d3e19429c2c69f0c9d225e3f58896a7071cac34288970fd60c629c0c72b06314dfe1ea888aa6fb11f41df537b8a3614a432552bd81b600e495e4cc5998a316a97ac7a103e9331697a85470a8233129bcc5250a3a166a9b9c33f20f216fa97ad37318764de4609803b04ba41ec3ce877f25ea308406e842b020d4de66099373180a31dc01d92f503aa30846079379184e098c9bb8836a6f30c34187861104de091a9bbc42d01ba43a29bac04b00d54dce186830f04e2490a9b8c46509c5436e2dc90daa6df19fc31d536d86220c2c117536b8b5222b29b4c46f07554d9e98f92dea6cb07849b1d08d0b7d4d861c0908ea6bf02141d453298aaa160282fc09f23fe417a63bcc7726524ac438c870706220c2c85d935d8bf608ba9adc01120954d663d6876925bd4d5e188830b217608ba9aac60f21f141762a4905ca6a70374083535184be41ea879c5ab21e643c2633c02f18cd330e017833b18cf1fe43b0807098a7319c29d853918a5319e661854718cd4d3e3a7857ea69b037c3a4534b88fa10629a4c4351c414cfe01d933f20f54d1e33f8a50a68b00dc94a534381064c5a9a0d1f10afd4cfe3cb874f259d4cf6906907aa6634cc40f1533b848e0914292801b04054ce6041809aa66f1d3c2c05335a54e0cea998c02f26614cce01681e326630e04997c04d265b1e743af8070a5834b04457532b8b521e4a994d31318ed0d36008834ca64f16ac1d45325a1f24c8e00a87faa643148c1e0531f99c205bc61d531d8a7647cc0f2531ba122078a98cc4ed015a065296cc0db04ae4b6298bc00f0f394c562b7806304054c4e18783111bcd4c4601b825d25b1472e8e5833ea42348440b8530f8a96456a986c0850f3a1da404f435b8aaa0d6a985c445261301641975307811216ac1d55305810a027a981c3930b394c063cd88750c6d4bfe1c98348a5fb183c32552fb806e041a97cc39325ef152c1a452f5861a0c3c979c0f10c360932978c39725df00fc1a6448d80821232976c86d0b794bae0ef92e9a5b6026a973c47d09c14b9608391450c754b8e3088246a5c347fc04f52df8106027a96ec5a91ba54b6e3b28798a5b3041c83281e4a5af0e042aa804d06c14b562a6834ea5a700dc968d2bb020d4b3e1be85550bc54b3622290faa59711141c692c98ac60cba963c60901be1042962c54d25870e541a752c190ea1e6a95fc09f0d9e05a417f52bd84721efc3bf8106a5670e5c95952bb8efa1e6c83d52b98c0618ea95bc63b256b22243cf907aa567152c1a752b1861e0c44957c05703f54ab62e785f0a5570c143598856a5531cbc8d9c1bb23654a9e8e481e2a3ef18648fb46db8d661b6a952ce411f46098c7574241848203cc307827ca54700dc0ef52a1812e06d40b9529f8cb21a0294ec7490ef2041a8fcc0ad23f14a6e24e86b1215f1c8c0dc923d215d4a6604583e0a49706f4054924b0a014a5e016854504be4a560389293a12241ea19cd0c706714a460b286cb092148fe391923ea51f02bc0588024a51b055c0aa928b80f201dc012521b8e6e486a944d18106314a1e0a6889b8d660b3a0e7c1cf11354a1633982a0a5071c8c24e9158a5031cc493f520f837a483a93fc1bd0a0149f63e387d6a35f12fc8d7527b8f3e1e4293cc4b7159149de89786dca4eb12ac2528bd4a4e715f456c52718afa2b8a937c12908a944c635891309ff719643424fbf879222847df83d91ff549b607780eb036149ae53d8ae123be2752934c4b3096a12b450b526785820512932c30d02b206c2931c465209549862f280bf07f948e608d9238a4bf0b443eac7d50fc548ae915833aa2fb06fc8be525d8d7246b292dc6110ca1480e0a784a521c1167e42b92028b3b167428c859ea16306d43ba87892161495e04b9256a4b302a492bc1b5215e495681980caa49b49340af8244a4a7012c0fb524da13a49341235251837242ba927d23702e128265048a1f097e2f0a504c4b709662822837c24b20de186c248524d8c321242920c4af2481492e1f68817902e2132924c2990cde092a923c2332141491611982ce8f93046c3e4524381ca0912920d0f5225e455a91fd159247b44bc36c47c989d60c143318233051a1f2442e51318e4644c291cc6630519474e1d79238902b474c40a523b82be06c291cc6ff0e06124c0d187a6a46f1e243ed51af829a1acc8d7817289ff12dc27f523584620a72919c1a3092547b61f783ed0aaa47b41d5523182a20b3a917c76b0ff148b6106804b001e1eb2330c0f70cc148ae2c187f18e9e1fc2914c1c523b9489e01e8055004948968979158a44700fc1a552218a3614a4328521f905e212a90ec5490ca1486e2688506a43320d44245217838a134c8ee52158636484e0b992118f121fa28c8c7372321483e05480caa41b472419e44d58e6e1352905c39d07f548260918454a40f05540ab8024a40b) (ReplayFast.packedGroup 6 0x4dce308824aa6870f749a153698dd613729a9c6cf09b94d0e27884f5077e0ef4009851b0ff54c4627984f1182d4b4601d92a7067d49be1eb833ea28b451431e525b8c22194a8fac0ad23e9485614f8246a3af0e3c79a47658372466c8ac475d8eca1d728eac72f0b9a06ec8bb8318a39b1cb48ab919ba2c217ca8ccc72f062d45de8bb87e6a213475436c50e9a63601d2833c7f90ec2423a823c4f309e23da27ccc60f22013da60738376982f0ccc2104c09982e44fc6044f3580b20dca786c7230db93c2625f8097036a1c848e692149da7285c765c49d14213ab639286b123ad3a3629f93729b3f018c8cd4d1d89ce12bc31484fd22361a1268ac7f10b01344e93690f89a23065c8cc4cf5810a0f449b44cc5998a096412d8d0e998b34541318d2a982b0b2496e4823a0ce45523dfc8230f7d0d1e01f8041068e347a606c7110bf51dee1ff849718190d1e01f877b068d303620d846f07a22ec2422c1d3106d0d1e01f8d7e868b00fc0208027002600442a68347068a152c0378845085a35fc0088013004e2114606842d1be930360088013004e21142168ee30022004c0138845085a403c0088013004e21142168c0d0a6614640f1879d0ebe30549b0802703c61e5482a80111ff220947f483e906e93056013853303c61e64436879d0ed21d7c3bf8795103a1d2c21684270a361464009801107860f041f4835f182a13c423680dd201233d47f48485065e0fcc21f844d082a06c42898505198a040412e8141254933160b480972716138a60ac51b00260f041e184f101ba10b42138519004e004460a810100d605a40258c7720123fa42428483065e0fcc1f8844d089606c438d85050dd2138a60ac0ff00d6002404c4c0d81ba147429985190656406c7798e011b12303460a4c21810a0f4c04d4c15a2aa1e540e980dd004e0cac60a8f1900961d240418f42982b00440ff820f21ae3d0a422ce67108a347a4a7c141026206c2422c5331b262114735851b0a6614647058e6107860f040f187950e960fa41af84251cb213c419783f307e230ec73284850906113422581b10e36141437481c109c521167348e0b07a6169c04281e30f2a1e743cc90550ed221b41d5809f0b8611b425181690d9e13847324757801601c2037c027002a004c0088c2100de1d5c6c98e690a3614cc28c8e0b1cd6078c3cc886d0f2a074c1958601108a39842d383d30f2616fc2bb8b8e908b18040f18795103a1d2c1e183c108da0fa4209840d001610fc19788451cb1252612c8e32911316d42c04825810a169c78447578a3a146c299832b1a4e343c6948cff0c021d5c8aa87950f3a1e6c828881d0ed221d431e863b0d9e1b5c33f8d231a2e209468a939108da0f0c2708d1d02d202141e9809e904b09ac12582c925ba344a3abc1d30a3a14cc127825904be345468b824904960a3c1648d111a26155c884406f804e0054009801100de1d5c3bdc8931a651d5e06e851d0a6614644448757182a146c28c8ea304b61dea1afc555070201341af47af8b4e0ea23bdd3530ef220743bd47578a3214cc662860101ba147428d832b1b3e093c130824904961d5c401882510ce1044209843f08da0cbc1e187af0aaa0e04026835f0b0225245c7839f0f2216d476c47af85923ab47698ecb051e0f4c7408e8d129e155c8794757859209fc3d787571bba3c341478eb725ba3a2a786c2c91d0a4b7473e4d9f8a3214cc66280dd0a3630643bdc60101ba1044209843f08da0cbc1e181070ef61d6c6cf93611da5367e6cf83811d99367e5c7908f07a63b2a662c0dd182b098c96848898c0203741958cc51b3e4b4419586011b3e30544444da9851e0802444c60101ba209444484110c7610fc33f832f1b4a09ac6d48381162d305619586011b3e037460a4ddd8aae494a6cfc24f04c609841248db31b4a09fc1478d9f1b4207542ab804b0b523772662ccc504b6098c6d14cc58c02037454c8381198a104421f832f1bc13316412879f03ca36b2037c06f1be9309e2aa83810b0501be8078d7f0a3a146c29985191dc603740138015002600440e981e326221e543ce9055103a1d7c874824f04ae01bc004804b009a33141ba832f07d210fc208840f0a2611b41e18c271e130f4c1d44cc59f2a3d8c6128f08984f3e647b48f0d184b0a3c124406f903a1e843a58027002a004c008832b0e92020c0428c25049209fc03783811e6a0cbc21f8411081e144423681f707863c341478f9880df2e3c049806e984b004c0088f6907860f0423683e9081e10fc1978f63108b0e044224b9d8b722e72610c51d0a660cac73380dd1842406c7798e011b123094606c1d3004e005412b825d181a3dec7d7828f1e32012c7a1934303c5309606e8027182530864498ede9833209460ac781020d304e8749154981b093c12b82491ef5302e1ec833a980b19d49374beb810a169c1e9904707512f96019802d1a092d3613a925a9673151c01d81e295ff40fc3cb4af98c1e2bb623e910495d3151c01d907a840b081460949e78a8a180c83d823906031ee43ca420598b633146068c05040a302a11bc69f042309e4327420581b6095c5f2854700760c9411b8ae9040a303c13c9395184d081663b81d5061a0c04187831106160a0459c8aed167e41ec1658211040a0be417d879d001e279c5a6804f036e46843a987e095d3))) (q (q (ReplayFast.packedGroup 6 0xcf43fc87610286423c5f743a589ca0df429c8f9918f215cc61183df006203ec19e87f90f3e1ef4654869f18c615cc1ef8031074a41ea3dec57307be00c4272837d0a7203ec19e87f90f3e00c4631851784ba41ea1d2c24f04ae0e9464b4421802a412a201c1d3106e435443043a5851e0d8618e82c681f70d847cc80fb0856337a07dc0fb197d0d861b080370a76074c07d84e5064e0f9427984f109ea100c6388cc704c610b4660833308420ddc8808c8f01aa007c29285fd0a520f1465b83a517ee440c13f82390f7a145c2d58c8288070d8429d81d301f603d4272832707ca13cc27884f5086a444463e833308420ddc8808c9901aa007c00d85250bfa14a412b83c519b6100c11c827f04010e9629d81d3064e013483d87950e961d243c983a506bd100e3de85170b4e33f21b0c0fb06c2315421a8c6a86c30d847cc8c6286c303ec2158c5481f703ec28e91010a9a337c2168cf881f74b0c2728c3717fe03d48109343066a317c0268381092e0c9c1f281d30a76423c82b87590ec21d6c33c874b10ce1e5c1af83610b0241ec32c8727049e098c12e80fb0d0a1d2444a882b086e100c3c983a521ca336a61bcc3719ca109c66f4c379f3233942198cf8981320043ce4bf9803e0f125f8c4f309ea30da5f4d35b06e52f9e01693a697a30a3c16346a3a0ca4bea272c4e5199515e69c4907a89cb13d4279913f18f11046216863a87cb153c2ab855507ca2fc49ce8c090aae15541f28bf10af2153c6398c4904ae097420893c718dd104e1478249003636a21f2cbf9267a15542ab83e50d4630e2208c4f309ea4f0a1f2c5550aae2fe409d83e517d22f441c1802f17ce154c284851109ca3e6463d842b01ba0cf43f787f9103a1e043b084110826040c0a7807500e206d40248047273e110a5fccc0900ce2fe25f4c5790aaa155c5f48c6f181209746244be9a67a153c7108579049e15542ab86a318721a7c2a686510c22324412b8c488d4715e41318c488af315542ab86a302862fc499e85550aae31b461c854f0af22f447108c730d46142428884f309e200ac624907b0f2a1e743dc877f17d24f0463d93cb06ed4f0606e842d020d388627984f5070e0dc2636c5550af22f44351869f2782448a2bcc5550aae4f242bc843508564f1461c4579a79215542ab850909e613d462b8579227e38846369311229631ea2bcd3c90072142435185550aae15e461c8c57067a1fbc3dc85110a9e31cc5f48e211922184413782492797006c1004be984fe0a3c64880db047115e69e480390af231225f3c4f309ea2fa489f8be68af314242bc53c98d464cf609d8c3e8af34cf428485110af24ada9e3c0571b514f167cc8c7a8b7721b42dd53c3992244fc6364c7b89e613d463d913f199930262ab85550ae63022351c5570aaa15cc3518c0899eb10a466646a38d462fe607a91068d471a8c988855519ea333409c83e527862fe406e8509020e1df43cd907b18914f0e2aa8557085610b45e892c518712fe601b8c488d471a8c0d68713053a15542ab854f220e33d48818c728d47155c2aa85090a9e312409c8bf1005a41ec3ce875f199613cc27a83710d460dec022807097e313cc27a8bf9227e2fc29e0c387199530261ef8c0898df13cc27a8c9d227e31ba604c4f309ea3022996c02d26594efe98d8070a77b1e843ac4c4989e613d462453bb884632fa94ac04b25294cae0eb853526550f7e1ef8c5ea77312ac3f8c4b7179d178e3f885e2a76f0b2487653a98052415a8e3c6010c751f063e0826887bf0f7c6794c89809640ba1efcc8907be471c67593a907b60f646729343197d4ea62d480330a7613bc27893b70f3a1e643b4886d25be170c0b486cf09be4ea29dbc033274d471e1e38c89006633ac29d91c725be4ed63b4879d03c5471e1ef8c8919d6471c1e38ceb275300cc29d8ce5276a4ea443953b58b5213bc27885c3095612dc25e8bcea7630c7411751c7878e00cc29d83dd197e4a9c8e353a98f3e078a1efc3df19e633541e985a7010a4ea467585352762078c62f53b189de13c43ce87990ed24ec29d9c38310fd4ec6436809f0b864ebe0b49352a75b05a426e53ab8aae012c0fa53a98066317a9d3c53b03c5475e0c184ef09e24da2633c38318cd471e19d8c5787060df46658cf517fd31262ab8555186f312489f8c56985f0dec891446f837e1cc418c90a31e050f7e1ef8c3e87cb13cc27a85570aaa30bc89f8c3687bf411c66f83df19ca0f942128cf887cb0f7c6728cd508de0f941ef8ceb027633e433f8ca487db20641f64cf589e613d48eb4cd98152335e0de8c45a38e03325e8c4f309ea155c2aa8c71227e32d21f2c7050e260f942788bd0987313cc27a8c7d227e333a3bdc0e504950f9609d86a887bf33ac61c8c4519ca0f947cc870d07be335c66f84230ef5335e1e88f990e1a13bc2788cc108de1dec5de84af09622efc17e8a0487cb3e6466b8cd9196e108c1eb84ef09e20f945d88bb3093a127c5dc82fd140131161f19152988711a43274c399f32310c61c8c41188a14d42d38cf5101e1e7c61693a58066078a0f3c53b03cd4e8e30880e504ea092a917d2df245e222a8a2c601228a41b29d0d11b0d114e7e4178784a73b0164351539b8a9e1e4a34bc69707554e661e6833ea72b00541bb539389de13c450b8bd3093e2f529c5c2c905fd) (ReplayFast.packedGroup 6 0x77414d511ba2361a1aa2cd2ab0d66227644e86d890b720d442d54578abe165a927d287029a493a65bc5e1196d1a1638f86290d093b46152916a86670774199861b0a61054e35c815308f11bc6768837f1d891a2e30786508d0f1a2c3788686a8ab1acca29c6290db1514631a80ff0875513e318862b159105ce0b984faa89b0ffc24a4ba9a1f21252590cba9174218c4590544b978e18c459743ef815a046c1f754498d62053c3c5c6d90f1605c2a23c63514a151163158629148d489691286da8dbb12e431a86dc87df0d5433183eea8873e7c7c6837d1f0151063948500a87f007c00d80c0a87b060c4a4543b9e7a0e0c795412982520a82786d2251e1944ae394862b22554fe640a8e5f070205da93bc11b088144ae25b92769ef744ac8ac4e9f8e522b7a40acf7b1d3e2054779494992923b8c705825b1d4505ce85c817282ef05dc9fc5439849a09f2a1bcdf10cfe37d2753cd091be20e0c6ea481584b6098c75343ef902a0fbaa1ac75b1dbd50ce25b846ea6373cc41be8f2aa54f4a9c7e5475ba6363afa3a6c75b0e9950c6249841b02be43e2a17c72d0a013a7e7bd8e0e9cbf397c74f542d83220fba75dc38307023aea949d29300d550ae2aa931ca85300ec19f541ba83635f2874c02d21d1509e07681b0a84b41446e94c498da2215a28fc5210a3e3122a11c02d17ce0e040269092a84304a414f52f5a5ea1e52a0fc6290d1550766be900b07023f9a7f6c5a91042170a6c3cd871fb20dfc7f6533580764cd2976d2ed0f312086434887320a21e7c41081e2a8373f24a0cc37f1fcd505e7c08d5b06fe3e32a0acf2b1e620dfc6a253f181da4fc2a09c1b71131504641a87e28c4b18943c9540f80664ed499c4cc580664ed400141878d4e16720bbccc51a52095c6aa417582ea061c0bb512d81fe44b2a06c2632811502e3e393c6a81310d463844ff8e4613faa03ca8f055229929d0d3a12015501602f8200a8070b142ce4ed584b6380a74fced51c12096c74f4ed99d8e36cc1e68ed8a8031ca405053ff899a1bb29fec16505b54fee03181fea18f431c03a53f9998a34f29fbd3f506314fb669993ed1d7d4fd644b8688a7e7196c68e4d739ae636241be8d6c889b0184226832ea7e30b4c1254e7f8e3e18ac34248019dc6095475147ab84b639fa0fac7ab03e91e963d28801213145ae0df916aa7df34f41bf8ed4a7db0dfc7664805900a14029f5c02b1a5d4fa61aa8442a7cf03941244fb987020e0c7dc516b8e6240768b5901ca7433e8433f900e81434e84280409d81fe383a001c0a1000602729f2d11b0a013af6448887a9b5736ac75e83d31b4d36ae1ec83cb1b554f8e0748248a7c301641ba4d159a2a0cea9efc57f27bb18843c9410982124f6e006809ea7b3036c43051b7805a46da8a2c42d22894d962a09364904700cc4114c138066304a689cf991a2543ce19490f2a0ff14fc83f536f8a6e4dba61bc499186d279e12c89e69a3b1c7c68e5131893a44c296cc03725b14cfe29c933ea68b09749a251b5837646d289fc0ed227d41960dc906498fb06f463e4c718a8e31c228bc0370a2d4e6601a9398a4df00d4937531986124c6293ac49f24e9499e0e49266a3f702b48fd51c182a647028f2c1bb23c9443e0de910ea2cf12948b34477894a11da27ec4e709f94f5e2a393d697cb00ec5f251a1836e468244fc325113d4f5e01d833aa7ab15542ab8f06a76714e49d953d38a8e10c463853d1810616a410553cf88fa0f0a9e6c0e1022d4f2e2af85610e354f26308826f0ca14e36128938ca5e3152c97853c78cb60a329e2c4cb24514f0e8ac881707dd4e7e39685b924ef49dc928539d82b612429c4c25d04c234f29b4c06106e54d6e0d0819903094cc62d683c4a647159c1ba51d380ba06c21f5c0a907d5472e0e180b10361358e6b191cb23a60e047e351cba39635926b1d3232396358a991d1d31f654c6e1be8ecca54f3fa41be900ca47735146848d7d21ae34ca4a4c9491ec7095c1318f72929325247354e5f9ec6096412b8e5e9ec738c41318f629ef748ec7bd82631c6d48ee12c82571cf1474e1c1837f1fc9472e6bd837d1add46de98d806aa27f069c0d29111a3ee092a833c4f5016a06c2832c49f22b1207e41e881e84cb08cc1324ed38b9a02a43f487e70eea206443e91b70199336e7328edd04c6402265bc5dd0a61324626383af23a6141c0cb819b09261c2c3d34c7d814e49548ab4c7b815217341f74c73811a12141e14c718076472a636c7030e161bb2454c1c711524a2c278923a98cb17348e64c49823e051261bc8a7243213ea0b9c1b902e5308e0db91e897ef1ca47fd4bed86ee147499148618c0608e23dec26304b63132272cf9919bd03ee07d8cbf09ca1ef41c08c5f005a4cbc9d3482b88d219423ded2c517fd0e967698a1282070f7c60f40fb8f7a20ac4308bed0f7a0e94272837d0a7203ec01c80dd067a1fe43c0879f0a2e040a5f6c139187d20ae27285390ae600bc41583df2662301a415c02f09ca0df429c80fb10552186272837d0a7215cc5f68bef07be00c428b80fb2419040e08184ef09e205a49b48c0702de31923dec4e506fa14e42b987bd00762fdc608886107bd2fde3de803b09ca0df429c813b187e218607d8837a54e0cf23dec7bd180d20ae833833c8f7b3144272837d0a7215cc1ef803101f6)) (q (ReplayFast.packedGroup 6 0x544ea898a98aa5b0dc4a4695298ad61c6aa27d44f2a5154ae28d83c4a94f529c7ca5015884610bc80a552994a22b1c31a8ae2aa3f15f45274155aa3e08940aa51e383b608820aac4d3039e071490b84d32a3e119c22d846509aa141c381815509de54ac1f3415585f20bac0c2935b07ce068c0ad815702aa08841f18d9f07fa0f14294824b23c654a452855278376220a8f1c64f0b3a549c0a182c723c6367c9fc9516a3c7478c15055278c9e051479a803f1cbe01fc02b82992056549ca278eb91e9e095c724552b865a0c44086812d0222412c29080bb229954a65208a49148a50b45275517aa2e2a92a93caa3159e0d5455d55258a32412aa91c05d06e5547e26981c508ca547ca91818507ce3444196928d0a420d3aa91c10d022204e406983e7065a412c290928eaa4306ec18d551fa42e0bd41174ebd8afa173c75e929e9da706ec3978ed306351ec62e782170f62530639394c0a7d3046c9f4410b8ba647e40858216a85b1734393857d0be621ec440882f2859541e09081448af3541c733452d806e15e2120c52d048150b640c942c848314bc1208024aa3b1464a8ad51507ed546e30784189c27384c7ed54678a4e519a9f4c65927d1545ea8b8a40aa3301fc029805907f9545e54d8aa3130e52b45404ebd9d7a17caa8ac32f00ba1e9aa89cac70afa2b12a88c0410695543e2d783bcaa1b1c2c37f85faa9871c9ca61550ba9560a8280ec1bf20391af62c785890d79542609082a0821720643da40fb81f633aa082c547085603749694005821600140825317a62e077a3b2c72d0ec9541e726837d1cb12e2e3968723171527b6258849913d9541621a920ca6eb00ac9ba506b893241aaa73c54729cd525e3949496970f1c9c5c351bd8ba646f2a81c02d03c954062a093a4a84319d4a1053fb8ade4feaa65d4cb285d53fe7d08dcb07b23e02a7ec55f0a961662a7dc059264527ae5bc89eb093e2dda9f0c56707e24f8241ec05729c51fce260883d0fe5537e25484b5179d39e6046848902cd375e2168dd69c2740542158e789c1b3834a6f8e129c1b10a421a8e0ca9f300e401d8e0a910f150c01c8435110e18faa7bcfff1fc20e046bb54f5855229720e6c1cd219929de0a7814d14ed15a62b481fca2c71cb48b185f0a9e72a0455182a914b153c68948a9ea9df2a042378a9ea12714ec1c0804d2125296e5588a830552296aa76ca8308de2ab2441c883230d53ae5468a6305522b6aa74c1bf03722712685c42f067d341e683837d1a153fbe1c1837f1fdd220e44194baa64f02249934d83885e108c6c153d780a243aa906cae90a8e00ec906514b8a86452a740c04b009a3a02721ce3d1c9210a47214f1781ba10ac78b51c995d247249eb54e78a7e14e477854e58a7615042a38fd8a9c715a40ff54e18ad2086c0ff4fa9a9c210d42158fa8a9c33e2c2168f82a0c701348314d29a9c2346469084291a515386a7084350856360aa70cd6d085a359aa6fc42b1dd15376300863ca9b73b04703842d1d91536629d8c88a36f012c8db5209a41211aaa6bca8115322a7c89c89c6a80f501c56f54d59212243c47c913911ad534e7c08d5b07063e7aa1dd43b1a89424e016909320f5431e43f802f218d1c5e0ee8716a1a300e421a90d0a957186ca5552eb81064baaa68c0371a31533e2a0907aa99b01340258f06a9971cb48cd4173837205ca8bbc72f22ee4622a64c49f1761531e0a69396a98b49b41bb54c3a85e15f48cd54c18afa17ca736ce6d08523942a5fc53b281d52f63978318969f19645a753358a8e4cd2a5dc72f0be145868b085ee9bc70dfc6f1516d8e5a45b2a5cd0a322f9191e32386a8a89b220c8c353e5833206a40695237a14248dc901523f8c6a48fa9e3c14728992fde39493e517ed470607f8268a2eb06840d4808f023d3f069e3818d059d3efe0de9174914318a4257923e87930f247df88a107b60f5c7e0512fa82247026ecd12f1bb10fb61f687e8a2eb025c25a9174a96f13441f354b5a14e3012a59c05103ed52c62dc86daa33f132c8cf54978e56525aa57c4bf095212ec5e954ad8c561c7c0dd82ab1132225e44b8ffa8e2f1c5c01240a18e52196405054ab81e2107aa54c4c90dd9529e6b0837f1f1552969f6825f29473f2c7f4837f1afd528608990fca93f03d413e543985ca50e2a4ec7232785201638f84eb1009526e0db93f6a0ff16a483f53658b524d92a4cc37d265105ce0a68172a92f1c7c5c4549584860bfa912c4b724491c5e38c871701d2509a402c6590c564aac446929e870b20141c254938ace0de2754ce1104b63aa2584cb0915f62c2c4538b06a92318441244b878e521cac5c34e3984b238e29fbc72b27ed523e2528b82a91b159c1b854858a325212a45ce611cd20f2c72654898a8243a2a43c72b0e5e2e9aa42c51b0bcd2d3e32d8b4ea907196434254818b5a0f02a3fc01100260302a3ec011022d51ee07682d3048951e602e8374a85b19641aa942d088551de25a8aa8a8eb0e6c22f8378a8e712c42375465823e519401254718a5e107aa37c1dd127e4ff4497546d90321fa2a34c35528d21402a35c55f0b3151a640b91bca8cf00741ba5465821e0512a31c2ab08dd1a160db8899112e1a12a30c5250a52179aa05c29d0536049c0ff4785a8161e12a2fc7db059d1e2e25e878aa8bb0534870545b83b6) (q (ReplayFast.packedGroup 6 0x3d64764523988fa52aa7b3d35925b93d6e0e495069d431b2416d4c678466491c93e923888170134195874b0e92102c96b406f87b201bc7a94c138b5e120c1e14889aa8e107a0bdc48502f6136a037c06f111238cc1e395109113304c193806f07a60f6c1e3837b1eda38cc7b2915b22a64c3c299851d1ee63dbc5768ea30aaa3dac0e98601072a353c5f38c670f2e1e4c3a7888898270f1c0378c13070e3d72609d5111c65024e30092b680df0f4c1ed83c700de005400f87fb0a36024c1ff95b89047098c6094093878e01bc00a87fb0a9615341a580d52b6a03d41c38ea31ede25247ae8f5b2846025c411406fab6e56d403383c701ea0f4c1ed8f6725f23a8404983492aee0d2c0378f6a81270f6c1e995b52b6e3a841e392f900620e1c7518f6b01263dba97fc54d0ca53d9eadb95b507a60f6c7508f5bab6a0f1c0188f5b06924bfc1c38ea31ed6024e7ae81d317ce0cac06e804d28461e5404987489eb715347b9842d1ed53a861e390f9088a3a847b695af25f23d9a750d0f9087e3a84ad795bd1d493a8675095bb1eb556f67af95bb90064b5aadbd5b5078e14a428e87fb0692004cadb55b99eda3d949e78f6aab6f0f4c1e392ff1d463d945f383c1070e1e541f48f5d0e960d7a97fd2ff1edd56d66a795b3878e24e2ad8c60f2b5f11f420f544f849e513aa9dc66b2a7552d6a5a907cab5b0dec1a455ab818608ba937c42f24dd07be3dc81d50c06036c3c9874903de21828e8c7e91032173405491d107c519b6279866caa6747dc12650db8e42436a972c60101ba4b928a6c21903fd062e0708117025a4532067c2d304990326064818b019d1a2639387e50fce224443e95330d1110f68ac843d104f209c42455a98e4a053c2559396ab4f02a495455a5a2b2486423d525fa312053492f54b18e4252c2ad1c5190a4a194a8b0d16122ad466e2e7872d233654e27d4c47f0831390e7d48e42ab375114529544bab3637d25d5cbab288e512aad0d4ab180924e61ca9222926f24e449b8024ab3f0cb4856555181be5542180c0df06025542acec0df13cd566e7e583d9201d56667e383d9201520f6388883d053d565e3149018a8e318a47d5520781de51c49034f599e5a3d6412b8e56a03714fc29c854320355656558857d155d564e1ec8ee0a5b700cc83d92db01315646291851b0b2d563e29385210b2d563617c864ea84f0c3c0929427168b19ac14e43898a96158c1c4859a8b7b06543f488592b1a2d148c385bcab1b1c9438f82aeab170a0451d529d83aa012c94e55898a824d8ca8054dd8aae16029ebc69b22f144fe090830f0e3637a415082b705b244fa1f7c5d307dd4bd62d485c2a56b28045dc84b71765160e2ab82810b06217c3d087b903ee002c11c51f1a3fe4b7a7e0c1d701061d227bac69b08d53c360ea93d69c770e4c8904e358a8a4ad4a6e488d8e463c32285c50b1c7610a471a450b886a10ac7ba41f581062234285850903ea082a446c1e3111a1e542879051041539fe29d8be723e2309a446d2f503c51f1615382330cb61acc3e2888d1cfd1f163e287d31f8142be25b90aea14754e485194bca363128c4534835894a480c8d888a6905b20d441655878ac60dc2ab9c7372315058e0b19572ab0b056c0e08184ab070e1cabb556daada0ff2ac0c4c9231555fe1548684aafb158c984557b90d24202abcc5210a5e192aabbc54d06912e862a4864a973b2e845ce8b8eaaeb0b14117557382be0092ab8c5d928d555be1fb83f90e2255b60d48454a4670fdc1fc870b246542560b290948d8f1b0c3638530aad717643d35569816a0ff2ab3c04120952f3e22d8bceaacb111423e93cf0a521062ab1c6d70b81558641f84c2aabf00d41d3880706754c2e1c7930aaabb1cec2fd555b87e651e25d1c4e909ce133c2698ba297d72fac31a9154981316a48c6481f98120d6a1d3c4ed09d20e9a206c4e909d6180420644c189d213ac30084250982207c20644c189d2139c36b84250981556600d90f8a28f13a427584290c02451c44555578dae13028a3d14708190d6e27684eb06b50e9e04283a6aaab13a427580dd081d554e3a090c886bb01341ae41518c121052043d051010e08340a88748aaa3182411c554f8b4e0eaa90fd3db0201319e3ca8be69007200c3cf8be68f0b012c6334443a85e487c221410b815a042a06cc0d901ae036c3c2554d8992073a65bc6410c8a32daaa5c30f0cd61c6a031c0632a9945162c785890a61408e81182029e5b552c13182591c5d3ca67948f2d0702350275dcdb104b23712698c16f22891bc66988ebb0de14fe60a1813b27f155362b783749a6334e4697837d1a61552e703825b1d395526291851b0b352e7e8fb824696432c84a238b170c562e7a95bc545256d511e3149446aa8f185c309871a9d8310947604ee588523b925d5cbb9164a18ac5db4355971e2eac1aa8baeaa8b15941005237846648daaa1c60d0c161c6aaa0c1bb112f1cac44b8318a47b16542fd44f98e4612bc31a86b3247a13e280ec72f203954fe33386650a6154f62e685f0a51306ec944553b857e37a2944d289019954e6396927eaa6f1ccc376436586ca4982a9ac72724fe212c426889110fa1a04a99c6f90be53b566c5825b1b453a2676a8e88aa631144030832e80eb105c24a407380ea0004039522f87b248baa97c54b2095) (ReplayFast.packedGroup 6 0x46fa65bc32d196d1c5e1968716a2eb0cb48ba528d865a5192454c32d11514a2e196928aa44f0cb494651ab865a4a3a88fc32d2355177e19685dea1a70cb49134fd5865a3f5284dc32d223d40c619690d29dab0cb484d48b1865a40c208fc32d023d009619680248a630cb429848ad9daa36d231ec8b10dae1d9c3b5887510e618f428988ac8f5707740ed82630f5558fe39a85faac7b0bbc117563b917e0bbc4625639a0c20bfab1bc635095e1b62b16d62d07c1069e0d281a6a44b06e491256358e4a5482940c1b9250158ce39286daabf3173cafc555f879a557a851c1bf214558c629d9350ac2b0574b0a4fa98c2e3ea2067c0ed019d49be2a1926e9eb70aec7ad415f8a76145a03ac15f00e92e2e3988b8a81770cb410788e901753dee0dc8f7aa44b1c8c912544989565122975c03325d5526e155949aa8ab1c94a2a541f8e3e507a410c54110414e7e259939e9a27183c68950f383ae43caa6fc4bb29bd58be0db9202ac5b0f9c26783c4816b02d43d3562b8046005c08b5629a5f242b2b13c20f045d56ae10795aaac4b57a449e546f8d561ac4359946eabfb1f8485e87e90612029c0dd855b05170a2c0ca42d18e4a54848d088ba840f0b3c10382d0ab4f0a8447954c78fd220648fc54bd806a4b7a144c1dd03b60a2215ec14d2bd10a2615e903e840f081c1445289a23a23ca475c2b703ba076c88e48e991d623a411288bc91d323a4475822311f123a68d888e9121d48f639d923c919712bc46551fd81524a228f1cea31d5e094c7054963a25212c44b151d1a3a254828d6c971225212bc4b148e991d60894474519f837652f2453c4a5114d23a64758465044e1484293859911d144be26383c491d3478ca338521002e412c47490db9ac623f2474c01d002e58920e2c1c5233e132c482439f8d66129c1cf91ac91c7238c47088e911ba16e4499c1bb2bf9238e04b81b511c6173405495a721b6251a471c95f1e1224ea1f6c93305da44bc1f68097036a238c4af89592b5224ea897c8c911a623348ca88ba926724cc46488cd1176231446184a92c0244bc8c3493387da025c0da88e312b224ec49984a90e5e531a471c5cd0152569c065893f23fa1db21f6c8e111c623742e680a9073e06ec1f69186a3c702fc2f291e2905b20b445350538cc6414ab12c46500fd588e263918aac431acc8ec561f8a5e148432955f5895657d2b0ec52f0a4220aab01c1652c05586e16282c10c9d58663959288ac2f0cb435e90e6ac2b090c16d56138bca5202b08c4451b3d583e34786990e3557466cf95d11bd15836218842b1f49582e2ed883c8ae3199c2b856098336068c0c25145807e01fa884c72522120c5a364c32d0d8a1b248a256078bb21cec35385faac0b15747864bdb894a12f42588bda935b06e40db81b51359580e0ee86cb05b558060db81b5118957fe24a848f0d7e138aa5ccac3139a2a1ca198ac89eff0e047bf4d5f895a11ba6accd5906fa357a7c9c37f07063e4a7fdc6631ff54a06258945c8c8f1ccc3234c45815231123e6c7cd0f2d46c6a5c92809e670e0c799519d8c620aacaa0418d880211040c69142a1d718a480450539ff620b48d8441b8836065c482c6ff0a0d0cb6196919d12091d363a6807090b7196442d88a69d7b375475e8dec9ff7100493b4c27a0a6309a75ec4291be91026214900086af0d5c20490ea9c57127c7fd4e238e4e3af2701ce031c460964715510b837a442aa34c5d328d157f62e68882abf7046c3a955f98e5e17ca049c033012548469089520abef025c63e55f58d621c9436c47d58faa4a1a0d3c1a70e3540fe335829a8f770a04aa887bb207e52caabdd0512af5105627584e908290c0e1838303055947ae0e98033010a47aa93dc1d30a82169c93d907aa5a3151c96855f3806607d2af8c02d0a824d8c0f155ef8b4e0f2c2df55ed8a7e16fc83c887ea9671574a5955eb8b9a530aacfc0a724ab06f40655219837a49548ac5163837a458a198c4b703721c8c8b3921922b10cb6196833107c14676198959e9d773bbc75282551d65214675d8dfc8ba3494427f85d0902746744098850abd303fc31a878aabcf1a6c90e55e58bb20fda8e2d20f238a47d2af1d373214e03b483055e18cd60a6c8a0940a9ff705340dc872920ca212c423884911221f4c85b90a102e2094c12d8ffa913b1ac48b3871f0c5220cc44e55df8c2e1062aeed5110309574e2dc91629db3574c5564dab9b563b62aedc4bd140d0e160de8384abb317444e255d7802a004c0be8166890f1c6c2438888abab048415d95d1053d574e4e49433156557462b586752611573e15d9420ab9b271c27f8a6cab9729b43e28aa4ab9306e424f8f7aab8f39ac21590028937126c25a84ad142157161f483a8ab8712cc2568ac89eb31764a7d4f2d9e5a3d62ae0c4af156556fea198972906f151c41b55bd8c1e194aaddc47d09b9539626690609d8f5394a738ec70a6a3b12adcc6410c8a14c241bc03b106d4cde3cb850f266d02de18880b7011a06c2adbd5991be156d61bc85230789026e042809aa92702d405783c09a2b00d429c85571a2951064c282a9130150162ec9492868b0d2c1a28348a2e302a48b89359902e54e2987c5651b014ade0de9440a4fb367c9304d81824250122c1c60304aa160a002cd81000904a633a81288bc70e0c2f193b29eb3))))) (q (q (q (ReplayFast.packedGroup 6 0x173c8bd8c7b01ee47ec8b688e9079e0e841d18329014e07441039157224e31f463288470052013429a85551066170c84388690d6a021c2058478840f23a41e781bd093e11cc23a8207241e1dcc426942e840f0ca40de88e9014e1cb427385cf0612466ca178c450a6a211c014804d217a1f4c42b8f67040e085a1e7c3a3037a029c39685cf21ba47143da90bd109e1dd443b915920ca033495685f3005214d482f40f7837e071405683d122f6008c474872d0b9e0b443da888121ba4ab42f9853501ee0f3c1e98c7c87db12d4afb43d192be0bdc49d42d1909e54e20dfc0ad11a606fc17b88c4837f02b446988c9004623a40e285cf225245f40df88830fd21f843f38819217a21f48fc91f52bf20f3c29a82fd1176127c07bd30720aa4122056c023015a03dc465912881ef231417a88bb05a258ec27f88c2815b071401188e90b9e06f4056916d07a203dc1f6893a81ef23a405383d1096e449c2e79251108e42f410b804b0fa606f4396884f02d216dc273830927860c9c1f6946f10b203dc0a6820687db0b7c17788ef09fe23d21e8c8e90b9e06f42c380a70e5a0f441f685f511d2029c2e781bd0b0e0fb43da821721ba16cc2db872d09ce161440d8777019a032c02588b30ab1161647480a70b9e06f42c383ed0f6a085c86e85b30b6e1cb4273830903a245ec63d8329011201442ff83810ab2483c63e876d093a1b4c42b91ed0cbe19742c245ff837a1cb462245598fb623a418481d100523d9c96f86b30ec62164043820687db16cc0de884f0eea206494180cd019600a48bd80850d2d0f4647082f5127502b68bf802391d207142e780ad07a2029c1f685590046256c4a0896f0e5e549c0dd95211da616e42ff40238ab20fb447483d1014e0714056802311c22374471872f0376548476985ff8fd21dd440c917b0eba31ea011c55907da07141e880ad00460074010801705d60be40aa86050c4e1c842ff893b126e16e4a9e8879110a1b7449e462791d2029c2e7895f128e255c3979527255254841e994c68bff1c8447480a70b9e0c240e89527255254842dc85b70b661fa43f08931129a22dc3ba8819217a1f4c35984ed0fda45ec86e821710ae00a402580850bfd181647485cf125a247c49085b92a4d17fe04f8207010e1d8a2acc0ad05ea235a1f6c2f7015a15641f682fd11c1156617e88e487db23a41e880a7038a02b42e782fd11ba1cbca9392a92a421fa440c917b073a0f4c46f84d107c50f4605681c51176232446783d105fa234a1e8c2f5118a1c8447485cf05f222fc1e887e90fce206443e91f929760e742dc88c709a60f8a1e8c1dd03b60c5c15182a5223a2302056c8bd11d207142f4820f015a03f617b822e815b071405680fd05de06d447a88ef1236053435987212bd2242207ec1c511d217a4b1340ad82d2071405683ed05be0bb41e880fd128e1cbca9087e90f1258bc4b243ed85da234a056c0ad07da0b9445f43ed815a1b3c0b483d185be0b941e88922815b07143909603059205a447485cf06120b7cb0083ed0bfe232446688c509da02b40a786b109563ab418d88130b6e1fa43f087df103242f442b9143237a47d42ac86048bff1c84b0185ff092e12ac49f895923a2254a2ffc7212c060b242ff893f28de053cb1246058c0a43ca2ffc8e9014e1c842e781d12a4e4aa4a9085b3012202543f487e10f121dd440c90bd0cc21fb486e82170096374c3d6800f064e31ec45c40f7837a139c47480a7061222d449d892f0ba6580c17682e5127e251c1e8814f093e4944391946f01ee44c207ed60305da25aa07bd49d2536211cad295c90b4e215c31986270f560e8c07e80f70ab23c32168d603119a127c0a782df05da0b9446288d3117e1cc4237929b04c257220e2c2d104560e7c0e2890e873f45fc47c42d1838a0b44473839f05ea250a1cfc96d05fa46b2168c1c512da0b444b882f712c6250a168c4b72252250c17782df125213fc49a41c5838a0b4417b88bd11ae23e41cf8097232224021cfc8e9014e46cc395846712310b4645e81c50bfe0e7c17288e9061207740ed88f9123623d446b890703761c94168814d0d6613b42e987e90fc24c6442b81190cae57f4ad345ff85de0e7e1cf88ee87a323a42e984ed11b606d4496830905fe247c16496030e4a468449287e90fc21f8c35884ab1d5a1f7c40c90bd10ae221436c853d232e46f48fa85590bfe43ca1cfc52f0a42194c0ee962b1291071617e82f92c3e05540e2839f07a222fa1cfc2f5073e23e21e8c1dd287a48a21cfc2fd123623a439291b52a421fa43f18819110a241c17588e923f223d448083d307a258ca0e2c52b00420bf417a815507820bac468895d12aa24d44b889432c6a1fa43ef81c5073e259a2c9c4cf02b6070a030c06123a516362c9858d0a6142c604b90b0a1a7434c0c256298e8258a486441c383860612b22d1291511590e05e8024ac8306f445042bd8d660af2ae9d3fb07f6018aad2c14f03725692893c1bd224d56e6000800b020d54fe29385210b3554a62c786c90d8e059a98bc7110e061aa23d2c1d3262d1d7606680cb009a00a404280710eba027a2c3c4b32ba516163d294b28a13161c2848584a8cb00ac0384ffb8ace54a2416c82d1ff50cb619695b8a40f0cb490346c7865a1b1a0b1c32d02c51af619686bca51f0cb4a9f51bf865a) (ReplayFast.packedGroup 6 0x30d412787130b0e32340d683df053e490c164866087bf0ce4640849d19ca0f2c6598c5104c630d40c18587191a03942a283df09e213cc60b8ca9049e07a42b28c6f0da6083c6088caf00664f443d687f7091a04e464d8bf508520dfc19e4661867232042c38c8d079632cc6288263186a0f7c27884f3182e32a42468c9b195e198460846d3a8fa07fa1efc339079632cc628826307be30421e5c3390b0e3234127849d19ca06b4279871309e213d4308877719d603ec0f4829f0492007c00d8c510dd6496c28c851b0a9a0de41e28c9b195e327464f83cb06fa4cd22c3c6d30b0e0ce412b8c508b0f1b4c07a8231093a33941d685868da730fc62f8259093a33948eb8cf88cc310a487646499806331c1bf8cce8673093c24e8ce509de13c432487bd0f56411c36980e50dba318c6358bf1030604e426d811717de0f1c0138041009a3154330807108520ce236ec7bd0f561b4c0728649049e097c61c849d19ca060c27784f10272136c08b8c03078e0104663837f26691b4e36986dd19311ef632482a301f61dde3bb86268c93192424e8ce50f561bac7cc824f09de13c426e8c3f02d209741298c0718c6313401886110ca615346348c55189610ac91747ab8f5631ac1308c2c8f57097412f8c468c930a8c38981ad03d20a7c0ea824f093a339438284ef09e2411c3bb86d30f561aa432e848d0f7a097c67d8c99199e331c19580e50aba151c0c1824909ba136c67e85fd19161b3c1e386488f7b1ddc3699047049e318c6358c4d18aa490c21482c9180e312c8768c688f57127467282a30e2606b40f4829f0eee1b4c12784ef09e204e4891837b0f563134921818305da13723d5c2a30e2606b40f4829f049e097c64c8c032486012c01682c900e233f46148c8b0eb2414496e4785807a045a3bbc49d23ae33923b1c25b26911d760168e348e1b1ee4aa846fb8502554236ec25f18991b4e12a825118d51aae16d82fe8d2f15942cc466197e22fbc1bf8c548cbf32fc1bf8bfe8cbb13cc27a838d2b0d19262d490868c6715f44eb44e5844208ba24ec4e5093a13bc27889cd1586127c56044e58c6613bc279864909ca0e4c7ba44e58c6619242728427187e03ec0f48713035a15341d082a10276197464a82811949197627984f114be10045304649a7761392321cceb01f61e149d944e589ca18ce382870d092e1bb424e86430c664e4a321c4ef09e22f6c321849909462882321c4f109de2f6c50e84af143518ce24e84ef09e218cc7658a128c6713bc27893b88c5f00dc98e4627835a067c34d912307320512302c5fd0c02180c8808c96893b0bf424e8627094618142778adc8c4f181427784f115a5181624e84f1095e12648bf82fd05ea2e1224ec4f11582127417e8ac8893b12742778ac28bff17d45de8bc509462eca2fac5f5095e12645df45f5977212745d845878b0e311c61682591861161e3de8c9904ae31aa2c2c585096253222c2ca05093228022accadd0c562b6a297c6010c0633049888c8e8a570c3427787370d823fea255c29f05420adc125447586960d24008851906e911ce31a84bd0db1102e264916e87a3198c93b43cf9d52098c71c43a38c92190c29843a1969a54ec814428d984e4b5a132c26125c902b61398248810f427484a40238f2a533a010c8e9117a029c01088ef05f20bec17782e511ae246c47c88f52c0246840a687e1004623a418488eb08be23cc48584eb2bf5008e01088ef05f2235c17d891b05de23e48d087e9109e008c474820f24a2243c233953f2aa608ba010c0ad010e00820e2c32f1ac5021e151822b11f20a941034021815a008c010852b010e08ac47c82fd05d622f448d88f5037622643f18885038a2404119890f2452132c1e19628846712cc89441c58d661c9490b890f2c6e24220c9cda51b9e09646e04087815a17a4043802307d208ac47c88bd11ae06ec18a87e90fc21f8c3ef87d3110a064c47a960305da243448d95a92bea465c2558ead012e18cc41290452105064e3c481bb11d2029c46b824f061207740ed82c9029a0bfc39a819311e604a448584eb032a04641509113092e43844844193829a06ec47480a704660e8416780970dde46ca056c8e9041e22f413281c511e608bc056891505be0bd448d85cf11ea235c39086b3046605340da81928517098c716419391d2029c18482cf0fae1f6c3ec87dd0f8e1ecc2ad828b03261bec146428b851621721d0c14d0466491c16786ab0dda125c8708951099a2582144c6bf27fd07160e288e9041e2464144822e84cb07140ee81db0546099481f891884cb0994474820f045e22f417b82f5122a246c46b8721036a0af4484426591e60a9447c82df11e907160e282a3054e081e0ee81db25110716474820f276207120e8d32d17cd07160e8862f0c56021c0e281dd1d5e09647a68dc100de3024a8041d1810e23a410781dd1e9e08bc0ee81db223a0b7c479823311e907160ee8f1d1d1609647934087810e08ac127852f0a4219440118087117a23e42ec85270e760714398890f08c64f5c2fd41c58e76093c47c85d90c3e13d4a9087e50f86071448d86e105fa0bb4aa588d711ea242447980ff054a09920e2c6cf2c3d06fe39685f281ef029c8934087810e02b6474820f01f9021e127961e8047071401181bf26b245fc0e280ad037e0f4401181bd11d2)) (q (ReplayFast.packedGroup 6 0xf22637c70905aa0a82635c8bb079131a632d957e98071b8c6014c638a7614b262fc19b11ea416a62bc70905aa0a7262ac23b05b5314602d8200989b3ae474d825b1c0930e661c8d070706378a625c00506e5311e29290f8988b1ccc3464c41856e46e261fc1b9036a264261ccdd11bb60e046824c35852606c2338c431118119b646084352025090633686710a61047e298811f048130c61c183811f6a3eec2128fb68deb06f4b2086f51a3930be9de8070985b0cb498b4c29862222e48614b4d8a462d32613d00f0cfe402a60fce771caa0e0c6934c11885610d46fb4c0989e643e2603cd911b3a10a46ca4c038dd206c25ffc4e32b760f825facbf5086210cc7c54bf59f0a10d47d54bf1885e39125f7c8b906e92fa65f48e531a4a0dfc72e4be997d20e0c1be8d1a97d334641c08e4a977f396c728837f1a452ee66ad8f9f07023e325cfc6730cde14c2249c6c702c6124a5c2c5af03612d36294867694c337846ea837d1be1297e796817707062052502c2591b85280634a86a5036125c60cd81a911ea05124b7cd031b8e0dfc6e4496da6363cf24b5cd871f7235ac1be8d7092cf3ca44b38f331a85259e1be837f1a8d259609681350359258ea1b8dca8b0719fc29b858292c357fc26d495f8e121bfc354495d9286382a4add28f09392566097813f0359255e072802492ab28ac54294691511254e2a695bc92a317348bb494f8d8e24c24a6c2a914a11a8e35192a28ba7174c92549478f3a0426018877f0ed204224a1c25d04c23b8a4a0d08d2ac524fe01993b5013700cc04d493d8b4e562249dc605049124de0e981d51d05007600d801d00321624a9449358bee51aa498c5af078924be24581a6902754ec483859b0ac2204a496c6c7092524a618686c903612496042852e876f058c1db808e9247248c12e82511c65248e72082571e8d058676e816f1b5905760b0815d0049248604683c2923f056c903491b824a03ca486d1ab01a5242e0cd91c2920f0c3c09081ac91eb043c08a80ba91cf071c05981ac91c755a4a8c48e1856e528246fc3872c21237625e819e91b7151ca1448d38176088237dc2550df5017e02f805b035923460d190bf204e17741fe48cf87064832466c04d07025192465c537206d232634f85190ca1231ea10841c918b096c9ec48c3a40a183c22e8650918323044618e71085e393a461c423084a395a460ce6d1ce922fe35990ae917b098ca8248bb87820efc2d7849083c315040f04061a05628ec52882a9147d00160028060917300147fd48b7800a434a45ac0052c2d22ce002960e911300145cf40b7800a02da243c005090d221e0028888831700140c545c5800a171243cc005129d21de00295329027001489f47ed800a509a3bbc00529891d8e00291108e370014aa34713800a550a382c0052a591b4e00290228d2700148b4468d800a552a32fc0052799197600290728c9300148e54643800a4f2a313c00521cd181600291f68abb001493244f3800a49b202ac00500a9087e002821e89e3001487f44ef800a1a4a24ec00520610ce6002868c81c3001407041b1800a1c6a0d6c0050361067e38f945282070014030837481f7158c985400581f60014081819e81f7067c24e8c3f01f6050c3138cf9086a150c01c8ca5000a0dec19c81ad0e26448c33c92e519be4c4464a829d0c0a4af48af828118f1127609c80fa800b067c00280fb07321572002c4ef09e611ac0cf833501f6190c09c800507fe30fc2158776800b03ec32181390cf213cc2788005083217f461f819f0672434467c4005833e0ce424e8ce509de13c467d8c410a86221c01c84350d9e4eb40024643833e03ec34d855d99d614e409c8762833f32fc0cf80fb0e0a13bc2798713072a11ac95981430d51079e97481e68a5f455401992e889eb149428e859887cb15743c9419f997e4b1407dc0fb17fd040e62b8cea81f7040c1bd80fb07ca317c01682a306721c1427784f30e2611ac33c86a9220e1974823848d0c92151483d879b10ea067c31d84f50cbe32d227ac37f19e9067e297860106fe3332081c3e50546127467284ef09e2040c26d8183220d040e62f8339078e472465f80fb0da633e462f802d0672151483d879d0ebe423c66540fb833e03d408184f109de1274672819f0c86136c62f83e501f60a8c0d684f50d36528490e8529077a42b43f64643878e317c0cf80fb0fda190c65f47ed9f320ce427787130cba1a6c904837b239232fa07dc0410a9a412c1bd905d01f5067e0cf81ad07ca0a8c0a243e598be32945ff881307ca30bc3f643e5805a0ce433c86a719d60f941c1931c9027329499e8bff1026307c67983c7005a0ce48aa879d0efe1da443b8169243d21de19c83c7093a339427784f110ee4d0c26e86cf231e169c66a4877878e127467284ef09e24d4c19c91550f3221b42a092f51905204e24e8ce509de13c426c82fd09b51fb62a3813b0ec730fc19c8f1719be3e649888cf90ec632523ebc7970f8f1d3c99447bd8a3a165a3d5c02d252903ee19c8ceb01f60f7e1ef95028ec7150c3b14777867230fc67c8cdf229632fa36ec60126551986292865086730ce409d86608da713cc27a8e21070e14645f44661987e198467c826318bd198619c849d075a33922c3c3d926690f7e84883cb805a012c038433986720f2c6598c5104c6) (ReplayFast.packedGroup 6 0x3d747a9837d1edd4d261f383e1090624c2939d27315b54d0e5ca846f16c54cf67b782571dbd4a7694e832ea65b2e6c2378b64a6573b6c2158e0aa63b3834a6d531b9f8a472476e4a13a9be284a0b1c16320bd4c463178e68a5d33b5c1e98ee09a37346c75143b787ce0edc26e52e5a3924af676d84291dc54aa6a0285faa54b1ac48e5423395922a1c1198ac293cf037c01989e6a53b438c45c4181830205f40d645dd87f255a42ee8c72a5371b8432150d18d8e12422d8c7110b613d2e07490d091833ebc12c8f4a8ce32964ae58aa28cdb19b446084330ce14a5639e87370c9d36ae6d5825d29153a267448e989c8f391c75a82571e9547ce29d91f303c54a4e301932a877b2e141de528f947e45ac52652898dc2194a71ad3cf0a5256ba076c0ed01d238d4123528594a2547c5205283ab2a2a5293dcb85078549e675f95931b5949de39986a8a4db51843894b858b5a2e12934c4dd07cd499649893310d1918f6219863ca4b716b42d78a00a45f11f41bb521fa89e48467e593351dc5481e75791011f023e8ca048e40a40b3cd498485e1016947ae01d91eaa3a7474c54751fb8afa29f28ecc6f723b147e6a4091f7982606c2339c673234d47d65528a6d153e22fc4e351ed8a46146c2cc4e4b806a392a8f5c033006e3642888d11107cd1ef629287bca3af2a1c8b58ac28c6718cc4ea51d38afa2a428e8d0e309e124a639d89288ebb097c3ae4265885a09928e5c49f2b49471625e945089570484255514187b245025eac4b517a9470e2a092f4815b184405651bf815e034a839c61920e52f7e3938bde91cf0c4447348e182422382205c73708153aa630c8ea8a35b0e44abe40758d8601d28b6c47d07ba146c1e1801f0a3a107a278c1e909e145a62b681b0a29706d4908402b80564a728a1c32923d545062d495eca27f10b497240d9860e036244ec4a5113944c625a87648c5f155c317512fa7aa1602891c4b91441446e5058bd51425445694c80c08c3b2ffc271861d192a14c2888d12f07c1441e00a8692a203257495250ff9f02390421a8fa29b3b36741f040cf819e09f23dfd3910f7e55425c4cb8916da12e45bc4b8da92e1c8c5c64f91853a516c4584ccb9996076c14c4caf995e166a5b7ca4315060aac5584671884e19c47e84b4b877a0efc291801903fd2cf6a2d91be929b3e4459e8af7129a2c1259ecb3d16963b445b74b3d85560a9c59e4f9197862cac1558b6c9abb3e147c8837f1ab943ce7d08f8107aa3e727ebcfd71fd60dfc6c250e7958e53d454350d3955a45ac54150d181da06b2610cc2123fe420a47ccabf156a29741f78a3291e723bc47982a511f1430e39d86a88f8b2a4452b8a6b15261f1451f4a5594d629541548a7c85af296c71c41a785ae069a5eac4bb097e2f52809ca6315ba293456d87c514f11a0e38f862b0d0524961e9892496e312bc5b84fcd95122a1452b83ef145519b6809866d1f9a2302505c4f724d2282a5bdc2f9058d282e95a84af0962282a259c4b3095a2dea85fc3371975090612081b089df1af427750b39b02071c02f88e703fd424613e82e9049941ce16a8246a0bf02341df505d80be07fa824c5910a61411e16a826b0ec5411639486312236446281bc71324390c5e32c872b27ea0c5a818c72b062d408e08a810f00493fee041852e89e713cc20f4fb9920e4fc488e4fb7920e0234945415d861a05720f3c03303cd3ed6976907a9f334f940a24f758baa175c1d193169ecf19d42354f4fa522107464b4f3383d207f4278cc7709e13ca635891089e1b22e46454ed9865249ea765c3811a65124e0ff8019129d0dae5528a9f096e271a0aec15d12b10da61b4836b09253ab693c89cc811f068404788b09d530b64076824c9243058c4904e779a22070a73acac308de2a1a738c23b188139b625884af13b12ef6a748a5715264fcc548458589362ef45d984a5140d126e24d85849cbb12ec4e94e5b9cb6272425689cc9cb712c4a3b4e57873622e4a3a464b8e26192a725c0391b1538e676c8a829c6b0c340d64c8d8ec618140728c8c9c6700b49494e2d8c522a1a710c9d713820aa44e24e058e0e1c642fd449989322872606c7011819378e96286a89ba3093c3274dc98a3214943254d9d878a12141f34d95811a058c1e24d879fce3f241be900a84cb00ac1324d71a22a55426a3c30f0a622e7c302940a9a872cac2378b049a470c9cb024d1b8c063b8a683ca8122fe2a7a67eca8122d62a7a67dca4115020a9452c4cf9949228ec51283ef148933d656e917f152533ce556917f150533ae582917f16550d360fe81fb0a320d32672ca6915260aa457149f5972a2e644fa84b719bf2e548948b62975b158433b4b49838e32748924af396922eec57983ef175933565b1916b172925764ae89439286097c7354ccd999a333e12a82611c65333673582531ee5332e5cf829c998f2e7c8dc4cc18c9e1b9c652444f889e06c265fc19d0356051265ac643216532ce8d1802518de5852657d121250932a653c86b315b92f7e394871f17bd32963898650993f397c796837f02ed327608a928c8d8b1b1416d45b18e1216c264dcf810cfe3f2a64cd1410d5219ac10145b18b622e7a64bc6cb27f932561f083e7076a1372647c71b21f132362c986cc991700141974c83803e0302640c05f03f531e637186bf2a1e))) (q (q (ReplayFast.packedGroup 6 0x26bc5cb8b91233a2c4a1dbc5f90bee32fca838145023a0edc74e86df0e261b12302c06508b617e48c584c708ca4de48c88ba10456485c1e385e9126e52dc1648605214a4b243259477294a29445238a4b149226fc44e8a528c0b24dc11580650396541c030860494af443448593fe926f01942fc919108ca4de4aa4918b098e0f1c0e5845b0bd20b9436686c504e244745d695cb0c4d1b1665f95072915192eaa18eaf1f423c944b785412af64b72302c0650bf2462c26391910396116c2fb85e9121632fc74e87771c862fca1dbc5f90bee09f4302953304990b5ea7f94da80cb08ac2b985e900ca4de41db82d708d64874a10806129fe56a417e8bf314862ac4556904513910b5e1db8065045611ac091942129420bec27188ab05ad0ede0329379045617e411683e707c2125c1ce846b2842192c90e8061076e4f9c0c1935305da0a2473a86c529d211bc52b8a8b138a29ac91b8a3e876f0194235942104560edc325c06508d6508409183e7092e08ac116824f2942351c17d82e521ce388467294eb135a44e449b864a9a8f17a412783c71b963e047d08eaf006a552a5f9cfa11e4a16a46dd46c5951a29e45698adb13221caca90941124b9174e2f4958727da50549b2941a876f01849bc921d0143440494740658456117c03283b70142174c0308b6f223a37a433788ab0ef6060c17684e28ba708ac2b994ff2a7d02861db8065071a117c113822b0bf217dc2b9822d121632fc1fe903701422dbc856927928960e7412f85d2814308b4a7f80a0876f01941c6845f0b22162c1bd8227045617e42fb822d00420f9c1f083b7026a060c85286c500c24bb46f48d470cde004c1d880c11f711b161f390e50306125c1f0822d004217a45f994bb1cea44541d883fd075e14c40d186050d8a56ec9fe5115a14a04d41169115251e03844b2944f090a02341768166876f0f841ce8065071a117c1bd8227045617e42fb822d121632fc1fe9037076e25742e943b7997e0f9c24b85e929764a3c73a944f1c860a24a404065845601941db811305f651bc64ad4ff1c710ede22f85f90bee32fc17d82f909c63a74455827d083a047e3368aa880cb093c22f822b078e019408f8113021e0f9c1f08497245e0bec172827b04e20edc88e822b126e33d4a7594e92252192e47d9496876f0deca5c92e51f01047e2c885f90bee051482d8cbf023a0b9443b827d0c960f9a032c38d0b22162c1168021032e06640cd81c1026a019402182fb192a0edc08f55cb9836572662d8cef27e63212adfc971044136eea7f8eaf1f4256246dd55bd8b8242340f045bb8b761e62addd12920d72a2c5488a8920d629aaad4d4ff17563e8aad3c0e50ec553d633f853704c944461978c8b0032059a7c9c37b2a1a432470287051ac535661bd874107c243246068e0529ea2e1400c91109aaf355c7c98d58ab4b35fc2148d76803b16542c4832f003a4f2aacac41d1c8552de90b94b705fd55fe800842b1cd155f66f6842b1b25552e9b195478b523c92aa1cb21297554fe5588a83062e2aaaa9ec447090d54ce5d682d50c4d19a63338668aa5b43e472155298302138aa93ca9322d62b727bac22d00423dd4aae551f8e7608b401089290ec5525e11685e922524784a4b89849eff13644554e49837a478271ec5a926c512762c7822d0042162439d869103621b1c24e926897eb26144c895bf132d2fc65fa8e3d17e239226ddcd031b8e36ec017950e9aaf3e1c7bf8d56aa1f16a4746550581160f0aa7ad50d1ac643245f754df8bd2534ca7f8d14a9b7505c66a5079a0f20ceaa63c5e91f3e3abc29d94c717ca078aa64caad156627249128a6e811f06a404754c78f2e1d3c2c085571df534567cf8f811df634546e554c581ba00aaa5dcfb11e4e3e2c6b091411b9d525eaec8a6a8ba729445228a25149a25fc39485d2a4ab089c9fd50338552289a6fdcdfb0b0128c627d903324aa483c0538a30a6c715049b1907a9a2f35841318d16a9172eb431354818e36106274ec7131741355674e82551d9134ae6aa825f04aa34aa6aacd5504a234f264bcf451d5609647c544df992e137aa3ec011065d51de5408a4105562a8a4a0c5411282078aa37c59504560bec27188ab14b6514e138911ca5db018408b8121003603948d18298814326245568ab1155606f40504cad87b6372a63fc5412101303e97681e297e732ec6078c7f195a45045f953b980364ee2325c6eb0c95514613d90e48f9b0f4c7cb42b5856a1f3483d4933930e2a0454b893315414656552919515395106278905c88a7114c604536980c64da2a1ec74123494eb69d68f46a86f010432f542994c62b6c1538a4ca84f297454382a5148d502613d864ea80b30346f453ffa7960ff29feca4d15962b0c4e98a7915a630fc41a53f5812e56229f9c5a92b114f665518a59054e29029e6d44113294f2e2b18c8aa7870ff405e91a2a77b2e7c14f5369a8420dc49b4856b053d4eee2f293ba8cd319a419753bb817e08829dcc01902ce017a9dacb9f05354ecea058de6918f231c979463f9e96093231cc0412a5d143631f850d0c714eb67d182591d5d44c62e79130a727017c8d14f2182f2017a595cf4b049526765958b2d224e267224ccbdb095e1262744ccbb040a0f646774e039c063a2412b82631e414d663ba90c4a6a70bfc64b84dc9ebb) (ReplayFast.packedGroup 6 0x98c08241ef84b607ba635c3c718d53ede0da915c9c93071c7db449383b6124a24cc70b208d0e961d284991c9151167ce8d79201240147f18def1dba00a433f854520ad43de04192df21ee082aa05c0a3224d50168128f8a811f023c14e48cb8cfe232a9ffc5250cde502a6b4ceb9266a3e2a120c7010481024e76e90091bde024c7fe4c9b99363f1a6b3cd671ad14ff67a58244a7af0d1c6bb5365835e1c643d3534387023f8a1b3c3670bc20fda1fcc7a707f217841974cff9a0233fc1318d0ca677441c21984251cc5451602b9144a5db4bb4980c031006e36b2976ce0b0066364a972ce0b1db610b477152b5a20e3ff42168e64a20f39ac80184272011406e6bb8edb1fc239fc7ff4da9a8f6441c1224b9f973e0b1a612cc250a4a36a202ac17f02f20152762d0710af13b06760901b1d9214dc7624d9583460ff46ca529ba0f20ff216dcc6f05b549c618682449897419c625525d8e6e45ba18fc31f0e8d01ae016806aa46f098c5f44d4d86fa353290bce4d1cce0e0c68f4087810e091a8fbc05d0181198e55295cd153d110e3318442a3a339b4509513395c62b6c25b89d69907275c04b89948e37429432f8c83022d113e38d844e9f27140c8fb4e8f805e00e46874585851e4cea24dc49b1d1e16125cfcb9f1f25447e222841c96672c1c8b58b32a2372b245618a8723762732790c1e903f631dc79090a4a22b025c4ec50bf97be1c8c3968be2a0f302e4b2150458b9e28aa80ad00d1f960e0c6bf50119e9621da7c9d509058d36ee7d48dbb1e1a12043bb407580ea091270dce1b0ba634a4a6c931c889f441423f844f1f253fbe980907a9f9f3f1c7ff842920190c96192832b1f850b660d682d916553eee35f95de9d83406c2a2853b1fb53ab68e881fe9baf3ab46eb8ec09f732ad4769898c9f271c6c87d4f7fa4e22b8250ed01514393b9677284bd09762aca772c9d909722722760cec11d9128767e784251fb5128625c84bb09422872756ceef1dca3b0a6c1d0191fa610a48084d679b06359c2128d6c94273ab456145858936284c2c24e8f8b0a128425d8a1a9cf33ff480484291f892dc62568b709c9328842518a1a9c27446c95a4dfb81de39e26ebc42f08463ba24e8c9c1139e274441689c29ae71064a3094809abb02147474d47806a36b2120c7090e221c5412040ed81da092265fd261205a4eea64ad2611b3e4eea52bc651279219bc1504929a23e43f230ed0790b7d0b5e28c85230a4a1dec66340a18bea28fa032cb1d22fe2c0a00ec0a104560b5c00e80650e7654ec23084691f2633ea2fad17f1499174e70991331cde10a4729449d9ae63fbc7dd83811fb50b5e0328f75014301941158595003a54ec2f482d71976028417d85d319f5028616b8cbb00ca1a4434d8467045616542c78589003a54ec2f480a1093a174ea1383372b95127665f870f045a00842f482f904e2572c30e88aa85af0194348822d004217dc494869b08ce118411585950b1e162400e873b2a76189c45a86c701420b5c6eb8889093a0f1c7bf449d893a0f9c5568a830bea44a224ec1c10bee05f40c193cb14ae327c2e942d780ca162411680210b1e1a4431386c7116a17dc233822b05f2137424e8c94814333ec17c811c803b537c032846108ce08ac05081350d2216542c4801d1942375c0bc818319160f9c16b401d845a0284a7f85f700ca1184233822b026a1a442ca858f0b12008417c82fb1942189c24e86c7003a138c2c28d5d268502866a380650b12165417c822b08ce4f5c0504d47997e08ac03286911a8e375e11680210bee22d449482fe9a8f08ac032846708c216542c493d705f609f4aca94b887d717dc494406580ca0fac11582f91a8e0194a6f4c11a89e566c5284c07955a57045544bf3980e30446eb8dde87d701941f58bf304560dec39a94d31ac6432417d936900c136ee0d181af1e19356630294f297e701941f5822b17e60bec6a3d40500c1345602585571bf531a625e89d2978b26544c082a712fd0fae0328c69178a0faa634cc69045608b41f5845b08ca072ca8b94f328a6541a1f5c3eb0456138c64ac8ab15062ab44e49139155131a603294d307d608ac64a845b08ca2a6c5518aa5138e2a04a418a9887d708ac6348d1500ca35641168c0d07ce0f846b18de9092e0e741a994eb279a38846728e4907d6211c42983af10661fac8cb91a11515345603294d318d30f1c032822b0bd231a42328c0d1bd253cc68a4c6997e60194115822d181a0f9c1f08de9092e0e74a79839b09ba0d4c1d783eba9d64f347108ce51c92211c42988110fd60fac8d08a8497e70194a634bc588b61d047c94a599416576c5e249af888e11aa4b7caa5113a2a7249bd29b27ad1b160e59506804b00140d6810301720092302cb9f1bd10ede5408aa314b22a944e38c6915310476540836b29e1019630280650396119422d822b26f20edc90e811d0d8a49e4a7f944b00c2097c88e8a510ef651141768a528d8b08b4032845b08ca072c302822b076e04749bc921d0bd2192c5b78eaf1f4256a436784d50b82429443992c90f3e54044b7411da6f24874a83814500c20474a7f952d15510ede17d806508b6072c2fc918b076e044c127846526f208ac30285e909c209c488e8bad0d8a42b4a7f848329e6439c85f86268d8b296c7578fa117ca552a325cb63171e)) (q (ReplayFast.packedGroup 6 0x309648580b1015e08b42ce804112ae41f40308b7399fa14bc7cf4b0d9a0e33cc19b8ac322fe2a1a557cac3150e29747688a46955744e48e94a7795622abc555942d154d23e647c8a771a0d255647c8d0712aa2c32587cb4319f629dca134aeb845208941168a7792aa514a47cc8f915312786235859d1cba33f46ab852f088a0dd47c386611eed2556a7491ab22fe1cb44aa49258a32559a44cc6a7054608b459a80d326ae358c66a90ad24b6524a1a6c1c7219a2d0a081c103058a0afc233846102860a8c86782251685090e1b9837100225492081d097045a090c1a695770286071c13c83ad0cc222ac9ab90cd02062bc231ec0852a9d14be93991d2869b08a40a18225219e090c1168279075a0b1c327830f1d4a0f9a121c52f069a090c0e6c143038e04ec09880d3015e08b422d8b35039a1674061889922623b7c6f88e67201a4fa4492863d1fea4df48024899902a10749f442438286071c06980af045a4d5c1a6845b02622cd40e686330a5e4a0c114909711ce04ec44c8243250a0adc116859d018636248984243838e034c0588851049e090a44cc22d2506544c17d840b0e6e4a141df80ff215a0d2c1a48345002a52146478e628c6718cc4e3452f878e08b42ce813b018622646f88e672016403479e8edf0106098c2974899828604ec81081c7069a034c058822d26ae116c0988b352436433c1e38229212e239c2ce82a30186544c4288243049e0adc13582e5226232041db863315d63dfc44c81b70e4a12f48d085a924e21fa4263878914ee4e5c0b8940f010603e47668e831a36348a121c22d01860b1c94282ff129234e41218c2516e2513c767434d82863fec23582290262425c473822d0b3a04ec15180c316e64fa46bd8e672016403476f84450a7a098c8db89e11e222c3c15b834c9ff708a4116813b05463fec135859d16e6399c76f91fb20193fee1e3822902760a8c116859d01862dcc4a48df120163b7c7fd8f3c96e7544c67e91ab23a640745b950978346050c84b526da94a4eb2724c41d04f9245629385210b3113ce116919124ba2dfc856928288ab034495881db00ee22a448a8201205a14942b684f308a9245695881db00fa071c83e90c71e963924ae948d791d2245448788d711fa173c48c81b9298548167208f8108563e6a279c1c7115213ca863d5a120f939765618a99156a2b1c4e68ac5037257aa256c4ad1cb9424e8028d791fc6424c76e4f7d8c66474c7bf84bd272d39ee55f8ac7158a50b455a43cf879e3df477a82571cf541a683490c7239234ca834cebf1aca46dc7804e2b97662edca318b6a983330648344d51948e2afc5398ac7158627347158ac08b07160c69f4bdf946a298c53c8adb15ba2b644e985cf0cb62f7c3148d50a3c7475c6ff9016a3572b64547913913a944c67f38d7d1dc2424c805505f8a9a559a80cc3c12bfd405e56589d314c62b4c53c84a51059332e0e38c812166148c6654feb8082559c4ab851922761b4a7ecc4670b393f4ea42946a9c8b3e14b068e449f9b02341e04fa783d231dca83910d0da53dde7d784291f4d3d7ea10953b08d5198628c86609de31afca184eef93fa45fc4f44c35843630d2775d48f13dd2fbe2358bef0483090422a4ecfa36e3b8a752c6e724da48026ffd16b13d937e61bf8e5892434c2490285230a4e248211ec1dd235608f4a4a4ddb9246478a634c0d112b12e06130934691e7240447994fe96ff121482f4b759b3e08849dd948c96873f3467e4b359a2242ec6254b319662376c6ff83d51bf12cc65988fd907ae405a598c3db07b23f4a587c59d1ac633f2578c59d1ac62a52577d2912c712bae577857d16ea2d0c5c083ef15e12b964288ef10a7a3bca428c53b0a6e14d477a410b95d6042c598406d98d221445728b0f00520c9c2aa804d284601b47528e951dda3bbc9498758961f3bac80c82591eed2c364e98a35151a474456c4ae59ebe3b3c12c8fea93c327848b58b0515ca276c8988b0e93c32bac5868b3523a227825b9cadb151a2b645a0d0310d1315f43444aef96e62bbc5a083ef16fd3f36a29916b1f99514e51a8acb14c60fbc55b53e9a01a3ffc76f88931ccd33e667c8a408c7b14f431e5273a2d649ca6c4cd8924d72a842dc8aa49b13474c3198f7f234216e43f28adf14ca2b3455c882f27d134e66bf8d3304c6347a692cd891a4a098c69c51fb84c64a3a8caca971542271c8ca8a949133474c3198f7f036e22643f087d324d6477c8fd527b8402234a938d0051dba37bca5f8f3aa3a3173c8bb4f799dda39cc12b8f78989317ac6244b4d82ae409c5a6927aa2d32b6455685b915b9457651f8f33a25229325c4c7230a0128c60de8a3089173ccc2458c8096e33c5474182631c3112ce5c484b316e22daa6c2cdad1bea098c6c94b7196e22e2249dd2711275354625e945889bf137c17f4d379f1609647a24c699a6e361412c8d509793139c27584ed17912f1e8e88c6915b9288e3e2806108de404a504ca0914462f1a85fc2790d3a45226c1cf9d1f02108c7cd4be183fa15a487191689447282451184b517c1287650e8d82846708cc55447578ebe1d5a823c7cf056539fe7f18d791dba39fc8024c79878e31e224cc6ff093132ce27b90be92af07744ab494b804208b44a54915804208b448a435786560d5a646c70f191922c64588cb284b7) (q (ReplayFast.packedGroup 6 0xadc28c85250cc21fec00a90f915de126c036909283572f24098813b05460ecc15b82e505f638e40d5844287670a8c16383b30c9e0bfc7a78c6f093658541bb92b529710ece75282ed222645cc150849b083a4ad46a8431f8262071c040807d01e634440d680b120ce239c1c98465063e0d0c11483b319025384149828f056e300c9a943b3810201f4114849708be11945e481311a22239c1518469045a0ecc15b82e505f6110ea5c8bdf08de2ef21d9c08104520eb4098813b08be11a423282c70766110c11e9352888708a424b84cd05da110a22ac54115c9110e040845f08d2119403e837b01863544205d3e925ca45744288b71191234e21d9c41d26a60a84266866f08310c7e116808108ca11a40b183ad0262071c03e8d11035a02bc833813b0546117c271822905f60b1c18f91f905220c5a18fc4e30dc60bec11484db1a22125420e831792924a3a0d5c4ad23ad040e03e81c701a602c411490cf237e08b41cd8e572b6a05743a340f381e60f9c0798131038e020403e8d11035a02c4057906711ce08b409d845f08d2119411488ab1202010c08187bd2b22524c0d58279243906ae2b982a306f606ac12782fb2636282c2598a09062e2eea0d5c2a3058e22c417f8ef1093642146a1866d1c55040e480839b28ea4fec08182790cc1040e29185190546040c17d8e3882072e7c20e8aef0cda126c7158b2481e704c40e3808100fa34440d680b1015e419c473822d0276117c234846502060f849a4804302c6395c3de95912b1e190c9a585e7121a06c407982911759058e374831e82070eb424b808100fa344423284db09c608a417d86bf0dd2020423482c7045a04c409d82a308be119403e81c7120e419c0588e572b22524c24a841d215a25246a14081820602040b181ab076608b4205439f99760e7c650440b99760c2c650839f08ce2c321cfc30f06160e7ca79833714b5058e112840b01a208a40408939025e058c2338cf308865354454444389b622aa205c229020608b4040816308ce341c6798461038e344486693e518961d6c1d98337095a358c7e286911fa6300c2714163844a020408184430452116c22a8939025e01e403b822d0b3a071c06881ad1242102c0b183b709e6510a0b1c1030102110c205822908b6115403b8079025e071c06881ad124224e4116827f107a081c45484e12ad2058c8ca83c914ed13ce116859d29e6296ca038ce50b72361a205c22908b6115403b8079025e071c06881ad124224e409c822d24ba102c2ee87771b1208b42ce84f312dd1156116859d038e034c86693e5166a051405780b10766358c47e8a95193a3354a7f444388aa071c06990cd11ad0ecea88893922490e7e2ce830f0616544c8738caa8103089404090bb02721c1c38a8103073e118423383b1061a1c640d7830f061608b461d83b311f2195493443b387ce0bec0ae8497155e457407f89d087634acc6f1439f844a020485d8139020608b41cf43a3986632c42168ca6873f1674186830f0616328461d8c1b1556339c8738e2129e6501c52a931f02de116c2be84c7159e299c4168ad682bb13341f3408191d603440408229045a057448a81030272119c959869b184a11848d6822d23da2564097807900ee071c45483e107ce02346ca849709ba1c5c17d8ccd22b905760408467045205741cf890e82bb040c04088eb00f203444ac812f00ee118411481c702ba22a43bb895507f20ecc1d8928b0fda110c47185e1262e30b41d182fe8887119c230822d06a6110c80b94e922fe2a245358c371515110e5618abf158a2974a74811b08852556114846729ae040c03c8955027211841168f350eb6481433c8579286a0974951879b0f9e0acc13f88f892ab04e423092c525864c5c88085190a3a4c248d388e32a76033c67c48eb8206071c68890cf0102119c2308229045a23ac2b98691272637a44aa48eb838e040c114808108c2119c8678d1127ca2cd406980af0162242c3ad822d13c22d244758aeb11f927864f08d631a0d27867f5953b161d1d6e5618ab5150e28cc55f8a9929d21cc4a3441e7a34e3a0a040c08116e6473c22d89e101a225640a38139025e01e403b822d0b3a08a41e38103038e079c71f8d132af23724902815d11524c248d3875b12df399c7e3842b1ffd1d6e116859d0c661d6c551896f15351d6e114864f045a030c8e98f7f0e4a46841398f7d0fc23b1c3ad911d0fa6503c8ef8a549c7f0344116859d078e030c71f8f3d21963b7ca078df09c7f0f9c1f09101098e023494282e504fa3d2c0b341e7aa262a1c51989cd23a22b12040cb73239e116c4f080d1027201e403b8229078e040c0e392c5258614cc28e85211812057417f824f04fa3d2c945808103cd362673d8a9883cf08b42ce80c325da4fa4a8992e503ce258c6fa8d93227e37b2691ce3f1f2a10b47c74b7393c21156081812f08d611547af8229045a2aae5b990e729e653ac710940709622aac89c90450ec92dce2ce8b72984b43fc8eb49e1845a167411483c70206071c06190cf1a22034c9f280af0162242c46b845b239e2cd44f08d6311fa32743278cd5164235847d78f8b1f2a14e483149e1845a16740e380412ace255c28c85212166327488e806117720eda46bc103121602c4057822d0b3a08a40e388d708d6327461289e119ab0184a3b93691ac5) (ReplayFast.packedGroup 6 0x164e02581cc82c7058c58945858a82303a297c34906961464a3e452188963c32285c54b0d2d0e7e1cf833e89e701dc0d644db92be1bb2259c033261a4e92256c8212385129e2a2825f1fdd125634f93c888e34b7c8ff92f4888705345ad44138a3a1464209440ba13a4a4492643ef86561b721eac14f22c90ece344919e87631facb1a43a387461cb474f43a395b21c9c56d420d8b5208321cfd1eb1c950d3656e8a7913a60c7e3ea91a0862f1e6c43a863b257218047b540238f42008a187cbc714250c36526897f037a28ec033830f144a029c066830d0ee6292442692b708c22942187c227149a25fc0338a4f0e5a336465f8a44861b046c2738307037a03343b8876d0ee620bc3a9884d07a2051c27d8b8907fe125c2388a5320c2292a16dc43104530f54638420783620a4444441f784e220320e6c02d277d071e00a801b00fd014e02980c083872a9454c84a3153906be6b38c311439058e57b8b23164e0fbc573415d8df25002076c4a7295e2842069ce67201a098c76f40d193da3baa059cd7f201a0e047f440b1a6764ad203ec3811bc101e691b849c80ef1124604406d8aae07da001c003027202c2001c06d05f201b403b81a5038602c40a1830f061605a40618079078e164c00192c521ca32ec10284610d36546c6298cc5189e30ac630842b284d000e03680790b2605541e382fd00ee06940e184970162050c03e81af0e0e0c3c38a8169038e08b406180b30cf2118435484f501da10641d88c7719760814865803500061d9c3b587cf0ff20cfc1d1850b271a3832059c30d061e0c2c511407980da01dc0d281c301620c2c49c807921ca119c7448cf280f302c449c806d00ee06940e18497028601f403c87190e0e0c3c38a8311061608b41cf8e8908ce11843548a95150646b489488e315e502c685d8076815f10bc732407780da08b403b80b1122a02cc11680770162245403681c727ca034c6888649015e061c49440b180ee01b403e93e51a221924036807d038e034c05793e5232608b41c9846508d2563cac88929063a0be4b169493215a06aa03bc0b100da01dc0bc80d10cb901de03682f9016201b403e8077069e1484059d22718d101de05880d100ee01b4112822905fa057432795a303fe54ec05980b100da04bc4ac8181244e0f9c479415d816201e403b806d025e25640c09227123e19b448440b3828602c603680b10226057403680b111c20b0c16d806c8163081c03681c7016602c40b1815c816302cc103806d038e02c40b1c111021a4334a33890c81630a8c059820700da071c11690cd01a64f9473b946700c602c4a3c8b35092e4c8c28c85230ad60c74230845b088a300c0b18bef173e0bac24c8c8d002a0d2ca4990ad29d902ce103806d038e034c9f280af016202cc48589290222148482590da816704ec103806d1cee071c06980b1063a0a8c05993e5219a0bac0e681550b260c5c23082bf16850c5e03682fd045a0b6c23581630cea3014756950a839b01b41758207062e071c0698d11063a0a8c059834b0692005428c851d20ba092c0e6846108ce0afc1a641cd80da39dc1d6822d05b604a423581cd12924a1218bcd6300da071c0698d111cee0eb424b831d054602cc9f290cd040e08b4061831708c2119c15f86a5265a226464085931ae6386a18bc06d038e034c05782fd045a39dc1d690cd05b62c84a25831702aa0f84b16846b02c619d45c24317845a2bc216dc31d16f50a862978cfc840f11a403682a105b6044c088810d038e243410389092c3a23bc48c8631054e3e8a16dc15d054304ec22f837b08ca071c03680d305f20bac18e8e77075a02cc15182a10b0a0c5a150c06d1cee125c06183171cea1074205415d838e3e62085c2990ce646e2081c541231a5402079c8b9065d0206a89863301fe4a12036c08100fa42ec079808108be11a4232807d06f6071c1169193054246fc112822901a64f9468880b11216040c1c9838706860d044ab8ccb0532057481a806102160f8c57783c526623a8466091e300d90576a6a928c821701849a982ed0215040e040807d054234440e3822508ca11a422f83e1232646fc9a48103272603cc11680d312160f9cac883c502ba51441e3837b0186432c90f9068854302048c9807d054234440408387072603cc22f846500fa071c06980af1216454c8ad851b0a3a0f0487d95ff09b6126ca2242a18102464c11480f30102117c234846500fa071c1168d1101a602bc058890b054222ac4808c9d03550a8626d84e30dd21b8c72b87bd2b2243ec80c423da25a2a1a0d5cb6f21a5042e24b8bc923ae0a84266901708de41aa079c08101e60e1c1c9813102760a8c234846500fa071c0618d1111ce419c18f81ab04520f8c1ce823d03d2320482e828f056e19844a4909302162ccc8bf84b113b501b6061806d22b908f60d5808100fa04ec079822906860c7c22f84650262071c6889067179206b447382a308d208b411e82b705ca0bec150d4b9088639b45ef423d85460b1c15082ff047a0b6a150c22d1d4a444c150841d15de475c95a928f220e37fc3188ada835708a41d9808108be03cc03e8d110262071c0d69067063e1254473846908ca08b40d54495815e524c45d851b0a524c921d9c08100fa03cc18f8131038e344447383870726117c234846506f6030c640905d051e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149a5c4c19d28812e160ce929c96f706746474b2b833a2caa5bac19d27952dce0ce93b896e306747a54181833a06025b0c19d18112d6e0ce8b84877b06741de44ef833a13ba5a4c19d1e192d1e0ce8c02966b06746454965833a25924acc19d12b128060ce8a0095430674640495b833a256a02fc19d00bd00160ce8004916b067445a48b3833a22ca444c19d1111121e0ce8486910f0674443418b833a062a2e2c19d0b8921e60ce887890ef067443b4777833a1dda3b1c19d0ec51c4e0ce87128e0b067438246d3833a1b4a349c19d0d25197e0ce865e8c8706743214627833a189a19cc19d067103860ce80e0836306740d841ad833a06b2406c7412c4513ce0ce84f28fe34de45d0427584ea20321d2c3a524ea2f6c3f88bd28db70b7c536467b8cf60bd459a467b966a2a8c5508aa5153e32cc273863306d649444238849110a0b7c53683050d661b6c36c867b18912cd65528a81153e46ec3198b3529de0be4a3b4b35954a12bc54c471988621c62588c6311cd52c3e128825d1c6d2c3612e8e2e95ef09747294af38026413a578c46709b12bbe8e98a8095d706742fb951e95cf067465a86e1217d0576a61857d02b926a60da81b7000626a2572d10125c6376a48dc1cb20b50e2e01f838a91df0fcc1f041c586f607123fdc5d924c24f0a3ebc19d206d1c662178e6a8823086c8d143978a960f9a188d2950a0d0c2e3cd887508210816ab3851d259906760ce88ee83a302443a441a5809607420cece050e3242ec62d8311061633bc11785e90fae1c645fd8c1b2a021e64436802d0a820e5c102819d25ee08141e383dd210633420cecc1b2a021e743b4819d034a33840c2931f07b627241e3936719091f5e1cb863904091c669598204872f0e5c677837b18ee1f5c62d4397840a2fec1cb8e0511dd1c1e1ee87fa840b000c10287190e0e17ec9b648eb8a7248aa102c8ef11d6081238ac60f2599081610280031d124db42f495c88dcb16a421a8e8c8a434c4c9c940438086552438a87090e221c049bc864d045a00841638207120e19d42909481123614448568bab2946192a36fc6df0dca13c2557c56527652aae11093bb29f52a76222935494ef09c49f84a678e76469252cc44514b129761e9908294b348bc00f956494ab037460c4a239bf2347a057c0af1c990e2e02c838b00fd0f9619383e484d3173c10b426784d2099c1519234923300fc48c4a13a58614649854a099fca0f1cac18df1078e40345048e671fca0e1ca884a0987b6243c1e38a091fca40147ff838722da0d22504c42d01ba208c76f47fba2da1fec00980151c6927b602692968a23022c83c83c086c71e543cd874b10ea0d8c28888ae93c309cc9b94757806e211496987570f39276e13f9046933b09fc101490f921e37c2480c32b120124de29f95ee894b14e4a4c43d5894a0f52387c38708e90b6638782d888a7066422945e18e6e1782428c71110a1126602d914c86b31c3c24c435786b20d5a464c3351d89023ea2d808e916f54f464746fd8dce24da30ec53f0c3919c61ec957e8c8f0f64abe45278a9a329216cc61905b10b5e29382d688a706a422945e18d7e52a20c7c18f1f7d15ae183871f0cb61bf21fbc2df06d90dbe020903486db19c452043679dbe3b2c766434fac8a2b2a05cc525119102d61b3834f0bc20fdc2b1836f06da1d1450485230a3215bc3d381a90a4e27849de80670172066c0d180a30ad602d41b393650a4a0fa497790ad08ce1a4c0e38027007a43e445b8497133a191c4f684e2916f22dc247849b200a3fcc6f78edd13b6401a504c73b255127ce52c8e1293db0be44cec2491bb626724f0c7450bc202d416283fb2c0e08ba1a7c519069e0f823a2c7450bc20fdc1b6836708d5276e490882493a33abc9688f8092df098c7ed474586ce14641a783e10a320d9c2f080b507ee0dbc1a7836d0ac615bc9b283fb0a4a25544b790ad045e1d1409c81c72506575449d8c8f0ca220542e98a4692df17841fb856306de0db44aa80b507f658f24aac741255124a62308d9e9243203c3cf93a6923f0f4c610491980ae01fa043c2511ee501d627184dd07ba4274043909500e901f6684807d1be124567ef83811ae9243e1e98ff4921b068c81383f89213367c9dd952316e924060ec934c91fb0e0c6bb48f991f250147d548f991f23e942148f8491f340942128f828f831f0444746498e021c24388864891e71b3c8e148ef86220c2c47148eb98ee07a409c848d11cf04ec00e48e3800608ba35bc6b716220bf44ed46b785f60be417789f2846b1adc11a923091af2ec45b08b4718ce2eba45dc0032ae922e6841808525c10fae34883ea916308c489d48a9875e425244ccd6104b23522435c2812b39216e01993388f9b3e843e68dca847f08fc9ff48518e020a4449d44118c021042416c305094a1ae4274885a813f45543ce87690f2a415401985a7010a0eac8c7809f08da4eba3f6c00b0a591f5e2a085928fab097408247718b3a448400e47678066097c2538513231d1d6e2a2802d26a11c5e29d8be707021f5a374c53b26651b7602681cc8ce719ac93b42b985722d1203fc00300fd1976a8095890f2e143c9a746558a6a1604435908082530b1c60290a7025119260d888b324423b521afc80306bd18eea1093fb2969179e535916b14f1177642885412015) (ReplayFast.packedGroup 6 0x280a1b4c16f09ce281c1aec3db19e10d0e1af854d09da13a427584e706ba0d0c1d38a0d11ca286c50c83af06d248ca1d3cce306be1534275846323224bf466e842708ae283a1aec4ed09d2139c4fb89fd192227ea13ac27506b70f1c1ee8cd319e20e9c407879f2a023172146c2f902d230f41af92c517fa0a34671835b2aee560c62e8393199233a4401840c86b70d7c9628bfd078e0d6c41d88430e961e7c1ae8cc918ba2f9c674869b07110d6e1af84e909ce131426186cf084e1052146c35f04ea2e8c1ee84cf09ae0e1c4a984d309da13a427584e7179655bc5eb427586be4b145fe8c3d25f2560c62e8ce9199214ec0269345075a328a0a8cc1d06be054465e838720bd0546664835f09d213ac2738cbd22a60f1c2468ce906b61ffc3fe8751107e20241d38cf119a614d41ee8ce304f605440b484c50d9e193c9628679051a2ff20a8c04106be13a4275836f04ea045c66e8c9301aa054220ac95319b910361ad835d18010f3630480df08290d7627684eb06b90d7e60e8cf719e20f346718c5d07b60d7c61e843307af05bc4228263128d0d7e36b83d7197a103466e835f199208161c3820486bf1b5c1eb8cbd09da123409c8ce906be2ff21e6ccf719e2103466e8c5d098232f41ec876b187a039c1e68cd3247248bc649844504b2332446891c8879b14f427688e1079913062068cdd0e0e1304669476b881a337427484eb09ce0cd421a87f308fa2f3c5e644c189da2094407879f0ed60f4c2068cdd006621148aa9305121a30f2206c8d7197a103466984c11016338a260c3db0981202e1ee881e881b13b4412880b0ea210344708c5c903f4be449c8ce9068a2ff462e837b070e2f9c40f8cc891af00d446b490d849e05a41b748e1904a203c3cf853d17d5235e1ec91468ecf19fc3b347458e8a174a279c48109e523461bf870e900f1fd40b795608fe730746698cbd0a8610d41e643d789d2139c93783d7085e1fca1e6c3cd074e201c9cc4813983a338c1eb8cbc8e8b42241ad470f82722ff2366c0350ba714fc60542d98e120b6414e45978a921a6c2cb45218aba2caa265d0bf0dce2b9a255ceab07b23ada1ded3ef1d910db609c877082af2fb420c4043976a12ac021415581ba3ffa021c36d02aa24e40ab846508b6119c26a800309960be4327804317564a9c1de404382aa0db449c84cb2b6e135423382f90c9e050c0ab8bb508ca116c021852111a22564a7f944b2a0a2c8433f9447170214a419b8bdd17b210642008e4e8a4305541b689392159010e0aa836d1272132cadb804308ca119ca8944cb808611947ec436d80861194233859d176a0db4255c4cb2b090db60aa84d508ce116c2328bb502ae010c1b6817d00060ef617c82f50c9e2c84a25864a86db05f4abb834b068a00541bb9001173a4b946bb8fff0dd23f820becd6302b64e541a5415b9ac60d14a7b404382aa119c2328157278a1d041b6822b08b6000c0218c0d287a0ef4290815b28fe0d2c6b190ad05f2192a0adc52103822ed43a080430bf650f42eb8155278a119c23281572452303422d84d50ba60d2c1a482eb0022005428e94e302fa0be4255887902b5174e5da81c10ba604c40c045d39f4e0072290c741008650f40aa93c508ce11940ab922906da000c097907500a60602021d2290086148409781808a43055497c81c1044e05f443c85210039010e11381a3278a0554233846502ae1d041b68bb50382000ca3f869312160bac9e2815508ce11943a0954908b617dc9bc84d525f208ac5da81c10d9a06c4321867711c2010a1b6c5d92bca43241fe95492a09056e00e890b068a1ddca7b836c82b319fc9a0963082af119422d81c102b22dd4002895508ca070422d815902ae140c26a84cb000a2e1417084d508ca070422d81570996140c0ad8d9f03434eec471415982ae116c2328d9f099605540e084d50a06056c9dd8bb508ce000c0d18159170a01640d08c73169a0fc428d8f5b10264d720d0cbb50342070423281570a06116c26a84cb02b22e1402c814505460554008834b1b3e056c9dd81a317a6119cab590ad11c63d6cb0d82f128064a0c2e988d682b730b41b8870502b2438a0abc46508b605540e08745136a1c3caee834b0692068c0ab815b0022146c1e183f88e8b119422d846702aa07045db812f00b24c2479a8523121a06b41f98744936b48a40e78bb508b6119c26a815503820a8c0c295851156068c3bb89b5042219b24dac46508ce000c4da4bb783822ed49ad8144976b05e40c18003021a04444b280bb039e48a41174b6ba33e51b463d49b5971e2dac5db8bb5076626d2616c00506e5235e46b8b2498571c848d747d78e6a1f5a612c59b0dc2190a610c541231a078a60dc01107f10a2e626828b1cd6095c7b9428b84b20a2a60cc5410a7a3ae2607d503005a4cba604cac5150e3ee454c4c05851e41ca31fcf352612148c05a8c7307e625620cec19d0c7d19260ce864880ab067402a4207833a081a079c19d01e5300e0ce943680ef067403b4bfb833a30d25f7c19d27f9122e0ce848a97c3067482e4b4d833a2d325efc19d17c12f6e0ce8da897a706746dd4bc9833a3e4a227c19d089d2f1e0ce95288e37067438d4bbd833a404245bc19d116d2ec60ce95a68dfb067437e4baf833a3a725d0c19d222100960ce802488a706742294527833a)) (q (ReplayFast.packedGroup 6 0x15600181c7007a01fc02a811692a7021c9d647bb8f7600ec0198dd48f77351c75f40bd8f762f9469780291b4d02d605e83f3016a0cba4a3c54d0c2213a2018d1eb1b4e00c4703485d8aaa23aa1afc85d06bd24be94c808d035911761ba845d06f124b61e88846924311b4983490d802a221a474d26b152923960a692448cbb150432e45b18aaa47ca047c5b1011d0c2e185884480171ee43d0828110c2002c03648d7995a3e82468c2730c2203a4329461780521d32206c5550aa631ec40c840c80bb11147b48481259601744b243718ac611141c692cb06e2006c87c851d0c2e4de4ab885c4916f097c33f942a90b31a9c42c48578ac6215a44fc6df1b91226609093e290df53a44d689ee90bb0a8c0438eba90b3152c71d470da9fe21643868eb70a7e3aaa42cd1c91e463e2486b8dc68e1b1c347558eb11d3635c419d470da0f647243ca8f450e1a3e0a42bc38d0899210e44c8d2c82ff05e40bf81ac907f00ec7474039807200dc9f5483b960a2cbc7948b28905f166487186428efb4d6c87e41d18b8a0a32080c72b0e4a2f8a048c03103a2040404887a483a31df43cd92a281f300c407c81d0905b4b04422441b8836123a40fc7030a0d204e6bc93432009203e7328f9d1ffa35e480294f52011202e0d882d50ec514be4e48b27164a2c8c5968b2915fa1734393882c88eb301c1f8d5c315ba12e456143d787e20f5c800838706890fc61c384450a5d0f5e1c39223070e0d141a485190696004419784451db6560c1c3834525f211d41f483490a320d2c008832f088a400c225844d002654448108ded101e3fc4aad83f107ae2f2440943d79bda202c05883d71ff9204e5a38bc6901f2094407879f1242211473743d79cc63b6c1eb900290173ff41ed8dec900f09c49f3408784be021a401cb73040105f60be8d6302b60d2c1a4916d0902005428e8ba88fff118487c47fd9b2639341ec8e688fe70f8485689c88fe347c484047d78a8212ca3dbc7b7081d05462a081508f7700d4017803b1a011e363c689431a2d1e3669693891a1d1dae2ab81588ea71af42e24751947e11bc5264745883a508484e470f884a471a312c5a70652078c61086250f29087e292860d043e080a2ddc541108a1b5c2dd46fd84a21eea305c02d29a10b9e13e82e710ed1086210860a8ca3462c235460b916e2dec443892d088e24ba2efc9af0361174e1ec92d086030e6434d86fd0fe10786128830103c116f6306860b0c4d13c63eb864e89cb150c685449b84462892103c00312fd07767288e5507b63642074c0030c2209cc176824b0036007c17b93f10dce1b84074820710f103a6074861104e60bb4125801b05ee174c9f8895903ba1b9c370849b09e20a5c0ff821b0799126e6f4801d0e221392074c1dd0dd622ac308827305da092c2de80e92bc6429c9d182f705fa174c37386e10336141c2ef868d16de126c7228e748bbf066ca83821d1079174e13982ed25c516f60ee86eb07cd15ae30882730ca1077613986eb0c2207742a682ed0496091caf18015003e194481e856b07c5167e33588b48ad71b9c370868d196e4992276d0011dc23e8473487d51f91081e103821d045e176406044eb852e15b4100801b10ed13a611680212135139e10788e90bbd135e06e852c81ab03542b544d381aa437a267c0d50b3d131606a9058898703542de40d981aa0362260c0d528b1115e06a92aa832b03540ca441581aa1e32207c0d510b9103606a885887a3035442b43cd8dce1b840d843a7807e40f21bec21f1711017e02f820086d35444825952b07c50d7e7d58eb304b23d221aec50509c50c1e06a811b060e212c423882f0ea64f1c1e8435b8a921c4c298434384ba037421392d284eb0e1c8ed4151805a078a077c0432149035606a834306be03bc61e81510d360d6c67440d582a233c429f80d501de30f460e803506be174caaf87ef19a620741ae8c93079a09d21aeccf1183a054401a85d30fde41440778c3d06be4e8c16492dd190d0d6e1c1870e868703541af80ef28a230f213acaf919b903566788ce302a203bc61e835f01aa108c66e860f259a33241ad8ce904f6579a06ac151066a0f9c40980ef187a0d7c27380d519ba183c87d845b176503560a88c1d113e1fbc40e835f09d213ac207939101aa324c4f082c921da321a077cc1d02a200d427484e719e20f640778ce30862201c9bf40ef99e20d0c674835b19920d7c13a8cdd183a05441ec853f0c1e0cd427584e7153a1114077934b1f52334c1f0955f17760dec281850516910d6e60e8151006a0df43a2434386be09d466e85490d361bac97e4275983a054421595550ea21fd444f8cf082a330741af815106f632f482f854d04ea0d0c61e8ce925aa412c5fe8c5d002a0e046648a9d19ba0d741ad8ce286bb109c0b783c709d2139c26188430f3e5404678434386be32f42a695ad02a109d61af8cbd0a9a05441bd8c1d04ea0d241af905f078e0f7461e8ce319e205bc1ae859d0bd20d0a1aec69b06bd0d0e1af854d09d2139c1a184c3098a109c1ae434386be153441d883f103a21bc1a185c106bb337436792fc84eb30746788cd304ea31721a1c4272aa90a36321859a84eb13b4412880f0f3e54020a8c151183a0d7c65e8c3d051a09d4671816f068655dc60e8ce302de0d0c1b48c1d19c605bc275845706ba) (ReplayFast.packedGroup 6 0xb6c08287bb299e1e743fb813f038e37c4adb8fff200a199c30784172b5e1fee04f8ff48f9b1b0ca2187bb1d8e50d43e2c3130cf20ad2333c6c30ccd1efe361944304ba50d2361c1431ac5199e95388c9193519364558b7f215917fe22295592595176e9fd87fa83e3012c57f81f08baf4d5472444d3829a1acc26940eda95e03b22dec69b1b92165a2d7c45f08391576333882a897703940028116891f12fc85844759dc236b47488edd1dc64f44821936a8883086c5a343f19dc247247e443eba75a254c400428b8516333c48142cf941626bc4f942338a3a033a0d5c1b5012e27ea065c0cb05fa032c02183f081970f1c0658ee5139a12fc56440cb835608cc25d8ac3092e1cdc8b78233095212ec560954d092e08cc25d84a908ca0fac4c68a99150e2b1404b84670942544c22d8abf0766196415482ab148e0ba4539814d231245dc3f487e10dee032c3e987bf059d0fae233845b101908ce0d589d3092e55ca0d5c3c71cb506468d09411232d063e2ad922d04290626391818f24ad05fe0218a8c819720c43ba8441032206240654179897e484ca094113aa9244846ac41118c9a16f48a4410d8aba2fba002c2f5000902ee3278c1108ea4022002c1c10226044408682eb000a04ec0bc81a301763f5416b8aa082f328340028227022607040bf81211e41001609d8003004204340888005141a234c83c81c102f21a4c17e81830086007482f904b2a5e146467a8d0728f202cea22941d0dae02ca002c46908be044c086817905d6060c002906f04660bf40018043004243e4294851d173e4ed40d5423382f2060c0028a0d00060084247939d0b5e1b0c1f5950c800b283408682fd0226001491e82eb008604b409d888303570184809916b0f890016088810d141a176c17e81790006060c17581130086070401085f70baa1764507917507c617fc119800503560e6a119ca0d0bb2175c2fb810d05fa0bac089804328ea06ae09d8469110606ac03082332026357c3e245ff87c604dc41e84692486018432787cd0bfe2eac1af883a941f044408981c1078a022c0c54a0d800608bc08681110176234e096817e910749246f444eba01e3fe477184eb1be919be337829e8faf403c8058df31afa3f9c29b93a88bb7176c46947318dae34c2345c7311719199e28e88828017095400546138aca199a275c3d30fad114638084ea87cb07541f240eb81d61142018d4f900610d562ca835482031cbc080460b8076182a0d4c54d0d1501de0d4807688a7184c22949d78006008204fc3d3013d0e7e19a839e932b021c69b44db8042408a0ccc73309b5042e090810a80ef066403b423b84760a6249dc93b052e202a49ace411d6a098c7d749039cd63dcc129828a91ff3e8c7c0940d1d5d15c62b8846106e5220e2948611198d203639a865088a3114462395308e4b4c246cf801c89ef06640d48b2a8327064c04389351b69105e22d80032a364d5420b848116c2005448584650d2512863928ae309ee2b6c2508003008608ac4ca89d715be06d439082ef14a22b1c15e82df14f91c9617b84a18e4a13dc56d8ac70942010c47f476fa3b2220a250ca910e4a2b7c27b8adb09aa275c8c487e90ede2ac425d90b109411dbe27b919115b51c9639289d709ee010c56d4725844e1dbc571880d156208b40b48c8315221c944ca91b5146d20360b4880c8edf05a43b7880d15611dbe548822d132a05a464184f715b61d041138a3723ca1dbc85b918b092e308c50b480d901a13de5068a0f15c6275c50c8a7d09ee13fc1778a5089ef2a4450684f7141e44cc4814a19941a13dc507913305be240c5484a0f85da28344eb8ac70962283c56f8003132a455c42987eb143245f45484a19941a275c0dc8ac7096229f45078adf000626548ab8849216e51741798a50942f0bb453e4a0f941a275c56384b104562a4427b8902941b0bd417e8ae3152244a42578ac6901b203456d4903a2522b6a406c9d7158e20348c88ad715c6116c567916710721fac8d0822b152123fe57189d711fe240c551800315be2a444ca91a11da63c243f48abb15621f7c6488ad7232e482c117490388ca23fe5718a9113ae46ec56d44a180062652076c4a101da285a21ec03321ed101e118861f04f90d5e2038356886f1d0c67941ab8bb617642e3822d06960cd40d58ab111fe240c4c48aad145e2a9c554847515664adc05381bd0e523364518949d0c52212c92580850052013421e8829086e0d1406e837b0e9906ae1a5822b05f606aa1a5c46925ee24e4abb84672a224bb41eb8349069614cc28e8015141a1ffc0ad4a0d92be4c5c33c8b95171e2834589878d141e1a3449d881520ae397a506cb8f172a2834507c7330e7e2e648a78b62941b257c98b868d2871281e2a28541201d280e2a6849493f716e461549f784c2097c70849ef9e0252cc7d9466fa23a19bc3bd46df8636461c08046678cce1b7c93b49b5897a452a4d7cbd52246384a4bfc5e52c260a249984955829a452a4a7c77b010d24d612a8da290ef1c2462b829d04e22ec238dd47f0e350fae2c5904886ab1cec00181c708c2163c49a8b7b00420fac2c493090d4e119c34d813920ea4acc1aa87fb2a7621dc880827d061922d64498f9a86ab16242c786910c4e1b1c45a846108ce1a6c4a79349215a2bc42ff866d06aa3f8a1adc5f706b5))) (q (q (ReplayFast.packedGroup 6 0x121cab689590ac6556a094c12925f21abc1bd822d0d1a04a42fb802109de19b45a3813b06c217841bd954908b62eb415b82911292290c85686cb98e6541443c43618d5e1a3417d85f7045a00842778b4702760c7424b82a306c20a44361c9490ea11abe094873523160c7415188ab21a51a361bd85f7045a008427787350a923092094c5f7025208b401084ef0e6a0dec2a5828d0d7e1c241c491912a5e005444392088d0b423483d412986f646441f381290bee08b401084ef08d6112c5a341298bee08b401084ef06f611ac11582ed05f604a2196c32d22f119d67b38b468cdb1494294851d12b64de2328c65105ea2732328c65105ee2b22333cac3131a2afc54c91711569194616f8a7308ce0bbc56184ff148d05e604b81788c9b001487e46438dde1bdc2f94441888208bc8d194e32c7d17365908e6a8af300140fb436f800a0dba26bc1d303b23a8a239cdf5140a36b221dc973132212dc4cb4437a00a204c9948fe2882f1c4c9c3435b8bf20d6a1dec2a30f1a250c1de82611c120dfc70343b189ea1ccc01086e30c8614c42a584d1092e1ccc14482fd07c20ec410d897f0026007c08b953b15ca45721d8cc45197e0f140098019003e49ea1d7d3fb01450b6616c868c87230014ac24319a242379c39d823f09d21a32180ce0b1cb2399c3748d1e80bf0864483805e84df09bc9c242f19012553a174c2e91a9a354a174c37f07063d82171c61b0bfd01ee1cc8fd900f60e448d682e188c2167203dc07b00064bc485688ab073247b483a83c124c208bc17a82f709c5024e6e1806f1ee101ee03d8092819f00143c2409380060e641808143027204fc27a859d20ea1a4c03f91010d22015c59e80cf148501ee9788015007a01ec27a859d05c219e434d87ff12ba0b8c17d82f909c60b3c336809285c700f403d82e10b3a1a6c4ae8a4284430884b1e42e18b3a00f417086a71c810b862ce92f1030e1a6c47f42dd8e0219ac3284267a01e37d4771893d1ff107e65298a3d147629245259053148d05960b289d505fa2b8413381f9151d099e562816513aa010c56c84af0006264c0de82e105e229ec52786b3247d07e6562816513aa010c56c82fd229e2b820b2cac50006264c48b8913036a07e4250816514f6099c56c84b109fa212485b928123ce15e4527426784ce2b340fc84a1158a105c54782e30556293c16e8ad5113a0bec57042dd83f2105c2508a8f02ca29ec0018993158a0b7457084bd28aa0ec445242e383f2128420b8a8f0e56059453d8267159a19645628003132606d418c86850fd22b843ef82dd114e2b5216ec7372b0105961338acd03f2128432c8ac50006264c0da8165149e18c416e8417151e0aac9c142dd83f212845628165149e18c407f8267159a000c4c981b502d22b641d184b109fa518c4258849151e20a4442843b05c60ffc2008ae115aa0ebc239416582ca0b7456c416585d22b841338acd03f2128432c8ac5082e2a3c3429407113a39c456a870902ca31520fcc1f9086e0b94527443783f22b141338acd08ce2b640b480031326135c5708723066218d421b8ad5215e0ffc1d7c1650d96124484a86f709c60e741d7924b1571135e0fc8ac508ce2b6425882e309ad07e6562846715b212c40018993036a29ec2e68a4f01fe51740fc90b7151e212492882f715c1173653d8ac508ce2b640018993122e244c12791e70af32b84179857884cf116c0018993036a2b1456c84b104ce2b842e68a4f08c2128427e946310922a3c85b945d05c629ea2e6c26715c22b6417985cc84cf2b64001899304ce244c48b91e714f6293c16ec2dd0b9b2b142bcc4b109af44a4547426795b2048c133847b88c2128221bd251104e4712133cac50c6a03fc2588003132606d437a84fd11420a9c42588490d5e223453287c3216e19d413393f502e9105e0018993036a0bdc17782df15c2293c53d846709421c7c15e8ac485b7053c04b92a1272e1e0c377883308f507e689b90b91e05058e008801903f22cf2056c5cd0e5a492a051c0a3041e058a051c0a3015a238a0b1cd630286510c09c8579286a09746c3896d21ae2982051cd630006050ca2180ad00ce058c2ec955321920ff4aae871d01460b6c9e68cd729d50b6e6b1813f02c649842ec83fd034630340a18de917c2153c28c91b9286a3b1c09c8031288615e412e80ad20f61e6c3e7963f2aba554c2f4856b254e105c16d83e7092e46e4118827f22ba0ab417c8e71069b44a41a644179d8e0564adb42db82c64324aa9843682c7358c1bd8003027e058c3498959044e51fa0b1c37b1ac6050ca2181390af250d412e812f082e193416d84612aba3dd4533960b02c50b6e20b8d63015a050ca21864d025e0b6cb0585fb0e8210da20bcd630bd20dec0018143288604e42bc943504ba00c483a83c71b3a16849b18d8685b7193452d40ad9ac604e42bc87bf286a1b0c6b18ec7027215e43e684a105b6326c20b84d7015a3f0a20bcdd502de3f1417790e4815b1f3425086c328860b6c64d837b0006358c18994350f76361ca67879b0f9e0ab413f81c726aa116c18682f31b92440c7808281015a3d7216dd4350d86510c3dd8d631b0e533c3cb874f0f3221b41bd8003027215e40e3810505b6105c2be867f094a4a9c7f18fe10c1e56bc49b8fde882f50d43618d631b0e0dec00181390af2) (ReplayFast.packedGroup 6 0x147430a86191bd209fc0738627222e11a434b40e79d7e3e0412f861f19360aca011c00f1c9a020c75f80330b5215040e982590c0641ec86b87950f3e083c3dc813b1f02008c1928fc30f22240437d95510a9e01144ce8f0080473afc12c800f1c9a00cc2a0907b0f3221b49b58fc503060644073879d0ed2435c10782cb04620b247c081ef02e206cc0da885b078e42b46fd95af245e149483e86d30272296401141ef8066150412c907b0f3221b49b5879d0ed21e5486b86030b521e0c3c38789217a21f445181ef0d9e0ac42df83c725ce42b2158c5cf2962410499c800b0ab507be2a0907b0f3621d41b686370cfe049a0c8cebf0066150483d879910da4dac7e2879d0ed2435c04185a925b64b7c3f983c708fa138436782f709de0db203bcfbd215a2482007cebf0a8216a4019808304c6435c268848b02d2083c422879910da4dac7e2879f0f3a1e541648321032201dc7a980db001e208c19383290c523ecc7de918f078e296203bc61b214e4bcc13582fb2956231c5ff8077090211fc14b85050a060df20c8cebf108a1e6c43a8263006615040c8918f0c6e42b430192391ea506460b48ebf108a1e6c3e7879f0f3a1e5413180f50c3e0b2436782ff056208c413e8bff001e0ca42788fbd032211f42338968801f3afc13187b901b6218413f860303a6003c3c881ef008a153c1018f0089e30b0c4a242b185923d4c18f92f304d609fc1588f80891713c475f43219d7e21143ca87b9063a0c8c19082f705de3e0424584f191263f0a245cebf04c6429c7a980db10c209fc1408f0109162f7a268cebf0b52020c13190d70066150496d84d106da13bc17a82f705de2792277c5e92b55134675f82c904c621143cc886d26d63f14019879d0efe41b47e1876925be0f1c856847d0d9e1344853938f1ea5134617c84e089973ecc7e380a30b6112b68bd881722ad05e60a68178895712fc3b74487870e2a62220d00d1ffe10b473344138702303a1e2c4ab1b490d861b08f80876337847f383d31fbd0e5e7cb8dcb1f42027c757435b899609e434e854927921524115869d058e0484657858b00060084910835a86db15047da4361a66a3aba19cc1a303362414248432d837606dc4bd40398072381a186c69b0a920c342cb94570b7a15841e6430d8d3617dc2fc84f105f62eba170c965021e059a149cba516d244e44ff428d88fa56c400f83be83635334038402380463f22093c5cf0e4e17ca011cd651d7e3c047a9802d0502094401189ee817b0d1c825406580ca02f46f391a305ee0bb417e8003045e1cd42fb81b0817b0bec032841305ee152c28e851b03b602f42c682c70526049c10d8b47027622ac4a48a42824f086c03282f705f6076c28e851b017a16341638293168e0e5a05ec065044e061a032c2f7024e1644471820f05da147417d828d0ef6049c032856505fa0b84852820104fe41f487d837b0a960e6405e870c85c30bb428e82fb051a1dec1f5428d80ca39042a594ff11fd049e03282fb0a960bf40938227234653fc8529206844b006c852952c824f0bec2ce873300ca0bdc176854b0a3a159417e8fd9024e31b4a9b86bf044a091c401813517e20a2c5994225a1e64c3c43b8bf107ce2aa2093c2fb0b3a0a3411284971fb20bec2ce828d00ca0bdc176854b0a36049ca7f83b119bd0a464a7894280cb0bdc17d82ed05fa01942c88003045e086c2328291071a4982148c1db0a3a146c2c685910a960a44228824b214e1dec9f88b47003e440463583e720c2294422f852e852301848dc83eb2226125c8ae4065824e0bdc17d82ed0a3a1594a3b8d8100ca2d1467d406588ce1dec8808064851b147439991a31bce578400d830c824f0dec091850b0aca048c1bd859d0e66049c001907500f6469c8af828907c2118493e9264824f0dec091812705c2367a093c12700360dec09182fb0b3a1a440c384f505da092c5579261041e0dec09193ed0b3a1b3ca0d821b282a171463c84ac824f0dec09182fb0b3a1a440c384f52346498417682f7024e089420884410b8a31e41f38a42824f528c9f6926d04be098c3bd8e4080b7006402d816712c9048e17d837b0246159414685f704561cd411391a727f60a44890854b2a92379c8d18127003600642ed82ed05fa15cc3b1832d14a206c414e8657222609241e090ad0fe62dbc58289a927ed06c614981b102821afc5b9432da4da04ec64f42918246089c6f3822d0042167a146c22d00420cb48bc85d50481092626886748253468c2ed80192691048e11680210bee1d4c116837b0252048c2a5801d038e17dc14887350492221c35f85e10bbd092617d85f70252048c2a5801d02720dec11680210cda0a44aa4824920ea0a342f0822b078642b45b78e4315510a3609481230a96007409c837b0bee08b4010866d0522071c146830d05150a3600e822d06f6071c146830d85da092a146d11d06190926116801d038e41d439a919105120f841e29519007a3d7c848824905160c32091c37b02521cd414683390d82464435f87090bee1cd417e812286730dec39a828d0dc61c242fb8291025208b4010866d06720074455836d038e37a4848910114850ce61bd92f685231cd42a48c25048308b401086bd0671048eaa4822d004211ac09182910a960e24a97890d04810a46116801d07c241d40e3934902ce)) (q (ReplayFast.packedGroup 6 0x40b410081fd03b6011400c820f0436498491d808f092e0f74059867908c23dd43ff846720361f5c0b2866705de0d3c683840506ce01f48a190d71e6d02ce0c884a0811f01041e3905f07c651141b48475091207340478bb9016610943ae419187ba0784281845b098e19dc0d38802822f0fac83e829d0572367c38882dd181a128412483fd03b605946c48629154a2af4a168ad0811f3b6c7ff8f9b1bda40047fe86d70ecd016e09d800f0002016c2328469000a045c127848d03220e1c1ca82ef05ca0bec0d981ef011e0f8c0ec90e7072d023e1ca8387000a11940d983410082023a0f7c395070e001423281b30682093c0ed8469008203d404783e3092e0e5c0f094eb0d1645fc2218f7a83c30e5c4b18c270cfe1fec76f41db9afe3fa477184132019076627581d922fe27c431486b683b3287c3148a20811f0d44187944480b7045c0878465000a09c42468191070e0e540ed804105ca0bec0d98341198e023c1dc83b500b6408a0d9c4e3059e511208bc0410976001409a81170316007c0d98f910ada12620d9c005026a01040c590a5043207ea0c8c46904f615340ed8649008250242ae92010dce001409a812d022e4294071821e8307193c373852682b3152c89041518a96166a06fc5351dc10006007848d0082000409d80df1e223bec78a8e830a9a4b1413a83a11a7e3c1c77c82510825037e09d848d01be559c82f95110a663e8c8068ee3078e403c02080f51e8237d42d4940f0066540408195890f2a1e742f690510f4220743b492dd25be1acc0b481b5029a51240fb878b1ee60a049c894b3200608147f440df86f60e541c381511dc634cc2a6827b11860e8476d8ea301be3b34193804b03aa36b430b80831d2105461c3813b091a05448068f9f1fca153413d88c307423ffc37e8f6e82a30e541bd853b02a2164c6bf4151870e0e5409d854d04f6230c1d081511aee356c6a786fd1add05462ab813b070e0dec01683df02a247cc29d82a70dba3e320a8c02d0aae494c3d08150800304ec0004007808212ea000c00f008215e430f800f091a00041b783eb000e135c7b78ef91e8e3a8c6e18f6b0a6e19fc2ab803306561804253815920f61e543c985b31ee1001e30f848d07d60dbc0ec8603000e3bec7578dcb1f3e3e6c2ab854500660cac83d87950f26551c7d04007891a0dbc12a81b30cfe0644528903f000e36dc019818303c106ce76f8f111be23ffc14089e68323095433f8a51207e3a0c003c2552b150006007848d049e00047578edf1d063a8c33f800b05021f2c1594001849e12340c880010066372c6db8dc31be20a0400387a300d906462a284d7049e123483d87970e9e06cc7b78ef91e8e370c2ab88cb0cfe0decab395110a3a0f1c7b887670dae3db41ee8f65013e18942639105032106ce12781ef06f6060c1ca81b283df180c127854520f61e64436848d2a22078477d8dcb1f3e3e842ab8ed91f2e0f747ce936b1e490786a88854520f61e543dc87a103c23c4414086fb29663ffc1028fe483c30f1c301854520f61e6c43a879d0ed21e5433f800b26de129c63a8db71e261b5c36a86d10cba3c3c2f583dd1e163b64470840d0135060e2a2907b0f3a1d7c1bd839503060e1c0d841b3891a08140d98d7b0b06356a0d9c24f0a8a41ec3ce875f036106462a2831720f5060e6ad8d3f1a9e34cc4358d7682db201c1f541258a9a234204cc3d71d99024e7b880931e3e370c63f93390bd20262073c31d04d60a3c5e88de70ad2557445d409981864ec2027c0032761003e7958fc9001e3afc2a08dd50f76013a03bc7b7042d013e96e90510f2a078a011c27f28724272007cdd5059216a475f80330106003c7e5830d01ce3e04a8087950f3a1e6c3cc90510ed21f3c436820b041e008c13d93a31ea609440278313036619e4a2888ab11e6193a027d3a304f6020c019804f257e470a027c27b078e22aca2881830dd6119c26f40239d7e16a4041800f1f96039c7c095010f2a4144105820f0f3a1da43bf80330592393401186eb0322013c96f8099078e42b406180771ea6278413992e3003e049417f8c13030250fc87283f5116501de75f825d271d013e0c8800f1f963afc041830d1f8e039c7c095010f3a1da472680230dd609742d4879520a2082c107879910da1e6c3e7875f20aa1ee401982c902d205ac0b682ff04e63d4c06d82cd0496013c14081ef05523c042b784ca809f3d4c1078ebf1f02078411c8fc30a2a17f43038bff0f4a0114027807720fa11646e4820280ef546c9a58076809f02ac7a98f811d7e07847e185a90a8232e47808213009e130c14c84530535092e7268f531f023afc12e830d1f8e06cc33c8dc9055a07be13f82811e024c548d38fb3119a35920d9cebf055e132c13f8281262a3c020c8c00f1f963afc041830d1f8e039c7c095010f3a1da472680230dd6125c12e85a90f2a414410580330a820c4c11582ef14a605942e785ed098219f415a40e7801e039a0a8c795274d039e7e5813b1c9a020c75f95010f3a1da41d680239d7e00cc7e288ab20ed003e1648ebf0a82003c72680231ea60394073826d10a2092c921861904fe0a3c78081371aca012c0a895f30f2a083c3d08ddd1f8e189c9d884f501860dec81740e780463d4c0078e4d1d7e00cc16485411f02097c83d879b0f9e0394138824b2486) (q (ReplayFast.packedGroup 6 0xa8c094891b12ca051c07a81210c9a000c250898715022a6439582fb138e2a044da8aa4825353cc08982a3153e04843268a81138e46ec17d8aa48227019c0898a81000600644c3948703760c6c3f48775218a2a5a089d4f3054602fc2f28d0708b657441fe4065825e29b200cc18b29e651dc2f4894b0546044c2a4854b001e006488e813104e2067454a4019a9e60a8ca3b82270bd2252c089954900ca14642a585490bb6468c24c8297003209f409483c1215a2a52094cd9d12c901962a5854905f237a48dc86272346019400c85db235204a413883c10d8a42b44fa418ba9e60484a3b822d0546303417d8de9237239c4118818b20ea582c02b91450bf6136c00781310e820be413989f5033b512c93c88bd0ff9062e32689c714da2a9418f8a80826351dc007824f078e47242f483f11d2216a43dd861c825f2a9418f89c6824b00143be40eb836a06ec4f440b3a3024312058cdcb1bc237c46d688b71be9010620d92fd08b24d52013c135003f0a6400f82c5058602cc233869f1292028200fc469016644ec04f84670006007c0088013002a009c020803f12160514886846126b604bc098818b12be09f414580eb07fa049458b899b16322c7c58e8af5162a277405881b5285e02a40568777073a0c1a092c1db013e19e440983671772151483d879b10ea1c3ca7b87ff0bfa129c36b87d681d703ac092418b92164434098846100061a649aa88b303160ff46cf86e10e2615341108652831722ccabb8461221a027c23386790486376c0c594e5203639fc180836b084e03743518366831724c41f1413188c2027c23380030e061c2c98b80f32aee4d54248813126620f8a098d317004219e465b83a51cfd04be00f8041013e0054059830d04fa0a2ca7e86a1061a11845bd81258162291a00fc0b3024a006c00f904b066a000403f851e824b0494825851d23b6027c23383350ffe00041f580b10ca22b0c8bf8b06824b476c19a800104f90436020857881670a6404f8467024a02cc16182bf0d4a04c4205812f030a0e94b04810c830b41cc376412f858a0b0c151809f08ce336c3a840b3824a118420e809f01664acc0cc812f013e119c33c830f048d04be05992c30a3a04bc0c281a305f214820c2c469007e000c34940b3813e44340c2809f08c21074485910d2a0e06740928469048a02cc407818b05aa152c350946b03a102ce4858b71024a027c0594247a20207e2122cb71024a027c23380b30749067624892910c3206720fcce6520123b747fe8545061502cea9b83592a0e44f204fc09f058607e415f80b305d6091412380150a3a11a482540b388ce01d605981f9013e0afc16180750d2a0afc1618b4728f621e410e88ba8167027c15f846101660b14151873b08ce299c8648469168507e604f81f90276119c16282c30546125c36141f98d3e027a0e0d33d1ccd02ce353809f88d2027c34880b30e16189ca7e40b388c2027c959848d121654bc00892f707ba0fe400a86a1061a152c5bd80b327ae1a5c18686a108c22dec964890b08ce125ca668003220215cc0b2866725ca281c7198165044229346328a448167171448586a1061a119c230800300421d4c36485890d8e13740e09507177a0b9c14581f8813f118404f824b0166242c14d82af07fa0f741eb429ba62e55dc8ed83dd1835092e9629317053902ceab3951120be14641ee93172a29027e2338461066a19e41218001013e37c4158824b0571027e19a800125da11841218679013e3b847668dad0a6a415c1258d32813f14ec2308243066a19e400092ed013e372c7c6824b20ae356a04fc33500024bb429d8461048619e404f8d931bc2097482b942b1a124b1414d409f88ce0cd400092ed0a761184121867904960ae404f80b285730f7438383452035092e962824a81673f9c82b8d7c813f4bb4180825d0166027ca158fde856337c48058f9f1cce3fd476f825d013d0a6e230931705360dec14e82af07ba1c1c1eb815a855f1e9ca8a892512150a7649c92c307ba547214dc37b08c20cd433c824300024404976829b12724b0c1ee85330496364c6f88df31b5a37846fa8de5108a44fc2aa81d3064e169c3ca8ded0f2610743018dc284974b0c28e853312720f741e3833500024bb48808461048619e41258edf1c163b847668ee31dae155489f8327010a169c76d841d0832135c68d846d05e22152125d2c30a3a14cc19a800300024bb48808679053a39a4807913f0496400214ec3350002440497692c30a3a14cc49c83dd08ce000c33c809f1cc23fe489f824b1fe10a6e230837b0486257c2338bb9283a05f44ae83dd01650a6619a8000851f10d42148e6284db1c042238b7a84ab405421a92168497071c3ff4249878e019c1eb83b104731c1c0ad421f87ba3fda10bcdad1dc20f6c76e4213866a028c90893351dbe3abc766867f10b908167f084291fd1080e7f393fb1e2507f619a90cb0a7e14e4186900a83ef4a0c7cf41ef8a4a159490a41e1805e0cf20ecc6cd10fe340a0d9d44d0bdd069e07a840683233bb46d883d91d85062e2a593030d4220ba08bc4f3083d03862be84a0811f16e43b7405ba00a35e42098fe28003003c000805b011d02ce1b3807d013e24547fa408fa0be04ec020800503ee0fac0968135000604e4ab3851d0a661464a88848d093225940c580e1022e) (ReplayFast.packedGroup 6 0x2c600480030161033e0018dad00b237d412f8009016101fe09c80591bea36b40068d931b0a10d403f837b241901fe00680591bea364c21a800300b200241178143001619442ce400b9b9636b46f88963001501660728def01f601fc0018059001200346d68547066a1eec117831305de0b7c99a837b038e4394b0d80cf13c219e46e58ddb0569039603f80e481f7000c00480fc81cb36b40068335266a4b4421884231b2637b41868715014501fe006833511561bac001800900fe02c69d88dca80ff003419a88ab216a01641e38dad0272364c12e81051bda183c9a5847d08b6136202cc0090077003419a830d1d4e37c46848dad0a8e1ba42c98de127f636da011c003038d002600486790076016403f86a7004501fe004867900760164684800d1b5a151c19a8dcb016237d412f875b00fe1e6c753887506e2018a058cdcb0cf201646848dad001a0cd41868ea700fe093c1288dc3016209746c940b181d21a3c34c902901ca568c0b1880b0bca117203fcdad001a151c19a87bb0f5641ec6db879b13b640b202ccdad001a0e3c02c813900fe364c0a180151b9609740588a9d020a37b2058cdad04ba00342a383350f7637d4005913f1be203ec6f6403b9bc2002433c8dad001a00ec18686a71bea372c03e8d0900f604e41e3940d1b2501f61bf89ec8077378400683351be2028c2aa800d1b5a0cd43dd91f2801302c41078dad001a00242ce803b00b204e403f8d93002a050c6e5825d094204144b18a9d1bd900ee10780b1001216746f8800d066a3a9c03e8dcb027600ec30f82230006261c2508aef19fa550422d8a9a80fb088c03e400982ca0e346d6838f1a1237c41bd800d0a8e37cc5f381cd266a1e5400485b520a2082c6de40b19b5a37840a5837b01620c341cc8df51a12013494b8dcb027600ea058c37b24c2003419a839b028637cc00683350f7636b441b933501620f1c85a88ab051a04e4323414b9bc236b42ce8df102961ba4684414b801a0cd42ce80a30446050c6e5807d822651da01dcdf51b5a003445e8d92801700346fa85430076097cb18933f0f2a1e6c6f08875071e018cb0884451b6e002c20e8dc280c737d400683351bda3af48e340239b5a00346848df10276364c0118df51b0a10d446740238d3e1282006c0011baa364c006854d061a4b146f88d091b5a14ec0118de100fa01349a28dcb092a370c12b80db0295008e6d68dd51b2600349628d09061a37c42a68275070e0f5c00a8a9d1bda03740118dcb092a370c12b814b03a2012c2138db71bde0f74ae940239b2600346ea8275002a2a746f680dd07ae0f1c1c38df3061a37c46d6853b258a3424980825d02be0d0c0a587950f3a37bc004804b20aa1d7c0c58db71bca018c2d395c4801b36b46fa8dd5001a37b4011848d1b264bb46c293771089008e6ea8df10046056412780071b0905666f88df504420562011cdf5044211cc0ac400d9bea37540068df10442008c0acc1e50002364a011c24f06de3612006cdd51bea123497c8393256654bc6c98d851a12004400a884525961e543cd8de10e961e8443a8229083a52ac30d843f088e1124011815902a236dc2a7855f24a6426413f800d049a4274219909f1bde140c26692670bf21d1a011cdd5091a0e4c6fa8d93108a1e54a9780151b0a1e6c43a82290c361f3c33c86a71b96008c1594229872654bc00892cb1bc21ee42468d930a8a370c30188c51be622bc13f8def0e0e37942d383e52a8a36da006c37b0002364c6fa8dd5044237c4a978015108a4c043ce877f04c615143cd8875278237b4006841d21f2370c29292b90cf20542006c0011b2637d41318545087e00346e180db25a500361bd80011b2621143ca8dd526021e743bf82630a8a4f046f682211be24be41e38df325663424a97801125963784026854b10821d7c82a94ab08da00346f283dd076a37bc199882d06c6555c2b285131b6e16ec0569374801b11b46f983c72a9e003496942218002364c42293010f3a1dfc13193c11bda088411d8445045237ca11dc41d25b2370a114c2210ae600046c988450f2a3754980879d0efe098c3cd8875278237b46f0807d064e155449c83c7045237941ee8def0dae20b428685130afa16ea114c939078e41542a281d30b4e1e4c3018dc3295611b49838dbc844315cc0008d93108a1e546ea93010f3a1dfc1318545278237b40e984331bde1c1c6f28df30652169c114807d2b660882114c8df088a36dc20e855723de370a110c0011b2637542198def1be62114980879d0efe098c2a293c11bda1c1c6f281d31bc2155431241e59bea08842168ded03ca37ca110cdf5260215cc11080b10286342429d87568443121c6ea41e59baa4c040f287950a76074c2198def0e0e379419485a70452378446f8db70aae0884317422983ca1e5429d81d30aaa50ac110c6230f25052e6ea930103ca1e64436879d0ebe019c0e8814b1b9601c42a684951b8637cc29d857326020dec03e91db069200541e38a9d1bda109c3048def07ba379484185771db1052e6ea81d1260207943ca853b0ae6019c0e9934518c638cc1bd807d23b6005454e8ded0656109c3a480a502963eda0e8d2d30a7606761868df083170f74abb83a706f6342484783d71bc104c66d68def086608a46f9412f8d662372094c23b1741044ea79811318be))))) (q (q (q (ReplayFast.packedGroup 6 0x45447664093878e01ac2f48509265219e404c806b00bb03d400481cd21d2025c3f6824f04ba440446b90e51f39006e00485e92a021e5c3a785410b02143cac4879d0ebe002c000803300ba006ca448071012e1fb202ec0092a021e5c3a785410032089c2f48d1f1cce1c5ca6e8e5927f63862029c01b00a60a8c005800f044e08b4250805d0726261c51680a704565864540405d801200cc005800f2a020e243ce875f10b206c2029c5950586290200dc0092a021e743af801904c6095c029830d1afe519400d804b1e29014e00580092a021e5c3a78541001e089c2f4805d27f6014ca6e85091e2a3be433c854d0ad5017600580092a021e5c3a78541001e17a400d912f00a7070480689470a9a55742b5401b8f3221b43ce8769001200cc11380e70125002e0058335003217a4004801b07b256242c385a92875006e0058019044e402c6be838300a64fec0d28f128017002c02e801b0bd2002405788bd1cd102be01983d90c3a22f42d48e268017017419a837b0016006c2a380190bd200249d284a10f3a1fdc93780af1cd2506c803940d078e42d412d8a59200102be2a393a50f3221b41ec85d30c52170202ec30d00360cd400c80091cd6403c02e837b2946002c9bc85d3085617fc801401b866a00641138009003602bc186805d29464fec47340af866a0064113813b003a0ebc92a8053815e002200dc61f066a006411380090036014c09d801d09424fec0518587274102be2a385e9274a161c3cb900b0f8e3f9a029c61f0036303409d90c280370cd400d85950015006e09d83350032089c004801d0bb6468c00d8053015e0f1c1ec90b5115653fc5a5825f08fa102490640af8c3e0cd400e91c9049e254c2fb85f91275014e1138335003200749fd861f0bd20024a0b941b294a0f6463884a10c5256f200cc13901be08b4029801906f60d549bc81c725661eec007830d0bd203ec0728e0b1cd639a46389363085202bc2d38e632b5e3982072c5e901ca3b84058cee3086a02c2072c5e9281a039480740fb80a608b400c837b038e0c34127910112920d64428862681cb503463893d326c610ac80485a7200656bc7fc40df845a014c00c837b06aa552483a92b30f76003c1868009078e564c1ec90b5066e22aca2583c1279e0f0c2ec9519200211b401e87fd04c6295200cc1430031033e2f48e692102389a00cc05306aa006402992b3061a53fc09c9206818721b48408e9080330e64115801880a7050c029407da7b614b2035c53b01bd018e77085171cd1014e031837b00d60004976822d001e45142f4807d00a63e7c7578fa11c823e349ea81d30a764e9c19392c50f2a1e6c3cb8fa3220221d43a780c327be1612061d2c51f46144c2d388af1f2e3e7403fc3dd1271014e113806300d60dec0008c0d001e01fc1169145018608acaa9803f20ea37a4029806124c64b14119895881873034033822d045612846f493cd29d61ca40de8501109a1dcc06680a7206628aa03fc73b1bc501f61c5800e80d7018c1bd833501463d642fd955d0e8201aca7f89d102724814222846a80d7018c1bd833501463d642fd87430e821c74aae8353181a019c116806b24aa37a49e6838529d501ae031806b06f60cd40518f590bf61d04aae8009006a17a403e8ee10272382c03f80b1aa1e3a4203fc42b08d6111476d407d80c601ac1bd833501463d642fd87430e821c74aae8009006a3034113822d0bd22ce4968879b0f9e12849fd867d1bd240ac9e694eb00fa4d8c18192b70b4a168c496407d827211ac734844508564002035c335014600241e3959307b242d4455813914b21ff43ea900080c7089c2f4800900d601f419a94e72b260f64acc8b390f2e1d3c031407d80d656cc007406b844e17a4004807d00663b7c0358e9080fb01f47488f3f1e7a14ec9d393372b1101f60358edf27e6402a035c06b1dc219542a7855703cd01ae29d93a50f321e5c436874f2102018e99494dd040501762f4900f1afe45047a04059a7a23a4201dc98522522642005c22706aa002c6f386a70039002e15f866b0b1e0d54186801d0076468c00d8aeb06aa0074186858f00760a549fd85db0e7616243dd800f045a00842f4823f063213a429884930d8e168485690c7182e21dc276800b0c3900ee00e87711bce1cecaf0400b801e528c51186e5282900260058df5033a36b40068b390f2e1d3c00485e90a8e12946f0803b29ba49546db403b801217a46d6800d16721e5c3a784a51bc215cca86803b1a12002c6fa837b1eb222ccb1f81432812364c6e5825d020a37b46e4930a8077002c6fa80670012089c01d400b9b5a002c12f8dcb0c3e04ec6c2400b8016342430f8009001a36b42a3833500b2233c6f8805d0f3a1e6c3fb887503c2236c1bd837f02460f1c85a88ab1bc2296442b856300c6556c33c81812a9231cc1ae81ac80bb00345748dac80b3002c684861f001217a46d6800d066a10d42178ebd1b2637bc09d8dcb003a01f43ad8de10f2e584402e874f06f637c44b185088017187c004822d001a36b42a383350f76050c6e5800b04be0d541cc8139038e4de46c98131257636b40068335086a4bec06e8ded2b5e42b41f08aa8801301646fa8009001a36b42a383350f7601fc68480cf016201f43ad8de10f3a4fec3af8db700960f2c035837b1d4e030c2ce87c5045d) (ReplayFast.packedGroup 6 0x207a049c26b18090146140805100d902167d882591e9901f685282d703fd01de15584a080d70ba47aa8f510702352a034c09713f1018e314889680bb40c418a81bb1365015e0de80eb00862d9a029cdd923c100f606889ea80674b541f0402f87b22aa200dc003003600f4099869305a641d401e895700ae04cc0958137038e09c44418bda8037000c00d802f078e003c0e392d10012278477093b71d2100be00d8003038e003c1e3800b005e0c340a1932b00660f849f080531cce059499a80e108c222ccae88f35016a3aa44ac4053801e4cac902830d001610ac12e8fff2392059407086990d1e09cc4054033801e028c99a402f80660f9a00dc003038e003c033800b00361c640a1813f21fe008430d87ff083a167422d8445014600bc8048033a4720f82017c00b0b3a10d47338e650cfe2a7c08b8ba7281626ca010c28f2b8d006e00783c70286432c00d920722020f841f3839f18e21fd476f8ee310ea4dbc30092391db5006e0018143038e002c2ce84f50ffe53e48808019867e31c43fc8ee31c163b6c3c093c08017006c2f4802f00120064186800b1dc2085c76e8d331dc640ecab188710ed21fdc272806302de4b7c748400b80360c34004800b0066281c9d2879d0ed20084065806302de4b7c7a0826308660422010c0090016006c1868a07274a1e644368001003200bc2f490071af2399479d908100420dec2ca805300b9008600d800b00020c340178cdb0bf2003c03486790b1207e400d854b005e08b401085f7084101a600d830d005e402480380090016281c9d28795001e00cc0e985e9071205442508fe30a9e0c9c79d85a927ba1612031c01b001e4acc0009021005e17a47328e0b1cd22504735402f805e018c00d85e900120c340058033140e003c00081e31cd21e644368a5d1cc20f7497c402f8032018c7058001066a49e400d830d001234cc0178ee10bd23a448a0950f0bee17e49f6844f2579018e00c8069092e006c004830d203e018c0358ced1afa3b8480781d30016281c422800f0f2a1e741ee905120aa20743b48ff701360ca42598085018e03140b58077082a065479f883910361f6c20190f1260e4c9c2d5807d02a501ae031901f00360c340048069092e17a4035800f07ba099c04995890b4e16a479b40938a7a407c00485e918b234cc76b83290b4e247c84188b9010a031c062886902d6414482a881d104a553c74881d70416374c35c8077082a065441c881b0fb611e403ed1bd214210b41ab92c680ef012406b874880d7006c18685e900d5018e034849700c601da035c00b0161018e00d830d0bd201ac7488ee30b5214f42df88710fee41c4031406b80d6006a03bc22b00360c340048d7d1dc2403c79f826325d6290c54180c705f60b94559962114dd01a600d83c700d23b84035c00b00c501a61e3801b00120f64031d2f9001d006e00d85e920163b7c2a08f3d0b52002400c800b006635ec007800103c657c40658e670f2a243c5049005064e013438381551f81011676e9009117a399200dc06900160004034800b001e00642f48045078e006c68f871707ae396200dc00900c601141ed83c70bd201ac034800b274a1e644368a5d0f2e1d3c3ca9051001e00cc00c807d0b0a024c96e93d1060a1acc00d8d751af21c1c6bb832b01ba3f04055834506f653742c085090aa2154c38f8076803701a40058045078e003c2f4871700360f5c1bd800900c60f6c1e38069001615cc03593a50f2e1d3c00780190bd20ec411c8436803701a4005800f0ae6006c0314093878e01a4005800f003217a46a2871707ae3cc203ec00900c60f6c034800b0ae601ac9d287970e9e003c00c85e90a1e16a42c08d451e760dec38b8248808b01a4004800b00d64e943cc886d0f3a1da400780330032018c2f4865d019e42042e080450cf2351436787171e620f5c1ee8f3b02de1b5c7a08dd100f901168418c7f1e6d006e00d804480d3018c2b980991dae169c004808506520064699809306ce02bc00783d7078e00047058029044e01ac2f48e912106247c45c81d710d201a4063816b01f2414482a8fc1146643c41d583a901ae036c98c87db214102662b9801901260d9c057800f1a660f5c1e380011c160024014806300d617a41ee81610fe23a42049c0af0002382c0078009003234cc014822700d617a4061821725d20264383885f1db60cac06e8e911f82013402580928187089c031806b0bd202640618862815f0064699800900c617a41c191411d21026699494dd01273b349fd8e8280c73b84031809900c602bc7d0800b001e15cc1168395258a45140008c2722024c447894063815e3e84005800f0a7608b42f4837b000239a401b80631afa4b148a2900f0ed63c4a031c0af1f42002c29d800100c61e743b48e6904ba003c2b98067283a00241eb83c7006e01f40b7900707ba3fdc49f806901be037406d8092815f002c007853b0ae617a415181431afa00b4057941d00020f5c7348009044e4fec9d38f130f2a1e743cb855700961e843b4874f24a615fc8db80c7018a036406f825704c63dc4501900e81bf0f1c03e816f200e450c10f40af828602666be802d0a7617a49d387970e9e53747898ee10bd2495438b8fe68127400488f8f70808b0024014806b044e17a468a809310ca219c3af879f26c201c402293a71d06)) (q (ReplayFast.packedGroup 6 0xd432790cb216a2eac8078ff9104a41543f7833b29462dd480a410f803a03bca8884670272116c1b98001021e42d40fe81230992193c5d58d7f1fd2528c026c04d1985048e55480012a22119c00e813908b6010c2708f69022a028c1868204822b0bdc0ad410f803a03bca8884670272116c0218b7f12ca022c0cd83c1077e148caa4922109920714590944b0446056a00ec45b0396010c08a810f08ce04b400e850302460604291852916b619dc0948b7f12ca23d40a4c2ef049904a629185ad02c60eec6cf81288247002ca8890ad0246119ca8882ef045a07dc4718a5b0442044a091c467004b002c2ce401d88ce072c00e91dd0b3900762338123003a116c13882ef29e60b74620401d804a119ca88813908b609ec0a488ab155206bc6cf801d2505052650e8b31155100960968467021e0454a88813908b6072c021814921f6149428e859b26aa0ddc2f084a11ac60ddc012872509120f249418ab313922aa425e95968293116c233841d021e092c6208123039e53ca091c467021e544409c845b008643cc4e48aa902460ddc9aa90fb0a4a14742cd85e129a62e645cb84bd28e1048ea8890f3155209ec47c409f814e027a057c04b0051027e0a68149031d0266107824c805316a4041802900e21d343ac90510f2608d4106407583f2214a01ec2fb013e1a9c03a8467028604ec0a080af013200f40b980ff242d01d604f86a70d2a0dec17e820b0e66119c2308143057e04ec04c812300ea06149fc90c90485048e1bd87330146048c3718b470bb21c12091c20b0e66061452f409f84161ccc091809f181a1aa204fc20b08ce048c0cc809f092e1ccc35486650ce60dec01e8099015e118417e817301fe05d41528e41044a04e43348d5682eb119c04c80af007a05cc07f913916a21cbc8a5814d05da2cea091c467007a026405784610d22048c0b98175044e2d1c2e3857322ee0592113c20b0e661bb436086bb1f76089c12d8dd682eb119c04c820b004e44020b9d17f158504961058198807b0264057803d16f211845be82fd0136082c39982ed16b220d45c1828916da0cdc04b800c807b02bc17e809b013205d41768173096a049401e417396aa13ec0b98847012e1f4c0928b770d72097a0bac0af05fa026c04c84b109f6212485b945d05da082c3998b5501fe480c0ba8b57012e0a245a9412584161ccc1448aa8815f0bf44e2917f05fa274a04cc2fb149a0bec17b82fd01360bb410587330d9e02bc04c9537092e44a40928afb09f605cc4238097106633ac14484611611026635f8099093e4572057c6b7236202ba04cc09923622c2a105c2f704821904322868f04160f3209ec13d003d0906320864509d20904b1f425f96aa2ddc12f90a111622cfa12fc8e5248e28420cec1211105066e0cd819c84b7093c14842458dfe091202bc1bb00ad093600588e284971c4413642498e22114202dc37b00b5091e2348570848b1c2c43b423f84c620b211dcd2b108508e606f8b9b21462d92119c909014508beadb800f070642a20c3c00b030d08b61fd88e2832f06f4075417f85fa0be415182eb0086549c94785e70d66475c31a84f902fe442424b84a307222b4a0a5c00f202a3f3c21488fc8137052ca74809b032d08ae191880a8453107498e422797e243ec47c4221a6d2028a10fd10b2a710816102837f2b49085e30692888417139c47142038ab2293203ec07d0cdd05060a0801e8167008400740a982ca02a407689d3139627145c59182815302a454980ab157a02cc8c440a9840603ac5428a8d015212dc8934203a31246ec3f48ab726b202c200cc30d02864acc00794f92202002c03d83c70732008c27a859d21961ffc010801883ff002c2ce900c83f30c24053841483cf42b49a588aa83cb0f844978d9c83c3259409a812d000a0f841f3892f090a0b820c0cc73030225920eec47d15da14a4639950512c906467bc81e1032201bc1ec825703b9074617b81d083c337146cb82571b61074658989dd16362c0c08b84a905b5071e10d88e2813706ec04d4179a2d62fdc5444039907e182c01c405d952a036c4e38a41036a0b9417782fb14da2a040bc8aa4806f00dc02040038006017201dc00300750706001832c8363000c8fb41ad800610ea0cec0030e35065e001886e8317000c604418193ae14420bec9d70c91058e4eb929a82c3000c5fa415f80062f120adc0030c9500964eb802482b3275c3024155800624ca0a9c003187d052e00189ac8267000ca8b40c180060302098c003133d04ae00189a6824b000c4cc41178006266a084c00313410416001898e81fb000c4be40fb8006262207cc003130103b6001897281d7000c4c240e78006260a072c0031315037e00189b081b7000c4c340d9800625da06bc0031319034600189ba819f000c4d540c5800626e2061c003136d02d600189a48163000c4c840af800625d2055c003132d026e00189788133000c4d1405b82fa3ea40ad40418d0a470a00bceab04c63e2a00ac30f0699004eabb801326e255dc234958c80270c342a692c307ae55dc00980150c9e56341278465059e016c76e40158d3e0d2a009c013046e0052009c013061a153496183d7042e35e480286e91fc500562a692c30249004e81e8017002a004c1eb95770a9a0b3c076846300824bf49bd8dc907820ce486883fd032e) (ReplayFast.packedGroup 6 0x1e9c5258a49073a11da084cc270dd6401a06fca4d011a1cb42e485f10b5216942d390dd015a472c5128a450de6292a068c4b10c4619fc8b087650b92421a024c207012e28ec0468a4d0372034406f815d0962436442390bd10962244024861f2072195c37c8108809323c44768739019e293404682891496012424d40df94a6023452681b901be034404b84b121b2211c85e8d1d0cae1be451d810982420aec14f81e90446156c51240df949a02340dc815d0256045c3148bf708be0422068c0d1147d033e06780d9949a12c48ae40cf85ee033a068d4731499033e0b48a4d0962138c52986790c9e43aa062c5a50d621ad48434097812e031417b8a52818b29340dc808d096243644248885025e02d616f8a3c812f293451f82a928e5023652685f5147e0bdc0cc818f030a02d416f82f5033617440d7407b8d660534182807b050e0a140ca945e80f71acc182840f00f61f74141928680f706d42694069a756012c617402f805e1bc202dd1910e6e462c2648465006a116c02d807b00d255dc1a283d702ae3b6c7f08d770dd2023422040698e6e119408a805b08b6462c01a84c90dd6079a02dc467022a01ec17d873709aa0594034837b0012116c8c580350992031404b89df142a15f402d92f7061a552485686cb02e9016eadb83d700b5031622d816505f6135409880d101b203142be865929360bdc0674069822a1354004846500d2037a0f3c8ab215a14140e881e70eee14a4a8241d197e619c4007411583961cdc28384c900f60bec26a846708b6119401a81d1068a4bdc1eb815729ee04520e8c02515521bac0e8824b16262c445cb41d184aa003a08acaa904962e4c5c884011cc501ee17d873700f6119c22d918b08ca488c31f80a3022a1cdc232922300f6462c22d863f014613240a1803505f61354856927929fe0e74375894303a1084e2638f4e83fb383c1308ef28117019c006833529fd01669e882ef013101461ca800f03fa050c04583c7071e0e641bd933504ea3b7c7708ecd0aaa0f9c00487bb11d61b3410980510cf21fbc44f9051234e083c02c4275872a050c04583c704e90a064b78e528117050c0048395001e0dec140824d041e022c7d086cd045b1fbc828828c811711a4147838f0502093493083950732019c250808b08ca08b2045c009001e42b41ec808b184e1bac9bd428f85020e544558a83072a22ac232917f15590a369e88f2485030bdc140422d845a2ab407d8cd9154d0a061ca813908ca003c1bd82f5059e138c0cb804480a34cd41098ecd00a23a0a13ac37b06c101461868edf0aaa23ac19d87ef0e961e8484c8051296610fc751827f054e40a47058f171db603c49aa426d88fa4d2c917852917f1087610e887884d339a4800900b1afa53d47d0416da50e44d4118949e829f05b488040af815e09a2024c72d20ca213443e8773108e1f4c85e8853029e127c0de85cf014e07e413490dd2b3e03dc95691cd0092155c29a802884cf0c34353828a84bf0594390824d0de60fec545839d2549023e0b280cb011d05e651f91bb137d018623484a108ca117c30f824f188603a488e806105ee05e2030c24f05ee01820cbc2f705de310a0bcc17904b645ac0cb425b951a2b2caa080b082f305e45468b4f2705038607081648497272455480ff1625020601194908017002c04041a1801606820a0c00b028104f6005813c838f002c0e340a9801602a2013c00b004d007e005801e8383002c0e0407b801601ea027c00b009d059600581648487002c474424180161b7a080c00b0201062e005818a847f002c33d42358016142a116c00b0745089e00582a0844b002c31942218016544a106c00b15dd0826005916882ab002c0aa420580164a120fbc00b09e9077600587bc83a7002cac841cf80162e1a0e2c00b0b3106c60058746835f002c4f1419b80162c0205ac00b016906660058b36831f002c4934185801624aa0c0c00b178105d6a2587fd04c253fa063c0c7249d059e00588ba82c7250c4fb8ef481872f0c061919d1775056e2b691a681170f047e6808b12b1018e5658a8d0942018c56e40e38396038a0a5cf871d6a3eb42c38dcc8207022c0d8407f841e088c9c58208801b003c000cd5b1f42052c0ad8eaf00fe00047208f9d0dae08fc49c8513078e040c006415ba58a3e8a0a5d2c51f4604e472092b3258a11540a58a131f3e3abc7cb8f8d03a6211419485a70aaa1e543c990550c063d1ca55846d024600220a5c1391c8222d4757412984c63902091c3d30c79043e9e890d70f5a41443fb886911b618d48e140e3824200d40a240b387b20022046c30d25f202ca026d0c523aa1ba45b5403582760072017c25100d50076233801d0272116c0e5951101de00bc0e7918b06221cdc4558bab02b6528c9649014805f043c281801d01de5444233813908b60004004803503ba023426484830c9e03cc0268205005e506a026c64f21962c84a258d7f009a3fa2046c01d2a22119c22d804309c2023408a82f728ee53fa046c0090002007407795110272116c046822f21520f649649418811b010c270801d01de116c0918129065e14ac071808d02cd00d600083e9003a03bca8884670272116c0e583f9034600d4264814b025204520a5d511215904a609c845b1ed25444233801d03962aa40918b3516ea19840a540358012))) (q (q (ReplayFast.packedGroup 6 0x2960b28139027600140248105024e271c06d8a2d049a029c17b8ec7154a029408a812901ca02e2094c2f7000a187c06c82df23e9045606d8165009208ec10f8114824f04140028049049a009417b82df08ce1944552863523e9041609d8049020a0c341f54105844600f4082917f022b036454f4105827604e41118049047602e476093bb02aa064c1ec80e481d723bca3c402f805e355a072d3351d02330a071c20f0012003c7d0904d0a7e08b419d40e19b9e3ec47c585871d710326a538d68817f001409a8c0280fb048415d822305be01f205bc0490c9e045449a408d8942059405b80e1011a016c05f80ab05de088c02480fd0b9e0b7c073845b100a041205fc0b70446023405b805b05de02fc0958c111c46116c56840bf85de012405f81b50e4e0b7c0648a29057a28ca064c62b036a1c9c711845b14ea0af455f40bf81c2010c02d80ed13b20bbc1118049137a049c31580a710f6388c3d88891139e07a4ae789c10cb60a9c34140b781c20234021805b06f60094126803d041e1cac05b8165017e03b44ec81bb063606cc3f485b90b661dd40648f3d087a3b7a05fc03d036e02340b2872b063603941d9808d049a0dec0b2803d036e1cac18d80e10fc622144a8805b01c6116c48480be81cb1f8c442805b0156039407180e7025e035a072c05b01561f9444880e1283e035a05bc165016e00f41518b40816f019c070837b004a3e7c046824d06f6039405b845b007a1cac02d80e32a423b4c3f18909110a02fe93080be81c700f403b80ac817f29c455e812f031502de22d803d0396010c02d837b13b2273ca1694ad0766272c0248e21017e038c362812105ca32441fd80b705c1039622d803d049a0384021837b01da254464a80e4811b03ac01e808d013612840708165025204c437c94cb22ee274a098c03d01c2026c0e7831b0fca2244340412981d600f404684a102520514024807702610516094837b01d6023425080250c3e0594126820f039e00f404d80e105ca06cc18d84550fd21f843f387890fa621f4a6085cb22fe274c4888add14f2188436b91df211647a2094c0eb007a023404d84a102520aac050412982524e02098c1650092080c0ae862b02a62762075c37b01d61284070831d004a3e7a095c223147103ae04b84a101c2093c15380eb049e0a8c1bd822305be18ec23540eb82ca50a40af82232336289a046c2f5094203841bd802501d60232094c1650d121282091d00f1a4e098c69d41198c523f72075c03d00ee014a052c7210b7212fc05240ad85ca0122046c17f1f3d00f601e8a8d08ca02b2029c2f9009100f60b280eb037a00f447b88fb02320bac17282ed138a0124549862b225612dc9cf85b700a62a0c356825f150a0234256411982ca03ac01e872711ee23ec535811905f60be454989c50d6648940d584b724a205342db8a83108e212412f87d3110a2a1444d86d9095a180c046411994d60594075803d0092046417e8a930d6618ac9208a8682330124535803d138a053411e40ad807a19e40758165041a02b4549805b151a54d408c8049007a18c45434119815a0bec54940ad8232048c0948a8902ca00f433c820d0e4e010c4e28a870c5212f494f8895111e20c43ef8885015a04bc545821314d504a622d81188247059401e8679041a009454185b9201504665468165007a19e410680eb1c5a54d201ec4a101d6048c540803d1526046423d8a890252271425b81650e5a49fc42490b7108e1f4c425882922e22a140de8a8706622a2c095804905860b945359287226a069c45f412b81d6062427f91c5150629ac1ff88a8825303ac01e8a9305f20bac0248a6b09f22a1a091c4690941046625084671519045e07f86310f821a1a008c279002208da08ac94303f9038633c80e08173325c4ca8d5480d70124ad1844d17d2355c129806a8023016c37391db0a9a06a40be80b90022105c90485e506e9042605192d5220102160438084820703444858bee81bf058c75b81291f61036602d84670c9d034613e828b0091033e1f98102818b09a480740ad8cb20632052c48f1102228c8c240a185f6012204fc4ff012f0bbc024c04908ca29040b28a470092016c233864f14a215f404b944703fd025e024805b14a501260248a46811b16e42d980ad0e5a1e443c787610eaa023492c9219014a1eba046d157109a1dcc4238811037a02549af8c6518f64d848624049811a28fc7998049149a12bc05082f705ea2792046c04905ea26fa024c097149a12c4046820701ee01240dc90d90b9e213443e81bf07da211c85e855b0aae178c528915d096203dc03381b921b221343b9959f012a21f439692ad108e42f486e85a90106075c2e7884b1052214c04f80f502d607e408c80b583920b140a2409f89623dec21c832b013d025e52681b9011a12c486c88530fd6289404b8223147e02d451f8a4d0962443a05ad1a10255025e17b80d88093081c526808d096202b404b80490af618b4a9a40ad8aea172c3b24097949a06e404684b121b221244428169025e02d40bc4049949a06e404684b121b2033c1e3804911e223b404b8679109a21f43b988471066204485e8a5301a254d42b9820501be04242e1886910e61d2c82a87d1015a291408a824d06260ab2056c1b9015a31ec862920f02464b5c06283d4822b02fc2f286f306ca) (ReplayFast.packedGroup 6 0x271c04f86da8123088c01b408980464aba020c24d00530bd4232837b006e059417b8091008200a407689d911b223544e084690942022416f89c28113196c0de85cf014e1cb418486b308ae035426284cf081e1db43d9857b0aea1f74acf8089019900a623282f70082024401b84690372059439685cf05ea128405282f5015605942e7837b014e00a425b9251013e458c63e80f7108e16cc04a804b00e242f43ac9425042900a60b280a703aa06e439685cf06f60c2448e8a690cb607b40f580af108e213485e87d307a21dcc43e82150c86567c06692ad0af600a2057c165061e455a055c1b902ca173c055855b05a21ed2055c1650e5a173c052c0ab035a03e432d84fb108e115c16f80e6812300dc048804185760102048c2ef00f702c40b282f513a6029c2e782df0092298c0b28add0e4202c40da8a791952404c03d87c908c22b2a044c0af21b901d63598074810716e40db84aa80eb05b430f90f480830bbc011c121000e3d6c085883d00a2008c020815b0455010616f819c806f00dc51a8465006e28d4233808d145900de1268a3305de03f40b281bd0e5a0bd44de84b122b2212485b804925020b7c514402b872618e40c3830d00ea093c06882352566408417288c7006e39ac807802b1b7e36d46e78db91a1a37dc2a0834300960cac06e8dfd0f4a4be41ee80891bd500ae11a830d00ea093c31c818701a20b9446380371cd64acc0208d3d1d0e3a64774808306560374972802a808308d41868075049e18e40c380d105ca231c01b8e6b256640842a5900303be1e743af80bd1e2a0374195804b01224dd201bc075049e4acc31c9021046a061c18680d105ca231c052854520f61e743bf82310a9615cc82592f7078e02e4004804127823ce42a2907b0f3a1da43ca9051006e38f486b92dd25be1b5494387d910fa42aa020c3c7204202ec69080411c5102ee1e383471c4e01062a2907b0f3221b43ce87690f2a414402092eb25ba4b7c9b580c6817318e4734818725660c3431c823500ea093c81080d105ca231c052854520f61e743bf93c12001029631c8075049e08d495980a51a7636cc7428e111d2e3b9c041832b085a5312052c30d2566152c05280bd1a69029629e92b30c7240840c38075049e02946d28d8b1b4236bc13281d70b520cac216860101ba19e4083815127361de2052d2b30c7240840c38075049e08d4705853d014a3b6c195842d01ba02e40eb80831d5e0374216832b04ca19e408383890ef23a043a440b99cfa3a5401592f907ba3572052c53d0dae0f6c0b7873108e23a4a03ac54b038a061c31c830d01a214942af807505aa171401240758ac213dc0f7403b95a22b744ec8a69159202ac53f812b223206e408d814d00e900d601e816500761cbc89489d312aa29e2003c0070172119c04680a501de140c02d846508b600d419780f3098e041487140b9817e02ec05c8005214a04ec14c800701d6146429185670ade158c0ac80c111de091a060c525009219840a740bf817602e40d180a5000a42945798299000e117c23483e107e6033c13693492b6a088c61494e5036102ee05c8005214a2bcc00380bf08be02ec1f9932106f102fe05c800515e6001c05d83f32642556a05dc0b9000e068c09d8005014a01244b08715223e0faa05cc005014a125c14c804912ca051c05c84e302f60bdc04d87f3215a2aa454190e122fe42dc0c087e3230d02e60528135000a259432f829907c2121405f84dc814b00148528005014a0a64003804907ce22ac4e480b90e2a04ec55480bb1b060304230820b2b460cba060c04913922aa405d813b000e11ac327844b05ee03a48dc894c8177117c2348197150644e406140b9814a0a6445583e71552001409d89c9000e01241f5911f1cf212c455640a588ca0a641f3803480fb17740f1405f894200f403b916b23ae18c412d4007827604e40528465000e017c03e83c7000a4294579846906f604d409680490736074c0f289650182088c01e807701c6356a03ec00524c2093417b90ee80bf029409c80070736017c052846908ca0c34096813b000a01241f580b905da138c05d405f800a02948528469026a04ec024807d061a15948d181dd00be29dc1f540bf85da1334aeb407d827202941cd8007817e001c10c807d0499001e003813b014a01840244007800e04ec070c3eb0091029609d80a52ace001c01380bf0a32038488e808d01ca0bdc1fb40e1834604b409d800518a201f483e82450d56016c23540a5826a04b409d8005014a03842b2811500490386052813b000a42940708129024e04bc09286130ce60802097c12f04460bfa097d0a519321cfc1264127827602940708467024e04a400282df05da0dac09782d312ca0864126412f80924d4c1af4129800a429410595a3040244ec9d182d309322592070c13b014a001485280e101b2193c330846b04020bb4a5a40e1824e0594052813b000a012403e812900b60bb423594b529e6038411c8631052504a6052807d024e04ec590947701c101f600290a5044601f40fd4127814a028c09a812d027600142b2808d022b126435090a52a8a104416c40a5827204ec02480a5022a00bc186926c822b029409380a2814b04540524127804a07dca9d93e6822b04ec09680b9020b0b7c072c03d22fe2a7c02d846708b604ca05cc66f2485)) (q (ReplayFast.packedGroup 6 0x12400483c7266a001c00d402f802e0124004802f0ae6001c02a402f811a0124000800d005e0bdc003828b00d602d2017c00d00920004017808d049a013e2308908802f0024008905f002d004600080e08013061c027831d007a0a8c0068011049e0be413b827905ca0bec05390210bba1fa483d87750f2a4144004806f12120164161808c80df083c006806f187225ac9e8896680df49840264009801205040278909063a0a8c046805988b633f2004c2790bba013c00682772042093c83d879520a20c740a0808d00122a92026c165007a036c54b805700990026046926102ca00f44e38a6d02aa1acc92f80590011004602783c7000e01bc1d6801107cd01be024820f063a00040068177102a177470183cf17ce208497a85a902fe1e54367905100fd004634f801080db00047c482511ead006e00d8001161a3d12032c06f1b1d0156000828b061a02c2025cf2327a23e22022c001010e230200dc25104ae390200bc0011246012200ac0011ec600341e78e6b1e5a297c12c85871b1d000600a86110002005a00ac0150002012418e801b2201005600080150c22005e00b92ff0416480200ac24d041e005c01580150bba0004024800d027601b4810808104fe0114692807904c6380478c8f43009607d2022c00d204200ac02a826302ca01f40a08795094241443d0857500e201140f9806480ab0034810802b02ca01f40a08795094241443d0857500aa07cc70f93d11c2902060a082c680f3366470e81f1274901c6006812327563c6a032d3d11ded01560068cff1bba3632022c00d19fe37746dc40158002012400b810d2201000600b802b049e09ac177824d00aa0cd400082711c8209cc2ee800d204241ec3ce875f0efe00f417c82fb05ca08c400a808d00ca01c484783870b5e011200ac017005608c498b807904921aa439e801480f30034adf405585ca005c135827305de09c4127807925e60934107802b00a901e600b82ef04e60b9417d82f904e208c403c80a508ca005203cc27f005619e42ee824f001a408483d90470f3501560068009018a435c7138f4111263ce2022cd232b7100fe0b282a31532035c23290a31585005600a803c8043077423481f6802f005c138800680370b7c11180232485005e00b80e904de005c13980e91886005c0108273009203a400d9335106e059455294ff0b7212e412e8dab1b3639cc91c86708043005c13980e91886005c1398049061a006c010861101d2003406c88991a0e02d411f402195ee052a00dc017061a09cc024800d29a6097490b4017802e0dec00d4017802e006e00d883700424cd200bc017003609ac0248187008a00fc1c180d2807f003485492d1223e34a200dc017007e0dec13580490036432c036859300a901b618e826b00d900fe00b831d04d6012400d8187050200fc0d2805500db071c5e880931401015678282631c2d00fe00b826b00920a0400680392196078c3ca87a100360114860803f04c6377c782804b00da09fc84e8fd1065603747e08f2e807f09ac024804521820a0400680392196078c3ca801b183e39ac01f8e16808b003403c403f8f4209ac025855700da09fc84e8e4f07de389200dc00d1a32098c6b64017801a006c3c689431c82037c13180171b9e0f6400685870ba603241c18e4305c63eba018cd051ad64f446a0401b803600fa010c0311155006e00d800d0072432c83d879d0fee0114007802100aa22ac735800d0072047c272861b0bfe2efa02ac021001e011400d88ab001a047ca0693d30c3617fc7eb4021801e01140068039219641ec3ce87f70036015451182e300421ff4638405580aa02cc00688db281a528c171802080ab003402a90ad283629642764055a81a403a022c3e7078e003401c90cb20f61e743fb800f11b60f8491c80208037006c01fc00f2392483438c8045006342b491c81d080370124007801b001a0954adb8c70803700341c1822f001a4b4469480f10bae111424e940d17d10036028800d007e0cd400d804900ce00c482f8137000215e40434031801a2464018813d02ca1284046872701b60a8c033831d034200f48fe8a968063003400d804900ce0cd400092d51285003600d80550286003400d80490ffa0974045400d8062050c00d8067011a4cd400693d9013e51da018c1430036012401887fd04ba53fa018c1430032006c0408223011200c2040c03108c2119c0a1801b0092367c0848d06806300c400d8ec703c61e743fb876908ce050c7af80a90176020405c40bb88c2006c10595a3261200c476381e30f2e1d3c33c81430092094412e8081016238bc9678e308173006c0248067001a3904968825701fe3704a5e8f1c81632c3c72340a98036012403380d11286037c3a2800d1c86222a00dc1390286014400d803305de019c19a80a50001006e054804305de006c02d846702ca00f40468aa5152a271c78480da815302e417d80a9049e02ec00782f909c622ac04691c881530bbc00c806705f2026c126811d015202c49dd40bb803602e60338335000200cc04680a505e60bd404a4033827e007a00dc0b9078e006400d800f04fa4cd41778033011a028c12684611e6a0fcc55540b9878e006448c800f266a0234058c929014502be233800a8157295c16340a7862a46640e040a5849a0234089409f8446008a04aca9f154a) (q (ReplayFast.packedGroup 6 0x2c0048005000e000c00784611216000404c802305ee0b7c05a81c90072007c02382670095000601f800100560c34006400b80ce002400280070006003c230813f003e002c17b82f505be0244328802300b20594187872d01ee00ec27c80e68017026401f801901450026002800700060094046800b00b6010c007804d00ae0022005c08d0006009400280070015004616f8662801b0ef4a0b400b80160bd417b80948017004c113802e800b002c09c800b001a025c0018099000a009c230803f0061001600680970016001401e84670142001c00180ad002d003600580050006009404680f5000e025c05680a1003600f40278aa5014e00bc016801d0fd2089411086290dae1e240db913516bd002e00680070006025c01e80110056009418684610015004604b803d009202840568053001a001c001801108c200fc00a80a3002f026c0b28aa506d63bbc8c391290fd21f843f18b5d0f121f4c442805c802b00cc00094d6802300f40468041154a00bc54f94330449003604b8099000e000c233808d00820052003c007030e000e001800d08d2004417b8097006a00840488023029d00460288017005202840568053000600ac006846908ca004404d80f5007a026412080370fd225940228789028e0b3c0b889c8802f000c006846900560dec009802d061a306400b402980060c3401e8003001a00ac232845f0017002c0b94003800600a40484009849e0022024c20f0292012202ec07500910166127807a8053083c0144023849e083c0114057849e02ba02ac24f01c9013e0528048809b093c05b404b849e01aa023c24f020500de01b8971009101160f08048808300dc0898048807f242401b400180020d9a01cc24f17dd00d61278110806300049f6402f80023ad2016c0011d6d00760008eb8803709ec024401380ee00f2001c46900060bec0098048800711a40014017800200f41268077041e3adc7458da5078a3aac9e887a903b100560008eae8007000c009c001000e00f403b8eae8017000411480d0800711a401e810100920be4232809b06361f8c44287e9109e0b9400184a0800f050c18e817f000d002632785cc800f0054127800700020034004800b02ce004c02786f08027002c15f8015049e0202005c08d0013003400a824f0546002c01c8013002e059c15f803d00361ccc10582ed001251ec10e88888037000405387e50f862a941b5932d08de18d48e089fc802f0004009800d02ca005415182271dde08e408b82928027002c01c800d002a016c22d84670002093c17f82c90c9e2c840048ef51d923a646da841d263a43b2005c1410002002c0068165002a0a8c1138eef013a08e2005c001001a0054127805b0396007c3278b211cd6002c7794011800249e2006c31d002a117c232846900bd0026000824f115a3cb41e78e0300121b3436787ef05fe414460a4009800222b479683cf1c060f6483f400381360c3c88d84fd15ba32a40cf40018006093c0048001000e376a001c0090002004c18680d101ea012400182fb05ca0be4177803d002e032c006837b003a00d2006c003061a00ac865800d002235f40b2872f039a43a402381bb011e44548d9401782ca1cbc07d8aa9139229bc7728954802701240a48003002e0bec17c82ef0026006c02482ef007a0be417282fb02ca0524001808d002200b40659129005e119456e808313a500be02482ef05f2044c02e402d80062a5423294c8802f002400080d10092052400282fb05ca0bbc14c8017003711a4017846729ad005e00180010012034414c803d000a03d404684a10022005c06594ff014a119401a401780064cd4559811915510046121917f08ca0822007c24f000d002609d800900560d6c00a80011ec60f3c18e8e6b049a09641078065001d00260048011002b0124161808d00920b0415b82c305f60be400b83b680230054001824f01b2000418e83ad19e6032c0c84009828202340048049058200f401f81410942000c1eb82a304f2012400682f903b6017431482fb08ca33d2004c24f0282000c004957701b24e1422f82f700bd002600089488007000c234800d00222f94004800306f60f1c0b2933509421c9c020820f044600f400d804903be0be417d87950f3a41443af8031211e01cca9087e9103231ec23290ef061e44a455b401b80ee01b46e3950121aa012a008c00308d20024001816509421c9c020822300220be417282fb007a0594232804c8023000c0208223007a012403b801b0436060c008401b8092010410784a106f601840068d5b005a01240b2802b000203440228085003601f41b780690aea1e5477f83ef1df9002600482c300120bec001831d05f2005e0b2803d05460dec232845f007e0584851809b00c5003e0008f631e5a380c1e78e6b04b2043c6c74009800611a4001837b078e4cd40078003068200ac0208223058e048410784a100920f1c00b80070011005e16382110dce085c5fd80aa801300042ee8f631cd618ac0008e031fda0f3a001c01700120be417782e505f6000c233803d02ca1cbc026c09b061e0c6c89487e90fc21f8c53c89d315ba1e243e9888500e900be23082328007059401e808d014a000c55280db138e29b43f487e10fc6015c8dd87890eea1f4c4428a9f00ea013464881c2803700040438f2704b23c7200bc02f002e) (ReplayFast.packedGroup 1 0x12119c0018001000a001c001800100aa0012003c2f705ea0042000c00908ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32479 : (runProg 6 (evenMask 217) (s32479,get4 s32479 0) p32479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h76 h82 h84 h86 h88 h94 h104 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32479 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R (R (R Z7821 u40 40) u104 104) u118 118),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),(R Z5158 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2084,Z6019,Z2084,Z2084⟩,⟨(R u49 Z2920 49),(R Z7035 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z194,Z3831,Z194,Z194⟩,⟨Z1343,(R (R Z5258 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2328,(R Z6304 u85 85),Z2328,Z2328⟩,⟨(R Z3092 u44 44),(R Z7179 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4218 u20 20) u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1553,Z5529,Z1553,Z1553⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6714 u70 70) u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3249 127),(R (R Z7355 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4771 u20 20) u84 84),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1828,Z5741,Z1828,Z1828⟩,⟨(R Z2670 u20 20),Z6870,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3420,(R (R Z7645 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1181 u85 85),Z5189,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2135,(R Z6078 u70 70),Z2135,Z2135⟩,⟨Z2966,Z7067,Z2966,Z2966⟩⟩,⟨⟨(R Z273 u22 22),Z3875,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1393,(R (R Z5274 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2353,(R (R Z6466 u40 40) u104 104),Z2353,Z2353⟩,⟨(R u108 Z3114 108),(R Z7219 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4386,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5550,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2529 113),Z6742,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),(R Z7422 u85 85),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4820,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,(R Z5773 u106 106),Z1885,Z1885⟩,⟨Z2700,(R (R (R Z6902 u70 70) u82 82) u85 85),Z2700,Z2700⟩,⟨Z3498,(R (R (R Z7671 u40 40) u104 104) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3747,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1271,(R (R Z5225 u20 20) u84 84),Z1271,Z1271⟩,⟨(R Z2212 u44 44),Z6148,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2992,(R (R Z7111 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z349,Z3998,Z349,Z349⟩,⟨(R u76 Z1432 76),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2369,Z6548,Z2369,Z2369⟩,⟨(R u127 Z3154 127),(R Z7251 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4538,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1750,Z5605,Z1750,Z1750⟩,⟨(R u49 Z2548 49),(R Z6783 u85 85),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3298 127),(R (R (R Z7473 u40 40) u85 85) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5060 u20 20) u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1920,Z5811,Z1920,Z1920⟩,⟨(R Z2777 u22 22),(R Z6959 u70 70),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3564,(R Z7746 u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1304,(R (R Z5242 u20 20) u84 84),Z1304,Z1304⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6210 u82 82),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3036 63),(R (R Z7145 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4158,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1529 94),(R (R Z5311 u20 20) u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2399 u106 106),(R (R Z6638 u40 40) u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u94 Z3210 94),(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4654 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1789,(R Z5673 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2622 113),Z6828,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,Z7602,Z3359,Z3359⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),Z5111,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5871,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2849 127),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3614,(R (R Z7776 u40 40) u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3665,(R (R Z7829 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R Z1045 u22 22),Z5163,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2096,(R Z6040 u70 70),Z2096,Z2096⟩,⟨(R u49 Z2932 49),(R Z7044 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3849,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1356,(R (R Z5262 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2339,(R (R (R Z6324 u40 40) u85 85) u104 104),Z2339,Z2339⟩,⟨(R Z3096 u44 44),(R (R Z7189 u82 82) u85 85),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z484,(R (R (R Z4226 u20 20) u84 84) u106 106),Z484,Z484⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5536,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),(R (R (R Z6724 u40 40) u70 70) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),Z7369,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4775 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1847,Z5749,Z1847,Z1847⟩,⟨Z2678,Z6882,Z2678,Z2678⟩,⟨Z3456,(R Z7650 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5210 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2144,(R Z6100 u70 70),Z2144,Z2144⟩,⟨Z2977,(R Z7076 u85 85),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z309 15),Z3881,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1401,(R (R (R Z5278 u20 20) u84 84) u106 106),Z1401,Z1401⟩,⟨Z2357,Z6472,Z2357,Z2357⟩,⟨Z3119,(R (R Z7225 u82 82) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z557 79),Z4410,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5554,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),Z6747,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),(R Z7444 u85 85),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4850,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1894,Z5788,Z1894,Z1894⟩,⟨(R u49 Z2707 49),(R (R Z6908 u70 70) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,Z7677,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1285,(R (R Z5229 u20 20) u84 84),Z1285,Z1285⟩,⟨(R u108 Z2219 108),(R Z6172 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3006,Z7117,Z3006,Z3006⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4018,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1447,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1447,Z1447⟩,⟨Z2377,(R (R Z6575 u40 40) u104 104),Z2377,Z2377⟩,⟨(R u127 Z3165 127),(R Z7256 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4561 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1759 u106 106),Z5621,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2569 113),Z6806,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,Z7574,Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5064 u20 20) u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1929,Z5824,Z1929,Z1929⟩,⟨(R u63 Z2808 63),(R Z6973 u70 70),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3579,(R (R (R Z7752 u40 40) u104 104) u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z148,Z3810,Z148,Z148⟩,⟨(R Z1314 u30 30),(R (R Z5246 u20 20) u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z6228 u82 82) u118 118),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u127 Z3050 127),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4186,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1533 94),(R Z5424 u106 106),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6643 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3219 94),(R Z7282 u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z671,Z4703,Z671,Z671⟩,⟨Z1799,Z5715,Z1799,Z1799⟩,⟨(R u113 Z2633 113),Z6844,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3378,Z7611,Z3378,Z3378⟩⟩,⟨⟨Z917,Z5138,Z917,Z917⟩,⟨Z1977,Z5918,Z1977,Z1977⟩,⟨Z2859,(R (R Z7014 u70 70) u118 118),Z2859,Z2859⟩,⟨Z3618,(R (R Z7781 u40 40) u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,Z7837,(R u65 Z19 65)⟩,⟨Z1141,(R Z5173 u106 106),Z1141,Z1141⟩,⟨Z2107,(R Z6056 u70 70),Z2107,Z2107⟩,⟨(R u113 Z2947 113),(R (R Z7051 u82 82) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z249,Z3860,Z249,Z249⟩,⟨Z1371,(R (R Z5266 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2344,Z6416,Z2344,Z2344⟩,⟨(R u108 Z3105 108),(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4239 u20 20) u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5541,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),Z6732,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R (R Z7380 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4780 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1854,Z5755,Z1854,Z1854⟩,⟨Z2685,(R Z6891 u70 70),Z2685,Z2685⟩,⟨Z3465,Z7656,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1235,(R (R Z5214 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2154,Z6120,Z2154,Z2154⟩,⟨Z2981,Z7098,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z331 79),Z3886,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1417 u12 12),(R (R Z5283 u20 20) u84 84),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2361,Z6490,Z2361,Z2361⟩,⟨(R u63 Z3127 63),(R Z7232 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4478,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5562,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6755 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z7454 u40 40) u85 85) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4861 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1900,(R Z5797 u106 106),Z1900,Z1900⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6913 u70 70) u82 82),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3536,(R Z7687 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1290,(R (R Z5233 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2230,(R Z6188 u82 82),Z2230,Z2230⟩,⟨(R Z3015 u106 106),Z7133,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u88 Z385 88),Z4038,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1471 u30 30),(R (R Z5302 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2388,(R (R Z6602 u40 40) u104 104),Z2388,Z2388⟩,⟨Z3182,(R Z7262 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z630 15),(R Z4594 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1763 u106 106),Z5647,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2595 49),Z6814,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3324,Z7588,Z3324,Z3324⟩⟩,⟨⟨Z811,(R (R Z5068 u20 20) u84 84),Z811,Z811⟩,⟨Z1933,(R Z5845 u106 106),Z1933,Z1933⟩,⟨(R u63 Z2824 63),(R Z6992 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3587,Z7758,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3816,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u94 Z1320 94),(R (R Z5250 u20 20) u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2302,Z6256,Z2302,Z2302⟩,⟨(R u127 Z3061 127),Z7162,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4199 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1538 94),Z5462,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),(R (R Z7290 u82 82) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4726,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1812,Z5724,Z1812,Z1812⟩,⟨Z2645,(R Z6854 u118 118),Z2645,Z2645⟩,⟨Z3394,(R (R (R Z7616 u40 40) u104 104) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R Z938 u20 20),Z5146,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2015,Z5968,Z2015,Z2015⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7019 u40 40) u70 70) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3633,(R (R Z7797 u40 40) u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,Z7850,(R u65 Z24 65)⟩,⟨(R u88 Z1161 88),Z5179,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2130 u106 106),(R Z6070 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2956 113),(R (R Z7061 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3866,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1388,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1388,Z1388⟩,⟨Z2349,Z6448,Z2349,Z2349⟩,⟨(R u108 Z3109 108),(R (R Z7201 u82 82) u85 85),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z512,(R (R Z4246 u20 20) u84 84),Z512,Z512⟩,⟨(R Z1629 u30 30),Z5545,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2525 113),Z6738,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),Z7396,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4815,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 Z1864 108),Z5760,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2696 u84 84),(R Z6898 u70 70),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3491,Z7666,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1259,(R (R Z5221 u20 20) u84 84),Z1259,Z1259⟩,⟨(R Z2158 u44 44),Z6140,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2988,(R Z7105 u118 118),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z341 79),Z3943,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1424,(R (R Z5289 u20 20) u84 84),Z1424,Z1424⟩,⟨Z2365,(R (R Z6541 u40 40) u104 104),Z2365,Z2365⟩,⟨(R u63 Z3140 63),(R Z7237 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4520,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1734,(R Z5591 u106 106),Z1734,Z1734⟩,⟨(R u49 Z2544 49),(R Z6761 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z7468 u40 40) u85 85) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4883 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1907,(R Z5801 u106 106),Z1907,Z1907⟩,⟨Z2767,(R Z6931 u70 70),Z2767,Z2767⟩,⟨Z3553,(R Z7739 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3771,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1297,(R (R Z5237 u20 20) u84 84),Z1297,Z1297⟩,⟨(R u108 Z2274 108),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3024 63),(R (R Z7138 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4123 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1492,(R (R Z5307 u20 20) u84 84),Z1492,Z1492⟩,⟨(R Z2395 u106 106),Z6616,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3200 u30 30),(R (R Z7270 u82 82) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z647 79),Z4630,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1783,Z5659,Z1783,Z1783⟩,⟨(R u49 Z2608 49),Z6820,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3351,Z7596,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5072 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1943,Z5862,Z1943,Z1943⟩,⟨(R u127 Z2840 127),(R Z6997 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3594,(R Z7766 u118 118),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3827,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u94 Z1327 94),(R (R Z5254 u20 20) u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2318,(R (R Z6268 u40 40) u104 104),Z2318,Z2318⟩,⟨Z3071,Z7171,Z3071,Z3071⟩⟩,⟨⟨Z466,(R (R Z4210 u20 20) u84 84),Z466,Z466⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5514 u106 106),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6652 u40 40) u104 104),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3241 63),(R (R Z7325 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4764,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1817,(R Z5734 u106 106),Z1817,Z1817⟩,⟨Z2655,(R (R Z6865 u40 40) u104 104),Z2655,Z2655⟩,⟨Z3412,(R Z7628 u118 118),Z3412,Z3412⟩⟩,⟨⟨Z960,(R Z5150 u106 106),Z960,Z960⟩,⟨(R Z2025 u104 104),Z5996,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u88 Z2903 88),(R Z7031 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3641,(R (R Z7802 u40 40) u104 104),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R (R Z7822 u40 40) u104 104),(R u1 Z4 1)⟩,⟨Z969,Z5159,Z969,Z969⟩,⟨Z2086,Z6028,Z2086,Z2086⟩,⟨(R u49 Z2921 49),(R (R Z7038 u82 82) u85 85),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3832,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1344,(R (R Z5259 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2329,(R Z6312 u85 85),Z2329,Z2329⟩,⟨Z3093,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4219 u20 20) u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5532,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u108 Z2492 108),(R Z6719 u70 70),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3250 127),Z7356,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4772 u20 20) u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1834,Z5743,Z1834,Z1834⟩,⟨(R Z2671 u20 20),Z6873,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3451,Z7646,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3704,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5192,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2141,(R Z6080 u70 70),Z2141,Z2141⟩,⟨Z2968,(R Z7069 u85 85),Z2968,Z2968⟩⟩,⟨⟨Z300,Z3878,Z300,Z300⟩,⟨Z1394,(R (R Z5275 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2354,(R (R Z6467 u40 40) u104 104),Z2354,Z2354⟩,⟨Z3115,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4390,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5551,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2530 113),Z6744,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),(R Z7424 u85 85),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4821,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1886,Z5779,Z1886,Z1886⟩,⟨(R u49 Z2701 49),(R (R Z6904 u70 70) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3500,(R (R Z7672 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3749,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1273,(R (R Z5226 u20 20) u84 84),Z1273,Z1273⟩,⟨(R Z2214 u44 44),Z6156,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2995,Z7112,Z2995,Z2995⟩⟩,⟨⟨Z353,Z4002,Z353,Z353⟩,⟨(R u76 Z1436 76),(R (R (R Z5294 u20 20) u84 84) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2370,Z6558,Z2370,Z2370⟩,⟨(R u127 Z3162 127),(R Z7253 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4542,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1751,Z5606,Z1751,Z1751⟩,⟨(R u49 Z2549 49),(R Z6784 u85 85),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3299 127),(R Z7487 u85 85),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5061 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1922,Z5812,Z1922,Z1922⟩,⟨(R Z2778 u22 22),(R (R (R Z6964 u40 40) u70 70) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3566,(R (R Z7748 u40 40) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1308,(R (R Z5243 u20 20) u84 84),Z1308,Z1308⟩,⟨(R u108 Z2285 108),(R Z6212 u82 82),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u63 Z3037 63),(R (R Z7152 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4170,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1530 94),(R (R Z5312 u20 20) u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2400 u106 106),(R (R Z6639 u40 40) u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u94 Z3213 94),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4662 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1791,Z5708,Z1791,Z1791⟩,⟨(R u113 Z2623 113),Z6839,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3372,Z7604,Z3372,Z3372⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5112,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5872,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2850 127),(R Z7006 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3615,(R (R Z7778 u40 40) u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u1 Z9 1)⟩,⟨(R Z1046 u22 22),Z5164,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2099,(R (R Z6042 u70 70) u85 85),Z2099,Z2099⟩,⟨(R u113 Z2940 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1361,(R (R Z5263 u20 20) u84 84),Z1361,Z1361⟩,⟨Z2340,(R Z6348 u85 85),Z2340,Z2340⟩,⟨(R Z3097 u44 44),(R (R Z7190 u82 82) u85 85),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4230 u20 20) u84 84),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5537,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2510 49),(R Z6728 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),(R (R Z7370 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4776 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1848,Z5751,Z1848,Z1848⟩,⟨Z2679,(R (R Z6884 u70 70) u82 82),Z2679,Z2679⟩,⟨Z3458,Z7651,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5211 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2145,(R Z6102 u82 82),Z2145,Z2145⟩,⟨Z2978,(R Z7081 u85 85),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z317 15),Z3882,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1407,(R (R Z5279 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2358,Z6482,Z2358,Z2358⟩,⟨Z3124,(R Z7228 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z593 76),Z4411,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5555,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6751 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7446 u40 40) u85 85) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4852 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1896,(R Z5789 u106 106),Z1896,Z1896⟩,⟨(R u49 Z2719 49),(R (R Z6909 u70 70) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3519,Z7684,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1286,(R (R Z5230 u20 20) u84 84),Z1286,Z1286⟩,⟨(R u108 Z2223 108),(R (R Z6176 u82 82) u85 85),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3012 u106 106),Z7128,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4022 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1464,(R (R Z5299 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2378,(R (R Z6576 u40 40) u104 104),Z2378,Z2378⟩,⟨(R u127 Z3166 127),(R Z7257 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4578,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1760 u106 106),Z5623,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2570 113),Z6808,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3318,Z7575,Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5065 u20 20) u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1930,Z5828,Z1930,Z1930⟩,⟨(R u63 Z2811 63),(R (R (R Z6975 u40 40) u70 70) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3581,(R (R Z7753 u40 40) u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3811,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u94 Z1315 94),(R (R Z5247 u20 20) u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z6232 u82 82),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨(R u127 Z3051 127),(R (R Z7157 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4194 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5427,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6644 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3222 94),(R Z7287 u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z676,Z4706,Z676,Z676⟩,⟨Z1800,(R Z5718 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2634 113),(R Z6846 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3380,(R (R Z7612 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z934,(R Z5141 u106 106),Z934,Z934⟩,⟨(R Z1999 u40 40),(R Z5954 u70 70),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2860,(R Z7015 u70 70),Z2860,Z2860⟩,⟨Z3619,Z7793,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,Z7839,(R u65 Z20 65)⟩,⟨Z1142,(R Z5174 u106 106),Z1142,Z1142⟩,⟨Z2108,(R Z6062 u70 70),Z2108,Z2108⟩,⟨(R u113 Z2952 113),(R Z7052 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z251,Z3861,Z251,Z251⟩,⟨Z1376,(R (R Z5267 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2345,(R (R Z6423 u40 40) u104 104),Z2345,Z2345⟩,⟨Z3106,(R (R Z7196 u82 82) u85 85),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4241 u20 20) u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1606,Z5542,Z1606,Z1606⟩,⟨(R u49 Z2518 49),(R Z6733 u85 85),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4781 u20 20) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u108 Z1858 108),Z5756,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2687,(R (R (R Z6894 u40 40) u70 70) u104 104),Z2687,Z2687⟩,⟨Z3467,Z7657,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1236,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1236,Z1236⟩,⟨Z2155,Z6122,Z2155,Z2155⟩,⟨Z2983,(R (R Z7100 u40 40) u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z3907 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z5284 u20 20) u84 84),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2362,Z6492,Z2362,Z2362⟩,⟨(R u63 Z3128 63),(R Z7234 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4482,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5568 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2541,Z2541⟩,⟨(R u127 Z3291 127),(R Z7458 u85 85),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z758,Z4866,Z758,Z758⟩,⟨Z1901,(R Z5798 u106 106),Z1901,Z1901⟩,⟨Z2755,(R (R (R Z6915 u70 70) u82 82) u118 118),Z2755,Z2755⟩,⟨Z3540,(R (R Z7734 u40 40) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1291,(R (R Z5234 u20 20) u84 84),Z1291,Z1291⟩,⟨Z2231,(R Z6194 u82 82),Z2231,Z2231⟩,⟨(R Z3016 u106 106),Z7134,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4046,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 Z1479 94),(R (R Z5303 u20 20) u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2389,(R (R Z6603 u40 40) u104 104),Z2389,Z2389⟩,⟨Z3185,(R (R Z7263 u82 82) u118 118),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z634 15),Z4602,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,Z5654,Z1765,Z1765⟩,⟨(R u49 Z2596 49),Z6815,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3325,(R (R Z7590 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5069 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1934,(R Z5846 u106 106),Z1934,Z1934⟩,⟨(R u63 Z2826 63),(R Z6993 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3589,Z7763,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3817,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u94 Z1321 94),(R (R (R Z5251 u20 20) u84 84) u106 106),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2303,Z6260,Z2303,Z2303⟩,⟨(R u127 Z3062 127),(R Z7168 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,(R (R Z4202 u20 20) u84 84),Z455,Z455⟩,⟨(R u94 Z1539 94),Z5477,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),(R Z7291 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4751 u20 20) u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1813,Z5729,Z1813,Z1813⟩,⟨Z2647,Z6855,Z2647,Z2647⟩,⟨Z3395,(R (R Z7617 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R Z939 u20 20),Z5147,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2016,Z5982,Z2016,Z2016⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3635,(R (R Z7799 u40 40) u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3688,(R Z7852 u118 118),(R u65 Z25 65)⟩,⟨(R u88 Z1162 88),Z5183,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2131 u106 106),(R (R (R Z6074 u40 40) u70 70) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2958 113),Z7062,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3868,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1389,(R (R Z5271 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2350,Z6456,Z2350,Z2350⟩,⟨(R u108 Z3111 108),(R Z7215 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4250 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5546,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2526 113),Z6739,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),(R Z7397 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4816,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1867 u104 104),(R Z5770 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2697 u84 84),(R (R Z6899 u70 70) u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3493,(R (R Z7667 u40 40) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3742,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1262,(R (R Z5222 u20 20) u84 84),Z1262,Z1262⟩,⟨(R Z2159 u44 44),(R (R Z6142 u40 40) u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2989,Z7106,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z343 79),Z3978,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1426 76),(R (R Z5290 u20 20) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2366,(R (R Z6542 u40 40) u104 104),Z2366,Z2366⟩,⟨(R u127 Z3151 127),(R Z7248 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4522,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1735,Z5594,Z1735,Z1735⟩,⟨(R u49 Z2545 49),(R (R Z6762 u82 82) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),(R (R (R Z7470 u40 40) u85 85) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4887 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1911,Z5803,Z1911,Z1911⟩,⟨Z2774,(R (R Z6934 u70 70) u85 85),Z2774,Z2774⟩,⟨Z3555,Z7740,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1298,(R (R Z5238 u20 20) u84 84),Z1298,Z1298⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3025 63),Z7141,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4134,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1499 u85 85),(R (R Z5308 u20 20) u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2396 u106 106),Z6628,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R Z3201 u30 30),(R (R (R Z7272 u40 40) u82 82) u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z648 79),Z4634,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1786,Z5661,Z1786,Z1786⟩,⟨(R u49 Z2609 49),(R (R Z6822 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3352,Z7597,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5104,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1944,Z5865,Z1944,Z1944⟩,⟨(R u127 Z2841 127),(R Z6998 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3595,Z7767,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3828,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u94 Z1333 94),(R (R Z5255 u20 20) u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2319,Z6272,Z2319,Z2319⟩,⟨Z3073,(R Z7172 u118 118),Z3073,Z3073⟩⟩,⟨⟨Z469,(R (R Z4211 u20 20) u84 84),Z469,Z469⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5521,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6672,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3242 63),(R (R Z7336 u40 40) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z704,Z4765,Z704,Z704⟩,⟨Z1818,(R Z5737 u106 106),Z1818,Z1818⟩,⟨Z2658,(R (R Z6866 u40 40) u104 104),Z2658,Z2658⟩,⟨Z3413,Z7631,Z3413,Z3413⟩⟩,⟨⟨(R Z964 u84 84),Z5152,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2027 u104 104),(R (R Z6002 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7032 u70 70) u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3642,(R Z7813 u118 118),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R (R Z7827 u40 40) u104 104),(R u1 Z5 1)⟩,⟨Z1037,Z5160,Z1037,Z1037⟩,⟨Z2087,(R Z6030 u70 70),Z2087,Z2087⟩,⟨(R u49 Z2926 49),(R Z7041 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3847,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1345,(R (R Z5260 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2330,(R (R (R Z6322 u40 40) u85 85) u104 104),Z2330,Z2330⟩,⟨(R Z3094 u44 44),(R (R Z7186 u82 82) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4220 u20 20) u84 84),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5533,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u108 Z2493 108),(R Z6721 u70 70),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3251 127),Z7361,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4773 u20 20) u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5746,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2672 u20 20),Z6880,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3452,Z7648,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5208 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2142,(R Z6086 u70 70),Z2142,Z2142⟩,⟨Z2971,(R Z7072 u85 85),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z302 15),Z3879,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1395,(R (R Z5276 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2355,(R (R Z6468 u40 40) u104 104),Z2355,Z2355⟩,⟨(R u108 Z3116 108),(R Z7223 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4402,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5552 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),Z6745,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7427 u40 40) u85 85) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4823,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1887,Z5784,Z1887,Z1887⟩,⟨(R u49 Z2705 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3505,Z7674,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨Z1282,(R (R Z5227 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u108 Z2217 108),(R Z6164 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3002,Z7114,Z3002,Z3002⟩⟩,⟨⟨Z354,Z4006,Z354,Z354⟩,⟨(R u76 Z1439 76),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2372,(R Z6562 u118 118),Z2372,Z2372⟩,⟨(R u127 Z3163 127),(R Z7254 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4547,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1754,Z5607,Z1754,Z1754⟩,⟨(R u49 Z2550 49),(R (R (R Z6786 u40 40) u85 85) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3300 127),Z7568,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5062 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1923,Z5813,Z1923,Z1923⟩,⟨(R Z2779 u22 22),(R Z6967 u70 70),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3572,(R (R Z7750 u40 40) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨(R Z1311 u30 30),(R (R Z5244 u20 20) u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z6220 u82 82),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u127 Z3045 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4174,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5420,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2401,(R (R Z6640 u40 40) u104 104),Z2401,Z2401⟩,⟨Z3215,(R Z7279 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),(R Z4670 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1796,(R Z5710 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2624 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3375,(R (R Z7605 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z888 u20 20),Z5114,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5879 u70 70),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u127 Z2852 127),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3616,(R (R Z7779 u40 40) u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3668,(R (R Z7831 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R Z1048 u22 22),Z5168,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2104,(R Z6050 u70 70),Z2104,Z2104⟩,⟨(R u113 Z2943 113),(R Z7047 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3858,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1364,(R (R Z5264 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2342,Z6404,Z2342,Z2342⟩,⟨Z3099,(R (R Z7193 u82 82) u85 85),Z3099,Z3099⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4234 u20 20) u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5538,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6730 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),Z7376,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 Z1852 108),Z5752,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2681,(R Z6885 u70 70),Z2681,Z2681⟩,⟨Z3460,(R (R Z7653 u40 40) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5212 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2146,(R Z6104 u82 82),Z2146,Z2146⟩,⟨Z2979,Z7095,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z320 15),Z3884,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5281 u20 20) u84 84),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2359,(R Z6486 u118 118),Z2359,Z2359⟩,⟨(R u63 Z3125 63),(R Z7229 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4418,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5556,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6752 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),(R Z7450 u85 85),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4855,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1897,Z5792,Z1897,Z1897⟩,⟨(R u113 Z2738 113),(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3524,(R Z7685 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1287,(R (R Z5231 u20 20) u84 84),Z1287,Z1287⟩,⟨(R u108 Z2224 108),(R Z6184 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3013,(R (R Z7130 u40 40) u104 104),Z3013,Z3013⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4030,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1465,(R (R Z5300 u20 20) u84 84),Z1465,Z1465⟩,⟨Z2382,Z6580,Z2382,Z2382⟩,⟨Z3175,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),Z4590,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1761,(R Z5637 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2575 113),Z6809,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3319,(R Z7576 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1931,(R Z5838 u106 106),Z1931,Z1931⟩,⟨(R u63 Z2814 63),(R Z6979 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3582,Z7755,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3813,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1317,(R (R Z5248 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2295,Z6244,Z2295,Z2295⟩,⟨(R u127 Z3056 127),Z7159,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4197 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5436 u106 106),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6645 u40 40) u104 104) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3224 u118 118),(R (R Z7288 u82 82) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z682,Z4710,Z682,Z682⟩,⟨Z1808,Z5721,Z1808,Z1808⟩,⟨(R u113 Z2635 113),Z6847,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3392,(R (R Z7614 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z935,Z5143,Z935,Z935⟩,⟨(R Z2001 u40 40),(R Z5956 u70 70),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2870,(R (R (R Z7016 u40 40) u70 70) u104 104),Z2870,Z2870⟩,⟨Z3620,(R Z7794 u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,Z7841,(R u65 Z21 65)⟩,⟨(R Z1153 u24 24),(R Z5176 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2109,(R Z6066 u70 70),Z2109,Z2109⟩,⟨(R u113 Z2953 113),(R Z7053 u85 85),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z258,Z3863,Z258,Z258⟩,⟨Z1381,(R (R Z5268 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2347,(R (R Z6424 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u108 Z3107 108),(R (R Z7198 u82 82) u85 85),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4242 u20 20) u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5543,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2521 49),Z6735,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3259 127),(R (R Z7382 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4782 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 Z1859 108),Z5757,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2690,(R Z6895 u70 70),Z2690,Z2690⟩,⟨Z3488,Z7659,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,(R (R Z5218 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2156,Z6124,Z2156,Z2156⟩,⟨Z2984,Z7101,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z335 79),Z3931,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R (R Z5285 u20 20) u84 84) u106 106),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2363,Z6536,Z2363,Z2363⟩,⟨(R u63 Z3136 63),(R Z7235 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4502,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1712,Z5581,Z1712,Z1712⟩,⟨(R u49 Z2542 49),(R Z6758 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),(R Z7460 u85 85),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4869 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1905,(R Z5799 u106 106),Z1905,Z1905⟩,⟨Z2756,(R (R Z6916 u70 70) u82 82),Z2756,Z2756⟩,⟨Z3542,Z7735,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1292,(R (R Z5235 u20 20) u84 84),Z1292,Z1292⟩,⟨Z2241,(R Z6196 u82 82),Z2241,Z2241⟩,⟨(R Z3017 u106 106),(R Z7135 u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z406,(R (R Z4121 u20 20) u84 84),Z406,Z406⟩,⟨(R u94 Z1480 94),(R (R Z5304 u20 20) u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2390,(R (R Z6604 u40 40) u104 104),Z2390,Z2390⟩,⟨Z3188,(R Z7264 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z645 79),Z4610,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1770,(R Z5656 u106 106),Z1770,Z1770⟩,⟨(R u49 Z2597 49),Z6817,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,Z7594,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5070 u20 20) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1941,(R Z5849 u106 106),Z1941,Z1941⟩,⟨(R u127 Z2834 127),(R (R (R Z6994 u40 40) u70 70) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3591,(R Z7764 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3823,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1324,(R (R Z5252 u20 20) u84 84),Z1324,Z1324⟩,⟨Z2304,(R (R Z6265 u40 40) u104 104),Z2304,Z2304⟩,⟨(R u127 Z3063 127),Z7169,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,(R (R Z4206 u20 20) u84 84),Z459,Z459⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5511,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6650 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4754,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1814,Z5730,Z1814,Z1814⟩,⟨Z2652,(R (R Z6856 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3397,Z7622,Z3397,Z3397⟩⟩,⟨⟨(R Z940 u20 20),Z5148,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2019,Z5984,Z2019,Z2019⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z7021 u40 40) u70 70) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3637,(R (R Z7800 u40 40) u104 104),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3697,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1165 88),Z5186,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2133 u106 106),(R (R (R Z6075 u40 40) u70 70) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2961,Z7065,Z2961,Z2961⟩⟩,⟨⟨(R Z271 u22 22),Z3873,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1390,(R (R Z5272 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2351,Z6460,Z2351,Z2351⟩,⟨Z3112,(R Z7217 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4251 u20 20) u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5547,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2527 113),Z6740,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,(R Z7411 u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z745 79),Z4817,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R Z5771 u106 106),Z1871,Z1871⟩,⟨(R Z2698 u84 84),(R Z6900 u70 70),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3495,(R (R Z7669 u40 40) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3745,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1264,(R (R Z5223 u20 20) u84 84),Z1264,Z1264⟩,⟨(R Z2162 u44 44),(R (R Z6143 u40 40) u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2990,Z7108,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z3982 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1427,(R (R Z5291 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2367,(R (R Z6543 u40 40) u104 104),Z2367,Z2367⟩,⟨(R u127 Z3152 127),(R Z7249 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4526 u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1736,Z5599,Z1736,Z1736⟩,⟨(R u49 Z2546 49),(R Z6763 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3296 127),(R (R (R Z7471 u40 40) u85 85) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5058 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1918,Z5807,Z1918,Z1918⟩,⟨(R Z2775 u22 22),(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3559,(R (R Z7741 u40 40) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1302,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1302,Z1302⟩,⟨(R u108 Z2276 108),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u63 Z3030 63),Z7142,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4146,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1527 94),(R (R Z5309 u20 20) u84 84),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R Z2397 u106 106),(R (R Z6631 u40 40) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R Z3203 u30 30),(R (R (R Z7274 u40 40) u82 82) u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z656 79),Z4638,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1787,Z5668,Z1787,Z1787⟩,⟨(R u49 Z2610 49),Z6825,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3353,(R (R Z7598 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5105,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1955,Z5868,Z1955,Z1955⟩,⟨(R u127 Z2846 127),(R (R Z6999 u70 70) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3596,(R Z7768 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3829,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1338 u82 82),(R (R Z5256 u20 20) u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2326,Z6292,Z2326,Z2326⟩,⟨Z3080,(R (R Z7173 u82 82) u85 85),Z3080,Z3080⟩⟩,⟨⟨Z476,(R (R Z4214 u20 20) u84 84),Z476,Z476⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5523,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R Z2477 u44 44),(R Z6712 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3247 63),Z7337,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4769 u20 20) u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1821,Z5739,Z1821,Z1821⟩,⟨Z2664,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2664,Z2664⟩,⟨Z3417,(R Z7632 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R Z965 u84 84),Z5153,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2028 u104 104),(R (R Z6003 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,(R Z7033 u70 70),Z2912,Z2912⟩,⟨Z3645,(R (R Z7819 u40 40) u104 104),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R (R (R Z7828 u40 40) u104 104) u118 118),(R u1 Z6 1)⟩,⟨Z1038,Z5161,Z1038,Z1038⟩,⟨Z2095,(R (R Z6036 u70 70) u82 82),Z2095,Z2095⟩,⟨(R u49 Z2927 49),(R Z7043 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3848,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1351,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1351,Z1351⟩,⟨Z2338,(R (R (R Z6323 u40 40) u85 85) u104 104),Z2338,Z2338⟩,⟨(R Z3095 u44 44),(R Z7187 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4222 u20 20) u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5535 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2504 u104 104),(R Z6722 u70 70),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3252 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4774 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 Z1846 108),Z5747,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2673 u20 20),(R Z6881 u118 118),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3455,Z7649,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5209 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2143,(R Z6098 u70 70),Z2143,Z2143⟩,⟨Z2972,(R (R (R Z7075 u40 40) u85 85) u104 104),Z2972,Z2972⟩⟩,⟨⟨(R u15 Z308 15),Z3880,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1398,(R (R Z5277 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2356,Z6470,Z2356,Z2356⟩,⟨(R u108 Z3117 108),(R Z7224 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4409,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5553,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),(R Z6746 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),(R Z7433 u85 85),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4825,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1893,Z5786,Z1893,Z1893⟩,⟨(R u49 Z2706 49),(R (R Z6907 u70 70) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3506,Z7675,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1283,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1283,Z1283⟩,⟨(R u108 Z2218 108),Z6168,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3004,Z7115,Z3004,Z3004⟩⟩,⟨⟨Z364,Z4014,Z364,Z364⟩,⟨(R Z1442 u84 84),(R (R (R Z5296 u20 20) u84 84) u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2376,Z6568,Z2376,Z2376⟩,⟨(R u127 Z3164 127),(R (R Z7255 u82 82) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,Z4550,Z618,Z618⟩,⟨Z1757,(R Z5618 u106 106),Z1757,Z1757⟩,⟨(R u49 Z2551 49),(R Z6790 u85 85),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3316,(R (R Z7571 u40 40) u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5063 u20 20) u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1924,Z5816,Z1924,Z1924⟩,⟨Z2806,(R Z6972 u70 70),Z2806,Z2806⟩,⟨Z3575,(R (R Z7751 u40 40) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨(R Z1313 u30 30),(R (R Z5245 u20 20) u84 84),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6222 u82 82),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3049 127),(R (R Z7155 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4178,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1532 94),Z5422,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6642 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3216 94),(R (R Z7281 u82 82) u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z669,Z4698,Z669,Z669⟩,⟨Z1797,Z5713,Z1797,Z1797⟩,⟨(R u113 Z2632 113),Z6842,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3376,Z7609,Z3376,Z3376⟩⟩,⟨⟨(R Z889 u22 22),(R Z5120 u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5890,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z2855,(R Z7012 u70 70),Z2855,Z2855⟩,⟨Z3617,(R (R (R Z7780 u40 40) u104 104) u118 118),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R (R (R Z7832 u40 40) u104 104) u118 118),(R u1 Z18 1)⟩,⟨Z1129,(R Z5172 u106 106),Z1129,Z1129⟩,⟨Z2105,(R Z6054 u70 70),Z2105,Z2105⟩,⟨(R u113 Z2946 113),(R Z7050 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3859,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1369,(R (R Z5265 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2343,Z6412,Z2343,Z2343⟩,⟨(R u108 Z3100 108),(R (R Z7194 u82 82) u85 85),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4238 u20 20) u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5539,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6731 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),(R (R Z7379 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4778 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 Z1853 108),(R Z5754 u106 106),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2684,(R Z6888 u70 70),Z2684,Z2684⟩,⟨Z3463,Z7654,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5213 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2153,Z6108,Z2153,Z2153⟩,⟨Z2980,Z7097,Z2980,Z2980⟩⟩,⟨⟨(R u79 Z328 79),Z3885,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1416 u20 20),(R (R Z5282 u20 20) u84 84),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2360,(R Z6488 u118 118),Z2360,Z2360⟩,⟨(R u63 Z3126 63),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4470,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5558,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2538 113),(R Z6754 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),(R Z7452 u85 85),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4859,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1899,(R Z5796 u106 106),Z1899,Z1899⟩,⟨(R u113 Z2743 113),(R (R Z6911 u70 70) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3525,Z7686,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1288,(R (R Z5232 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2229,(R Z6186 u82 82),Z2229,Z2229⟩,⟨(R Z3014 u106 106),Z7131,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4034,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1470 u30 30),(R (R Z5301 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2383,Z6600,Z2383,Z2383⟩,⟨Z3177,(R Z7261 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),(R Z4593 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1762 u106 106),Z5639,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2594,(R (R Z6811 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3320,Z7577,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5067 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1932,(R Z5843 u106 106),Z1932,Z1932⟩,⟨(R u63 Z2815 63),(R Z6981 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3585,Z7756,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3814,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1318,(R (R Z5249 u20 20) u84 84),Z1318,Z1318⟩,⟨Z2300,Z6248,Z2300,Z2300⟩,⟨(R u127 Z3057 127),Z7160,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4198 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5461,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3232 63),(R Z7289 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z689,Z4718,Z689,Z689⟩,⟨Z1810,Z5723,Z1810,Z1810⟩,⟨(R u113 Z2636 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3393,(R (R Z7615 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨Z937,Z5144,Z937,Z937⟩,⟨(R Z2002 u40 40),(R Z5964 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7018 u40 40) u70 70) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3632,Z7795,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R Z7849 u118 118),(R u65 Z22 65)⟩,⟨(R Z1154 u24 24),(R Z5177 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2128,(R Z6068 u70 70),Z2128,Z2128⟩,⟨(R u113 Z2955 113),Z7058,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z262,Z3864,Z262,Z262⟩,⟨Z1382,(R (R Z5269 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2348,Z6428,Z2348,Z2348⟩,⟨Z3108,(R (R (R Z7200 u82 82) u85 85) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4243 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5544 u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2524 49),Z6736,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),Z7387,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4783 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1860,Z5759,Z1860,Z1860⟩,⟨(R Z2695 u84 84),(R Z6897 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3489,(R (R Z7660 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1256,(R (R Z5220 u20 20) u84 84),Z1256,Z1256⟩,⟨(R Z2157 u44 44),Z6136,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2987,Z7104,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z340 79),Z3939,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1423 76),(R (R Z5288 u20 20) u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2364,Z6540,Z2364,Z2364⟩,⟨(R u63 Z3137 63),(R (R Z7236 u82 82) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 Z605 76),Z4518,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1723,Z5585,Z1723,Z1723⟩,⟨(R u49 Z2543 49),(R Z6760 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3293 127),(R (R (R Z7461 u40 40) u85 85) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4872,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1906,(R Z5800 u106 106),Z1906,Z1906⟩,⟨Z2764,(R (R (R Z6925 u40 40) u70 70) u104 104),Z2764,Z2764⟩,⟨Z3543,Z7737,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1296,(R (R Z5236 u20 20) u84 84),Z1296,Z1296⟩,⟨(R u108 Z2273 108),(R Z6200 u82 82),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3018,Z7136,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4122 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1483 94),(R (R Z5305 u20 20) u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2394,Z6608,Z2394,Z2394⟩,⟨Z3194,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),Z4618,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1782,Z5658,Z1782,Z1782⟩,⟨(R u49 Z2598 49),Z6819,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3328,(R Z7595 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5071 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1942,Z5853,Z1942,Z1942⟩,⟨(R u127 Z2837 127),(R Z6995 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3593,Z7765,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3826,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u94 Z1326 94),(R (R Z5253 u20 20) u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2317,(R (R Z6266 u40 40) u104 104),Z2317,Z2317⟩,⟨Z3068,(R Z7170 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z465,(R (R Z4209 u20 20) u84 84),Z465,Z465⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5512,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2454,(R (R Z6651 u40 40) u104 104),Z2454,Z2454⟩,⟨(R u63 Z3238 63),(R Z7306 u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4761 u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1815,(R Z5733 u106 106),Z1815,Z1815⟩,⟨Z2653,(R (R Z6863 u40 40) u104 104),Z2653,Z2653⟩,⟨Z3399,Z7627,Z3399,Z3399⟩⟩,⟨⟨(R Z941 u20 20),Z5149,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2024 u104 104),Z5992,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u88 Z2892 88),(R Z7026 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3639,(R (R (R Z7801 u40 40) u104 104) u118 118),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3701,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1174,Z5188,Z1174,Z1174⟩,⟨(R Z2134 u106 106),(R (R (R Z6076 u40 40) u70 70) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2965,(R Z7066 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R Z272 u22 22),Z3874,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1392,(R (R Z5273 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2352,Z6464,Z2352,Z2352⟩,⟨(R u108 Z3113 108),(R Z7218 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4378,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 Z1645 94),Z5548,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2528 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7416 u40 40) u85 85) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4819 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1873,(R Z5772 u106 106),Z1873,Z1873⟩,⟨(R Z2699 u84 84),(R (R Z6901 u70 70) u82 82),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3496,(R (R Z7670 u40 40) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1265,(R (R Z5224 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2189,(R (R Z6144 u40 40) u104 104),Z2189,Z2189⟩,⟨Z2991,Z7109,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z346 79),Z3994,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1430 76),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2368,(R (R Z6544 u40 40) u104 104),Z2368,Z2368⟩,⟨(R u127 Z3153 127),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4534,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1737,(R Z5601 u106 106),Z1737,Z1737⟩,⟨(R u49 Z2547 49),(R (R Z6772 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3297 127),(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5059 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1919,Z5810,Z1919,Z1919⟩,⟨(R Z2776 u22 22),(R (R Z6945 u70 70) u85 85),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3560,Z7744,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1303,(R (R Z5241 u20 20) u84 84),Z1303,Z1303⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u63 Z3031 63),Z7144,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4154,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5310 u20 20) u84 84),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2398,(R (R Z6632 u40 40) u104 104),Z2398,Z2398⟩,⟨Z3209,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z657 79),Z4646,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1788,Z5670,Z1788,Z1788⟩,⟨(R u113 Z2621 113),Z6826,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,Z7601,Z3357,Z3357⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5108 u106 106),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5870,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2847 127),(R Z7000 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3613,(R (R Z7769 u40 40) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3830,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1341,(R (R Z5257 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2327,(R Z6302 u85 85),Z2327,Z2327⟩,⟨Z3086,(R Z7175 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z478,(R (R Z4217 u20 20) u84 84),Z478,Z478⟩,⟨(R u94 Z1549 94),(R Z5525 u106 106),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R Z2478 u40 40),(R Z6713 u70 70),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3248 127),Z7342,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4770 u20 20) u84 84),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1822,Z5740,Z1822,Z1822⟩,⟨(R Z2669 u20 20),(R (R Z6868 u40 40) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3418,Z7643,Z3418,Z3418⟩⟩,⟨⟨(R Z966 u84 84),Z5155,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,(R (R Z6004 u40 40) u104 104),Z2083,Z2083⟩,⟨(R u49 Z2914 49),(R (R Z7034 u70 70) u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3647,(R (R Z7820 u40 40) u104 104),Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32479 ok32479)
