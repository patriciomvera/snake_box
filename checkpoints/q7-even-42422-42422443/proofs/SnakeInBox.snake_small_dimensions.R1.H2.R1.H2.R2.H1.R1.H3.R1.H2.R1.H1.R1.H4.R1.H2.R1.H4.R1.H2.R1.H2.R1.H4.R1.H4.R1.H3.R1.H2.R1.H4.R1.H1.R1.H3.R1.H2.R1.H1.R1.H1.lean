import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s17445 : Store4 := (node (node (node (node (node (node (lf 141841429315594) (lf 8043699236229295472668) (lf 141841429315594) (lf 141841429315594)) (lf 16443154581) (lf 7449731119) (lf 864780748316999696)) (node (node (lf 5301985295) (lf 9150449850652492824628) (lf 5301985295) (lf 5301985295)) (lf 118210990497927) (lf 8389615707) (lf 123156980588590)) (node (node (lf 10268893333) (lf 1080987070501879898) (lf 10268893333) (lf 10268893333)) (lf 14430134419) (lf 3178761) (lf 1135024766928781398)) (node (node (lf 12953329809) (lf 115461874925636) (lf 12953329809) (lf 12953329809)) (lf 140752589652128) (lf 3293509) (lf 864774695634173976))) (node (node (node (lf 10000375941) (lf 1116991671687872556) (lf 10000375941) (lf 10000375941)) (lf 12953493657) (lf 140753663541484) (lf 918841536568459288)) (node (node (lf 3422773267) (lf 1080987067951743028) (lf 3422773267) (lf 3422773267)) (lf 99740291233317385788735498) (lf 14020102025499227553884) (lf 1080963977066709046)) (node (node (lf 14698111115) (lf 120955675049996) (lf 14698111115) (lf 14698111115)) (lf 1098999269451923604) (lf 3473693) (lf 7084234350616960499728)) (node (node (lf 129205167055019) (lf 120960372670546) (lf 129205167055019) (lf 129205167055019)) (lf 1990819) (lf 3473755) (lf 918844285347528728))) (node (node (node (lf 11476770955) (lf 123159664312364) (lf 11476770955) (lf 11476770955)) (lf 102816283967642) (lf 139104933028083) (lf 963877533110681628)) (node (node (lf 99516339626131) (lf 1008923977160769600) (lf 99516339626131) (lf 99516339626131)) (lf 59928551661581) (lf 1007727) (lf 927847087293972544)) (node (node (lf 720662262378037388) (lf 115458653700116) (lf 720662262378037388) (lf 720662262378037388)) (lf 121510733439131) (lf 3162411) (lf 109960826814480)) (node (lf 16040452267) (lf 16846266603) (lf 3457393) (lf 783712100156801052))) (node (node (node (lf 112710479093899) (lf 1080973873409556526) (lf 112710479093899) (lf 112710479093899)) (lf 680003) (lf 7986667575) (lf 119857706909740)) (node (node (lf 5838921751) (lf 131956429357168) (lf 5838921751) (lf 5838921751)) (lf 1062970472097464460) (lf 17249050873) (lf 963882483530252364)) (node (node (lf 1269903) (lf 107764085456946) (lf 1269903) (lf 1269903)) (lf 14832853149) (lf 3359035) (lf 918844284810657808)) (node (lf 32439284424723) (lf 139104127639757) (lf 3359103) (lf 7084360458003596869660)))) (node (node (node (node (lf 1335429) (lf 9298077833243826683932) (lf 1335429) (lf 1335429)) (lf 7986405427) (lf 16175194287) (lf 963877532305375248)) (node (node (lf 11745222795) (lf 123158725558324) (lf 11745222795) (lf 11745222795)) (lf 8486466157489772093634) (lf 16980599019) (lf 837768497676632116)) (node (node (lf 3959660571) (lf 1135039062526099568) (lf 3959660571) (lf 3959660571)) (lf 16443482323) (lf 3178765) (lf 1135026963804553306)) (node (node (lf 1400995) (lf 111063962566726) (lf 1400995) (lf 1400995)) (lf 1925349) (lf 3244363) (lf 7527055291976643887128))) (node (node (node (lf 13355835527) (lf 918839882200645676) (lf 13355835527) (lf 13355835527)) (lf 1581209) (lf 16577896691) (lf 1080953530968047640)) (node (node (lf 12013707411) (lf 9298239976024551850036) (lf 12013707411) (lf 12013707411)) (lf 8634004080183119200394) (lf 139105067180253) (lf 864793393975787578)) (node (node (lf 10477894764999764770828) (lf 7453376395475658784780) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 135254360342726) (lf 3408159) (lf 8043465042451602014224)) (node (node (lf 1053937981793255562) (lf 134156257230956) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 16443547845) (lf 3514795) (lf 8043699234030272217112))) (node (node (node (lf 13624369291) (lf 131956428636204) (lf 13624369291) (lf 13624369291)) (lf 1126002723126591642) (lf 139104933028069) (lf 1080953531236483100)) (node (node (lf 10537345173) (lf 1080976074177642572) (lf 10537345173) (lf 10537345173)) (lf 130305886871749) (lf 2105583) (lf 1080969474624847936)) (node (node (lf 990878240020267148) (lf 129752305074196) (lf 990878240020267148) (lf 990878240020267148)) (lf 1126020867820175514) (lf 3359023) (lf 1008901983706660880)) (node (lf 1581231) (lf 16846250155) (lf 3424627) (lf 864776894657429532))) (node (node (node (lf 112710479093893) (lf 1080987067549089838) (lf 112710479093893) (lf 112710479093893)) (lf 1728707) (lf 16577880279) (lf 136350381572140)) (node (node (lf 14429659287) (lf 1135039060915486832) (lf 14429659287) (lf 14429659287)) (lf 1504245711217672206) (lf 17249018097) (lf 123158994116684)) (node (node (lf 2214830105) (lf 129754318340146) (lf 2214830105) (lf 2214830105)) (lf 15101304989) (lf 3506491) (lf 1080973871396290576)) (node (lf 8929043885775664726162) (lf 139104127590605) (lf 3506559) (lf 9150395794262824747036)))) (node (node (node (node (lf 1335431) (lf 1117015863360159772) (lf 1335431) (lf 1335431)) (lf 135252212596886) (lf 16040911023) (lf 1134996725959720976)) (node (node (lf 13892968591) (lf 8855355988668131672116) (lf 13892968591) (lf 13892968591)) (lf 8486466157489704943750) (lf 16846315707) (lf 1080962877555081268)) (node (node (lf 6107389979) (lf 93467883945996) (lf 6107389979) (lf 6107389979)) (lf 16443482309) (lf 3457297) (lf 138553498820732)) (node (node (lf 19596214316) (lf 1654858) (lf 19596214316) (lf 19596214316)) (lf 1925351) (lf 3457359) (lf 1008905282778464280))) (node (node (node (lf 2162712) (lf 113263120072748) (lf 2162712) (lf 2162712)) (lf 1116998272919437464) (lf 16577880243) (lf 810737553593761820)) (node (node (lf 14161436819) (lf 1135017069743407162) (lf 14161436819) (lf 14161436819)) (lf 51132458688581) (lf 9445872513900345131228) (lf 963877535123947578)) (node (node (lf 10478164982626875768844) (lf 129751768203276) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1108003719927611542) (lf 3522847) (lf 9297843639466133225488)) (node (node (lf 7315234859) (lf 120959835799626) (lf 7315234859) (lf 7315234859)) (lf 135255904018630) (lf 3211625) (lf 9298077831044803428376))) (node (node (node (lf 24740152582155) (lf 1135039055815114796) (lf 24740152582155) (lf 24740152582155)) (lf 175930450911264) (lf 16980549861) (lf 100066497314860)) (node (node (lf 10537312389) (lf 1135020369217814606) (lf 10537312389) (lf 10537312389)) (lf 130305886871693) (lf 140754267586798) (lf 119860190797914)) (node (node (lf 270351) (lf 107763548586026) (lf 270351) (lf 270351)) (lf 51133398229021) (lf 3522863) (lf 7896017190651223769104)) (node (lf 1581201) (lf 62129722712109) (lf 3187075) (lf 963856087935975452))) (node (node (node (lf 918820095555379338) (lf 900822192135553076) (lf 918820095555379338) (lf 918820095555379338)) (lf 13758963909) (lf 16577650871) (lf 819750800632234030)) (node (node (lf 14429642887) (lf 1008926176989364300) (lf 14429642887) (lf 14429642887)) (lf 130855776895174) (lf 17248821441) (lf 963883583041880142)) (node (node (lf 4362346521) (lf 115460666966066) (lf 4362346521) (lf 4362346521)) (lf 16980353229) (lf 3408193) (lf 9150503874056812068880)) (node (lf 3557187605) (lf 1135039063399416012) (lf 138549404860483) (lf 918844285615964188)))) (node (node (node (node (lf 1597579) (lf 109963242799148) (lf 1597579) (lf 1597579)) (lf 1499289) (lf 7584211053) (lf 810737553325326360)) (node (node (lf 10805715085) (lf 9150512901047276126260) (lf 10805715085) (lf 10805715085)) (lf 1646788) (lf 68727329366109) (lf 864791194952532022)) (node (node (lf 14698127515) (lf 108861046964236) (lf 14698127515) (lf 14698127515)) (lf 134155184259268) (lf 3277077) (lf 1135043456478969976)) (node (node (lf 32438747504683) (lf 1720402) (lf 32438747504683) (lf 32438747504683)) (lf 1990891) (lf 3277139) (lf 1008908581313396760))) (node (node (node (lf 5033271307) (lf 138551887888428) (lf 5033271307) (lf 5033271307)) (lf 1414197357163397146) (lf 9224480056519836713138) (lf 109964250284060)) (node (node (lf 29139004497941) (lf 1080973874617516096) (lf 29139004497941) (lf 29139004497941)) (lf 51132458688525) (lf 1139548161054703836) (lf 1080966176089964602)) (node (node (lf 88521223348365) (lf 97866467393556) (lf 88521223348365) (lf 88521223348365)) (lf 12765561280206010400794) (lf 3260709) (lf 900805697044971536)) (node (lf 1433647) (lf 7449976939) (lf 3244397) (lf 1080987066072694808))) (node (node (node (lf 42334217805837) (lf 1008906383766503470) (lf 42334217805837) (lf 42334217805837)) (lf 1597507) (lf 9298276040563618513076) (lf 13423370284)) (node (node (lf 1237015) (lf 123159933681754) (lf 1237015) (lf 1237015)) (lf 130306960629901) (lf 8658067521) (lf 136352865214584)) (node (node (lf 1319067) (lf 129753781469226) (lf 1319067) (lf 1319067)) (lf 123709890977997) (lf 3408183) (lf 9150395787665754980368)) (node (lf 1466419) (lf 68726792233005) (lf 3416479) (lf 1116978477548273692))) (node (node (node (lf 1140973579) (lf 7600923348458071916596) (lf 1140973579) (lf 1140973579)) (lf 1630279) (lf 16712130805) (lf 918829992434565166)) (node (node (lf 1677910037) (lf 1135030265090900044) (lf 1677910037) (lf 1677910037)) (lf 1071970524325265550) (lf 3227907) (lf 981902379597906006)) (node (node (lf 12953329821) (lf 8707854092572713254962) (lf 12953329821) (lf 12953329821)) (lf 9298167940976811278492) (lf 3522881) (lf 7084252369413516525592)) (node (lf 1387172460461703188) (lf 7584211051) (lf 810737552788455440) (lf 1117002669220626460))))) (node (node (node (node (node (lf 1106053) (lf 1008918477186629660) (lf 1106053) (lf 1106053)) (lf 134152566751380) (lf 16175194347) (lf 109964250185744)) (node (node (lf 9731956875) (lf 9298023803242437673012) (lf 9731956875) (lf 9731956875)) (lf 127007083520135) (lf 8389615675) (lf 123158389964846)) (node (node (lf 10805780629) (lf 1117015867520909402) (lf 10805780629) (lf 10805780629)) (lf 16309248211) (lf 3211529) (lf 123159933378650)) (node (node (lf 15100813457) (lf 120959433146436) (lf 15100813457) (lf 15100813457)) (lf 17181712544) (lf 3342661) (lf 918817891967926296))) (node (node (node (lf 13221601413) (lf 1135006070465789996) (lf 13221601413) (lf 13221601413)) (lf 16711688373) (lf 7852679251) (lf 963859940656201752)) (node (node (lf 5570453523) (lf 1117015864970772532) (lf 5570453523) (lf 5570453523)) (lf 120410416455883) (lf 14020088513050675347548) (lf 1080971125167358006)) (node (node (lf 14698373275) (lf 129751768203276) (lf 14698373275) (lf 14698373275)) (lf 134155184144532) (lf 3490077) (lf 900803498021683216)) (node (node (lf 129205167022219) (lf 134154512400466) (lf 129205167022219) (lf 129205167022219)) (lf 8929278100447367282850) (lf 3490139) (lf 123158725328920))) (node (node (node (lf 13624254603) (lf 1080981565829988396) (lf 13624254603) (lf 13624254603)) (lf 137451504287914) (lf 16712114419) (lf 981874339434151964)) (node (node (lf 10537312403) (lf 1008926176184057920) (lf 10537312403) (lf 10537312403)) (lf 59929625468941) (lf 1720445434587955310) (lf 981890282822516800)) (node (node (lf 8117288054694580748428) (lf 129752305074196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1126020867820241098) (lf 3375405) (lf 123154966347792)) (node (lf 16040452239) (lf 15906726091) (lf 3482023) (lf 810733698323677212))) (node (node (node (lf 86321394720901) (lf 7600977388355065577518) (lf 86321394720901) (lf 86321394720901)) (lf 1614019) (lf 16712130803) (lf 15033720876)) (node (node (lf 10268893331) (lf 136354475868280) (lf 10268893331) (lf 10268893331)) (lf 8707854107422429315212) (lf 17249050865) (lf 981896882039767116)) (node (node (lf 1237135) (lf 111062620389426) (lf 1237135) (lf 1237135)) (lf 139103053766813) (lf 3391803) (lf 963880281084444688)) (node (lf 102816619585683) (lf 139104396091621) (lf 3383707) (lf 900818891990007836)))) (node (node (node (node (lf 1597573) (lf 1008919576698273820) (lf 1597573) (lf 1597573)) (lf 1396180759362289686) (lf 16040943823) (lf 123156242235408)) (node (node (lf 13892706443) (lf 1080973873812209716) (lf 13892706443) (lf 13892706443)) (lf 7896134315035445444742) (lf 16980599003) (lf 918841538447507508)) (node (node (lf 6107144219) (lf 1135043460572610680) (lf 6107144219) (lf 6107144219)) (lf 16443400389) (lf 3260685) (lf 131956429054064)) (node (node (lf 1466531) (lf 1622086) (lf 1466531) (lf 1466531)) (lf 1990885) (lf 3342667) (lf 1008901984243531800))) (node (node (node (lf 13355901063) (lf 123158187737132) (lf 13355901063) (lf 13355901063)) (lf 2040001) (lf 16846332147) (lf 1134996726496591896)) (node (node (lf 14161191059) (lf 9298276004821570879540) (lf 14161191059) (lf 14161191059)) (lf 8634058123378647646346) (lf 141304224719085) (lf 918836589504331834)) (node (node (lf 10478164982626875818004) (lf 111060070252556) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 118211594469526) (lf 3440927) (lf 1008889889078575120)) (node (node (lf 1053944578863022218) (lf 111063828348996) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 134156258156740) (lf 3162467) (lf 1008918476918194200))) (node (node (node (lf 13624500363) (lf 136354475212844) (lf 13624500363) (lf 13624500363)) (lf 1581121) (lf 16980582645) (lf 1134996726765027356)) (node (node (lf 10268876933) (lf 1135019269706186828) (lf 10268876933) (lf 10268876933)) (lf 112713566560397) (lf 2056439) (lf 1135012670153392192)) (node (node (lf 990879889489035404) (lf 134150351650836) (lf 990879889489035404) (lf 990879889489035404)) (lf 1126020317460381850) (lf 3408175) (lf 7084360451406527102992)) (node (lf 1433745) (lf 15772246187) (lf 3277173) (lf 109961632120860))) (node (node (node (lf 702640716170477700) (lf 1117015864568119342) (lf 702640716170477700) (lf 702640716170477700)) (lf 1613893) (lf 16577880247) (lf 136352529055788)) (node (node (lf 12282159251) (lf 1135043458961997944) (lf 12282159251) (lf 12282159251)) (lf 1504262753983479822) (lf 17249018081) (lf 1080976073842098252)) (node (node (lf 2214830097) (lf 134152364916786) (lf 2214830097) (lf 2214830097)) (lf 139103322218701) (lf 3522875) (lf 1117002668415320080)) (node (lf 8929061900174174208146) (lf 9298240007368016167116) (lf 3539327) (lf 900825489059872796)))) (node (node (node (node (lf 1597575) (lf 1135030261869674524) (lf 1597575) (lf 1597575)) (lf 1499317) (lf 16040714415) (lf 89620398571544)) (node (node (lf 1187857) (lf 9150503893848021368884) (lf 1187857) (lf 1187857)) (lf 13490503876) (lf 16846250203) (lf 1116991671687995444)) (node (node (lf 10537361555) (lf 93467883945996) (lf 10537361555) (lf 10537361555)) (lf 14832672917) (lf 3490065) (lf 138553499082876)) (node (node (lf 2408494) (lf 115462277578826) (lf 2408494) (lf 2408494)) (lf 1990887) (lf 3490127) (lf 9150395792063801491480))) (node (node (node (lf 17716936720) (lf 15034023980) (lf 17716936720) (lf 17716936720)) (lf 32439015923739) (lf 16846315731) (lf 878301993364799516)) (node (node (lf 7748434236364146507923) (lf 1008918479199895610) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 59928551710789) (lf 1153060609606975724) (lf 981886984287633466)) (node (node (lf 86322065875085) (lf 134149814779916) (lf 86322065875085) (lf 86322065875085)) (lf 8120885273) (lf 3178789) (lf 702640709660016656)) (node (node (lf 59926403964941) (lf 129755928952906) (lf 59926403964941) (lf 59926403964941)) (lf 2949232) (lf 3260777) (lf 8855364980474223640600))) (node (node (node (lf 24740957921293) (lf 900818893197967406) (lf 24740957921293) (lf 24740957921293)) (lf 175930450911264) (lf 139104664461493) (lf 102265520603180)) (node (node (lf 12147990677) (lf 123159665246294) (lf 12147990677) (lf 12147990677)) (lf 130306960629957) (lf 2105473) (lf 15034024099)) (node (node (lf 221207) (lf 111062083518506) (lf 221207) (lf 221207)) (lf 68725718605853) (lf 3375413) (lf 8043591143241168617488)) (node (lf 1974465) (lf 68727060930637) (lf 3219847) (lf 981870486713892892))) (node (node (node (lf 918820095354028164) (lf 9150422829054728552500) (lf 918820095354028164) (lf 918820095354028164)) (lf 13490495621) (lf 9150697582724241866934) (lf 878301994572759086)) (node (node (lf 14429905047) (lf 9150566957436944203852) (lf 14429905047) (lf 14429905047)) (lf 113813011087502) (lf 3162371) (lf 123159128072270)) (node (node (lf 4362346513) (lf 120958225186866) (lf 4362346513) (lf 4362346513)) (lf 14832738461) (lf 3440961) (lf 1008926172962832400)) (node (lf 7852171315) (lf 1135037413930598604) (lf 734172510832263184) (lf 927851484870721564)))) (node (node (node (node (lf 1335443) (lf 918833285130780716) (lf 1335443) (lf 1335443)) (lf 2039991) (lf 1657395039200723052) (lf 837759151089598488)) (node (node (lf 87970662170764) (lf 1008923976355463220) (lf 87970662170764) (lf 87970662170764)) (lf 1663051) (lf 114852675792889672658419804) (lf 918841538581725238)) (node (node (lf 12550627475) (lf 111060070252556) (lf 12550627475) (lf 12550627475)) (lf 120960373522580) (lf 3326229) (lf 5756068777307456864272)) (node (node (lf 58827831894059) (lf 1802332) (lf 58827831894059) (lf 58827831894059)) (lf 1925315) (lf 3342675) (lf 7527136356769936703512))) (node (node (node (lf 2885902347) (lf 123158993141804) (lf 2885902347) (lf 2885902347)) (lf 102816351084699) (lf 2007157) (lf 918823944650850332)) (node (node (lf 1243008891927830546) (lf 1117002671636545600) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 59928551710733) (lf 1153060609204256988) (lf 1116994973108994106)) (node (node (lf 121506840682645) (lf 97866467393556) (lf 121506840682645) (lf 121506840682645)) (lf 12765696388745191374874) (lf 3309861) (lf 7526974222785304559632)) (node (lf 7449468971) (lf 7315742795) (lf 3285391) (lf 1117015863091724312))) (node (node (node (lf 9887797121270329483274) (lf 1008908582789791790) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 565315) (lf 2023543) (lf 112161125400620)) (node (node (lf 3691192343) (lf 1080983770759037018) (lf 3691192343) (lf 3691192343)) (lf 1062970472097464516) (lf 8658034801) (lf 138551887888451)) (node (node (lf 1319063) (lf 134151828045866) (lf 1319063) (lf 1319063)) (lf 139103322218715) (lf 3424567) (lf 9297969740255699828752)) (node (lf 32439284441139) (lf 13429788191944845393964) (lf 3441021) (lf 1134992876326191132))) (node (node (node (lf 3154255887) (lf 7896071253637961613364) (lf 3154255887) (lf 3154255887)) (lf 179226167271490) (lf 17249018101) (lf 918841538044854318)) (node (node (lf 204823) (lf 9150666036628746534988) (lf 204823) (lf 204823)) (lf 1728595) (lf 3285391) (lf 123159665205334)) (node (node (lf 15100813469) (lf 108864805060676) (lf 15100813469) (lf 15100813469)) (lf 17181712604) (lf 3547567) (lf 7526974227183351070744)) (node (lf 12148170901) (lf 7584211023) (lf 819744752043212816) (lf 1135017067730141212))))) (node (node (node (node (node (lf 1138821) (lf 8855355975473992138780) (lf 1138821) (lf 1138821)) (lf 1499191) (lf 16175194343) (lf 918823943845543952)) (node (node (lf 9731956871) (lf 918844287226576948) (lf 9731956871) (lf 9731956871)) (lf 127008023109831) (lf 8255135803) (lf 1116988376039227438)) (node (node (lf 87971199107220) (lf 1135030266030424154) (lf 87971199107220) (lf 87971199107220)) (lf 8929206034056095482002) (lf 3293449) (lf 123159933640794)) (node (node (lf 15101075617) (lf 129755526299716) (lf 15101075617) (lf 15101075617)) (lf 194621209395266) (lf 3260743) (lf 123155503218712))) (node (node (node (lf 13221666949) (lf 123157516566572) (lf 13221666949) (lf 13221666949)) (lf 1482905) (lf 7718199347) (lf 963877532842246168)) (node (node (lf 10134659219) (lf 1135030263480287284) (lf 10134659219) (lf 10134659219)) (lf 120410282221707) (lf 14020102025498824900700) (lf 1135007172595253302)) (node (node (lf 1286173) (lf 134149814779916) (lf 1286173) (lf 1286173)) (lf 5839151175) (lf 3522845) (lf 7526956208386795044880)) (node (node (lf 837765199679471754) (lf 129757136912476) (lf 837765199679471754) (lf 837765199679471754)) (lf 16443613413) (lf 3539291) (lf 1080973871933161496))) (node (node (node (lf 11476787339) (lf 123159932780588) (lf 11476787339) (lf 11476787339)) (lf 137451504287898) (lf 16980549875) (lf 123156242333724)) (node (node (lf 12147925139) (lf 1080987068757049408) (lf 12147925139) (lf 12147925139)) (lf 12249124496039062568972) (lf 2105595) (lf 123158188548160)) (node (node (lf 990879889489084564) (lf 134150351650836) (lf 990879889489084564) (lf 990879889489084564)) (lf 990912328639266970) (lf 3391789) (lf 1080943082922672144)) (node (lf 131403384971407) (lf 15906726059) (lf 3506545) (lf 819740897712635932))) (node (node (node (lf 112709673787525) (lf 1008918478394589230) (lf 112709673787525) (lf 112709673787525)) (lf 1630403) (lf 16712130791) (lf 15032934444)) (node (node (lf 10268893319) (lf 138553499123836) (lf 10268893319) (lf 10268893319)) (lf 1062970472097415308) (lf 17249050849) (lf 123158993854540)) (node (node (lf 87971266216078) (lf 1458226) (lf 87971266216078) (lf 87971266216078)) (lf 15101305037) (lf 3440955) (lf 981894679593959440)) (node (lf 6863008549520194945170) (lf 132507057823949) (lf 3408255) (lf 7527082315773431414812)))) (node (node (node (node (lf 1138823) (lf 1008926173768138780) (lf 1138823) (lf 1138823)) (lf 12282388631) (lf 16040943791) (lf 123158389719056)) (node (node (lf 11745222791) (lf 1135017069340753972) (lf 11745222791) (lf 11745222791)) (lf 8486430125394151096454) (lf 16980598971) (lf 963877534721294388)) (node (node (lf 3959644179) (lf 81373255860236) (lf 3959644179) (lf 3959644179)) (lf 14161584277) (lf 3293453) (lf 131956429316208)) (node (node (lf 2392108) (lf 120959567364166) (lf 2392108) (lf 2392108)) (lf 1876163) (lf 3490125) (lf 7084360455804573614104))) (node (node (node (lf 108861718642823) (lf 1080969471201902636) (lf 108861718642823) (lf 108861718642823)) (lf 16711688345) (lf 16443662515) (lf 89620667007004)) (node (node (lf 12013723795) (lf 1135017069474971702) (lf 12013723795) (lf 12013723795)) (lf 8634058124478159274122) (lf 141304224653533) (lf 927843788759089210)) (node (node (lf 10478164982626875817996) (lf 7748542315054057996300) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 135254360342678) (lf 3473695) (lf 8855121781696298680336)) (node (node (lf 8633913991695749628042) (lf 120959433146436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 16040911047) (lf 3309923) (lf 8855355973274968883224))) (node (node (node (lf 7453250302387237781643) (lf 138553498501164) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 21475368992) (lf 16712114405) (lf 95668450738220)) (node (node (lf 12147957909) (lf 123159128375374) (lf 12147957909) (lf 12147957909)) (lf 130306960629963) (lf 2056431) (lf 112163609403468)) (node (node (lf 270363) (lf 8707854076080038838292) (lf 270363) (lf 270363)) (lf 1810525) (lf 3440943) (lf 900818891184701456)) (node (lf 1974447) (lf 1941613) (lf 3252619) (lf 918820090991181852))) (node (node (node (lf 7526974222789667537028) (lf 1135030263077634094) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 178125984538690) (lf 16577781975) (lf 138549404860460)) (node (node (lf 14429642899) (lf 1008919579919499340) (lf 14429642899) (lf 14429642899)) (lf 1504262753983447054) (lf 17248952545) (lf 1117004870861127756)) (node (node (lf 4362346525) (lf 107764085456946) (lf 4362346525) (lf 4362346525)) (lf 123709890863261) (lf 3350935) (lf 1135017066924834832)) (node (lf 8929061901273685835922) (lf 1135039063399416036) (lf 89620667195420) (lf 7527136358968959959068)))) (node (node (node (node (lf 1204363) (lf 123156979630124) (lf 1204363) (lf 1204363)) (lf 1581239) (lf 8855513644349823500462) (lf 107212584615960)) (node (node (lf 1224996691971784716) (lf 9298077846437966217268) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 13490503876) (lf 16846119099) (lf 1135006073083625524)) (node (node (lf 10537361547) (lf 97865930522636) (lf 10537361547) (lf 10537361547)) (lf 16443482261) (lf 3522833) (lf 1117024659922944112)) (node (node (lf 2408502) (lf 120959835799626) (lf 2408502) (lf 2408502)) (lf 1892547) (lf 3539279) (lf 1008906382290108440))) (node (node (node (lf 1138699) (lf 131954818023468) (lf 1138699) (lf 1138699)) (lf 1414197357163462698) (lf 16846315699) (lf 837759151358033948)) (node (node (lf 1220629) (lf 9150503897146556252218) (lf 1220629) (lf 1220629)) (lf 42336231399437) (lf 1153060609606975708) (lf 123157785894970)) (node (node (lf 121506572230805) (lf 8707854071681992327180) (lf 121506572230805) (lf 121506572230805)) (lf 1794139) (lf 3195173) (lf 6641530507245635469328)) (node (lf 7315234829) (lf 2949240) (lf 3309929) (lf 1008926173499703320))) (node (node (node (lf 42333143965709) (lf 1008905284254859310) (lf 42333143965709) (lf 42333143965709)) (lf 1581217) (lf 16980549813) (lf 105564055535660)) (node (node (lf 12147925125) (lf 1080981571735781462) (lf 12147925125) (lf 12147925125)) (lf 121509793800333) (lf 8658067577) (lf 15034024131)) (node (node (lf 221199) (lf 1392682) (lf 221199) (lf 221199)) (lf 68725718491165) (lf 3391797) (lf 1008905282241593360)) (node (lf 1974417) (lf 68727060930605) (lf 3375485) (lf 123155771654172))) (node (node (node (lf 918820095555379332) (lf 900825490670485556) (lf 918820095555379332) (lf 918820095555379332)) (lf 15369609413) (lf 2039929) (lf 837765199141748782)) (node (node (lf 7896026202252887867526) (lf 1080987069562355788) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 130855776895118) (lf 3195139) (lf 123159128334414)) (node (node (lf 10805813401) (lf 134152364916786) (lf 10805813401) (lf 10805813401)) (lf 16980353181) (lf 3473729) (lf 1135030261064368144)) (node (lf 64324987412501) (lf 1135039063399366860) (lf 89619861700624) (lf 123158725361692)))) (node (node (node (node (lf 1597587) (lf 123157382332460) (lf 1597587) (lf 1597587)) (lf 16711606425) (lf 16175194349) (lf 109964250251288)) (node (node (lf 3422724115) (lf 1008926175378751540) (lf 3422724115) (lf 3422724115)) (lf 50033081294923) (lf 14020102025499227619436) (lf 963877534855512118)) (node (node (lf 14698111123) (lf 1146892) (lf 14698111123) (lf 14698111123)) (lf 134155184259220) (lf 3375389) (lf 684626311150501904)) (node (node (lf 10994736881380184383498) (lf 1933420) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 1925283) (lf 3359067) (lf 1008911879848329240))) (node (node (node (lf 9597722763) (lf 1080976068271767596) (lf 9597722763) (lf 9597722763)) (lf 138001260109995) (lf 68727597867061) (lf 918841536836894748)) (node (node (lf 1243022086067363858) (lf 1135017070146060352) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 59929625468997) (lf 1056891) (lf 1135009371618508858)) (node (node (lf 121506840682637) (lf 108861583835156) (lf 121506840682637) (lf 121506840682637)) (lf 12765696388745191309338) (lf 3326245) (lf 1008892088101863440)) (node (lf 1360147563759878158) (lf 7315742763) (lf 3375473) (lf 1135030261601239064))) (node (node (node (lf 86321394720907) (lf 8043645202929371578414) (lf 86321394720907) (lf 86321394720907)) (lf 581699) (lf 8121147479) (lf 113260637044780)) (node (node (lf 5838675991) (lf 1117012567778066522) (lf 5838675991) (lf 5838675991)) (lf 990904631520952460) (lf 8658034753) (lf 138551888470140)) (node (node (lf 1319055) (lf 120957688315946) (lf 1319055) (lf 1319055)) (lf 14832853197) (lf 3506487) (lf 7527136352371890192400)) (node (lf 30240126951443) (lf 139104396091627) (lf 3506557) (lf 7527055294175667142684))) (node (node (node (lf 5301739535) (lf 1008911881727377460) (lf 5301739535) (lf 5301739535)) (lf 118211393167559) (lf 140754200477940) (lf 963877534318641198)) (node (node (lf 204821) (lf 1008926177123582030) (lf 204821) (lf 204821)) (lf 12470512451469747699730) (lf 3293443) (lf 1080981571400237142)) (node (node (lf 10805780625) (lf 111063828348996) (lf 10805780625) (lf 10805780625)) (lf 15101296800) (lf 3178821) (lf 1008892088638734360)) (node (lf 16443154611) (lf 7584210991) (lf 878301992559493136) (lf 7600977378459460927516))))) (node (node (node (node (node (lf 1204357) (lf 9150503880653881835548) (lf 1204357) (lf 1204357)) (lf 3691405335) (lf 16175194319) (lf 918841536031588368)) (node (node (lf 13892722831) (lf 981894682009878580) (lf 13892722831) (lf 13892722831)) (lf 118211393151111) (lf 16980599027) (lf 1135002774548742190)) (node (node (lf 1269787) (lf 1117024664016584816) (lf 1269787) (lf 1269787)) (lf 14832787653) (lf 3326217) (lf 1080983768276009050)) (node (node (lf 8265006124671490523280) (lf 134153572876356) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1892581) (lf 3162443) (lf 1080947480969183256))) (node (node (node (lf 107762072780933) (lf 109964048203820) (lf 107762072780933) (lf 107762072780933)) (lf 2039989) (lf 111830139851395719213236274) (lf 123158389784600)) (node (node (lf 10403094675) (lf 9150666023434607001652) (lf 10403094675) (lf 10403094675)) (lf 120410416439435) (lf 139105067245805) (lf 1135014320695902262)) (node (node (lf 51129237020685) (lf 107761535320076) (lf 51129237020685) (lf 51129237020685)) (lf 135804116164807) (lf 3359007) (lf 7600743184681767469072)) (node (node (lf 1053944579064422562) (lf 134155183489116) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15906676933) (lf 3318163) (lf 1135017067461705752))) (node (node (node (lf 11476885643) (lf 1080983764853276716) (lf 11476885643) (lf 11476885643)) (lf 137451504222362) (lf 139104664576181) (lf 123158389817372)) (node (node (lf 99516339658901) (lf 123158994157644) (lf 99516339658901) (lf 99516339658901)) (lf 12249124504285601153036) (lf 2105591) (lf 123158187761728)) (node (node (lf 990879889489084556) (lf 120956211920916) (lf 990879889489084556) (lf 990879889489084556)) (lf 1126020867820241050) (lf 3457325) (lf 6641611572038928285712)) (node (lf 130853629149326) (lf 16040943787) (lf 3539313) (lf 837755296490553372))) (node (node (node (lf 112710479126669) (lf 9150503890549486485550) (lf 112710479126669) (lf 112710479126669)) (lf 1663171) (lf 16712130775) (lf 131952334995500)) (node (node (lf 12282175639) (lf 1117024662405972080) (lf 12282175639) (lf 12282175639)) (lf 1695823) (lf 17249050817) (lf 123158993141827)) (node (node (lf 1318945) (lf 120958225186866) (lf 1318945) (lf 1318945)) (lf 16980386013) (lf 3473723) (lf 123158725263376)) (node (lf 8929061901273753084066) (lf 139104396091597) (lf 3473791) (lf 1008905283046899740)))) (node (node (node (node (lf 1204359) (lf 1080987066341130268) (lf 1204359) (lf 1204359)) (lf 16577388723) (lf 16040911055) (lf 1080953530431176720)) (node (node (lf 13892706439) (lf 1008918478797242420) (lf 13892706439) (lf 13892706439)) (lf 8486466154191170060422) (lf 16846315739) (lf 123158390014004)) (node (node (lf 3959644171) (lf 81373255860236) (lf 3959644171) (lf 3959644171)) (lf 16443400341) (lf 3375377) (lf 136354475827320)) (node (node (lf 2392116) (lf 134153707094086) (lf 2392116) (lf 2392116)) (lf 1876131) (lf 3359055) (lf 900818891721572376))) (node (node (node (lf 2162704) (lf 112163608428588) (lf 2162704) (lf 2162704)) (lf 2039961) (lf 16577880275) (lf 783715955829489692)) (node (node (lf 12013756563) (lf 1008918478931460150) (lf 12013756563) (lf 12013756563)) (lf 1679437) (lf 139104664527069) (lf 963872585778118714)) (node (node (lf 10478164980977407000588) (lf 120955675049996) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 135254360244374) (lf 3490079) (lf 9150269686876188377104)) (node (node (lf 3020251149) (lf 129755526299716) (lf 3020251149) (lf 3020251149)) (lf 16577781959) (lf 3178857) (lf 9150503878454858579992))) (node (node (node (lf 1155085) (lf 1117024657037197356) (lf 1155085) (lf 1155085)) (lf 21475885121) (lf 16712114357) (lf 98966985670700)) (node (node (lf 99516339626117) (lf 1080977173689270350) (lf 99516339626117) (lf 99516339626117)) (lf 121509793849485) (lf 2023663) (lf 113263121031246)) (node (node (lf 270359) (lf 97867943788586) (lf 270359) (lf 270359)) (lf 68725718605901) (lf 3457327) (lf 7527082309176361648144)) (node (lf 16174669969) (lf 62129722712141) (lf 3449251) (lf 927827290380140572))) (node (node (node (lf 918813498284261508) (lf 9150404814656219037748) (lf 918813498284261508) (lf 918813498284261508)) (lf 21743837250) (lf 16577781943) (lf 810743601377476654)) (node (node (lf 12282159239) (lf 1008923977966075980) (lf 12282159239) (lf 12282159239)) (lf 113813078204559) (lf 17248952513) (lf 1135019269370642508)) (node (node (lf 2214797329) (lf 9002902918560800620594) (lf 2214797329) (lf 2214797329)) (lf 139103322218653) (lf 3375425) (lf 1008918476381323280)) (node (lf 1482805) (lf 1080994218402152652) (lf 10939293740) (lf 1008911880116764700)))) (node (node (node (node (lf 1335435) (lf 864790088797028396) (lf 1335435) (lf 1335435)) (lf 12953510041) (lf 1974385) (lf 783715955561054232)) (node (node (lf 9731956877) (lf 1008919578308886580) (lf 9731956877) (lf 9731956877)) (lf 1646790) (lf 2072701) (lf 837769597188259894)) (node (node (lf 12550643867) (lf 107761535320076) (lf 12550643867) (lf 12550643867)) (lf 16443285653) (lf 3178773) (lf 1135039058432458864)) (node (node (lf 1400875) (lf 134153975529546) (lf 1400875) (lf 1400875)) (lf 1892515) (lf 3162451) (lf 7527109335172172431384))) (node (node (node (lf 2885787659) (lf 136352864600108) (lf 2885787659) (lf 2885787659)) (lf 1414197357163462682) (lf 16309182643) (lf 864780749122306076)) (node (node (lf 15944596496403) (lf 123158725656640) (lf 15944596496403) (lf 15944596496403)) (lf 59929625469003) (lf 1153060609606910172) (lf 123158390063162)) (node (node (lf 121506572230797) (lf 93468420816916) (lf 121506572230797) (lf 121506572230797)) (lf 51133398278219) (lf 3227941) (lf 7084252365015470014480)) (node (lf 1351139264859291660) (lf 24160174192) (lf 3342697) (lf 8855419023669752184856))) (node (node (node (lf 42334217707533) (lf 9150395804158429397038) (lf 42334217707533) (lf 42334217707533)) (lf 2105537) (lf 16443547829) (lf 13423108140)) (node (node (lf 6641530511650192507012) (lf 1135024767264325718) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 130305886822541) (lf 8658067569) (lf 131954818703472)) (node (node (lf 1288047087359016974) (lf 120957688315946) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 15101305051) (lf 3359031) (lf 8855247882485865283600)) (node (lf 131954281660560) (lf 62129722466349) (lf 3391869) (lf 1080949679992438812))) (node (node (node (lf 1171471) (lf 7527136372163099492404) (lf 1171471) (lf 1171471)) (lf 8412634141899923931268) (lf 991349) (lf 864786796906020910)) (node (node (lf 1253401) (lf 1117015866581385292) (lf 1253401) (lf 1253401)) (lf 130855776862350) (lf 3219847) (lf 1080977171206242382)) (node (node (lf 10805813393) (lf 9002956961756329164850) (lf 10805813393) (lf 10805813393)) (lf 139103053652125) (lf 3506497) (lf 702645107706527768)) (node (lf 7852171285) (lf 1957999) (lf 783715955024183312) (lf 1080973872201596956)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080962874132037676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1581237) (lf 17248952557) (lf 918823944382414872)) (node (node (lf 5570207763) (lf 9150566944242804670516) (lf 5570207763) (lf 5570207763)) (lf 99740291179273090748661770) (lf 14020102025499227619420) (lf 123158390030390)) (node (node (lf 12550627467) (lf 115458116829196) (lf 12550627467) (lf 12550627467)) (lf 134154513055892) (lf 3391773) (lf 6641512492847125954576)) (node (node (lf 102816082649227) (lf 1998964) (lf 102816082649227) (lf 102816082649227)) (lf 1990851) (lf 3391835) (lf 8855301930079440338968))) (node (node (node (lf 10403029131) (lf 123159127375916) (lf 10403029131) (lf 10403029131)) (lf 138001260109979) (lf 1675407239156768882) (lf 927831143905607708)) (node (node (lf 10268876947) (lf 1008918479602548800) (lf 10268876947) (lf 10268876947)) (lf 51132458639373) (lf 1056879) (lf 109964250579008)) (node (node (lf 121506572181645) (lf 1212436) (lf 121506572181645) (lf 121506572181645)) (lf 121510733439179) (lf 3162407) (lf 810727101253910544)) (node (lf 11745452175) (lf 16040960235) (lf 3408241) (lf 9298239960631389061144))) (node (node (node (lf 112709673787531) (lf 1008911881324724270) (lf 112709673787531) (lf 112709673787531)) (lf 614467) (lf 8121147447) (lf 117658683621420)) (node (node (lf 3691175955) (lf 1135026966287581274) (lf 3691175955) (lf 3691175955)) (lf 1062962225558880396) (lf 8657969217) (lf 927853686511222860)) (node (node (lf 1269911) (lf 134151828045866) (lf 1269911) (lf 1269911)) (lf 16980353243) (lf 3522871) (lf 1008911879311458320)) (node (lf 63225610018867) (lf 132507057873101) (lf 3539325) (lf 1008901984511967260))) (node (node (node (lf 5301723147) (lf 8855301945472603127860) (lf 5301723147) (lf 5301723147)) (lf 127008023060679) (lf 2056315) (lf 981880387217866798)) (node (node (lf 270361) (lf 1135030265225117774) (lf 270361) (lf 270361)) (lf 14698602707) (lf 3326211) (lf 1117010368419266646)) (node (node (lf 15100813465) (lf 1605700) (lf 15100813465) (lf 15100813465)) (lf 140752589652128) (lf 3195205) (lf 8855139800492854706200)) (node (lf 134702322573461) (lf 7449960495) (lf 837759150552727568) (lf 7896125283639350624284))))))
set_option maxRecDepth 524288 in
private def p17445 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2544f2885700fa0d541a98899112628cc44f4aa994b209ba553c3d3151110c62188472954b044c08a801e9547045c5054aa18226030c0a24a9f898e132c25b4a2394460c3c0a24a9d89b229e254dc46909a12a6614e8a9788020baa54ac43109a12a4e20081bc941305e45044a91876a2a3e27b8534951b122c1ad84b6951713941bf4a8980f60ff428a4a8780f60252542c19713dd2a0e084848304712a06276838094ff0f140d34a7d89b229ee12984a10b9615c253cc17300ae179a53bc271053129d60e5885694e70d341be436f89ca0dba538c36d14df05ec1be4a6d8122071a535c0c913f228d2534c06901a2050a533c3fd149529962728a6386d60dea530c29b05d5297e0298a569497137c5254a5d89ca0dac2eb4a5b82aa179a52cc53d0b05295e03d8199012a27bc2a4850e94ab121414e833c94a702041764a51892a0d2a527c07b0bcf094c2f38094949b0ff4525c9db1493178420d4a4787a6135c1aa810b09020a742508537067914a609183488a3f147c29445258a4a177a489c1b51225291608884850471290e13882de948305740b1810493cb27940964a3f82320d2251ec161013528ee08583531473120419e4a3782f60da41be45378ada17721edc53707b528d60ba80c9028528ce15184ba946315240de4a2f82f60db41c04a2d86ca0e024edc16d0bd7137c12945e983060e0a2f3c5130aed0dbe1b785d08bcb021c4e045e3808601ca2f0c5790b8d1766279857c8baf060c1c045d182f60e022e7c481067516fe2df84a08b9b05fc1c145c3808a012c17a452f89fa14ba2d5c1570b55145604a841b0a2a171a2d7c175145916a613e832e8b4f12044f045a3816210dc0f5457b804216ba244c48913b50bf6232847c8543097c150429f84be0a7a130c26105f914ae2bd852a8af315ec2bc456b8af615aa2afc57b0abd15462bd85508a2b15ec28a41578b52055a291c5a90a4516362d4858c8b2716a42c9456d8b52168a289c5a90a2500062b680008a7b15b429e45078ada141a27ec5a709f914362d3850c8b83170c2e045918b8616422a7c5c30a9d151e2e18546884f173c21345cb8bb2175a2cfc5d90b3d158e2ec85628aab17642aa45458bb21512298c5e30a6113fe2f184fe8b3b178c2ce458f8bc6163a2b0c5e30ac1155e2f185568b7716ec2e545898b9a16221c2c5d1070913ce2e884f28b2f17442cb44c38bce130a2e4c5eb098516b62f284c28b5717a426145318bc2130a213c5c9084d0e162d583848a5f16b41c241578a5e055a296c52d02ad14ae29881568a4f14ac0ab44ff8a4e055a000c4ff000113f627e800089f313e400044f589ea0002279c4f3000128a60c48a28942f062450b49e7886e279a13dc17b13b1097612e827a93af098c4eb49cb84c6272a4e2c363138906960c481a4835306240d441a78312069a13bc26304ed0ab613382ac937b062c4de41ab831206aa0f2c18b03c907a60c581e8860b09a4182428f84ca0a3a0f6c18b03d9079e0c581e683d7062c0f541ad831206b2148c26505210a36132828c85130994144428b84ca0a2a155c2670555270620389c0940f0624503414b8316052a516c0c9020914a629481568ab7173c2ad4a2b86ca228a514c1bf008a06a2513c3dd07c60e8a046c18b091a121c0f64089811a022400f426f84b609ba1bfc36706fd289650e84209447122c1b184b4944305b4084812a8a4b15ec2924a1f891a090a50ec40508060e8a50dc26904c60c7a50cc46d04fe0cba50bc26707960e8a4ddc021137528560bf84e506fd284e0bf837e9423123412249db89c6276a507c031141b16d4282c5a70a09282e24682469413045c0a34a078796012c0d54a0589aa10f424f4a03882210341d14a01806e06724ffc4ed07051d863b087f100a620ba4fec33311c527ee074832c93f305640af81048b03169c2c049f78a7202f228dc56d0a3527d604382f493e713c41c049f189ce12da4f7c3fd00f606f22dfc5d70bb216fa128c4d904a127b627889ec909b21341ea83d711f1213641d83d3109927b60c2838293d705f44f4c0870135279e058830493bf140c2bf49b384ca00a404882908a93178c2a4451f8bb2147a03ac489090e0e8a038c071000a01d24d7c9b3135e277c4d549b393660ad41598930936726cc160892a93cb055404a49e389160d8c25b49e182160cf24efc2bb0566249a25dc09109750c0e2478303068d27762428111046d276e20184d093b30da41bf49d7804a09da0a5c437016207a20a4c14902b2052a4eac18d13a700bc2e9c5350a07174c28145b9891a134229bc5b90a6d27460da81908b7317342dc49cf8a7606322c3c5870ba214ca4e6c47101e60cb229cc5390a3316ec28c45098b0e174428449cb804609da4e4c48b068d26ee020806a8553099c1e5804b055116be06b8015014a026403540a5814e02940b2453f8b5e14fa25dc41305e912e625c84c5097516c60c581ff137516be2e885ae8a8317442a0459981d2059227dc4fb0b3113de27b85b08a23174429f43f58b8614421f8c0ed01e2007a077c3f507120fc2075c0ef01d6007a4e3c0e501c6007a4e2c48b138704641a342c787b2015c16349c185460bd24dfc5610bc617524dec1fb015207a24ddc0a9085a07a24dcc15b02be051a4dbc15d02c2051a4dac91503e62492136c25b04d9) (q (ReplayFast.packedGroup 6 0xa92527c173149d2a6605786248103020454c4a55822229525b7c36506f927ce0b68250830306044f94b6d80460b2c2f1433f867e0aaa453c471114d2dae22f820a8873133c2668439143900a6014816496d305dc04281649297252c0f881f712e9252e4a581f31275189654a81ea8c47188c31283a296cf05b40b981710e350af65b382bd056626525b3c983056e25f25b2c1db03f12d8e1e5804b06ee0d8c1554b6188160e8a5afc359054622041c0815902ba0d2426682f496bb0f5426b841a96b701f41fd82ec96b301040d54b5789c211f25aac1fd03d12d4e216845896a30c2423e4b4f802a001c0354b4d84e201ba5a5cafd031d1406288850096930ed429f8192968f01040d44aaf955e1e42579c3a700462bca3c9c79304d92d160698070968707541f647938f260ed25a0c01501ad2cfe0e381d6967b02a406b4b3b878a06aa2cac59505d52ce605481ea966f0f141f64589885a02a40ff81ea89f313e42c4829e961b0e1c5864b35862a12ca599c04b07960ab2549c42d03d516ee0408a928b6716ec2d94aaf8666226a4f3c26913cd296e1aa805502d6135c52d8aae96631254091824694f713642408a7a8b73138c2dc4b2f84da1e4c1d94a3d82b228f24e7c183159114662b182368a1b14344e7450b8a32142a596c39903552cae274847d1653133c2104b27878a0fca547c3c507dd28061e582aa93ef2a3c0c6405b80720aec02d429f80720eec14f41b3877a06cc500429f85760a7a4e8c9f713a10cc62388330964b094427fc4ff0add2c8e0b68aae964303f40184b1f87860fca58ec57904a52c6e26e82529633001c00a806e962f00340374b15800e00540394b1387160e641f9451587a61452588c1b5031928360178a0d076529660c78a5904d906b61cc81ac961f09bc4ef802e961b0e441f94b0b8a0a00c2293c55b0a4d2c261c3839107dd2c1e1cc8458960b03dc29c4b039552063a01bc03700b52c06554818c95ff0f2c02581ac95fb2a3c1d94afb91de23dc19987aa8b0b0a5c4eb44fb89f61612548ca91031d2be60f9818e8ba7174c0c644258102055a04ec09d03e2109227ec4fd0a752bde556812a95eb0f0c1f54af385ae09da578c42d03cd2bbe02081a48a7311d41184425817a14e40c74261884a028c1304aed87fa106a575c4830a612ba626f85e782e6179a54ac43515292b9e24184a095cb0ea44e54ae389da175a570c4c7065d2b7e0c189fe952f020454b4add81d2041256dc06702ee051a56cc03115af174c0c74ad593be09b2569c123092a0d1a568c083010a007a567c3690ba313ac2e8436b89ca0daa566c18513e52b2e2378210959313ac1c149fd83322a0a484c55b0ac9234e21d8202909b234c426884891a7213448483d911e91e8e3d189fd11a50cc60798330958f034c0a04ac582e20942561c11702c929a608b824693bb0dcc53489dd003d1186209809105ed03860708460948b06645224ac18472094c2b18570957f01042a3c3c50351150e1fe8199036e150c2a385490aea06f40a885ea957b06640db85430a8e15242ba81bd097e094a294c11714210a9615281230a52091a55dc1611452091a55cc48510412a9e0b584d700aa2a9a4f2c16b0a26148c4f24ab7817e032c00f4ab385fe0cb2515ca2b023a0792540c3a508b129d60b182109457052c51581e694c702e40b4812a94af12042504a4d90220d5447b4a2b886a0d1a4eec1130186050a4ecc1db13b922ae05481e4914f03cc1974821833227bc4108238914706644f7489f822e0512230c46104150a9615281210691003e00780d691030a8c440489989ae05ac1ea889380a614522cac52b0b29220626284c9069221ce0b082f48a4b149409648218ac6152a3f4c02100d51e4e27b857e8d2705ec54044ef830a13c451642c78d260b1c277817711461e4c55988a68f2722ac451882109de105c1ea899d14e203ba349c69309df13bc163879301322a2c451479390421e4c44987e910df016448e485783062a2a3c9c2c709de29744514529835206941e5852889df22ac277889311560b1c41083d9133a1d660ea80ee89df28ac3f482c71042228c0c185d713e6134c2768881114e0f545268a74858f13bc163869386de228a2ecc19912a90b1e27788210eb222ac2ec888102e61364349804f149e179c42b807d113212ec451817b058e0e0427688a707aa267416880ee858f22ac2ec88810eb205cc41084d90d26013c2f3807d1132293c42b84bb11460a6c12985770b1a13bc1a6836d058e224a349c8210eb213bc48e88a300ae29c444945d989de05e445184f113b113be41087590fd2014c27788ab0bb2229c271891d00e2298c45145d989de22ac41087590fd2014c0b58693082e21bc44081d709be276c48e85e70aee01c40aa807900fa148c1578aaf02522264451834d097613941c082cb02fe25fc3c9826d016e17621b5c36b070121be0e484ef115620843ac87e900a605ac42b807b14ae0254439850f0a9227bc0cb8a0b020e08a410a879310de036c27f44ef90421d643f48053113e220448e8071156e229c27788a3030a28b255bc8210eb2014c48e889f11020f54451899d09e2061416c8380956b05ec559c4ed13b12ac60bd836d15012abe129812d155b148c2bb4aab80fa0252172c37105c9227e3ac816b04a215dc2918513150e) (ReplayFast.packedGroup 6 0xf2c0d442c3858625c44b98313127525c61618971060e25ca4b8c2c312e625c4188809f12ea03f40fb89d0927307cc0fb893892d725140f8896a8a4f036c29384f496d705ac02a8a8896cb0d4c0984af586220512530c5770b260fec03e8a6100fa15dc2ba85130b82025460c804f079a0b82574ca9503d9145626b851494bf0164591433f86460cfc18f4a4981e611c410849e387ae2fa2460c17702891b1e26c810b06a62c8a310c07d15d115ae24689f08acb04645ca836313c605140a382d11865154e0b58a5e8a2f0da4566450b8c42187c00f42bd857a26721f5c3eb135d12761e182aa884f0e741c783f287d70e6c1c683ea883306240e343b982e205cc39543858a1602f211ac4d907aa306c5244153874e2bd205dc1db0906135421e8bdb0baa127405d8565046a06c42b58419029f2bf40c640bb887a120c26a81db17b6175424e849f069a117c2a98b6502a6053c128855b09ea2dac07080d901be15ac1fb84190772312c05d822903a61ee205dc79d118a1b1c4608c4d098e27ec55982fb1186109c1a983850a2e02ea626c3cd0841312e5668c27021a1e7a0a7c1db029d2f6e2ab856117b511362268443074504861ad837a823b048408e4c4981d205d40824c47881e1272622c48f182e0d22621c3651883060c1be4c3d874a0faa58ec123092a0912207cb1d0bbd0a16207828505ed305e13383a518792e961ab8ab302b60df2284c4c9098e142208ec11d003d27a60bb89e895932b242338ba494a3139460b449382462942247c48f09260e8a61fc40705e930f61e183a2987710742684c3989d2108261bc4e90b5130d627585a88b0f161c1504c33808630c6010806e985f0b44616c04300dd13ce01e804305e9067616b8070821b13b41bd403b8a8200ec0ce810d09e530ae2758a128b87101c2e185469853092c0eb4a0180962802613c17f06f93096004801700dd2e4e02b8b92906f20e440c843d106d308e54a81e6886710cc21784d0937f26fc11c442b885610a42684c2182d6014c096489382d6224a60fc0c301a2022260ec46508c60e8a60dc4c109392d661e28b5898330fec20d4c1786ce0dea2d4c46708f9142613e85a902c60bda14fc05b0a120a7a60ac1dd0415304e13e82969813075c0488413181212ea258c4e10961304613e8460981f11045ab4bc389d60dea156c3c305590a261448bc3181b0ebc2684c0b89d60e02604ca07038d301e0b98252980b0fec2f04c03819205121c8c3fb14910e1e1c3839107d92b060b58053026114661e083ec829f053c0a6851882a715cc2b7855b0ac2054c105456386ce2b322a5c44b16ad05460cc84df07fa152c0de815102aa2b022a5c54b0a92158c2b78239029a17aa600c17f1591292626f8a49049d0bae0aa82ea97e7057c0b1804c8e6f05bc39b4bc789b62f1a1bfc17f06fd294e2008a52972b122c5ca45258a4a1e122f1c91317e50b3e16785e297ff281c16e4bfd82be0d1a495c2b112552fee0d78954922706c44894bf982fa026a2f0c5eb0bc22fa2554c3a717390646554819093a7274c0c74b7f96fe09b25f1ca5913092f065f18bc097ef04245914bf582e217aa5f9c923035e25622a1c3d70a852fc6004801700e52fbe2888533031d167e34f86f50c8e1ba435b870508be0d442cf4bed874e0a6201bc1af006d2e8e50f8ba314212fae0ad816301352fa626f841a97cf2c0c48b4be584ca098c14a4be382e205b43be40b181620c7a5f0c48102160d4c19d4bdf815a07b25eec17f09920e0a28cc51916d515ae22f81db0b92157c2b58bdb96d6054e0a9823697b3015448e4bd781a605225eac05506a2248228cc5190ab12eb61ab8acc95072eb45414bd386ce12d25e8c32f0f452f3e0858b22945b05fc516473782e205a439b4b85970a0e0a5c3c2870059174e2e98030815702ac18c40ad815a2e1a5e6c96503e6267a5e5c51103292f2621681e8978f13744624bc5810a00b2453c8a70f452f0e1d6828880230044006800301d600b22aac5550ae10cbe5cd832e97831e740b487ee886f10b421b4bbf89ba137c4734bb981522ee45684bbd86aa0d4c4784bbb82da2ea4556812897730e7c0f44bb7807e00f40b24bb5878e06a25d9c1db01c12ec60998072975f000c0068072886f10dc18f4bad937e2b9a44ac3d507ae22525d5c55516c919660c582108caf196432b83a2810302042c98576975305b41294ba787260e6420a459f94aa12142cf4ba582b60cb25d1c11f03512e8601080d6973f0efc1f645ad878e2d1a2cfc59f0b592e761df83ee96c3103c5b0418186ca06025cdc26904ca0ca221bc18b04d210dc1d146158c2618541d1466b8cd219ac1d1432f87e20cba5ccc17f13fd2e5e02281a8972b0d8c51f4b9380aa1f2a5c8c18513fd0dae0c2836a971f1324267847c971b05641a34b8b86ce0c8a5c4c36506f5140e0af821089eb036c5b544578a0613d21d5c4cf042208ec0b2427588ae09d41d54b87815e05925c2c15b065d21060ad83828a4b2104425450d8b3e15c201bc50d006d04c6085852514ad04be097814d02612e0e1ea83d711952e06091824896ff277c019453f8a7e0eca2d5c45f01b616aa420c33310812df615d82ea9047208c1e9881a96f702a40f44b79814a035a5bbc37106ea01c25bacad5005d2dce020806e96e3140401742a5892a))) (q (q (ReplayFast.packedGroup 6 0x98e0b6816b0ebd09260c58189092a092212cc16d02d61802111cb670499087626684b483eb042c59241cf80f6147c610414d8352091a098c4cb096903a6085835114bd02f60a689be814724ac48b407f88ae00c2036c3cd14f9007627285d6803308540f440138b2615b414e82eb1471002e1328269017a002c34f82690026098c18d80cd06320e7c1c68a148017004c00c86fb00160dbc2e88c1a8017004c00e8263001609a418c831b0402035a00cc013003230cc30e833301450066009806d00320dbc60d406d8026174434f401380261a7a00cc62706661c3a009c01300fe2b7c00c800b06ca01b203fc07f17ca0d9c0098131009e0d3436b86dd043a0f4c0748c5882632f94098406d86d201b2098c3570da103a60b684df026101fe1b2807e817b0cac0ad8b9b098e098c1c186328027004c34f407f97ca1b32009cbe500260d943664013802602f41b382af00fd02f65f283650d9a0d5c56f82f10da208743678603053a0154132826704d224a4192892c8147098c13282930db101fe131826707d5004e0fa807f002618f4111401381461a7c074801d0026006400580bd06ca142a05ec5fd06ca05a41328b9b099e099c134832b02c60be40af84cb0696056c2638c190dda1b8c36f86ef0216135424089ff0bd21bac303867b00fa16aa051c36706e21ba203fc26503ea2e6c267826704d20cac0b182f902be132c1a58c19066202f4157807f014631341ca812506f21c3c09282af04ce09a41a581d90dea1c341fd8a110b3d028e33981f480ff09940fa8b9b04d20cac0ad84c7070602f40fa831504ca2e6c267826704d20cac0b182f902be132c1a580e9069a189c06c87050dea0a74085816904b201fc2d085a50b2214ac54b807d0d06073c306407f8216278419c84c1014609842ca859b00fe000218ac315072b0994134832b02be2e6c26585fd03b2191c1ca868f03b6091435b439582b6057c563431584ca09a4195815b13fd08761b4863883eb07d435f89ed0df5085e15a899683eb0c5432081f50dfe085c380816d09ba0d3437d89f306ca0d5c2bb85710dc21be4291856d0b96042c09685a70576295a10bc3670d3d07d618a8641017a0d3411586bf03ea1c041b386fa83eb0e7c1c6839b072a085c34681f50d3a087431180b9158a2ab451041f589b2099c13481db0d6227cc24985770ae21be429185cb090231740fa849e842f098c134844f063e02d45108aad13e502f62ab80bd042e316a18ac3690df5085e05e82170aba088e32383730dd1085e1b48be50c7102f611185db0daa157413685830a3618241998475069a0e7c00e80130032002c1b2836706ae142c37786e309aa042c05e8315019a247c34586bf087a25bc10b89bc8c13088c2ed86090abb157435382b50da91826420810b0666189c23a834d04ca09a437483710e26135436a826d0b06146c05e8315019a1a3c21e89a3064a263a05ec481073e0e3450d89190876116424f81ef0bba02f42b6809f0675176e2ab869f0bb60d9c38045db84c6099c24b83650dc2176c3048adf07d5176e5ec83650dc1088e2ab82670d3e088c37f84eb06ca0d9c1ab86e10e021be42ed86f1053a291c48d86fd00aa2b7c30445db97d217a4178867d0c122a9c37e42238d3e155c00e80130032002c2ae86a70daa0ad41b2836706ae1bb437786e3044610ec18a844f0d16246405c850b045a1afc10e85db0d35246613282691231088e1ab836706ca049400e8263001609a418f891f0d7e08b411180d6923f049462a4919927a0c944a046d584c6099413486d49083098c13282690e0a0d74374855d0d4e0ad436ac981064a25ea353c26504d22464192891e8d472bdc603461d97ca187234fc26304ca18ce14986d48abb0994133826913120c944c945578aae3064132826906562e6c0ad84c707061c3a2abc6731736116c1328269066203a4195815b01b217f410585570ade15740b18267099e0be40af84cb0696189c38286f50d3e191c0b4810b0c661094341469f873e00741338373158e1ba40f4829d12c518f61b283690c7919ce5cd84c704ca09a4420832a8c672c6c62545fd84ca09a4195815b1736131c198869f13fe17a413d836506ce1a8c2fe86330d361a9c52d8aa7189619ca510c26704d2288462e86b109261be262ec16d021604aa2edc34d12ee176c2ef855b0af203844f98c5b8df60da432049778902136424f496f84ca09a44bb832512dd31664f686be98af014c5914c55869a098c134863d0dc61bbc18f816d021627cc05a8af68b17045c12042a18002162c1504a15942a30ac22c467b87fa0fec33d8be90dbd2b5656a803098a70dcc16e4c5186ca309a178c26504ce0bc2531c0db0a3e298a627c3d515cd313638784db0e19306e1cf838d04c609a418d8c1b0631312e0e486be98670074131800b04d20c6c18c844f01ad306e06984588d7f2f9435f40e984ca09a4074832a9833119c5cd437f89ca0dfa5f4c41304ca099c04882f897b7057c0ad8144972726940d8895685e3101c1784ac382ea2b0a5b2c3a507dd250e4a181f7135112b625684a909a12c1e1df83c109a10cfe25384a906450b3619f82cd064529be02c8b6492db04fc537438987122c1a076c0ed12d927460d481a5079209124b8c087187d25b6233832c85870b04161896c92772e4c3a043cb8096) (ReplayFast.packedGroup 6 0xe740c489570b761ab41048959036e0fb421385e5045908260dd81570076005c0c4800907aa244c35c806b059e25c20f0c2330076055c0dd81e1012218dc321863509020664522811102a215a42b385610c9215b42a7856f067a16ec0cd829b12e218fa0f0c1bb02ae00ec119809103c21b0c35984d903322a0c0da8bf683c306ec0ab803b04660244240810b03c21aa40cc89fd0ad2159c2b085230ada153c2ea8c21067a0d2c300829b0d9225c4103c5bb0d8107860858157007613640b68b23036a29ea0ddc2070316062412184c50482045c124815703760d342eb81cf839e19120ddc18b0312090408b81e1009e081c0dd8157048611fc124820903aa128a104c4d90942177c2bc824e83c30784103c03b0376055c26c818b031209040ac8243098a11fc08b8249002e0024035819b122615c42e584a1069a0e0432284a1039f0d4c38141bb831606241208107022e0e541248157007608cc048801700121b0c34c863706a606ec300806b04b2014c0e78207122906ee119818b0312090408b863702ae09243618353072a1a64121847f03c20da40ab803b046606240dd895907aa075436441bb846602440ab803b031606ec0ea86c909ae0f542508969041217521b4c18b0312090408b8bf10466056412184c505b20e0436241e180760e3c1ce81891686178a0abc1570c2200ec1c7839d03121c4456f818307da2dbc51b8bf10bc5055e0ab86a50426024401d818906d21af40cc81570d4a086c0c5894f07420e3c22c869503e6256a0abc091007608cc0c486cb06d21af40cc818b129e05cc03d85f1040e076c0f0824d0aee055c08784fd031d0da611986cb02e6024403d80930076062c00b8189001209041ca8117020e1a94035864b00a62454103823789fe09320cdc4d9180e27cc2f9403b84661954336819b0c5a27cc2b885cb0ade15842bb816d09b20e840c5838f073a0e5c0c482370c9e00ec329824904861984265847f098a0d4c1bc8a05087611f4335423781220e840c5838f073a0e5c0c48213044a089c32886130cd2036c22f83330cbe195c609865d0802109457581070482194a0cdc2330cda195426c850b0ca6146c127856f0ac200ec327866302f6034c1b481448077120c2f7818b0a3e02440c5818903b6253c11b819b031a00ec299451b8a16194c083848309b2062c127856f0ac208dc11c851b0c9e076c28fc6511492086c10c865f0cd20ccc309451b8122084c11386510cd2117c0dd85308a17062c0c4858a841308242984503831604bc18a80b511a5130e0ba8c0288bb117429843eb89da2e221cac18b0312090c12084cb0a0508ce0e8809103160e3c1ce8189042a0fac11981d30d420e542c5869707da19441ea819912b10e56119821503a60e3c00b839d031200241f6806b0bc61942119c3eb012208a410f822b0a360ff426b83950bf20b1c30c807b08be05bc28586890906147c26185c90a9e157c4f7823309e9147e04883fd00f605bc28586891042193a1cac3eb0452087c115838f0742116428d841703160e740c483950b16147c05d843d07da194c1ea89a88a3f02440c581890d76076c4a781990cd10e560c5801b0012035c49c83948a37147c0e9851b0c1d147e0e986908a37024403d818b0312074c314871502de02ec35c82490b1609043838649020e0d4c53143eb842a1844352822907d6074c38b43eb8c5605bc1158719012201ec28d86bd07d619b228dc4db01220ff4285c18b0312090c120847f020e16aa1f5c62b04561c64048819913de15342ad84f503b6087c34a422d8c6a014c2ff409187d608b404886f3039a1c2c0e481cb0d8a182c331817307f618840da85e0897b136460344a38946192438b86c70e0d128e26f84a30c962f3c38444a387aa18b43638660883305cc2f543eb845a0fac0c484190992071c0ae8b6e88332e241f5c22d07d6073420c445782e6301220cc1cb01220e741c783ef184a062451b8a5113da115c20c85e3126217d402a862c88af183c37b86c90cce1c5c03e8a9c88330f5c1e9866c87d708b40e5822d184a07341c7839d03120fbc2f1865a8123024420984188663109c2f1422d802e002422b84a300d62fc4340822d0cee115c317816d07d60f341c7839d0662297434383ed14f62b8c1ac867e88af115c1f5838f073a128c03384a583aa0fba251c64d0312127a22bc3eb0c9a08b40eb85f708ae0f9c33c8c2500ae247224fcbfb1239115e11681d707d6109c5588680889f075403543eb8c9a0e7c0d8899c873f06244aa439b83160e364d381f312cd0de61a98976845b193410a867104561a1411686750316062410f866f03b602ec4a7868706f206bc273867f122a09540e88017001215940354379845a19d41158229042a1a1430b867103b6276448484f48697135c627422d843e062c0c4858b0c5e0e841c7866f143e0904343815902c20d2c1c6839508b20de411680b90c2d0e560c5896a86f3062c0c4858b143e09040ac8161071a1a1c1a58378871b00241148b7886f30e841c78945045611621a5c66f0316006c004843d0d0a08b406b893886730d9418e424982460922198c18314e50c5625284bd09450be622584cb16ad0bc6122824107922d1a00cc1170b16091c21a801885d7002c2748a2484d323943fa835311b1099e23283b084cb24744cd8127127d)) (q (ReplayFast.packedGroup 6 0x23241ec88e8851b00a4146432584de277c01841ab802a06aa007c003001d0976192825d09f6098212ec32504b910960e687dc88030e641c583ee87ff141459043f180062c5a036c06d08410eb6272848d04710e8e20f8c3a873f0f7c1f2810e87370f841f48206872f048c24a8b31048a0f2c0a58492872b223c1a7889c8707135c1e98aec86db0634299853b0a6a1444282834b89ee0654102834a86d313ac517436387a617821adc15d07050d2e1da8b05006100ae0908104805300ac014433d86a62b0219ac05513c90cc602985e685ab0fec1eb85e0859f253c0d88968854705e42738119138a0d8c51142a1811e007a0afc17502be050402e806302410a7e1b08119098509660218023059601bc1d383c30949093e01f8bb080270d3c1fd80128493135c1e98a5684870d5c1c0815b156508e61d68c0c8017002c226423780163112119c00b091d0476005811c845b002c60f420980162a92103c00b18390046005801083c3002c5b041cf801610e20ddc00b15a1066e0058ab68333002c4ee41578016280a0a9c00b144d05460058a1c80eb002c03a40eb801603aa090c00b138d044600583f0803f002c00f410f80160e8a06fc34f07f60f4c26b84810026177424d40dd955e0b1a01dc38b0075036e06f8c14817b13ac5c440898592054a043c463181d01ae00581b90122022201dc393086d005e0c58bb88013005c0048662802f062404885d9002d006e0888ab8801300ec1b78008802f00240c581890076287c1b786b48013066c01d800914ba021c1c7839d031218b45f880dc8013005c04881b90012087c0eb40178316062401d8a1f010e18d40cd8091003618c405e818b031205444a74009810e17cc0c581890076287c31a8091002e0024316806b0332043a05ec1990c59006e00d800906fe035a043c0db0316062401d8a1f012206e400b8009017a04842fa85ff00d6178c0cc81d712220f9c0434121817a036c0cd81210caa05b40c581890076287c329810914ba196c048838f073a07541f78667039e137c2f586610aee12141a8856d067a2c8c52a829f14cd04860cd803b14ba2fc40c4838f073a037625285e2817b092c0e880db0316062401d8a1f0122005c00485f50bfe01ac05e40db81220e841c78017073a0e5c004809300f605ac06d824b01ba04240358121042a087c11582290ca2193c335861503b6149a090c0bd0121037606d80930316062401d8a1f0036005c004806b0ca6014c48a821f0452035c34481f11219036e049819b0316062401d8a1f002e00240ab812100d6036c32985e307ce1aac1b38bd481b704840dd819b040e042c048816b00f600ec11b818b01b61944524865f01ba078206dc0db03c30dfc309412182ae06ec049803b0336139400b8009024201ac104822d03c2194433080db06b608ca104c03b09ca062c0c48a1f0d66122c1ad81cf096a1074268838108f205fc22a823083c306ec084809102d60782103c093002e0024035822c824306ec0b580930336062c00b8009149201ac090820700761394104822d0cc2197c1ad80dd0467284c309422d82d6024403d818900a6244c55e4209807613940c58189143e1acc357835b01ba284c30d4121807613940c58189143e042409086b2840f02440f0c07b046d073e2728a8c82af024404981568377024c0c581890076287c3548091002e00240358655017b066405e419b8cc60e7c0488017001206640d781b1033601ac48e419b83aa062c0c4803b143e18d4048818b031200ec50f86b907fa074452586a882af06e40eb415183e224da087c03b0312178c48883e700ae18ea05ec18b0312253c48880530c0208542fd81db043e17e2043c0590c0900ee048818b031208cc01d81570376021c05e81e102a2081c0e786c50d6a0cd40cd8199090615bc4a785490ac216ec4fe82390bda18fc0aa80a1021e0a8c0de895307fe0a82103c233007605440048017017a01ac0f081570122062410381991222082431b80530c0108260488199033615bc2a485610b7629144fe864316be18fa103c03b017a054411981bb02ae024435485ff045a1364527415183c2310c0dd803b01221ad40cc81d502a1078605e803b03122fc4198415182ae00ec1c7839d03120fb44ac83d50e1502f60488189007617640a881e103760e3c1ce80bd040e0fb205ec03b012208cc0dd86a902ae13640c485e3009e02f20a8c157046606ec35484d9007602440c481b512260f6435580bd80ce293c2ff40878376055c01d8087017a05441ea83d90d721aac103cab10d6905460a881e1884e26720a8c1bb017a021c4cd836d0d6902f601d809103121762043c1bb02ae00ec1198091002e062400480870c6e18d40cc848302a2192405e844f122502f624184d915ce02f453e408783c206ec0ab803b046602440c482090d52066408489fd12ae15a42b385610a46153c2ea8c21069618043648087040d08260ab803b012227cc2b785710a9215842a289fd041206c401d809102ae27cc2b785490ae215142b089fd0412172c2bb85230376062c00b8009062a10ec124824300d608b428189b50d1109260ab8315087606ec01d839b035e140c34442438076062c1c7839d031207541f685e312d22fc40f982af05aa2f8a043c03b03120024043897113820b3c198420983c206ec01d8091071e) (ReplayFast.packedGroup 6 0x47e4a5820f0012282c0f18161023e009c00f866b05020d0209bc0ef0c6e04dc0108b1916e604fc10b8b0900120a641d38075096a139c22781d6826f18dc077813702f21a1427d811506ea051209bc1d70c6e04dc077852916b22c6434383a700462e74227468781de1a161ba8322826f18dc58c840101de07a40f58aa3157e2a3c0df83a7041a04dc191468396722dec0738ac28c6f18dc07784e70d0604c45838bed07dd18de0eb80ef06ea26dc31b468386ea03ba340c81106a2240a334c0ad03c90ca65de866884ff09fc194467f9366071a33ec11117e60cb233dc93f01fa129456c404d822a013233bc67703cd19e633a82c68cef083c583467588ee267a339c4e500ea2f4a338c231139a1e8a337c2a105ed10c61d784308cdb0c6405583048cd700442dd46478272191a334c8f906a22412333c1e5086a091a055c0ab06450ad64c182b513290afe15f853483db0b1c42a87e71142223c0f687548cc30d94191465f89d6159a329c3fb10c504ee4da8653056a04ec0f989628543022c150465d831a2f2c299421d894a2ce45e6408597d605f404d80850209085e264821c8263131c098413b842e249209ac13b026a059232dc4771521195e3c78853111617bc43a465580ea12d2329c96103e6261a295c8ab137a10d4534423f82ca08fc31144cd81d608420c8c19112fd0afe266852a85730ae415f897c8793131c1e44395872a2292328c9bd03d2038c082451587f61452327c31f0296252a1e4c4cb099e14d2024c3c3009108f611c810e83570f2411e81ab15d11926324864e8a0300c428081948c9f1d0c02a87d488731dbc0298802877b0ef41dd8952808b011421c464d976e1fa2325c91d0beb1d84281c5031275100e004840281e303c42fa42b392fe2644159899c8beb023c5c3453784fe14dc29a44fd89fa129c11c85f48c93015c02c873c8c8f030c0998029003d190e50783b28c831114228810e8c7f12bc077463d86260a6231cc0ad03d118de5f68635951e2e740e34633882629b22c8c59105bd029604b8099014918c61ea84d7067915a606a85688c5f025c2bd462b808218a60e08bb48c4f0c5c14c4623815a07aa30ec4a3029602a418e461383e225821c5c3990715023604684b48c1f25940f8893e8bdb17b4309860e8c3726740da891c8c3307ec01d46178956129c2ae4615940212ea309c2bf1255184602c81b686830c8c1a0831e8c1317f4077452b8a5601d2202c4050761002e304800a87db0e9458384a707d90d061a0830488572e9c215460f924e0ae44d5460d93ee0ed2305c08702ae176a058c0a9016118261e483c70a3d181e25785608bf711ec2fd4605898229f2301c4e1096907b626d8b6a835b08ec0d681ec88fb132c262847c8c03280458e8afe8bb713842ed438b87160fb22ffcc1705b917f61d284ab160e0fba2fdc479160e002a0d1c189034507d60b681f48bdf05c42f745f9912a208a224c3c3089109261a7824882bf00240af403b873200ea2fbc42d16a91136273844c873f00241cf45f587c60f74004810e8be705ac35145f18da62f42166c3c3059917be1fe85e08bdb26c449782b51359179600481ba825f2ab409745df89b2311a05dc86d10b221ac42a80bb10b50446088832c82a70f8c271815300ea2a6a29ac53509a11776103854a8bb7081c2b384a709a1018e02e8063003d12ce043844b0a96132c23281530965176626684b688930e9c16483f304ee122c002849c8583267448e82c112fd100e2108403080a002a0cdc46b07610216041808503350bae595844905d517561648b1e8ba31084293c4050a4d060e0c1809a8b9f245c0d789508b87255c0d789208b7703ac00f8165015e08420ccc06702ee2fac51e809b16d206622d5c297114d169e2e18547001a0a42295c46d0a55169649981af12bd14fe29f81948b4306c44aa459f898e2ca22cdc27115f51656140801e8b23275c18982e0834f0f240d3402d83120404052802502ca00b4023801e851313a423e8c3709960a222c5ca490f4512ce27184b285eb0f741f180750ab9058e0b182f4849f0084127419981060662242c3d5090915a6062801e8acf081c23e446989c611a42684495892a2e022b0c3a507120fb2039cbb700e5157e2158a808a4f100c29340f5801a03d2234c239051e11a40a9455d88d613422abc4f10b99153658a8ba08a6f0f04248810e8a6b2a6c236810e8a5709fc1d8446f8a0200c2171c37105c511ae237846b021d047608e83488823008c5a6440d83720244208840d0a4f002c5c7451f88f211ec268451b84e203ba07ac01501e9142e54a89bc890f0fcc243810e8a07016402b8738834b010417881a485630ac44bf44ff89c212ca09ec16102ba051209bc13d026e0592155c26f08ee0aac2bf44a5894a267a158c99b05622642090c121158513f6255842a89f7008c16b806e89ef2edc03744c38152007a1a1c099012e0592059c16102c602ca0d1c1e30346007a119c23306850cae088832a894b07dc49f44a3952a07a21c2c2330691016e1c2805a8237047c08d801e855713dc1db404980920aaa24dc37d06f6056c570449396d22eba247c0e702c90d7617f835d15a5121608584d706a6295c29b85ce889f01ac0e3444d891a12d221cc04702c910de0bc81170281109e2138835105e0f4c41c44279706)))) (q (q (q (ReplayFast.packedGroup 6 0x4ee12781d5019e100407780c100560744118867b039628f45f5863710ae151c5058b39042204c4189835f05321274463813b111104d6004801e819f093c06081d1005608c41028696818319ec1278beb147a030406781cb03f61d641d58009018a03540dd8183026a0c4c14c83d1893e20ca09ac1cb03f61d641d58131093e031400480d50376060c5f5813500560c341968524819f093c30d824f0cf6002406280d50376060c0678313026b0a6441940cf818a002406a81bb030612e44cd8675089d03060bb81470182033c09a424f8476002433d802100561534127805d005607441e8834287db0ca44cd42d58cea0b521e8c0eb04610e6e0048b5708fa0e6c27f43cf83aa03bc1d0c61b10390e463348639022e12440be8246868b0a64444419184e21a640c8432782ee0c9a11dc1ef04750c9e51e814086071b1c42342d58ff222ec46e86c711d50a3645c87f711b61b1c474403b8c7200ec1c9828c858708340238164854f0c9c1d7842f08e50a9640c8853111621c443a8543110904d62f281348477024c4e9414d8cd22dec21a8399029908865248acb052105f65a381a5073218e2042cbc50109057e2d0899c80eb002403a8602820b127c13284a50f85011e023823b165a188a04ec42d015d021632c85ba807708ec334402b810a00ec080809702fa00ac1278164805700ac07b8093055e2dfc4bf403b82fa00ac07b822500760272073c3ab166d0396213899c81c726bc46340d9961e245a066cb0f12a1021600480848197152c26384cb166a2a7a056c45504061864191403b820a039c01d8650806705840194073899613141f64033815a17da015c02b019205f40af810480570024015803304e2032c080808502fa01ca05fc8450b4620ea044c69d111d00ce044802b062600240428af3019602fc0dd80cd020205f407280e300e612e4620817d0432072c06c803304d22e4c41940e580560224066822f0cf1038e0448bcc813b24fc04e896480670a94515402b81ca05f400480230056010408280e3148227e4247808901ee024c112822112962b5c01942218cce1942105c3a7151d06b61ec861081cb29045fc40d982ca02b40d64089845e08940728089062e0ea40be84590742290406c40e582fa2a2c0448317148205f436980d9813605f4572802300be00aa044c311062e27e44608311184e036418b817d13f209cc138830b03aa039418183450112082c11080090056010c02582a70bc6213441f882b07222122105c3a90d2903961888c2701b209c40ea832901de21344d240d9862e05f44fc810501c60394139827106220c2c2258455088a272454580d9146a002403140d9845229040be89f9091e041407185f701b22b741d481d50d1e0b54161888f11ea22fc47b883b115e1b9440186e70d0213745d483d108be00ac2b980350ab6036c34f820a85870b0c16387e7113a21f41e7881c8587198c16186808cc7241c46288491202203c1e7cbc701d10b0e52089f9091e0f5c1e7884b105621143318665104a1f545e38ba9021600ac22f8573164600d42ad82c301b61a7e0ef852e8d0325340f8897885ab075416a8bc70c8b1a0447b42d582fa29044fc848f15ba0b5444788bf115e200c4778ba90ae6156c5d98a1111650b560ea82d5118a212440780e912010b560be82d50fde19143ea802b07ae0e4440589eb03c213ca16ac17d06a20b5438189eb03c213cc015469d8fce0d4444e42d586a2230c47e884502da0b5234ac22f08b10ee61dc869502de1d7a2aac55504991a6e2f1865c8d33290c1e585e28d2f186c32e469587721e72348c1b112a10c0600a83010221066e1f183dd03360bd2058c0b109451a3e58484730bf91a3649981f7121d1a2e583823c8c330c7c1af861901620c12344cb670ef11a1e4a3809d12e518d64db86348927230c1a788be86530ca44018813069e2032236c7730ede0d3c3ba444f949a242a12ec967134209744c640b3838e02cc227412788da049c0f8891488db07c44b343c789260fc20d6c047035909fe236827e83870f1c0e144c38316130a17ac4e305e908de1d282368b37166c3d144b3801212ca0d5c62903551a1653b811e8cfb085c5cf467397de064a335ca5912fd19265bd8bcc8c7b18cc0eb4637800a2d0231ac04d003f0344061801e82332d3c5d04113828a044c08c83048c2b0f145144341966e127a08fc11f044a03bc528834100e219ec07780090c2a04c414c83a7004a0c341f78a8f0786127c33e85248c2b18f433d45a386a21f521d5c3c5174629fa1a0c67b01a6047a0d5c1ab09a107b630a8632826f19fc0eb411f826e08a409b811f03ae0a641d38025173a2a3c05f844e826f047c58480ef001204dc2738299074e0c4c32a4137826e047c11880ef03ae0a641d38025062618d459e813114e9047e08f8a4104520a641d3863503ad079e1e28a7f172e18e45d1411f81de047c2b184a5023e04dc1e681c903d902be0f481e7015e282a08fc11f074e2a3c09b8071161203bc0048673094a0c8624f881c83c7014c40d411f81de2e2c08f41c580ae1cd208fc11f026e01c4447864917cd047e09b823101de2e2c4a5820f041a10040778187023e0f140e284ad0642168c246823b157605920e2c1c30756188a0e1c1c5172d047e191894b041e01c420080ef095a047c31181c303ad) (ReplayFast.packedGroup 6 0x7ec0e784b5057e12340e68a7f093e14920a9c297083a138c27e867a820b052408240f585220a5a066c41d03aa0f9c038837516320f8c1ee84e30012177407a8af302a60c8c19f831b0c2e1154066829f0321054e07a8af307ba075400483e30bba0f9c03881d306ea0fc42718021003e034c06482c9185e0e4c5ca835f0462185c33640f5853207541f3807106ea008c12c84f702a603d412ec0c9069d054e1ba800902a609fc1868bda81eb0f9c0ea802304b213dc208804100e22a8c1ee800907c617741b7837509c603d41648bdb0c2e0e4c12e8b39060b2f3406e425983aa0f9c0388259172a0f7400483e30bba0dd458c84e302b604e40ba82c907262864182831d0c2e11540c8414382c205740a142c9801219041f382c886bf04e40698bb701e608c21adc5b3087d0d2e2be85830afe1444283834a869f05d44fc8144849b05cc12685770a26025403e88ff11da0d3c47e4347822e14ac120432f833e075a18ac26500250c060f9865a82330f0c08c424f849e310208dc11b14150be6263820f09450b7e5db8041041a14aa164c2a5096a0fca152c3c1090d09d61d28519173e147c2b04119874e0b241f740a7814e046212ec2d71689093e16980ee849307342a3424389c6108211dc3b90129088619783010b29044e089831a842f2c640f54199891a12da09ac011046104560a38115026906460e982308307133c10b85fd01c503c641888270e82115c41a40498482125402440e181e2007a041c183032102062048b9e8027004c3bb822900261ddc3ea817f06fe1f6c01587330f9205cc04087d9044a1f0c128843d0ae2172c5b789ff0f9a1f5c04183d3069a0c52041c013184e1dda040c22100271f544f687c901021f44009843b06661f64275817101c21f042258b890fb61f3412885710aea172c2e083830fae04341a6835712ee1f4a009c08300261cca041cc43139e020a009c01302de0664276810d13da1084528834d06ae1f241e687db14f61f4a0ccc0e10f821f5c0cc87d909d611f45c4822b0f9a1f242f783cd07a61f6c1b384b08333020419987d081c302043e8833314a202043e887d9044e1f0c10d87c5039207343e487d717ea15cc2ad8bb30f8e03840ec85710b9613ac3ed8b1d0fa62e2412487cc810302043ec846709d60dec5a88ac8810302043eb84ed033102064f680810f9106663e585e90e6605bc00981910f9e27b43e484dd04a615dc2c980810fae066413c8a53039a1f020ccc2970f95020600987cb03221f3c0cc80810f99064613e850906b60bda040c17107f6064404087db10ae1cca0ccc9ed0f922fd40b884db0f962e2462183650a121ccc53087ce83230fec1b140138322004a040c07d02de08ea009c0810fae1ddc3ea81990f9e13241fb8b890bd21f34399816f00fa004c3ed85630f9208ee5fa80df8bc215dc289859316fa0252009c7770faa06643e784c917121f3406f80810fae136c1fb83d3083617142e380130af21f4c5fa823a8103037c3ea81990f9e13240ea84090e661f045c48a51021a27b43e687db06ae1f2426a87d30102301a06fc62d0fb2149c3ec822f0fae1f643bb87d5139e1ccc0cc87cf02de2e3c21d84cf09920fdc5c4854b0f9a1f6c1e980df0bc21f4c11dcbad0f9108861178776833313240cc85e90e6506662038413012630a40cc418384fa060a0ccc9ed0f9106465ee87d4830713242678b84829b0f0c5b2413b805617a429240ed917e05c43d540e589b21282071c4c90bb103661ab82ff04860e042658b8c81ab13441078c22819f1dac02987f8819b10cc29a8304811b023410140c588aa2cda04dc7f70e721fcc22b87ea802f09cc013400f802e00240cc867b018a089c10d80170136072c1cd802b0c6e151c15781d501260e2c5bd80a7147a003c06689d3006e26d2007c1d5070e00ac05e8a77001e0024189830d059200941d3838501ae19f407689f5051609a412e40a7805618ba04dc0170cf6026c6218a770396029c189822105bd029e621822105c1026e0678017818a086c11381d10cf6075400b83cd014e28f40e5875908022c245bd80a514220a6404d40a78cf6031400b81d5014e04fc07782f90c05026e10e809a814b0c4c1d38074813700ac0ea8656802f072c00b80c501360a644e780d4813719ec052813300ba013c0bb81cb002e031410d822703a2075404b814d05e20a645e682a4802f02940bb80c50436089c33d8025159e036404d8017179a0e8206cc67b018a02945678227061a05dc10d813f0972072c04b839108fa270c065c99b179a0e52052c0c50cf6029414c80cb03aa0392053c02b044e1532052c0c50cf600ac11389cf061a009418980d7167a11f405384b1068e0ca4052838d079d0296062867b0056089c01280a501ad035611080e2818b020c004819903a200ac11d867b039604ec06280830c6e151c53b802b0462081404980d5019a036432e40d59886035206cc1af01b103160e8808314ee00ac33d80830276072c0628231040a310c06a82df07961a6a06ac02b061a19c2062c1ef0322002406a80c50376060c13a859104430f2c2f188328277020c067c0670cf600ac04980970af603060f789d28107093c33d802b03aa03045f58a3d03a2072c11880cf01de100409d817713d22da41b7809b0106151c5518b39044216aa108c3a70b09)) (q (ReplayFast.packedGroup 6 0xc2148009074a12bc225836f151e2a8c00383af182e004400f8149136e013418b80f301460a041648832814714940518afa81e705240048634803f11541b7844b095e10a400483af182e004400f8299062e09cc07980dd08e20a041048179046103ce0048429075e305c25783a506de000c5478aa3003e0a6418b8009074a043c25580f30c1d007e57982b1118d0046257825c800f1154001814d08520e940018a8f095e001c01580c9045204f415a400780060e942258b09151e2a8c26784ab095e0dbc008801f000e00840118625052a183c444401f80060e94547844b095e2c24008801f02f207440d884f717b60c5c158401f88960dbc2d58230802310a40048149136e013418780d1003e0cac0088472812306e4048815685b3111c22981e084d302a40d440b18aba081c118407783aa02c413488e50ece1fd445b8833118e014c26c85e700ee01f44e088cc82ab23943b387f5116e20cc26c833102aa315a07ac0f505b213a423c8b07074a002422081510bb50b660ea800901ea0e94274844302a211e458383f305b20dec1758299079a074c11783b90a3e11fc21d88b70bbe2392175c3a505ae112c1f940f589d2075400482eb05ae2bcc27d82fd0b520fc429384f301e90bae20e84e903aa0bac17782d90436142c19142ef9632089c10d84a285d711f40ea83a308c611941cf80710532089c56782a1979a222211ec3a509560f8411e40d981b2131c26282a085ab015c009425984b20462165c5f9103e22441ec88a8851f0a3c17785988593186c59d849e857f021c17542b987b6063215ac00903ae055c59f42ad817224fa150cab305fe2ff214fc74d11161f8c438855310a50a2e41a80530fed0a1e0578a1e81bf05cc1fd807d01be1062045c08b003d06c60e882150452087c14384e703621eb4392828b039205e42b287890f520dd45508183094614a400d8796851708a40d88725050e1dec038829e83630854115821f050e06c41458071100e1dc414fc05312390a2e47d8771050e139c0e481790aca219c47983751542060c2518529003622d20d8c1b10ac623d20d8c1b102de05a43b7836f0e7506c62b184db042a087c14384e70ede09540e48865036215941ba88f103062a842518529003622ca0d8c76f00f60ff4401843911262a1c28781b114610a1e2b1883a844705ac0b6879b00561d72104c20915e904be1658c2c825b009459e40e5924a06d44d4409f824a02e4097822280b70d4c240810b02da15dc2b885230ada172c62e812d14720cec0728a05013e0f5402d421d8f521eb43bd87250c621ec2051c5c3043a028a01cc039077614ba13fc25f007213e212cc0030199026e04d87370d1109063488984847f0a84179421d85720ad20f2ca01163a281a0e7c3710ad506be5ae83d509ae16fa08dc0090235031e06386828353133c17c403382b200ca073c1d501cd066e0f7864e805b040c01641918042191a0b1c1ef043903ce1cc867681e310d411f40cf86ae302a055c4db09ae23aa04dc16902d605b4390404b94ca0d945b7817f02f605644f680e7079a2cdc5f6837b098a012c5af834901e2026c168837b098e2f0c5d2891d019e014c39183330ec5012e1b28b3706f613142698bed13da2dbc0bd83a701ce03cc5e183a5071605640c483cd064602ac18c866d13760bec24d82dd00960ab41438569048a07a4102865d02c606443fc87fb087a267a0c8c1910ed21db424287648323014c16a41638e9a1f8c446833d110d03ce5ac8bfe81cf003c0e583c5074a2cdc22584ab094e2a3c52e802b0312039c0d4842d03fa005432081e9047216aa06ac3bf082903361d385d4816323941aa87f4815b0abc046c1ef0cd502260f78049882e2d2a001c00907ce138c1ee83e3032202b44eb8277000e107400184af09520d9c2ee8535009208943d1404987c60f7427180090aba128c4a5888880070f9c0c883e3015a09dc00281cd0a8e074c20e8007000603341ee8009011a012404482f5033609fc079828a81130f9c1f18277000a151c024841d00060f74271800901120a2c0d782070462284c1e8408987ce0f8c4eb83dd00120f241d184a70209012620e83e707c609dc00384e30162128c0448241009221ca044c41d07c60f7400485dd07ce0f8c13b800703ca000c4eb84e3046203dc50980890012290423482f68113129c24581491296022434340b187ce0f8c13b800707ba138c00482f50aba09fc2248162811b0f9c0c883e3015a09dc00389d709c61154109808c815b10740e780b1095212bc0c880cd07c60f7427183e703aa002406a8535015903561ba81fb04b102c60e78375095212bc0c880cd07c60f7427183e703aa00240e6841d0aba02c406a82598bea26d45f340b181622e8a0e7c191019a10740e981cf04b20f9c0ea864a84b30f8c1ee84e3059205244dc80c304b209fe1c9800908d62b2c2dc81ea84b303242598230839f03345eb80cd032207bc1f381d50bea2f9a0d7c3e307ba138c1d882c883230a640a9c41d03220f741f383e30012054c2ee8313021a0c3418b80cd09c6074c0e68297039e16e4569853708d60ebc21882310b4e14a407b825912ba24bc0d785d284b3191405f84770b49073e1ee83e3021a138c53f82c90726127c10e881c8323054c189810d07ba00241f185dd061a0c5c06684e3044a) (ReplayFast.packedGroup 6 0x52424f8012800b001403a815301960e9c1f98b2703a6107c20e810f01020f0403480f50436089c28f861d12960c82034c297160e105c07680a3063a01a410c82a680d32c1c118847100d103b60f78b4a800b0e9c4e58005093e20ba002c3a704ee00141248075874e04dc03a89d71396056a03ac0ed01de2c241d38185062e04dc03a4185826e0e9c58480ef01da01d40088067033a099203ac075023d04de1d38b9d161203bc076820b095a06140798467036204dc14b4185939629441e8415b8292056a076c75910ae04641d38b9d13ea072c0e8802b079a003c00880ed00cd032e18980ca82ef05cc0b7879e82eb05b40b9873482cf119420241658202040c0b2415b84ca019a01cc25f0071055e26c840f12ed00de48e803712a9001e077801106ea001c5ab811e82a314b42a781bc821b0e741c783ee8133129c04c40cb853209c40048299074e0334586830d046603bc08683ed05320c3418b80d30186002414c83a701de03345868233021a0a941d181a9019504f602a82d48277019c0e280128263098c3f7412f88aa1d62096c17f15b9048610e878281b30d5c06c411b82920ca42e14115849a124a076c0ed11ea22fc53386530bc1044e0778387071617fa040c29717da0a64040810d02230c4c087c3110cf502064f6810f03ae04440408a651551044608789ed03ae044428d84e5095e0dea088c10f00121a14275865f186a11f411c83c50cfd043e0ea8857049e0a62079c63f023d03c6011812e81c7267406ac4991335034627485d0818f0ffc29d40af8aa2172204cc4ab09a1025e0bc889e809b01c42fa8417012e24941558477122e0edc2db853d009a2be449f8915025a08bc04c40a396262a0204bc0710bea105c04b80998132081429f4099876608c42da80f71615025e20b8475076e16d42828581164224fc18b826f122d024624f80e70c35001e54f80070261018e0bb8aa10012018c08a814880db125c20b80ef0f060f54033806d0e4a01c4042c053124501b63c183d500ce088c3cd806d14fa1304525406d869a31043d54069821a2bea033c80300da1fb403384dd00d21dec015873b02e6094c2b885cb06fe089440487e5087a309c1a6835712ee2002034c06700d20ccc3ff406980d21fc2036c9ed100501a64018a51101201a40094067900e200c03387f10c76043403682bf07ba0f8c20e8207095901b6009806d1011019e4018a51100e200c404806718021dec4f687ed02e202145e14067900a019c404406d80d21ffc0ea89ff021a13b439d8167030a0d341ab87ed1002136425e848114f615bc2b883cd0b9625dc21d806d16560fdc22e880680d301a440281d517322e444ff810d09da1cec04d87ed02b60d341ab84bd09b220042b78481012214c41fb806c8123116c1968307053101a604187fd13da1fb4034877b07aa05c422b873b188202161a6835714f62002034c069045e201a034c7ed09ba11d4015873b02e6094c2bb8593052e09e413e80690ffa2d6c4024069900e1374015873b02e6094c2bb859304f209f43fe8a530849019e1ea8012809b11dc0fb8a90808b0af457d400d800a003400a804502362a4a01fc1d103fa112c0158231041a01340348343007e025c04c820f00ce075404980850c12024458782408123019c580897e810b07f4106842d01e2083c049818b055e0194042823d13aa2dd4120404d805607f42258231041e10b40c5804d095e12ac1d284a70d16175c2d5404d8396019c02683cb05c626bc42b861b107501360fe85e3009a2a4c2468a3d048d01360fe802b00ce076421d80a9064e215c1728bc105820132033c1fd085a0244270847900ce07a40578015035502460fe802b04620c5c102893f01fa1402034c099012e011c1a140678056019c225830b062227342eb87a280cf112c106820f03fa0754185831104e2072c4e68609030612dc24681a715320d0c2f1813a809b004c3c1881b105202e42aa81f8803f114400f842d03160544121401f86ea112c2168067009a05240ff85b10b120c3c4e6814901a22a8c04889b7018e038c54f818b00d22a8c0a4836f03ae06840878283003d024619784c280d3062c09a83b10346043a033c42d02f215ac0fe8aa103d50136026806900c2019c54f844b06de062c185831708222f6c08885af0f45019e02682db03ae01a403080e3085a062c0488aa3037e285c09080e305b6024455181bf033201840c580671102118414289e703220c6a048c589140e04f40e3406785b6112c1b78aa316660d7414c87a2809b112c1b7804d15462dcc011802117b604f4561829906361e8c46382ff14020aca026c42d03fa085a008c4af002205241878007095e00440a4804d089626e41b7832d003d013625780110c4e0522008c4a70956001c26883a3074a2e74257806705ae01843148aa3009a0a64008404d885a1624048813d03ae05e410a8bde8023129c255800709a20e8c1d28b9d00d20184008800908960dbc051844705b2024402640a38896129c255800709a20e8c1d28b9d00c201a4008800906de133411881c9009a11140f0404d89a2035411c85f0800f10a400483a5094e12bc225836f000e0f8411e83c9009a0b5c14987a3003e05d4089404d8852112c0048007074a0f841e484a7047a0abc257836f0292007c064859b0525007e06487a2800f))) (q (q (ReplayFast.packedGroup 6 0xa5a016ca770021009e00e801105320e9c0778b3704ea032c16982d70209007600882990a36089c008800f08aa1a12008c02d074a007457983170622004406e80c5093d004600e802d06220c5c579804b04ea004413287f4803b00b400e800f004e00dc15780ad007d00de077801100e1009e007801d03ae00b40048037040207f401380a3074a12bc1848b37173e02ca01bc00f003a00b413a8011123a140c01f402d80860074007803702322bcc02581d70976011c419849f04161854169821914d600b425282650fcd00b6081802d00760a82023c00f003a012c0eb8043006e0e9c02f881d179a12940548025062601ac33e8047038d017e01b8af3093e011e01b83a7003a003c59b83c50096075c02180090c162224338830d0949010e02582270cea238a01bc67b006e003c04682af01a6038a01bc04b006e00f42528888807b002c01e80a6806f012c007801d006e075c02180ef008e127c0e082a9007e17b42568889179a09a4252404780ba20bc418882701be1d02021c2af003a00fe075897e806f00dc10d804b001e007431e81d7007e302410c861504260b0c068819f0012222425280e10f4500fe10c821b0b1500de007801d03ae18f425d8037007e017c0f2403f801e007431e8c0903ae12ec01b819f009622240fd82cc806f185400e804b03de2f34023814b094a26f40b28671010e0e2a00ec01d009608ac10f81c9111209545798215006e09d43038317088a00440f387f5013a02d201bc04b10662bcc1d380610681007610f821500960074030838b111219240cd401d845600740e48229043e0854007804b04ea181c00883e1006e0b441e583d0806f0b745a780a70bee2e8c419860f053d007600780ef0362018400884af029a010a007c00f007e007401b81ef15e604bc02fc2af0cd500fe00e800f03a200ac0258275007e01cc04c823108e21e8a01fc00f006e09d40e8803f005600241d284cf173a019402f84cd0a9608c201bc04b001e28f401b8759021a10045848011095e08dc04880bf133500de15780e7012600da025c0e906ca310402540eb869609b2025c0e909de0d941bd837d099205740258b3e81d3294407740e380e2192a030c56300c2087c10a81d304aa072420081e7050e038a030c21f07d20dac2738371089a01841c980e382c6222206ec1490629034612a818681930264256810480e701cc28f407780ee0552014c029051d031e20b80f70c8502d6093893e81471154089409f818e063a040c00b137501be1b98a0880c7276c2ba85c10aee1634029862109be0f5c07489e314f20fe403c8b03031e161c162401d801e29dc14c8063095e00740e881d5095e060c253851f007e00ac22a8317061608c44e6860f01b9018e0ea8a7701dd0186004865480bb2124528805d00c2213a02ec06f107a02044288355024a018c3c389cf0e8a089c115805d103e027c4164081802628dc424406f909229944288061109e0da44f68bc3002620b41ac806f108d0186030884300c60ccc3c3406f89b2018c3c3816904a615c42e585770ada148c085835306f22f84095843b05f602d419c406380c620b4424837f10a228dc009802b0e8a3144613805d06ae0c0a036c35506690186030878700da01bc186831313f6131c509884880df01843c3812d109101b6030878700561d144248a37002605ac1bf80d910a2211c085835300c620b426c86c702ae17cc02e843b016a1982030c849146e004c0b4806110a2018c416884900de27cc2bb856d0d8e0d4c53d8a3b009e0f3414d82bb109201b441e406f81b2211a031c9ed10910186528884880bb04f4029883c808b04ec04080d080870abc03885ec808327cc2868a3a807b00ac08181010c99008629282211065002e4b680090192002c10d8021032216aa010c00b043604fc069896d019204dc03080431492008414c8889008a028c5e64021862e0c12005c1210192034c118805d001200840c88297001500860a2803d0082075c2068b3e8017048406480d30462051402e896d001204fc010819100de075c116840d038e099c005839b00c62bcc47280e3133d018e18c888902962f3202ec121027204fc55080d312da002409980c90042075456d806300ba06ec1e38029026a03ac14b800f0396112c0be82750309051627480f508062caa090c21503a604e409f80d312da0024099815b0322017409b8061008205840a98121081605140c18c3d030b057c419416181a60a640038317179a057c40e415b845604e409f8aa112da00240648021052e054c337823f099e010c2f84153845608540e980d312da04cc12b81c902a610ac2d881a51066057c0088a8082a7085409c813f1542034c4b6813304ae07240a2817d034a070c25141458a560a82051c0110145007e008801e808f0584023413782720b7a023c159008d002e0c4800a8243051c0a284f3186103460f1874e810304ec09e80590e7d01d630285e080db0d9417040678f5628dc03380d1010201d4077872500da1eb43d88783024201c41ea805301db0d5c49a40d1939e03443d7406d81021ec451b834d159a01d403687ac81a328dc03380810f6227b43cd89f300ea1eb40498c4100b60d5c3d4408194a21eaa03ac1d30f56075439281cd0f1201ec3cd80750f5e13743c18331156a019a03ac7a10c3e0204068406984ca) (ReplayFast.packedGroup 6 0x22f403980230c42234453880b1019a00da06ac16f00a6042407e812880c720e400188e500e603543fd805300c613ac113888d055a00f45c480cd1245018e06a80df115a01cc03c8839004622f43fd84190ae6156c07b88e511d608c427a81ef00c607644658b8906ca0df426281590489037e41c80730ff6014c03c8023117a137c472821b042623ac446833301722eec46b810b01b2237a06aca3711c901e64f688e480a3014403c85e6801f003c0bb40d1801e0b2a058c00f0161033600784268147003c05140cb801e1eca064c00f0f7101ae007806a818f003c45040c5801e1dfa060c00f10d102fe00787b68133003c3cf4083801e1efa02ac477046900a643e8055005229944414029818a1f8404c800f10fe00a403e83fb1132205a02ac099018a1f840b58029001e21fc43b805510fa294406088828053020c43e8acf005202f443e40a5801e0292041c879058e21d405f878d066621f4041887a817f21f405f8c5110ed02fe06287e10132015415780be818b28dc43e402990ee026401487e0818301f428a40bf80e2247205ac071027a2472020c351008100be0b9802e803f000c00f40ab8fea014c036404d815602d40b9804c80371e2c3da801b0f3100ae0158b76803f00ac00f408180560202010c02b01a100260048020816f00ac0ba40b5805604c2059c02b01e101160158044813700ac04d40b1805618f2056c02b169d02ae0158262814f00ac58c4071805601c2052c02b03ad028e015872c813b00ac3ad409980561d2a04ac02b0ea1024e0158754812300ac38f408f80561cfa046c02b0e39022e0158746811300ac3a4408780561c9a03bc02b0e6101ce015876c80db00ac3b3406b80561d5a034c02b0e9d0196015873480c300ac395405f80561cba02ec02b0e350136015873c809700ac390404980561d4a023c02b0e5100fe0fe8b528047003c011402f807e28dc45b401f8a52007c25c402380462382014c09300aa01c448e4023805e011c45c8a370fee00a446d8353004601043d28c511191011e28b802911b61fdc023856311d101060b686c700820aec53d40238092008c467402991c200a4017ca5111d100a601487a511c2036446a802f159e0ccc473402f80521e9402e88c9009a1fdc0258055005e22e2014c05d119223841ab8c2b175a28dc01488b880bb238462888e101b2235405e805c8097012c470405d91ce0ccc3d2404d80561da2025c7f7008e2eb446d40498fee0d4c08584d900921da403e85f301f207d2011c0490ed205c426c82530aee1fdc2b688e100da2324017852305ce2d7c46d8a3b00460d4c62e80b704fd00be3fb817109b2094c2bb80490ed201b446485e7005e01f4467402f892e092c1468b5f11c100a601487f68057024c060802b0126012c01782050a0e16dc1da81d10a71012e5b881948093024c506400f839a003c001815f082e053a007c00f0006167c5a3862b187212240ea8081009207bc1c484a4801f012c00181d5082e074c5a5804d03de2524007836c809b03f4321404b923a105c57e8b10805323845df802b0ed2015452785e710c201f446788e702da2c6c2b8854508c212ec0bf82af0c6607b40cb805d140e048c0d68029075a23a2023c497049601740258769005606043d289cf084e23240b4804714dd012e02e8353021604940b58c2105161474290859d07ea28e414d8a87012a218403e84bb119d011e055804709aa22ec0e988e6808f22f40e988e880870d54076403f82d605cc3f5403b960625fa01bc197036d00b61578601135d009e07e893e803b00744bf8003133a0c5c06a899e803b0c4c4bf401192fe001e18b8313061a001a007c00302be020430d40078006267c4ce899b13321264211899f0cea0d6c1da400586aa01d2001c0070112003c15780050cd6001c00e841d083e000c07a803d0abe1292001c3cd000e074c0028299003a031c00783df07ca00440ea800315620ee401b82af082e009c016403788fe209c41c85df087611f441b4027800e00140078003039a0f2c629400f803a000c00381cd083a107c20b8b0d1626003c0138b4b006e151c00a84a3179900de252834702c5009e1028007082e14fa001c0070006009a016cb2f0b9d009e0138005000e0a64044802c804f001c002829903a6075403b4005804e0074065810f003a0e9c003802704e22c9c06581d5000a06740344027800a001c0ea81d3000601dc0028027005b001c0e981d507d60132013c089000d008e0208be1066e29ea002c0070112001c12c800515e600240888023187e023c04581428047001c20f827b000a031c57981d3004619c418681488047001c12c8003083e09ec0028af3074e0024011827902ce17ec2b3847d07be0f144198a3f0422046a011c007000a2bcc0a4898b062e0a2200ec003000d00160038003000a032c0874005800e032c06683a7039a10740e981d500121a4c00e804f0822008c16b83f109e62c3414b8005054a047414882791892266c2368027022a23fa013c07d0476143c2c78a5305d20bb414e84bf0bce217200ec0cb02910046003841d083e074c00480b10745003e00485fb1501001e016802700220a640078037003a001c0ce403796120c5c052811e803b003c0088299074e00b4547849f15522c242008027003a037406480f30456119c0eb82b51366)) (q (ReplayFast.packedGroup 6 0x24740da80dc8003004400681c9001e000c00c8009002600f4002804b0bc6096c0cb8015005a2cbc56a8b7504da0ff407f80fb00f6160c0a881070142274401a8000802b00240294005800a063429985110a820024580819512c207740ed81df122e261401c81b312fa0f2c4a84013800600140048023160200540158aef0025005600280090046000c2f183cb135e009c56a400f862e003c0024013927e07c4167400f8012183a006c00f00220c5c006401180060014004894b007a26d4009860d002211dc1868b01130d004e00480e5036a00a2008c009031a18342e9853308ee0ccc2cb897504c2268a007c36d0532011a004c00900220104007801f000a004c2524011801e09ac008800d804e00c2004c00d003e003c004801380060ea41158215007e2bc4188856a801b002400f8005001e085411484a5004a02a445580d706262822004c02f001e0ea400f800300122d4c23d847904362f2400a836d0356178a004c00f005e0c5c00f83110292000c1858a5108962a7c019820d043219c40108017001a029400480130bc500ce017844b003e08c407b803180620292017c01f001e001c00180050d1a250c0da836c803f087c05281b903de19ca009c1bf0585003e00781c900260db414c801e802707bc01d400f801e013400180a5042a00f42d880130096178c07283cb08ee26bc3c940139602261c23b860c801f00bc0528255009a052c002893f063e00cc578802b0282003c07e83250095003e00980b9001d00be10a80a4805307cc4b440238c2624fa00dc27100e1003e1148023001e010c01b8785003600bc3be401b8052000c15183770ad6006a017c0430006006401781cf0f31008e007822904561e1400c803707fa00a403d80430f7a1eec26b83d5042a1e5422f80230f3200ac03788930ef9003e0228557001d011627884ef0b9a019a00cc0450092013c42f8051005620540448003003202143ef4049902a013c42f80510182000c1ea83d710da073c4324019809e217c028802b000605e40248117028e034c061837306260d8400c8865140226ba028c9ed00a208a43c5405180aa01444f6886c80a308ac528886b00a2085410f8859000a076c27a855901fa11dc5d540558456125c4f68215043e02ea028c0a513da216a027c24b0149013610f80a4808f007c0524031837201ca017c0290aa600da011c3fd09ae120c05788a2803f0724049805114a2008c1eb802f118e013c001837105c200c400f85e280632944055402f80a2294401183d7118e0dc40288a5100620154036805114a2011c01184db005e106453088cc8063015431984bb1466008c0288a51003e01342f585770a4623643fa810b02520f5c48e80b312fe00c4581405580a2294445b405392d206d448a404b8006245c0da8984809300ac21b4047809227b4023404991c608ac023c0a503722d22022c9ed0149010e00780668083087c01e402b8056045c10a821f0392095c1788041014e128c2d680188083002c1b980968057072403884ef043e08541cb8229015a2e84002802b00e2010402180370efa00a43de86310f69010e1568a770fe9010600982ad008100ae001848d005627c2020c24b008100de064800f00ce00dc014814f14a2020c26c800f00ce010c5af80cb00fa2dbc0bd83310189010e0078067029e02fc0218a370189010e52880830052014c363803789de0262007c037019200dc0a78a5101060f64014805713da0294007809904a215dc2b885130a8a2aac0db80cb032e18ca020c78513da1e0201bc029006e000c02083d71339010651b8784806f0abc05a40298052017401b8067011a01c4437403780c202f4020804300be028c0258029006e011c02e805b13e5010e0308a5100ed01062778060806f018401b8359159a028c030803716be021c1fd8029011a2944031804b0136178201bc08d00c229440318077005201740338071000601640214029946e0182002c005005227b403f4005800a29dc00180b10081001601b8003000a010603f8a5101a201140388922800b001402082c6806f01fc00280bd058d001603f8a51006e008c26f8005180e15c42e5805510310106567807e800b01fc4f68029008205c40358a51013a01d403483d300920014032404980fe2b3c0244075809202f403f4041809201fc04889ed14a228dc032817f005213ac04e80cf145a0102024c07f00ea0d340248c270121012603a82c700fe294404e80b100ca0d4c0244075858e01d4035807f14a202740e4808b07fa023c03c81af01221204024c04901b20ccc04a40798aae01fa03ac06b00fe294404e8029011e0f5403c8074816328dc03f40938006267203fc81d018e024c058802902e601fc2f083fb112e02944448c1111362a441998ad8816301fc0638093045208ac0e48791058e21540b784db15da2a242de804f0a922a1424f407f9112031c1eb888f04e20d12020c0690082012203cca37016d01ce2378192803f2d8c00f8a0680c701dc1ea80a280a300dc1ea8022806309b42c18507017200c201bc06311d601e445e8073004610642b9855b09be00dc3d386db016222b422f8225111a20e406d805100fd02c601b82190f4d018e472803718021e9a01bc8e500e6008c03c88bd083215dc2b885230a8a20e403188b101aa1fec01b805714e2232a01bc8e51072) (ReplayFast.packedGroup 2 0x600040f78b02800725fc04980070626000410f8003000e0804005800d16da07bc0028008801b006c0234005800a196c15b89a68013000c003800b16da02041de826b003a0ae2003c93f000207bc04f40038006024a002c009132e0c044b14003800e000400482030622)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17445 : (runProg 6 (evenMask 217) (s17445,get4 s17445 0) p17445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  intro h30 h40 h48 h84 h86 h88 h92 h94 h104 h106 h108
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6505 u30 30) u40 40) u94 94) u104 104)
  have u95 := (R (R (R (R Z6506 u30 30) u40 40) u94 94) u104 104)
  have u47 := (R (R (R (R Z6507 u30 30) u40 40) u94 94) u104 104)
  have u111 := (R (R (R (R Z6508 u30 30) u40 40) u94 94) u104 104)
  have u4 := (R (R (R (R (R Z6832 u30 30) u40 40) u68 68) u94 94) u104 104)
  have u18 := (R (R (R (R (R Z7241 u30 30) u40 40) u82 82) u94 94) u104 104)
  have u19 := (R (R (R (R (R Z7346 u30 30) u40 40) u83 83) u94 94) u104 104)
  have u44 := (R (R (R (R (R Z7713 u30 30) u40 40) u94 94) u104 104) u108 108)
  have u52 := (R (R (R (R (R Z7715 u30 30) u40 40) u94 94) u104 104) u116 116)
  have u2 := (R u18 (R u4 (R u1 Z38 1) 4) 18)
  have u3 := (R u19 (R u4 (R u1 Z91 1) 4) 19)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u36 := (R u52 (R u44 (R u4 Z1838 4) 44) 52)
  have u50 := (R u52 (R u49 (R u18 Z2545 18) 49) 52)
  have u51 := (R u52 (R u49 (R u19 Z2598 19) 49) 52)
  have good : Claims4 f s17445 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17),Z5160,(R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17),(R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17)⟩,(R u92 Z1330 92),(R u63 Z2826 63),Z4006⟩,⟨⟨(R u15 Z320 15),Z5540,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1800,(R u63 Z3127 63),(R Z4354 u48 48)⟩,⟨⟨(R u92 Z594 92),(R Z5863 u48 48),(R u92 Z594 92),(R u92 Z594 92)⟩,(R u106 Z2113 106),Z3351,Z4692⟩,⟨⟨(R u79 Z792 79),(R (R Z7691 u30 30) u94 94),(R u79 Z792 79),(R u79 Z792 79)⟩,(R (R Z2504 u104 104) u111 111),Z3639,(R Z4941 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5338 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 Z1432 92),(R (R Z2906 u104 104) u116 116),Z4088⟩,⟨⟨(R u1 Z423 1),(R Z5581 u48 48),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1897,(R Z3201 u30 30),Z4458⟩,⟨⟨(R u79 Z659 79),(R (R Z6988 u30 30) u94 94),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u106 Z2187 106),Z3455,Z4740⟩,⟨⟨Z1064,(R (R Z7719 u30 30) u94 94),Z1064,Z1064⟩,(R u113 Z2538 113),Z3738,(R Z5012 u36 36)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5404 u48 48) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1494 u94 94) u95 95),Z2992,Z4168⟩,⟨⟨Z491,(R Z5739 u48 48),Z491,Z491⟩,Z1943,(R u63 Z3238 63),Z4522⟩,⟨⟨(R Z718 u94 94),(R (R Z7122 u30 30) u94 94),(R Z718 u94 94),(R Z718 u94 94)⟩,Z2328,Z3517,(R (R Z4789 u36 36) u86 86)⟩,⟨(R u88 Z1159 88),(R u113 Z2731 113),Z3829,(R Z5073 u86 86)⟩⟩,⟨⟨⟨Z282,(R Z5470 u36 36),Z282,Z282⟩,(R u49 (R u1 Z1679 1) 49),(R u63 Z3037 63),(R Z4294 u86 86)⟩,⟨⟨(R u15 Z531 15),(R (R Z5783 u36 36) u48 48),(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1974 u104 104),(R u127 Z3291 127),Z4600⟩,⟨⟨(R u79 Z748 79),(R (R Z7578 u30 30) u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u106 Z2381 106),Z3589,(R Z4859 u36 36)⟩,⟨Z1247,Z2787,Z3880,Z5104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5164,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u19 Z1356 19),(R u127 Z2841 127),Z4028⟩,⟨⟨(R u79 Z340 79),(R (R Z5547 u36 36) u48 48),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1812,(R u127 Z3152 127),Z4374⟩,⟨⟨(R u15 Z621 15),(R Z5870 u48 48),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u106 Z2168 106),Z3372,Z4706⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z7697 u30 30) u94 94),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u113 Z2526 113),Z3665,Z4957⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5364 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 (R u84 Z1437 84) 92),(R u113 Z2940 113),Z4110⟩,⟨⟨(R u65 Z440 65),Z5585,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1920,Z3211,Z4470⟩,⟨⟨(R Z692 u30 30),Z7001,(R Z692 u30 30),(R Z692 u30 30)⟩,(R (R Z2236 u108 108) u111 111),Z3462,Z4746⟩,⟨⟨(R Z1072 u86 86),(R (R Z7732 u30 30) u94 94),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u113 Z2575 113),Z3763,Z5024⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5412 u48 48) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1499 u95 95),Z3002,Z4178⟩,⟨⟨(R u106 Z498 106),(R Z5758 u36 36),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1956,(R u127 Z3250 127),Z4542⟩,⟨⟨(R Z722 u94 94),(R (R Z7156 u40 40) u104 104),(R Z722 u94 94),(R Z722 u94 94)⟩,(R Z2345 u111 111),Z3536,(R Z4809 u48 48)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R u113 Z2744 113),Z3837,(R Z5077 u86 86)⟩⟩,⟨⟨⟨Z291,(R Z5503 u48 48),Z291,Z291⟩,(R u113 (R u65 Z1705 65) 113),(R u127 Z3056 127),(R Z4306 u86 86)⟩,⟨⟨(R u79 Z545 79),(R Z5787 u36 36),(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1999 u40 40) u47 47),(R u127 Z3295 127),(R Z4608 u48 48)⟩,⟨⟨(R u15 Z759 15),(R (R Z7586 u30 30) u94 94),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u106 Z2387 106),Z3595,(R Z4865 u36 36)⟩,⟨Z1285,Z2796,Z3885,Z5113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5188 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1393 u83 83) u95 95),(R u127 Z2850 127),Z4046⟩,⟨⟨(R u79 Z346 79),Z5556,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1817,(R u127 Z3163 127),Z4410⟩,⟨⟨(R u15 Z634 15),(R (R Z6935 u30 30) u94 94),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u106 Z2179 106),Z3395,(R Z4718 u48 48)⟩,⟨⟨(R (R u18 (R (R Z889 u2 2) u17 17) 18) u50 50),(R (R (R (R Z7705 u30 30) u40 40) u94 94) u104 104),(R (R u18 (R (R Z889 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z889 u2 2) u17 17) 18) u50 50)⟩,(R u113 Z2530 113),Z3684,(R Z4975 u48 48)⟩⟩,⟨⟨⟨(R (R (R u4 (R (R Z165 u2 2) u3 3) 4) u20 20) u36 36),(R (R Z5374 u36 36) u86 86),(R (R (R u4 (R (R Z165 u2 2) u3 3) 4) u20 20) u36 36),(R (R (R u4 (R (R Z165 u2 2) u3 3) 4) u20 20) u36 36)⟩,(R u92 Z1443 92),(R u113 Z2953 113),Z4134⟩,⟨⟨(R u65 Z452 65),(R Z5671 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1929,Z3224,Z4492⟩,⟨⟨(R Z697 u30 30),(R (R Z7020 u40 40) u104 104),(R Z697 u30 30),(R Z697 u30 30)⟩,(R Z2241 u111 111),Z3467,Z4750⟩,⟨⟨(R u18 Z1083 18),(R (R Z7799 u40 40) u104 104),(R u18 Z1083 18),(R u18 Z1083 18)⟩,(R (R Z2645 u83 83) u116 116),Z3794,Z5028⟩⟩,⟨⟨⟨Z250,(R Z5416 u86 86),Z250,Z250⟩,(R (R (R Z1629 u28 28) u30 30) u31 31),(R u106 Z3008 106),(R Z4262 u86 86)⟩,⟨⟨(R u106 Z503 106),(R Z5767 u36 36),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1960,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R Z4572 u36 36)⟩,⟨⟨(R u15 Z728 15),(R (R Z7434 u30 30) u94 94),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2357,Z3543,Z4820⟩,⟨(R u88 (R u84 Z1225 84) 88),Z2757,Z3866,(R Z5082 u86 86)⟩⟩,⟨⟨⟨(R Z297 u86 86),(R Z5522 u36 36),(R Z297 u86 86),(R Z297 u86 86)⟩,(R u106 Z1749 106),(R u127 Z3063 127),Z4318⟩,⟨⟨(R u79 Z556 79),(R Z5807 u48 48),(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z2024 u104 104) u111 111),(R u127 Z3300 127),Z4628⟩,⟨⟨(R u15 Z764 15),(R (R Z7612 u40 40) u104 104),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u106 Z2391 106),Z3615,Z4874⟩,⟨(R u18 Z1296 18),(R Z2803 u86 86),Z3971,(R Z5148 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5330 u36 36) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u92 (R u84 Z1428 84) 92),(R u52 Z2860 52),Z4066⟩,⟨⟨(R u88 Z393 88),Z5564,(R u88 Z393 88),(R u88 Z393 88)⟩,(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),Z3194,Z4426⟩,⟨⟨(R u79 Z648 79),(R (R Z6983 u30 30) u94 94),(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R u106 Z2183 106) u108 108),Z3417,Z4730⟩,⟨⟨Z1025,(R (R (R (R Z7712 u30 30) u40 40) u94 94) u104 104),Z1025,Z1025⟩,(R u113 Z2534 113),Z3703,(R Z4998 u48 48)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5381 u36 36) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R Z1471 u30 30) u31 31),Z2961,(R Z4152 u36 36)⟩,⟨⟨Z471,(R Z5714 u36 36),Z471,Z471⟩,Z1933,(R Z3228 u94 94),Z4502⟩,⟨⟨Z708,(R (R Z7096 u30 30) u94 94),Z708,Z708⟩,(R Z2317 u47 47),Z3493,(R Z4758 u36 36)⟩,⟨Z1129,(R u49 Z2701 49),Z3813,(R Z5051 u48 48)⟩⟩,⟨⟨⟨Z267,(R Z5439 u48 48),Z267,Z267⟩,Z1659,Z3013,(R (R Z4276 u36 36) u86 86)⟩,⟨⟨Z512,(R (R Z5779 u36 36) u48 48),Z512,Z512⟩,Z1970,(R u63 Z3268 63),(R Z4584 u36 36)⟩,⟨⟨(R u79 Z742 79),(R (R Z7442 u30 30) u94 94),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2376,Z3574,Z4824⟩,⟨Z1235,Z2773,Z3875,(R Z5086 u86 86)⟩⟩,⟨⟨⟨(R u15 Z302 15),Z5534,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1765,(R u92 Z3101 92),Z4334⟩,⟨⟨(R u4 Z567 4),(R Z5813 u48 48),(R u4 Z567 4),(R u4 Z567 4)⟩,(R Z2029 u111 111),Z3321,Z4676⟩,⟨⟨(R u79 Z787 79),Z7628,(R u79 Z787 79),(R u79 Z787 79)⟩,Z2398,Z3619,Z4910⟩,⟨(R (R Z1311 u28 28) u30 30),(R u63 Z2808 63),Z3994,(R Z5155 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5161 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1339 u82 82) u94 94),(R u127 Z2834 127),(R Z4012 u36 36)⟩,⟨⟨(R u79 Z328 79),Z5541,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1801,(R u63 Z3128 63),(R Z4356 u48 48)⟩,⟨⟨(R u92 Z603 92),(R Z5864 u48 48),(R u92 Z603 92),(R u92 Z603 92)⟩,(R u106 Z2115 106),Z3352,(R Z4694 u48 48)⟩,⟨⟨(R u79 Z793 79),(R (R Z7693 u30 30) u94 94),(R u79 Z793 79),(R u79 Z793 79)⟩,(R (R (R Z2505 u104 104) u108 108) u111 111),Z3641,(R Z4943 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5339 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1433 92),(R u49 Z2920 49),Z4098⟩,⟨⟨(R u1 Z426 1),(R Z5582 u48 48),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1899,(R Z3202 u30 30),Z4460⟩,⟨⟨(R u79 Z660 79),(R (R Z6990 u30 30) u94 94),(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R u106 Z2188 106) u108 108),Z3456,(R Z4741 u36 36)⟩,⟨⟨Z1069,(R (R Z7722 u30 30) u94 94),Z1069,Z1069⟩,(R u113 Z2540 113),Z3739,(R (R Z5017 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5405 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1495 u94 94) u95 95),(R u106 Z2994 106),Z4170⟩,⟨⟨(R u106 Z492 106),(R Z5743 u48 48),(R u106 Z492 106),(R u106 Z492 106)⟩,Z1944,(R u63 (R (R Z3247 u31 31) u47 47) 63),Z4534⟩,⟨⟨Z719,(R (R Z7126 u30 30) u94 94),Z719,Z719⟩,(R Z2342 u111 111),Z3527,(R (R Z4795 u48 48) u86 86)⟩,⟨(R u88 Z1165 88),(R u113 Z2732 113),Z3830,(R Z5074 u86 86)⟩⟩,⟨⟨⟨Z284,Z5473,Z284,Z284⟩,(R u113 (R u65 Z1695 65) 113),(R u127 Z3045 127),(R (R Z4298 u48 48) u86 86)⟩,⟨⟨(R u79 Z539 79),(R (R Z5784 u36 36) u48 48),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1975,(R u127 Z3292 127),Z4604⟩,⟨⟨(R u79 Z751 79),(R (R Z7580 u30 30) u94 94),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2384,Z3591,(R Z4862 u36 36)⟩,⟨Z1273,Z2790,Z3881,(R Z5105 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5168 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1364 u28 28) u31 31),(R u127 Z2846 127),(R Z4034 u48 48)⟩,⟨⟨(R u79 Z341 79),(R Z5548 u36 36),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1813,(R u127 Z3153 127),Z4388⟩,⟨⟨(R u15 Z622 15),(R Z5871 u48 48),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u106 Z2170 106),Z3376,(R Z4710 u48 48)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z7698 u30 30) u40 40) u94 94) u104 104),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u113 Z2527 113),Z3670,(R Z4962 u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5369 u48 48) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 (R u84 Z1438 84) 92),(R u113 Z2943 113),Z4118⟩,⟨⟨(R u65 Z441 65),Z5586,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1922,Z3214,Z4478⟩,⟨⟨(R Z694 u30 30),(R (R Z7009 u40 40) u104 104),(R Z694 u30 30),(R Z694 u30 30)⟩,(R (R Z2237 u108 108) u111 111),Z3463,(R Z4747 u48 48)⟩,⟨⟨(R Z1074 u86 86),(R (R Z7741 u40 40) u104 104),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R (R Z2593 u82 82) u116 116),Z3765,(R Z5025 u48 48)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5413 u48 48) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1606,(R u106 Z3003 106),Z4186⟩,⟨⟨(R u106 Z500 106),(R Z5760 u36 36),(R u106 Z500 106),(R u106 Z500 106)⟩,Z1957,(R u127 Z3253 127),Z4550⟩,⟨⟨(R Z723 u94 94),(R (R Z7157 u40 40) u104 104),(R Z723 u94 94),(R Z723 u94 94)⟩,(R Z2347 u111 111),Z3538,Z4815⟩,⟨(R u88 (R u84 Z1214 84) 88),(R u113 Z2745 113),Z3847,(R (R Z5078 u36 36) u86 86)⟩⟩,⟨⟨⟨(R Z294 u86 86),(R Z5504 u48 48),(R Z294 u86 86),(R Z294 u86 86)⟩,Z1712,(R u127 Z3057 127),(R Z4308 u86 86)⟩,⟨⟨(R u79 Z550 79),(R Z5788 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z2001 u40 40) u47 47),(R u127 Z3296 127),Z4612⟩,⟨⟨(R u15 Z760 15),(R (R Z7587 u30 30) u94 94),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2388,Z3596,(R Z4866 u36 36)⟩,⟨Z1286,Z2800,Z3886,(R Z5138 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5189 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 (R u84 Z1422 84) 92),(R u127 Z2852 127),(R Z4058 u86 86)⟩,⟨⟨Z353,Z5557,Z353,Z353⟩,(R (R (R Z1865 u104 104) u108 108) u116 116),(R u127 Z3164 127),Z4415⟩,⟨⟨(R u79 Z645 79),(R (R Z6939 u40 40) u104 104),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u106 Z2180 106),Z3397,(R Z4720 u48 48)⟩,⟨⟨(R (R (R u19 (R (R Z940 u3 3) u17 17) 19) u20 20) u51 51),(R (R Z7706 u30 30) u94 94),(R (R (R u19 (R (R Z940 u3 3) u17 17) 19) u20 20) u51 51),(R (R (R u19 (R (R Z940 u3 3) u17 17) 19) u20 20) u51 51)⟩,(R u113 Z2531 113),Z3686,Z4977⟩⟩,⟨⟨⟨(R (R (R u4 (R Z167 u2 2) 4) u20 20) u36 36),(R (R (R Z5378 u36 36) u48 48) u86 86),(R (R (R u4 (R Z167 u2 2) 4) u20 20) u36 36),(R (R (R u4 (R Z167 u2 2) 4) u20 20) u36 36)⟩,Z1464,(R u113 Z2955 113),Z4140⟩,⟨⟨Z455,(R Z5676 u48 48),Z455,Z455⟩,Z1930,(R Z3225 u94 94),Z4494⟩,⟨⟨Z702,(R (R Z7021 u40 40) u104 104),Z702,Z702⟩,(R u44 Z2252 44),Z3488,(R Z4752 u86 86)⟩,⟨⟨Z1086,(R (R Z7801 u40 40) u104 104),Z1086,Z1086⟩,(R u52 (R (R (R (R Z2670 u20 20) u36 36) u50 50) u51 51) 52),Z3797,Z5033⟩⟩,⟨⟨⟨Z261,(R Z5421 u36 36),Z261,Z261⟩,(R (R (R Z1630 u24 24) u30 30) u31 31),Z3009,(R Z4266 u86 86)⟩,⟨⟨(R u106 Z504 106),(R (R Z5775 u36 36) u48 48),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1967,Z3264,(R (R Z4574 u36 36) u48 48)⟩,⟨⟨(R u15 Z731 15),(R (R Z7436 u30 30) u94 94),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2358,Z3563,Z4821⟩,⟨(R u88 (R u84 Z1226 84) 88),Z2767,Z3868,(R Z5083 u86 86)⟩⟩,⟨⟨⟨(R Z298 u86 86),Z5530,(R Z298 u86 86),(R Z298 u86 86)⟩,(R u106 Z1753 106),Z3068,Z4320⟩,⟨⟨(R u79 Z557 79),Z5809,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z2025 u104 104) u111 111),Z3317,(R Z4634 u48 48)⟩,⟨⟨(R u15 Z766 15),(R (R Z7614 u40 40) u104 104),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u106 Z2392 106),Z3616,(R Z4894 u48 48)⟩,⟨(R u18 Z1297 18),(R Z2804 u86 86),Z3978,(R Z5149 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5331 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 (R u84 Z1429 84) 92),(R (R Z2883 u24 24) u40 40),Z4074⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z5573 u48 48),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,Z1871,Z3198,Z4436⟩,⟨⟨(R u79 Z656 79),(R (R Z6984 u30 30) u94 94),(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R u106 Z2184 106) u108 108),Z3420,Z4733⟩,⟨⟨Z1038,(R (R (R (R Z7714 u30 30) u40 40) u94 94) u104 104),Z1038,Z1038⟩,(R u113 Z2535 113),Z3706,Z5003⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5386 u48 48) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1490,Z2965,Z4154⟩,⟨⟨(R (R Z481 u2 2) u42 42),(R Z5715 u36 36),(R (R Z481 u2 2) u42 42),(R (R Z481 u2 2) u42 42)⟩,Z1934,(R Z3229 u94 94),Z4506⟩,⟨⟨Z710,(R (R Z7100 u40 40) u104 104),Z710,Z710⟩,(R Z2318 u47 47),Z3495,Z4759⟩,⟨(R u19 Z1142 19),(R u49 Z2706 49),Z3823,(R Z5052 u48 48)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z5450 u48 48),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u49 (R u1 Z1669 1) 49),Z3018,(R Z4278 u86 86)⟩,⟨⟨(R u15 Z518 15),(R Z5780 u36 36),(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1971 u104 104),(R u63 Z3269 63),(R Z4587 u36 36)⟩,⟨⟨(R u79 Z743 79),(R (R Z7443 u30 30) u94 94),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2377,Z3575,Z4825⟩,⟨Z1236,(R Z2778 u50 50),Z3876,(R Z5087 u86 86)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5536,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R (R Z1789 u3 3) u36 36) u51 51),(R u92 Z3110 92),Z4336⟩,⟨⟨(R u44 (R u4 Z574 4) 44),Z5814,(R u44 (R u4 Z574 4) 44),(R u44 (R u4 Z574 4) 44)⟩,Z2083,Z3324,(R Z4680 u48 48)⟩,⟨⟨(R u79 Z788 79),(R (R Z7688 u30 30) u94 94),(R u79 Z788 79),(R u79 Z788 79)⟩,(R (R (R Z2501 u104 104) u108 108) u111 111),Z3620,Z4912⟩,⟨(R u92 Z1317 92),(R u63 Z2814 63),Z3998,(R Z5156 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5162,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1341,(R u127 Z2837 127),Z4014⟩,⟨⟨(R u79 Z331 79),(R Z5542 u36 36),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1808,(R u63 Z3140 63),Z4362⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z5865 u48 48),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,Z2135,Z3357,(R Z4696 u48 48)⟩,⟨⟨(R u79 Z794 79),(R (R Z7695 u30 30) u94 94),(R u79 Z794 79),(R u79 Z794 79)⟩,(R (R (R u49 (R Z2524 u17 17) 49) u50 50) u51 51),Z3647,(R (R Z4948 u48 48) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5348 u48 48) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 (R u84 Z1434 84) 92),(R u49 Z2932 49),Z4100⟩,⟨⟨(R u65 Z434 65),(R Z5583 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1906,(R Z3203 u30 30),Z4466⟩,⟨⟨Z671,(R (R Z6991 u30 30) u94 94),Z671,Z671⟩,(R u44 Z2191 44),Z3458,Z4742⟩,⟨⟨(R Z1070 u86 86),(R (R Z7728 u30 30) u94 94),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u113 Z2572 113),Z3741,(R Z5018 u36 36)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5408 u48 48) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1496 u94 94) u95 95),(R u106 Z2997 106),(R Z4174 u48 48)⟩,⟨⟨(R u106 Z495 106),(R Z5747 u48 48),(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1947 u40 40),(R u127 Z3248 127),(R Z4538 u48 48)⟩,⟨⟨(R Z720 u94 94),(R (R Z7127 u30 30) u94 94),(R Z720 u94 94),(R Z720 u94 94)⟩,(R Z2343 u111 111),Z3528,(R Z4796 u86 86)⟩,⟨Z1171,(R u113 Z2733 113),Z3831,(R Z5075 u86 86)⟩⟩,⟨⟨⟨Z286,(R Z5477 u48 48),Z286,Z286⟩,(R u113 (R u65 Z1701 65) 113),(R u127 Z3049 127),(R (R Z4299 u48 48) u86 86)⟩,⟨⟨(R u79 Z543 79),(R (R Z5785 u36 36) u48 48),(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1976 u104 104),(R u127 Z3293 127),(R Z4606 u48 48)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R (R Z7581 u30 30) u40 40) u94 94) u104 104),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,(R u106 Z2385 106),Z3593,(R Z4863 u36 36)⟩,⟨Z1282,Z2791,Z3882,Z5106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5183 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u92 Z1370 92),(R u127 Z2847 127),(R Z4036 u48 48)⟩,⟨⟨(R u79 Z343 79),(R Z5550 u36 36),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1814,(R u127 Z3154 127),Z4400⟩,⟨⟨(R u15 Z630 15),(R (R Z6890 u30 30) u94 94),(R u15 Z630 15),(R u15 Z630 15)⟩,(R u106 Z2171 106),Z3378,(R Z4712 u48 48)⟩,⟨⟨(R (R (R u18 (R (R Z887 u2 2) u17 17) 18) u20 20) u50 50),(R (R Z7701 u30 30) u94 94),(R (R (R u18 (R (R Z887 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z887 u2 2) u17 17) 18) u20 20) u50 50)⟩,(R u113 Z2528 113),Z3677,Z4968⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z5370 u86 86),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,(R u92 Z1439 92),(R u113 Z2947 113),(R Z4126 u86 86)⟩,⟨⟨(R u65 Z446 65),(R Z5616 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1923,Z3217,Z4482⟩,⟨⟨(R Z695 u30 30),Z7010,(R Z695 u30 30),(R Z695 u30 30)⟩,(R (R Z2238 u108 108) u111 111),Z3464,Z4748⟩,⟨⟨Z1075,(R (R Z7750 u40 40) u104 104),Z1075,Z1075⟩,(R u113 Z2632 113),Z3773,Z5026⟩⟩,⟨⟨⟨Z244,(R (R Z5414 u48 48) u86 86),Z244,Z244⟩,(R (R (R (R Z1627 u24 24) u28 28) u30 30) u31 31),(R u106 Z3005 106),(R Z4254 u86 86)⟩,⟨⟨(R u106 Z501 106),(R (R Z5764 u36 36) u48 48),(R u106 Z501 106),(R u106 Z501 106)⟩,Z1958,(R u127 Z3254 127),(R Z4556 u36 36)⟩,⟨⟨(R u15 Z726 15),Z7168,(R u15 Z726 15),(R u15 Z726 15)⟩,Z2348,Z3539,(R Z4816 u36 36)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z2753,Z3854,(R Z5079 u86 86)⟩⟩,⟨⟨⟨Z295,(R Z5505 u48 48),Z295,Z295⟩,(R (R (R Z1734 u2 2) u36 36) u42 42),(R u127 Z3061 127),(R Z4310 u86 86)⟩,⟨⟨(R u79 Z551 79),(R Z5792 u48 48),(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z2002 u40 40) u47 47),(R u127 Z3298 127),Z4616⟩,⟨⟨(R u15 Z761 15),(R (R Z7590 u40 40) u104 104),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2389,Z3613,(R Z4867 u36 36)⟩,⟨Z1287,(R Z2801 u86 86),Z3903,Z5139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5323 u48 48) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u92 (R u84 Z1425 84) 92),Z2855,(R Z4060 u86 86)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5558,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R (R (R Z1866 u68 68) u104 104) u108 108),(R u127 Z3166 127),Z4418⟩,⟨⟨(R u79 Z646 79),(R (R Z6960 u30 30) u94 94),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u106 Z2181 106),Z3399,Z4722⟩,⟨⟨(R (R (R u19 (R (R Z941 u3 3) u17 17) 19) u20 20) u51 51),(R (R Z7708 u30 30) u94 94),(R (R (R u19 (R (R Z941 u3 3) u17 17) 19) u20 20) u51 51),(R (R (R u19 (R (R Z941 u3 3) u17 17) 19) u20 20) u51 51)⟩,(R u113 Z2532 113),Z3688,(R Z4987 u48 48)⟩⟩,⟨⟨⟨Z194,(R (R Z5379 u36 36) u86 86),Z194,Z194⟩,(R (R Z1469 u30 30) u31 31),(R u113 Z2956 113),Z4142⟩,⟨⟨Z459,Z5678,Z459,Z459⟩,Z1931,(R Z3226 u94 94),(R Z4498 u48 48)⟩,⟨⟨Z704,Z7032,Z704,Z704⟩,Z2295,Z3489,Z4754⟩,⟨(R u18 Z1095 18),(R u52 (R (R (R (R Z2671 u20 20) u36 36) u50 50) u51 51) 52),Z3799,(R Z5047 u48 48)⟩⟩,⟨⟨⟨Z262,(R Z5427 u48 48),Z262,Z262⟩,(R u92 (R u88 Z1649 88) 92),(R u106 Z3010 106),(R Z4270 u86 86)⟩,⟨⟨(R u106 Z505 106),(R Z5776 u36 36),(R u106 Z505 106),(R u106 Z505 106)⟩,Z1968,(R u63 Z3265 63),(R (R Z4576 u36 36) u48 48)⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z7437 u30 30) u40 40) u94 94) u104 104),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2368,Z3564,(R Z4822 u48 48)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z2768,Z3873,(R (R Z5084 u48 48) u86 86)⟩⟩,⟨⟨⟨(R Z299 u86 86),(R Z5532 u36 36),(R Z299 u86 86),(R Z299 u86 86)⟩,(R u106 Z1755 106),Z3071,Z4322⟩,⟨⟨Z562,(R Z5811 u48 48),Z562,Z562⟩,(R (R Z2027 u104 104) u111 111),Z3319,(R Z4636 u48 48)⟩,⟨⟨(R u79 Z785 79),(R (R Z7617 u40 40) u104 104),(R u79 Z785 79),(R u79 Z785 79)⟩,(R u106 Z2393 106),Z3617,(R Z4900 u48 48)⟩,⟨Z1298,(R Z2805 u86 86),(R Z3986 u86 86),(R (R Z5153 u36 36) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5336 u48 48) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1430 92),(R u88 Z2889 88),(R Z4084 u36 36)⟩,⟨⟨(R u1 Z414 1),(R Z5577 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1873,(R Z3199 u30 30),Z4448⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z6985 u30 30) u40 40) u94 94) u104 104),(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R u106 Z2185 106) u108 108),Z3451,(R Z4735 u86 86)⟩,⟨⟨(R Z1048 u17 17),(R (R (R (R Z7716 u30 30) u40 40) u94 94) u104 104),(R Z1048 u17 17),(R Z1048 u17 17)⟩,(R u113 Z2536 113),Z3733,(R Z5008 u48 48)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5387 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1491,Z2978,Z4156⟩,⟨⟨(R (R Z483 u2 2) u42 42),(R Z5716 u36 36),(R (R Z483 u2 2) u42 42),(R (R Z483 u2 2) u42 42)⟩,Z1941,(R u63 Z3232 63),Z4510⟩,⟨⟨Z712,(R (R Z7119 u30 30) u94 94),Z712,Z712⟩,(R Z2319 u47 47),Z3496,(R Z4764 u48 48)⟩,⟨(R (R Z1153 u24 24) u31 31),(R u49 Z2707 49),Z3826,(R Z5053 u48 48)⟩⟩,⟨⟨⟨Z275,Z5459,Z275,Z275⟩,(R u49 (R u1 Z1675 1) 49),(R u63 Z3024 63),(R Z4282 u86 86)⟩,⟨⟨(R u15 Z519 15),(R Z5781 u36 36),(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1972 u104 104),(R u63 Z3271 63),(R Z4588 u36 36)⟩,⟨⟨(R u79 Z744 79),(R (R Z7470 u40 40) u104 104),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u106 Z2379 106),Z3578,Z4850⟩,⟨Z1238,Z2781,Z3878,Z5093⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5538 u48 48),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1796,(R (R Z3118 u108 108) u116 116),Z4348⟩,⟨⟨(R u44 (R u4 Z580 4) 44),(R Z5828 u48 48),(R u44 (R u4 Z580 4) 44),(R u44 (R u4 Z580 4) 44)⟩,(R Z2107 u42 42),Z3325,Z4684⟩,⟨⟨(R u79 Z789 79),(R (R Z7689 u30 30) u94 94),(R u79 Z789 79),(R u79 Z789 79)⟩,(R (R (R Z2502 u104 104) u108 108) u111 111),Z3632,(R Z4917 u48 48)⟩,⟨(R u92 Z1318 92),(R u63 Z2815 63),Z4000,Z5157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5163,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u19 Z1355 19),(R u127 Z2840 127),Z4016⟩,⟨⟨(R u79 Z335 79),(R Z5546 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1809,(R u127 Z3151 127),Z4366⟩,⟨⟨Z618,(R Z5869 u48 48),Z618,Z618⟩,(R u106 Z2167 106),Z3359,Z4698⟩,⟨⟨Z810,(R (R Z7696 u30 30) u94 94),Z810,Z810⟩,(R u113 Z2525 113),Z3661,(R Z4949 u86 86)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z5363 u36 36) u86 86),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,(R u92 (R u84 Z1435 84) 92),Z2935,(R Z4108 u48 48)⟩,⟨⟨(R u65 Z437 65),Z5584,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1912,Z3208,Z4468⟩,⟨⟨Z689,(R (R Z6994 u40 40) u104 104),Z689,Z689⟩,Z2229,Z3460,Z4743⟩,⟨⟨(R Z1071 u86 86),(R (R Z7729 u30 30) u94 94),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u113 Z2573 113),Z3756,(R Z5020 u36 36)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5409 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1497 u94 94) u95 95),Z2998,(R Z4176 u48 48)⟩,⟨⟨Z497,(R (R Z5757 u36 36) u48 48),Z497,Z497⟩,(R Z1948 u40 40),(R u127 Z3249 127),(R Z4539 u48 48)⟩,⟨⟨(R Z721 u94 94),(R (R Z7154 u40 40) u104 104),(R Z721 u94 94),(R Z721 u94 94)⟩,(R Z2344 u111 111),Z3531,Z4799⟩,⟨(R (R Z1181 u83 83) u95 95),(R u113 Z2739 113),Z3832,(R Z5076 u86 86)⟩⟩,⟨⟨⟨Z288,Z5479,Z288,Z288⟩,(R u113 (R u65 Z1704 65) 113),(R u127 Z3050 127),(R Z4302 u86 86)⟩,⟨⟨(R u79 Z544 79),(R Z5786 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1977,(R u127 Z3294 127),(R Z4607 u48 48)⟩,⟨⟨Z758,(R (R Z7584 u30 30) u94 94),Z758,Z758⟩,(R u106 Z2386 106),Z3594,(R (R Z4864 u36 36) u48 48)⟩,⟨Z1283,Z2793,Z3884,(R Z5111 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5187 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1371 92),(R u127 Z2849 127),Z4038⟩,⟨⟨(R u79 Z344 79),(R Z5555 u48 48),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1815,(R u127 Z3162 127),(R Z4408 u48 48)⟩,⟨⟨(R u15 Z632 15),(R (R Z6894 u40 40) u104 104),(R u15 Z632 15),(R u15 Z632 15)⟩,(R u106 Z2172 106),Z3392,(R Z4716 u48 48)⟩,⟨⟨(R (R (R u18 (R (R Z888 u2 2) u17 17) 18) u20 20) u50 50),(R (R Z7704 u30 30) u94 94),(R (R (R u18 (R (R Z888 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z888 u2 2) u17 17) 18) u20 20) u50 50)⟩,(R u113 Z2529 113),Z3680,(R Z4969 u36 36)⟩⟩,⟨⟨⟨(R (R (R u4 (R (R Z164 u2 2) u3 3) 4) u20 20) u36 36),(R (R Z5373 u36 36) u86 86),(R (R (R u4 (R (R Z164 u2 2) u3 3) 4) u20 20) u36 36),(R (R (R u4 (R (R Z164 u2 2) u3 3) 4) u20 20) u36 36)⟩,(R u92 (R u84 Z1440 84) 92),(R u113 Z2952 113),Z4130⟩,⟨⟨(R u65 Z449 65),(R Z5621 u48 48),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1924,Z3220,Z4490⟩,⟨⟨(R Z696 u30 30),(R (R Z7018 u40 40) u104 104),(R Z696 u30 30),(R Z696 u30 30)⟩,(R (R Z2240 u108 108) u111 111),Z3465,Z4749⟩,⟨⟨(R u18 Z1082 18),(R (R Z7752 u40 40) u104 104),(R u18 Z1082 18),(R u18 Z1082 18)⟩,(R u113 Z2634 113),Z3793,Z5027⟩⟩,⟨⟨⟨Z247,(R Z5415 u86 86),Z247,Z247⟩,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31),(R u106 Z3007 106),(R Z4258 u86 86)⟩,⟨⟨Z502,(R Z5765 u36 36),Z502,Z502⟩,Z1959,(R u127 Z3257 127),(R Z4560 u36 36)⟩,⟨⟨(R u15 Z727 15),(R (R Z7412 u30 30) u94 94),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2356,Z3540,Z4817⟩,⟨(R u88 Z1218 88),Z2756,Z3861,(R Z5080 u86 86)⟩⟩,⟨⟨⟨(R Z296 u86 86),Z5519,(R Z296 u86 86),(R Z296 u86 86)⟩,(R (R (R (R Z1736 u2 2) u36 36) u42 42) u50 50),(R u127 Z3062 127),Z4314⟩,⟨⟨(R u79 Z555 79),(R Z5803 u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,Z2016,(R u127 Z3299 127),Z4620⟩,⟨⟨(R u15 Z763 15),Z7604,(R u15 Z763 15),(R u15 Z763 15)⟩,Z2390,Z3614,(R Z4872 u48 48)⟩,⟨Z1288,(R Z2802 u86 86),(R Z3911 u86 86),(R Z5144 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5329 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u92 Z1426 92),Z2859,Z4062⟩,⟨⟨(R u88 Z382 88),(R Z5562 u48 48),(R u88 Z382 88),(R u88 Z382 88)⟩,(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),Z3177,Z4422⟩,⟨⟨(R u79 Z647 79),(R (R Z6982 u30 30) u94 94),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u106 Z2182 106),Z3412,Z4726⟩,⟨⟨Z1023,(R (R Z7711 u30 30) u94 94),Z1023,Z1023⟩,(R u113 Z2533 113),Z3697,Z4993⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5380 u36 36) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1470 u30 30) u31 31),(R u113 Z2958 113),Z4146⟩,⟨⟨Z460,(R (R Z5713 u36 36) u48 48),Z460,Z460⟩,Z1932,(R Z3227 u94 94),(R Z4500 u48 48)⟩,⟨⟨Z706,(R (R Z7071 u30 30) u94 94),Z706,Z706⟩,Z2300,Z3491,Z4757⟩,⟨(R (R Z1100 u24 24) u30 30),(R u52 (R (R (R Z2673 u20 20) u36 36) u50 50) 52),Z3800,Z5048⟩⟩,⟨⟨⟨Z263,Z5429,Z263,Z263⟩,(R u92 (R u88 Z1650 88) 92),(R u106 Z3011 106),(R (R Z4274 u36 36) u86 86)⟩,⟨⟨Z506,(R Z5778 u36 36),Z506,Z506⟩,Z1969,(R u63 Z3266 63),(R Z4580 u36 36)⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z7440 u30 30) u94 94),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,(R u106 Z2375 106),Z3572,Z4823⟩,⟨(R u88 (R Z1232 u86 86) 88),Z2769,Z3874,(R Z5085 u86 86)⟩⟩,⟨⟨⟨Z300,Z5533,Z300,Z300⟩,Z1761,(R u52 (R u44 Z3085 44) 52),Z4326⟩,⟨⟨Z565,(R Z5812 u48 48),Z565,Z565⟩,(R (R Z2028 u104 104) u111 111),Z3320,Z4638⟩,⟨⟨(R u79 Z786 79),Z7622,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2394,Z3618,(R Z4905 u86 86)⟩,⟨(R u18 Z1308 18),Z2806,Z3990,(R Z5154 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5337 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u92 (R u84 Z1431 84) 92),(R u88 Z2900 88),Z4086⟩,⟨⟨(R u1 Z415 1),Z5579,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1894,(R Z3200 u30 30),(R Z4456 u48 48)⟩,⟨⟨(R u79 Z658 79),(R (R Z6986 u30 30) u94 94),(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R u106 Z2186 106) u108 108),Z3452,Z4737⟩,⟨⟨Z1063,(R (R (R (R Z7717 u30 30) u40 40) u94 94) u104 104),Z1063,Z1063⟩,(R u113 Z2537 113),Z3735,Z5009⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5393 u48 48) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1492,(R (R Z2986 u42 42) u50 50),Z4158⟩,⟨⟨(R u106 Z489 106),(R Z5721 u48 48),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1942,(R u63 Z3234 63),(R Z4516 u36 36)⟩,⟨⟨Z715,(R (R (R (R Z7121 u30 30) u40 40) u94 94) u104 104),Z715,Z715⟩,Z2326,Z3498,(R Z4785 u86 86)⟩,⟨(R u88 Z1158 88),(R u113 Z2727 113),Z3827,Z5055⟩⟩,⟨⟨⟨Z277,(R Z5460 u48 48),Z277,Z277⟩,(R u49 (R u1 Z1678 1) 49),(R u63 Z3025 63),(R Z4290 u86 86)⟩,⟨⟨(R u15 Z524 15),(R Z5782 u36 36),(R u15 Z524 15),(R u15 Z524 15)⟩,(R Z1973 u104 104),(R u63 Z3273 63),Z4592⟩,⟨⟨(R u79 Z747 79),(R (R Z7473 u40 40) u104 104),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u106 Z2380 106),Z3579,(R Z4855 u48 48)⟩,⟨Z1239,Z2782,Z3879,(R Z5098 u48 48)⟩⟩,⟨⟨⟨(R u15 Z315 15),Z5539,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1799,Z3124,Z4350⟩,⟨⟨(R u44 (R u4 Z583 4) 44),(R Z5834 u48 48),(R u44 (R u4 Z583 4) 44),(R u44 (R u4 Z583 4) 44)⟩,(R u106 Z2110 106),Z3327,Z4688⟩,⟨⟨(R u79 Z791 79),(R (R (R (R Z7690 u30 30) u40 40) u94 94) u104 104),(R u79 Z791 79),(R u79 Z791 79)⟩,(R (R Z2503 u108 108) u111 111),Z3633,Z4918⟩,⟨Z1324,(R u63 Z2821 63),Z4002,Z5159⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17445 ok17445)
