import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s30953 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 1044936275599523896) (lf 57349)) (node (lf 12953329809) (lf 6862972507520915324956) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092566125265038) (lf 122606687084582) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528440393833) (lf 1098989367538212938) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 79174032212100) (lf 981891933633462330) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446959) (lf 92366493351976) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441748167) (lf 114362027737100) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105583) (lf 7674728314962298044424) (lf 2105583) (lf 2105583))) (node (node (lf 5570207763) (lf 756683909751963664) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119897) (lf 100063074762804) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843297) (lf 6375735338) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 9002839851673342902292) (lf 3375389) (lf 3375389))) (node (node (lf 10537361547) (lf 783718697226534936) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 1116994970491748410) (lf 1663171) (lf 1663171)) (node (lf 136355080093864) (lf 882810542673657912) (lf 136355080093864) (lf 136355080093864)) (node (lf 3162443) (lf 936846584397054000) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597575) (lf 107214061027352) (lf 936856480001851452) (lf 1597575)) (node (lf 127005338443943) (lf 819740901605031964) (lf 127005338443943) (lf 127005338443943)) (node (lf 12470512453668972421186) (lf 105012487651336) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 141303956283609) (lf 990910678095855704) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 15944059559941) (lf 1597552) (lf 15944059559941) (lf 15944059559941)) (node (lf 133602945163411) (lf 11275305000) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711885015) (lf 1004393986301149204) (lf 16711885015) (lf 16711885015)) (node (lf 8658067553) (lf 4026925068) (lf 8658067553) (lf 8658067553))) (node (node (lf 29138736029715) (lf 9664102416) (lf 29138736029715) (lf 29138736029715)) (node (lf 33539064487979) (lf 14362001460) (lf 33539064487979) (lf 33539064487979)) (node (lf 9445746397716005126304) (lf 127556167467050) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326247) (lf 9003001981259928535060) (lf 3326247) (lf 3326247))) (node (node (lf 33537050976269) (lf 105557411659800) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821735768159698950) (lf 1116998268758130752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454063665) (lf 107758515421244) (lf 62129454063665) (lf 62129454063665)) (node (lf 3424599) (lf 114354578489392) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1105927) (lf 963877533110681628) (lf 7674737355146901635140) (lf 1105927)) (node (lf 57727112241161) (lf 123155772080156) (lf 57727112241161) (lf 57727112241161)) (node (lf 16443482323) (lf 1004421473286946824) (lf 16443482323) (lf 16443482323)) (node (lf 8389615723) (lf 972852292208394248) (lf 8389615723) (lf 8389615723))) (node (node (lf 11745222795) (lf 136352529088632) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299797) (lf 8264961095818015064110) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675210) (lf 1004418175557320724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3285391) (lf 972886377069330444) (lf 3285391) (lf 3285391))) (node (node (lf 5838659603) (lf 864770301614358544) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860061) (lf 837769593765707830) (lf 68723570860061) (lf 68723570860061)) (node (lf 16242229442) (lf 111057050353712) (lf 16242229442) (lf 16242229442)) (node (lf 3424565) (lf 936839987327369254) (lf 3424565) (lf 3424565))) (node (node (lf 221207) (lf 102262903357464) (lf 221207) (lf 221207)) (node (lf 12175328519691862294538) (lf 136354072559706) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 891820484734795844) (lf 16443662547) (lf 16443662547)) (node (lf 3375457) (lf 1098989367538040880) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13356032135) (lf 113262784528436) (lf 8560262138778398425162) (lf 13356032135)) (node (lf 10994736874783047434250) (lf 85770229383196) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 990910679371776148) (lf 97862910623756) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 14020088513050675216444) (lf 828737101985349640) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 44533509398541) (lf 6715317483540607893520) (lf 44533509398541) (lf 44533509398541)) (node (lf 1515577) (lf 11677859886) (lf 1515577) (lf 1515577)) (node (lf 1810651) (lf 105014501015590) (lf 1810651) (lf 1810651)) (node (lf 3326221) (lf 81367887380500) (lf 3326221) (lf 3326221))) (node (node (lf 48932092846089) (lf 981863891926204432) (lf 48932092846089) (lf 48932092846089)) (node (lf 96716463925156082222497824) (lf 1116992771468492854) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16577781959) (lf 134155384815664) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 101159096746026) (lf 3408193) (lf 3408193))) (node (node (lf 1826959) (lf 113257214492696) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 1117005965339525198) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250566708) (lf 909835989198389318) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3309929) (lf 882803388063383602) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548869) (lf 3416479) (lf 7674737348549831868472) (lf 548869)) (node (lf 319523) (lf 783712104586002460) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 122608834625599) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528305946681) (lf 1004421478118785104) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1138699) (lf 107214866972730) (lf 1138699) (lf 1138699)) (node (lf 62125695639569) (lf 9150404808059149271080) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076798002144061571222) (lf 122609640030220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056431) (lf 7969930263337716285448) (lf 2056431) (lf 2056431))) (node (node (lf 5570453523) (lf 6715398548333900709904) (lf 5570453523) (lf 5570453523)) (node (lf 66524279021593) (lf 12482723892) (lf 66524279021593) (lf 66524279021593)) (node (lf 70925010313249) (lf 14965768234) (lf 70925010313249) (lf 70925010313249)) (node (lf 3522845) (lf 936830091722719252) (lf 3522845) (lf 3522845))) (node (node (lf 14698111123) (lf 11274616856) (lf 14698111123) (lf 14698111123)) (node (lf 178125514752004) (lf 123158187999296) (lf 178125514752004) (lf 178125514752004)) (node (lf 7181262891) (lf 1004411580903374904) (lf 7181262891) (lf 7181262891)) (node (lf 3342667) (lf 882806686598234160) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 107215269134360) (lf 972886377069330492) (lf 872488965)) (node (lf 127005875364007) (lf 8264979100320919928860) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698602707) (lf 105012487749640) (lf 14698602707) (lf 14698602707)) (node (lf 136905641107641) (lf 1099000919121363032) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1206980094170578948) (lf 1597564) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133053122240658) (lf 92367299149864) (lf 133053122240658) (lf 133053122240658)) (node (lf 1794139) (lf 1004400583371014164) (lf 1794139) (lf 1794139)) (node (lf 8658034753) (lf 120952453464076) (lf 8658034753) (lf 8658034753))) (node (node (lf 10182836931263069331474) (lf 79173159125008) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 94905178124558541550665754) (lf 16643981364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 105015306240048) (lf 942181) (lf 942181)) (node (lf 3309867) (lf 91263492030502) (lf 3309867) (lf 3309867))) (node (node (lf 85835946946058649289785356) (lf 123151745187864) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127008023044231) (lf 119860592590926) (lf 127008023044231) (lf 127008023044231)) (node (lf 13577380161132323012656) (lf 122609103093820) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3211609) (lf 127550328635440) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4764803079) (lf 107213658423336) (lf 7969939303522319876164) (lf 4764803079)) (node (lf 57728185999369) (lf 7896134290838605381660) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443400341) (lf 1099000913752653832) (lf 16443400341) (lf 16443400341)) (node (lf 8255135803) (lf 666607514862911496) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892968591) (lf 79168327057424) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 7084387489496965791790) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 990873288258060308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 747678905225494548) (lf 3350935) (lf 3350935))) (node (node (lf 12282159239) (lf 123154966773776) (lf 12282159239) (lf 12282159239)) (node (lf 68723570810909) (lf 9150449851752004452406) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 114355585286192) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 8560172046994641551398) (lf 3522871) (lf 3522871))) (node (node (lf 1319067) (lf 1116998268757737496) (lf 1319067) (lf 1319067)) (node (lf 14698504331) (lf 15033401440) (lf 14698504331) (lf 14698504331)) (node (lf 16846315731) (lf 936856481008582724) (lf 16846315731) (lf 16846315731)) (node (lf 3490145) (lf 1044949469739221040) (lf 3490145) (lf 3490145)))) (node (node (node (lf 22541129293831) (lf 13087244340) (lf 8560262142076933308496) (lf 22541129293831)) (node (lf 26941189316623) (lf 7084333443002902364200) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269854576788) (lf 122607894986764) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1056879) (lf 972852292208689160) (lf 1056879) (lf 1056879))) (node (node (lf 114908697059465) (lf 7600761199080276983824) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279136309) (lf 1008901981559586862) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101304989) (lf 1004411579695415334) (lf 15101304989) (lf 15101304989)) (node (lf 3522833) (lf 990873288056373268) (lf 3522833) (lf 3522833))) (node (node (lf 84628054252196339615170568) (lf 79173159616528) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115624272032) (lf 864793391358541882) (lf 106115624272032) (lf 106115624272032)) (node (lf 1908841) (lf 882810542271004722) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 111055640952874) (lf 3547567) (lf 3547567))) (node (node (lf 2214830097) (lf 117656066375704) (lf 2214830097) (lf 2214830097)) (node (lf 43435743043599) (lf 981902374833176662) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147447) (lf 1004421477447696454) (lf 8121147447) (lf 8121147447)) (node (lf 3482023) (lf 7969876243231931924530) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 7969930289725995352120) (lf 286739)) (node (lf 1376388) (lf 837755296490618908) (lf 1376388) (lf 1376388)) (node (lf 1513271053890756624) (lf 105012487356424) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 113643749955258445950812216) (lf 1044957723055947856) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 2885804043) (lf 1116999922857476160) (lf 2885804043) (lf 2885804043)) (node (lf 91882494649641645491159056) (lf 864783494948585512) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526963769431) (lf 120952655151116) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023615) (lf 828743699054886924) (lf 2023615) (lf 2023615))) (node (node (lf 14161191059) (lf 7895990169053459496976) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297257) (lf 12885426228) (lf 136901614297257) (lf 136901614297257)) (node (lf 106390194929471084095537184) (lf 122608834625578) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3473695) (lf 1098959680723976212) (lf 3473695) (lf 3473695))) (node (node (lf 8043618171440365453450) (lf 819750793317302296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613957) (lf 7896134310629814681664) (lf 1613957) (lf 1613957)) (node (lf 7449960527) (lf 972882535221231672) (lf 7449960527) (lf 7449960527)) (node (lf 3342673) (lf 945857082320945200) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 117660831105048) (lf 972891874627551292) (lf 4630618117)) (node (lf 1035927981128999046) (lf 8043645193033766928412) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14698569875) (lf 1004410478170505224) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812360920) (lf 1099005867393450088) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5301739535) (lf 1008923977362178134) (lf 5301739535) (lf 5301739535)) (node (lf 31339638579221) (lf 11677368366) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626206978123) (lf 882786897200971796) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249018081) (lf 101159096745996) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537312403) (lf 9150404794865009737744) (lf 10537312403) (lf 10537312403)) (node (lf 137451705688242) (lf 981902372551442484) (lf 137451705688242) (lf 137451705688242)) (node (lf 843843) (lf 12818284592) (lf 843843) (lf 843843)) (node (lf 3211569) (lf 972868784883105830) (lf 3211569) (lf 3211569))) (node (node (lf 87971467575444) (lf 864791188308672536) (lf 87971467575444) (lf 87971467575444)) (node (lf 1035945575395639430) (lf 13825441870) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852679251) (lf 118760074313788) (lf 7852679251) (lf 7852679251)) (node (lf 3440987) (lf 972885277557686320) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4765048839) (lf 13087653934) (lf 8560280149878373056580) (lf 4765048839)) (node (lf 101716168335497) (lf 8043744272225569259548) (lf 101716168335497) (lf 101716168335497)) (node (lf 16443449541) (lf 91265840758796) (lf 16443449541) (lf 16443449541)) (node (lf 138004951417018) (lf 8117233999950018412552) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 26939175854093) (lf 927820693310210064) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407757334) (lf 7896071250339426730030) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 105014500868134) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260681) (lf 9002758786880050085908) (lf 3260681) (lf 3260681))) (node (node (lf 13745439023113) (lf 8043708236831480463376) (lf 13745439023113) (lf 13745439023113)) (node (lf 516151) (lf 12214730806) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 118760074313776) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 4026925098) (lf 3391803) (lf 3391803))) (node (node (lf 1826977) (lf 14630469656) (lf 1826977) (lf 1826977)) (node (lf 1712331) (lf 8043744299713359953998) (lf 1712331) (lf 1712331)) (node (lf 2007157) (lf 990899676537126980) (lf 2007157) (lf 2007157)) (node (lf 3195235) (lf 990910671452045360) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9739988966106397196292) (lf 963877534855512118) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 104465350049934) (lf 783718701655769128) (lf 104465350049934) (lf 104465350049934)) (node (lf 48934106587159) (lf 107764957872140) (lf 48934106587159) (lf 48934106587159)) (node (lf 1007711) (lf 9002812823478508863496) (lf 1007711) (lf 1007711))) (node (node (lf 114358941237384) (lf 9150287701274697891856) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339772715033) (lf 95665834033198) (lf 31339772715033) (lf 31339772715033)) (node (lf 794719) (lf 1004418176765280294) (lf 794719) (lf 794719)) (node (lf 3277077) (lf 7674647256766074994708) (lf 3277077) (lf 3277077))) (node (node (lf 1946378259) (lf 864776894657298456) (lf 1946378259) (lf 1946378259)) (node (lf 1153027620231119008) (lf 136351925076026) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282160193960349040680) (lf 1004418177570586674) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260741) (lf 936856480001851434) (lf 3260741) (lf 3260741))) (node (node (lf 4362346521) (lf 123152819290136) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644900102929432590) (lf 119855089844314) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130775) (lf 1099000917913403462) (lf 16712130775) (lf 16712130775)) (node (lf 3277173) (lf 9003056040948131495986) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204357) (lf 107212047581200) (lf 8117540271112959230008) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1008892084880834588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123159329751184) (lf 860278797419986952) (lf 123159329751184) (lf 123159329751184)) (node (lf 136905775554745) (lf 990907373118521426) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13624270987) (lf 14631329882) (lf 13624270987) (lf 13624270987)) (node (lf 30240126951443) (lf 119858042454056) (lf 30240126951443) (lf 30240126951443)) (node (lf 1549304248956297302) (lf 127558314950668) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9445859000902036996286) (lf 1098959680723648524) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161240211) (lf 783705508321542160) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475176) (lf 105560632983604) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709622460577) (lf 114355585286186) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211559) (lf 7969930269934786052116) (lf 3211559) (lf 3211559))) (node (node (lf 51129237069837) (lf 95665028186136) (lf 51129237069837) (lf 51129237069837)) (node (lf 12027736550504854511682) (lf 963875880890449984) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911023) (lf 1044957721445335096) (lf 16040911023) (lf 16040911023)) (node (lf 3277139) (lf 1098979471933243440) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13221568645) (lf 136352529055768) (lf 972892974139195452) (lf 13221568645)) (node (lf 26940786663433) (lf 864776898684125212) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564352197) (lf 1004413776705437704) (lf 14564352197) (lf 14564352197)) (node (lf 9445854497302006923448) (lf 74770012012552) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 9731956875) (lf 119859854671962) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412501) (lf 95665833541678) (lf 64324987412501) (lf 64324987412501)) (node (lf 104575551798932480008470554) (lf 1004413777510744084) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3162371) (lf 114354578489356) (lf 3162371) (lf 3162371))) (node (node (lf 1677910023) (lf 7896071233846752313360) (lf 1677910023) (lf 1677910023)) (node (lf 35738222026781) (lf 123152819290164) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 122608700391472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195187) (lf 7305739406784581795878) (lf 3195187) (lf 3195187))) (node (node (lf 120956816408724) (lf 1116992771199516696) (lf 120956816408724) (lf 120956816408724)) (node (lf 58829979607051) (lf 136353804124246) (lf 58829979607051) (lf 58829979607051)) (node (lf 8255332403) (lf 127558314950716) (lf 8255332403) (lf 8255332403)) (node (lf 3244381) (lf 990900775847247920) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13355786375) (lf 107214866432052) (lf 8117540278809540624454) (lf 13355786375)) (node (lf 15637881001) (lf 1008892085954936860) (lf 15637881001) (lf 15637881001)) (node (lf 14832672917) (lf 14965620748) (lf 14832672917) (lf 14832672917)) (node (lf 14020102025499227619420) (lf 7231871349203642138632) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 44533509398543) (lf 79173158895632) (lf 44533509398543) (lf 44533509398543)) (node (lf 9076653869361651925158) (lf 864786794288775214) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846489067548) (lf 860285396503117862) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3195149) (lf 972858889278406676) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 963849492611383312) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564855) (lf 1008906379606097974) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 127556167467056) (lf 15638257863) (lf 15638257863)) (node (lf 3277117) (lf 118753161773098) (lf 3277117) (lf 3277117))) (node (node (lf 1826971) (lf 1015832) (lf 1826971) (lf 1826971)) (node (lf 1712325) (lf 8265123242996786741326) (lf 1712325) (lf 1712325)) (node (lf 13724936103172250681444) (lf 1044957722250641476) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3342691) (lf 1099005860212703280) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9740061028098951421956) (lf 1116999922186387510) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 35737416622121) (lf 864783491727261736) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038939215151174) (lf 108858027065356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 909375) (lf 8560117987306438590472) (lf 909375) (lf 909375))) (node (node (lf 1204243) (lf 6715371526736136437776) (lf 1204243) (lf 1204243)) (node (lf 35737953542169) (lf 12214255668) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843423) (lf 1044957720237375526) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 7453313349478921994260) (lf 3424537) (lf 3424537))) (node (node (lf 6107127819) (lf 1008892084880637976) (lf 6107127819) (lf 6107127819)) (node (lf 614467) (lf 9150566947541339553850) (lf 614467) (lf 614467)) (node (lf 136904835915945) (lf 1044957721042681906) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227975) (lf 1098989367538040874) (lf 3227975) (lf 3227975))) (node (node (lf 6510092321) (lf 92369446043676) (lf 6510092321) (lf 6510092321)) (node (lf 113813078204559) (lf 1117015861212676192) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781975) (lf 990902975072010314) (lf 16577781975) (lf 16577781975)) (node (lf 3424633) (lf 936849882932019256) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 1098979471933276216) (lf 90117)) (node (lf 15100813457) (lf 7084333436405832597532) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092016033906830) (lf 14965792816) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926621122665) (lf 1099000918181838922) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 92368171745412) (lf 1008913531397734458) (lf 92368171745412) (lf 92368171745412)) (node (lf 62125695688721) (lf 7084369471799921393704) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441649815) (lf 114355585286156) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105567) (lf 8560172030501967134728) (lf 2105567) (lf 2105567))) (node (node (lf 5570224147) (lf 9150341744470226436112) (lf 5570224147) (lf 5570224147)) (node (lf 35737953443865) (lf 1116992771199516724) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555800657) (lf 14965669930) (lf 53332555800657) (lf 53332555800657)) (node (lf 3391773) (lf 882786895388966932) (lf 3391773) (lf 3391773))) (node (node (lf 12550643867) (lf 92362466721816) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 113262583201856) (lf 1728707) (lf 1728707)) (node (lf 16644907176) (lf 882806688410271800) (lf 16644907176) (lf 16644907176)) (node (lf 3244363) (lf 972875381952888880) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 13086654488) (lf 945863679390810172) (lf 1204363)) (node (lf 100616656707719) (lf 7084387479601361141788) (lf 100616656707719) (lf 100616656707719)) (node (lf 12470404365078690807826) (lf 122604673695752) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 141303956283577) (lf 1004423677678944344) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9887580933094851559428) (lf 16644595832) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213598867) (lf 1008898683024703528) (lf 133603213598867) (lf 133603213598867)) (node (lf 136904298930391) (lf 122605478952980) (lf 136904298930391) (lf 136904298930391)) (node (lf 8658067521) (lf 107756703318028) (lf 8658067521) (lf 8658067521))) (node (node (lf 29139004497941) (lf 927820693310439440) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924949019) (lf 14630469684) (lf 67623924949019) (lf 67623924949019)) (node (lf 9445746397715736690848) (lf 127558314950698) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3162411) (lf 9003056024455457079316) (lf 3162411) (lf 3162411))) (node (node (lf 51129237020685) (lf 426008) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023109831) (lf 105561438683200) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577380161132323209296) (lf 122608700391484) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3490135) (lf 115454224334896) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1006706695) (lf 1008913529384468508) (lf 7969903274725300846660) (lf 1006706695)) (node (lf 31339370061833) (lf 10469900316) (lf 31339370061833) (lf 31339370061833)) (node (lf 14832787605) (lf 1004423672310235144) (lf 14832787605) (lf 14832787605)) (node (lf 8389615707) (lf 990866690986311688) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706443) (lf 702640708586242064) (lf 13892706443) (lf 13892706443)) (node (lf 11363716799950966136882) (lf 819750797209681966) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8191345281055680184474) (lf 972882532805312532) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293443) (lf 972891874627551244) (lf 3293443) (lf 3293443))) (node (node (lf 5838921751) (lf 113259361976336) (lf 5838921751) (lf 5838921751)) (node (lf 35738221977629) (lf 105565330604086) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852597349) (lf 122609103093808) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 972868784883204134) (lf 3359031) (lf 3359031))) (node (node (lf 221199) (lf 12885426200) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 14630748250) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662515) (lf 1004411581708681284) (lf 16443662515) (lf 16443662515)) (node (lf 3408225) (lf 945870276460675120) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7305658333200028598407) (lf 119859854393396) (lf 9002983996548232970314) (lf 7305658333200028598407)) (node (lf 10994736881380117200906) (lf 1116978477817331740) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1098999269854691476) (lf 122607492284428) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 14020102025498824769596) (lf 74770817613832) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 44533509398537) (lf 6862891436130552741904) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953558581) (lf 136351119769646) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853149) (lf 122606687060006) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 882786895388868628) (lf 3375377) (lf 3375377))) (node (node (lf 84626873552489231146975240) (lf 1008885488885170192) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 96718788228421268288241696) (lf 105565599039546) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 1004403883919212594) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 909828284765110314) (lf 3440961) (lf 3440961))) (node (node (lf 8191210140627507527822) (lf 1117005965339246616) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535523139655) (lf 113258020077646) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712114419) (lf 1004413780866187334) (lf 16712114419) (lf 16712114419)) (node (lf 3285391) (lf 936846584397135922) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 90119) (lf 3506557) (lf 7674755362948341383224) (lf 90119)) (node (lf 352291) (lf 9150368772665060474908) (lf 352291) (lf 352291)) (node (lf 62127843434513) (lf 122609640030271) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926621024345) (lf 990906273606893648) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1006739467) (lf 12885426211) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446929) (lf 102265856147496) (lf 62126769446929) (lf 62126769446929)) (node (lf 9076798002144061472918) (lf 118760074313740) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056415) (lf 8117504215927661133832) (lf 2056415) (lf 2056415))) (node (node (lf 10134659219) (lf 6862972500923845558288) (lf 10134659219) (lf 10134659219)) (node (lf 94300641405253634983526424) (lf 1008908577555300404) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 70925010280529) (lf 107764957872170) (lf 70925010280529) (lf 70925010280529)) (node (lf 3359007) (lf 972858889278554132) (lf 3359007) (lf 3359007))) (node (node (lf 12550627467) (lf 92366493253656) (lf 12550627467) (lf 12550627467)) (node (lf 1459221259480481796) (lf 12885819456) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1957999) (lf 1004413779926663224) (lf 1957999) (lf 1957999)) (node (lf 3490127) (lf 891813885987192880) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1409359877) (lf 286744) (lf 936859778536783932) (lf 1409359877)) (node (lf 819750800968704134) (lf 9150422815860589019164) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16309215443) (lf 122604673794056) (lf 16309215443) (lf 16309215443)) (node (lf 141303956185305) (lf 1044957723861254236) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1206980094371930116) (lf 113262784806990) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 133053390676114) (lf 819750793317351470) (lf 133053390676114) (lf 133053390676114)) (node (lf 51133398278219) (lf 1004403881905946644) (lf 51133398278219) (lf 51133398278219)) (node (lf 8657969249) (lf 127550328537100) (lf 8657969249) (lf 8657969249))) (node (node (lf 10182836929063844724740) (lf 7084369458605781860368) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550600218) (lf 1015860) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 827427) (lf 122607492284464) (lf 827427) (lf 827427)) (node (lf 3326251) (lf 882796790993518630) (lf 3326251) (lf 3326251))) (node (node (lf 85837127663781805736280084) (lf 7516618776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575865442498) (lf 123159127523406) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 111225898279995991730552880) (lf 114355585286204) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3277145) (lf 134148203708464) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2617368583) (lf 13087604776) (lf 8117540277710028996676) (lf 2617368583)) (node (lf 12416524455) (lf 8043708243428550230044) (lf 12416524455) (lf 12416524455)) (node (lf 14832836805) (lf 81370235961356) (lf 14832836805) (lf 14832836805)) (node (lf 16846315739) (lf 6789068426640514777096) (lf 16846315739) (lf 16846315739))) (node (node (lf 7600842263877932630150) (lf 819734300642705424) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93694038668630720082395158) (lf 837765195719196718) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 1004423673115541524) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 6789149498030877360148) (lf 3178761) (lf 3178761))) (node (node (lf 14429642887) (lf 9664593936) (lf 14429642887) (lf 14429642887)) (node (lf 11658900736126696718364) (lf 864791192335286326) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7449944167) (lf 122609505796144) (lf 7449944167) (lf 7449944167)) (node (lf 3178809) (lf 7969930279830390702118) (lf 3178809) (lf 3178809))) (node (node (lf 1319063) (lf 105561438289944) (lf 1319063) (lf 1319063)) (node (lf 981897982089117834) (lf 16643981424) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315699) (lf 1004417079266902084) (lf 16846315699) (lf 16846315699)) (node (lf 3514795) (lf 1098992666072973360) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13745036271621) (lf 878304194132918326) (lf 9002983999846767853648) (lf 13745036271621)) (node (lf 91276186993368266130636814) (lf 95668786282536) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1761367) (lf 12818284556) (lf 1761367) (lf 1761367)) (node (lf 1056863) (lf 990866690986606600) (lf 1056863) (lf 1056863))) (node (node (lf 114909770817673) (lf 8043483056850111528976) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953558569) (lf 9150593962542034059310) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101304989) (lf 909832139229970470) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 1098959680723877908) (lf 3178773) (lf 3178773))) (node (node (lf 84628054252200188107210760) (lf 1116971880747565072) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 140750441922744) (lf 119859250413626) (lf 140750441922744) (lf 140750441922744)) (node (lf 66527500754985) (lf 1004410480989077554) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178821) (lf 114354578489386) (lf 3178821) (lf 3178821))) (node (node (lf 4362346525) (lf 1008926169741606936) (lf 4362346525) (lf 4362346525)) (node (lf 61028197556239) (lf 1008923971792142422) (lf 61028197556239) (lf 61028197556239)) (node (lf 7986667575) (lf 1004423676470984774) (lf 7986667575) (lf 7986667575)) (node (lf 3506545) (lf 9002893911361545863218) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 8117504242315940200504) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 864776894657495068) (lf 1368103) (lf 1368103)) (node (lf 15101206735) (lf 74773166129160) (lf 15101206735) (lf 15101206735)) (node (lf 113643491687329514818043960) (lf 1098992666073096272) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2885902347) (lf 13826023502) (lf 2885902347) (lf 2885902347)) (node (lf 11216124835161333628944) (lf 9150449844055423057960) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 53332287348761) (lf 122610311200780) (lf 53332287348761) (lf 53332287348761)) (node (lf 1958111) (lf 81367887151116) (lf 1958111) (lf 1958111))) (node (node (lf 12013723795) (lf 8264925050528321617936) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184553) (lf 963875879145439284) (lf 136902151184553) (lf 136902151184553)) (node (lf 106390194929471084095471648) (lf 111063492804650) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490079) (lf 7674728321559367811092) (lf 3490079) (lf 3490079))) (node (node (lf 1286173) (lf 864786790262095896) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 8043708263219759530048) (lf 1630279) (lf 1630279)) (node (lf 7449960495) (lf 1004421476508172344) (lf 7449960495) (lf 7449960495)) (node (lf 3162451) (lf 972878680487821360) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630683653) (lf 119859854393368) (lf 990906273405468732) (lf 4630683653)) (node (lf 1035927981531652230) (lf 8265006121918684200988) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133605092909203) (lf 891817738707189768) (lf 133605092909203) (lf 133605092909203)) (node (lf 9445854497302812360888) (lf 666607512983797768) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5301723147) (lf 1117010368419266646) (lf 5301723147) (lf 5301723147)) (node (lf 64325255864371) (lf 981880382318608430) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398212635) (lf 1004410478975811604) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018049) (lf 936849882931986444) (lf 17249018049) (lf 17249018049))) (node (node (lf 10537312389) (lf 819734305340571664) (lf 10537312389) (lf 10537312389)) (node (lf 1126004372998078618) (lf 1008923970718318644) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 843811) (lf 14965768240) (lf 843811) (lf 843811)) (node (lf 3244337) (lf 1044926379994775590) (lf 3244337) (lf 3244337))) (node (node (lf 990879889489084564) (lf 12214255640) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489704943750) (lf 119861129461846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679219) (lf 122610042732604) (lf 7852679219) (lf 7852679219)) (node (lf 3490139) (lf 1044942872669356080) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9597689991) (lf 1116999921649516590) (lf 9003002007648207601732) (lf 9597689991)) (node (lf 128105521160359) (lf 8265105201110486532124) (lf 128105521160359) (lf 128105521160359)) (node (lf 14564237461) (lf 122606686879756) (lf 14564237461) (lf 14564237461)) (node (lf 68727732084829) (lf 9002677715489687502856) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 44531361898509) (lf 1008885487810838544) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107957927) (lf 8265006131814288850990) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 122606686912550) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293449) (lf 828743699055067156) (lf 3293449) (lf 3293449))) (node (node (lf 48929945346069) (lf 927820695592353808) (lf 48929945346069) (lf 48929945346069)) (node (lf 516143) (lf 136351656640566) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 122610042732592) (lf 6912794663) (lf 6912794663)) (node (lf 3440955) (lf 107756703318058) (lf 3440955) (lf 3440955))) (node (node (lf 1269911) (lf 15033171992) (lf 1269911) (lf 1269911)) (node (lf 1663173) (lf 8265105228598277226574) (lf 1663173) (lf 1663173)) (node (lf 68727597867123) (lf 1004423676336767044) (lf 68727597867123) (lf 68727597867123)) (node (lf 3228003) (lf 1044953867785797680) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9740061023700435124228) (lf 981891933365026870) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130854635823270) (lf 9150368779262130241576) (lf 130854635823270) (lf 130854635823270)) (node (lf 65426915254343) (lf 107758515421196) (lf 65426915254343) (lf 65426915254343)) (node (lf 974959) (lf 828737102253850632) (lf 974959) (lf 974959))) (node (node (lf 114359947894926) (lf 702640715028725776) (lf 114359947894926) (lf 114359947894926)) (node (lf 66524279136297) (lf 1116988373421981742) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 1004421475300212774) (lf 778331) (lf 778331)) (node (lf 3293461) (lf 828743699323617300) (lf 3293461) (lf 3293461))) (node (node (lf 1946378251) (lf 10469212184) (lf 1946378251) (lf 1946378251)) (node (lf 1597507) (lf 12483264570) (lf 1597507) (lf 1597507)) (node (lf 13282196222757368004648) (lf 972882534818578482) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293509) (lf 972886377069330474) (lf 3293509) (lf 3293509))) (node (node (lf 6509830169) (lf 1117015860944044056) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644899552838074382) (lf 1117012562677792858) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712130743) (lf 936859779543466058) (lf 16712130743) (lf 16712130743)) (node (lf 3309941) (lf 882806686598266936) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1597573) (lf 13087408144) (lf 8560262128882793775160) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 85769423585308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 1004393985495842824) (lf 1728595) (lf 1728595)) (node (lf 136905775456473) (lf 1004423677276291154) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13624369291) (lf 15033983072) (lf 13624369291) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 123156577386536) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1549291054346977304) (lf 134148203995148) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2105473) (lf 91262686642188) (lf 2105473) (lf 2105473))) (node (node (lf 14161436819) (lf 819734300642934800) (lf 14161436819) (lf 14161436819)) (node (lf 1116998273120780456) (lf 1116998268757737524) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9445746397716005191888) (lf 122609640030250) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227943) (lf 8117504222524730900500) (lf 3227943) (lf 3227943))) (node (node (lf 51131384569883) (lf 1116988373152940056) (lf 51131384569883) (lf 51131384569883)) (node (lf 12027664488512300269574) (lf 1008911877164236864) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040714415) (lf 1098979471933300792) (lf 16040714415) (lf 16040714415)) (node (lf 3293523) (lf 107756703416368) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1220741) (lf 13087244312) (lf 990910671452045372) (lf 1220741)) (node (lf 57727649128487) (lf 113260167282716) (lf 57727649128487) (lf 57727649128487)) (node (lf 16443449555) (lf 936853734980976648) (lf 16443449555) (lf 16443449555)) (node (lf 9445854496202495295672) (lf 828737101985054728) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 9731956871) (lf 1117015865977405536) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286613) (lf 6863008546213539004462) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961242) (lf 936830092729516052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3187075) (lf 118753161871372) (lf 3187075) (lf 3187075))) (node (node (lf 3691192343) (lf 8265006115321614434320) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 123153624596532) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 108864469516336) (lf 1990887) (lf 1990887)) (node (lf 3227955) (lf 7969822193439333613606) (lf 3227955) (lf 3227955))) (node (node (lf 120957017759892) (lf 864793387331960856) (lf 120957017759892) (lf 120957017759892)) (node (lf 12175328519692063694914) (lf 14362312790) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7718199347) (lf 134148203995196) (lf 7718199347) (lf 7718199347)) (node (lf 3277149) (lf 936859778536783920) (lf 3277149) (lf 3277149)))) (node (node (node (lf 11208351879) (lf 107215269134388) (lf 9003002008747719229510) (lf 11208351879)) (node (lf 15637749897) (lf 9150593952646429409308) (lf 15637749897) (lf 15637749897)) (node (lf 16443482261) (lf 12818186252) (lf 16443482261) (lf 16443482261)) (node (lf 14020102025499227619388) (lf 8560036922513145774088) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 18143082815497) (lf 6198808649475800924176) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651925142) (lf 117659421818926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1004400584578973734) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 1098959680723828756) (lf 3244301) (lf 3244301))) (node (node (lf 31337759285257) (lf 9150548910053085855760) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 9150593966940080570422) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 127558314950704) (lf 15638257831) (lf 15638257831)) (node (lf 3326269) (lf 120952453464106) (lf 3326269) (lf 3326269))) (node (node (lf 1237135) (lf 963883575726948376) (lf 1237135) (lf 1237135)) (node (lf 1810641) (lf 981897975981359182) (lf 1810641) (lf 1810641)) (node (lf 13724936103172250681396) (lf 1098986074036666436) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3178857) (lf 828760191998033970) (lf 3178857) (lf 3178857)))) (node (node (node (lf 92918464454791) (lf 107214598537270) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941189333009) (lf 11274715176) (lf 26941189333009) (lf 26941189333009)) (node (lf 103366625961301253300994070) (lf 122608834625548) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 115457138689183988937637950) (lf 936823494652952584) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1543675923) (lf 7084306408210998558736) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023605) (lf 963870381587218484) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 1098983323579875366) (lf 1827035) (lf 1827035)) (node (lf 3490073) (lf 7674674278363839266836) (lf 3490073) (lf 3490073))) (node (node (lf 6107389979) (lf 85769423388696) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 1008908578629353530) (lf 680003) (lf 680003)) (node (lf 16644907238) (lf 1099000916571226162) (lf 16644907238) (lf 16644907238)) (node (lf 3260743) (lf 972891874627551274) (lf 3260743) (lf 3260743))) (node (node (lf 10805813393) (lf 8264898035527627112476) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092566125297862) (lf 136347764326512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781943) (lf 1004423676739420234) (lf 16577781943) (lf 16577781943)) (node (lf 3449251) (lf 945857082320977976) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 7674728341350577111096) (lf 155653)) (node (lf 15101075617) (lf 95667980976156) (lf 15101075617) (lf 15101075617)) (node (lf 1712209) (lf 14965792828) (lf 1712209) (lf 1712209)) (node (lf 66528306077785) (lf 945870277333106768) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 92368641532038) (lf 107214866874426) (lf 92368641532038) (lf 92368641532038)) (node (lf 35737416572945) (lf 100066832859176) (lf 35737416572945) (lf 35737416572945)) (node (lf 9076798002144061571270) (lf 122609505796108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105535) (lf 7969885227341442498568) (lf 2105535) (lf 2105535))) (node (node (lf 3422773267) (lf 756683910557270032) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023593) (lf 100063880069172) (lf 66524816023593) (lf 66524816023593)) (node (lf 70925010313305) (lf 122607492284458) (lf 70925010313305) (lf 70925010313305)) (node (lf 3440925) (lf 891794094777925652) (lf 3440925) (lf 3440925))) (node (node (lf 14698127515) (lf 819747494782369816) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 117660629778496) (lf 1613893) (lf 1613893)) (node (lf 7449960523) (lf 1004410481391730744) (lf 7449960523) (lf 7449960523)) (node (lf 3260747) (lf 1098976173398310960) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597587) (lf 107214597963800) (lf 972885277557686332) (lf 1597587)) (node (lf 127005875314855) (lf 102265050841116) (lf 127005875314855) (lf 127005875314855)) (node (lf 12470512451469747699730) (lf 1004400582565707784) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905641238745) (lf 1044957723592818776) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1206973497100812292) (lf 1015843) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 102266796662930) (lf 9150593959243499175976) (lf 102266796662930) (lf 102266796662930)) (node (lf 16711950553) (lf 105013292957716) (lf 16711950553) (lf 16711950553)) (node (lf 8658034801) (lf 114354578391052) (lf 8658034801) (lf 8658034801))) (node (node (lf 29138736029701) (lf 1008885487811067920) (lf 29138736029701) (lf 29138736029701)) (node (lf 67623924883483) (lf 15033172020) (lf 67623924883483) (lf 67623924883483)) (node (lf 843877) (lf 134148203995178) (lf 843877) (lf 843877)) (node (lf 3195179) (lf 909818389160345638) (lf 3195179) (lf 3195179))) (node (node (lf 51131384569877) (lf 117653515960344) (lf 51131384569877) (lf 51131384569877)) (node (lf 118211393151111) (lf 1116998269026631744) (lf 118211393151111) (lf 118211393151111)) (node (lf 13577380161132323209264) (lf 122608834625596) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3539287) (lf 118753161871408) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1543577607) (lf 1116999920441557020) (lf 8560226106682844512324) (lf 1543577607)) (node (lf 57728186064937) (lf 136349911810076) (lf 57728186064937) (lf 57728186064937)) (node (lf 16443400389) (lf 1044940126038065160) (lf 16443400389) (lf 16443400389)) (node (lf 8389615675) (lf 1044909887320064008) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222791) (lf 756683904919994384) (lf 11745222791) (lf 11745222791)) (node (lf 11363716799950966136852) (lf 9150404811357684154414) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9224371956933029675162) (lf 972858889748545556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 990906273405468684) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 117657408552976) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311925) (lf 8265006136212335362102) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258181) (lf 114354578513968) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 990883183661121574) (lf 3424567) (lf 3424567))) (node (node (lf 188431) (lf 1008911876090232856) (lf 188431) (lf 188431)) (node (lf 14698537163) (lf 15033303136) (lf 14698537163) (lf 14698537163)) (node (lf 16577880275) (lf 909834883244310596) (lf 16577880275) (lf 16577880275)) (node (lf 3440993) (lf 972891874627551280) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122313) (lf 123158389325876) (lf 7969939310119389642832) (lf 1122313)) (node (lf 1433647) (lf 783718697629237288) (lf 1433647) (lf 1433647)) (node (lf 1098997070428668052) (lf 105015708942348) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1056891) (lf 882780298319101960) (lf 1056891) (lf 1056891))) (node (node (lf 82209907429036952849072140) (lf 7084252365015470014480) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772813353) (lf 11677958190) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853149) (lf 882810541465698342) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 936830091722620948) (lf 3457297) (lf 3457297))) (node (node (lf 84628054144109948558278664) (lf 9150593946049359642640) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 96718788228421268288176160) (lf 8265006138411358617658) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15503777959) (lf 105015306321970) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 936849882931986474) (lf 3506497) (lf 3506497))) (node (node (lf 1318945) (lf 113258019799064) (lf 1318945) (lf 1318945)) (node (lf 61028331806791) (lf 8265123247394833252438) (lf 61028331806791) (lf 61028331806791)) (node (lf 16645005554) (lf 936857586962661446) (lf 16645005554) (lf 16645005554)) (node (lf 3375473) (lf 1098976173398392882) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 155655) (lf 3539325) (lf 7969903268128231079992) (lf 155655)) (node (lf 417827) (lf 783712105391308828) (lf 417827) (lf 417827)) (node (lf 62128917192721) (lf 122610042732607) (lf 62128917192721) (lf 62128917192721)) (node (lf 66527500640313) (lf 1004423677142073424) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2885787659) (lf 12885450816) (lf 2885787659) (lf 2885787659)) (node (lf 11215908654132681310224) (lf 105564391079976) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9076798001593970114710) (lf 118753631862796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023663) (lf 9002947931467330224136) (lf 2023663) (lf 2023663))) (node (node (lf 10403094675) (lf 7084333429808762830864) (lf 10403094675) (lf 10403094675)) (node (lf 106115288719529) (lf 102262098051124) (lf 106115288719529) (lf 106115288719529)) (node (lf 106390194929471084095537232) (lf 122608700391466) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3408159) (lf 990873288056471572) (lf 3408159) (lf 3408159))) (node (node (lf 14698111115) (lf 1116985074618007576) (lf 14698111115) (lf 14698111115)) (node (lf 1459221259480481796) (lf 136352327729216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211023) (lf 1004417078461595704) (lf 7584211023) (lf 7584211023)) (node (lf 3178833) (lf 909828284765110320) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 1597464) (lf 972888576092618812) (lf 4630585349)) (node (lf 1035927981531660455) (lf 837755300919853084) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14430134419) (lf 882810539452432392) (lf 14430134419) (lf 14430134419)) (node (lf 141303956185273) (lf 1098999263142862940) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1171471) (lf 113262784905294) (lf 1171471) (lf 1171471)) (node (lf 1089973376620322962) (lf 837765192095268910) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 67626206978131) (lf 122605479100436) (lf 67626206978131) (lf 67626206978131)) (node (lf 8657969217) (lf 828760191729549324) (lf 8657969217) (lf 8657969217))) (node (node (lf 10182836931262867980292) (lf 100065222246416) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001260109979) (lf 1008919572671742004) (lf 138001260109979) (lf 138001260109979)) (node (lf 876647) (lf 105015708942384) (lf 876647) (lf 876647)) (node (lf 3359023) (lf 891803990382477350) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663781805736280076) (lf 136347495333912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 963883583311200390) (lf 13825343566) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13577380161131920359472) (lf 122609505796156) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3359067) (lf 891820483057057840) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764852231) (lf 95661001654307) (lf 8560262135479863541828) (lf 4764852231)) (node (lf 11342766217) (lf 8265069172313467502620) (lf 11342766217) (lf 11342766217)) (node (lf 16443482329) (lf 122605478772748) (lf 16443482329) (lf 16443482329)) (node (lf 16846315707) (lf 666607515668217864) (lf 16846315707) (lf 16846315707))) (node (node (lf 1187857) (lf 864770297587499024) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 837765196524503086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057755) (lf 1044957719029415956) (lf 68725987057755) (lf 68725987057755)) (node (lf 3211529) (lf 747678906030800916) (lf 3211529) (lf 3211529))) (node (node (lf 14429905047) (lf 136349106503696) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 113261912113206) (lf 532543) (lf 532543)) (node (lf 7986815079) (lf 115461539381296) (lf 7986815079) (lf 7986815079)) (node (lf 3309881) (lf 9002947947960004640806) (lf 3309881) (lf 3309881))) (node (node (lf 1319055) (lf 13825064984) (lf 1319055) (lf 1319055)) (node (lf 14027415749) (lf 1015920) (lf 14027415749) (lf 14027415749)) (node (lf 16309182643) (lf 1004418178778546244) (lf 16309182643) (lf 16309182643)) (node (lf 3539297) (lf 972892974139195440) (lf 3539297) (lf 3539297)))) (node (node (node (lf 22541666230281) (lf 13087719478) (lf 9003056057440805912656) (lf 22541666230281)) (node (lf 91277957943850287122169870) (lf 7600842277067709333544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106587207) (lf 6375833612) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007735) (lf 1044909887320358920) (lf 1007735) (lf 1007735))) (node (node (lf 87970662170760) (lf 8264843985735028801552) (lf 87970662170760) (lf 87970662170760)) (node (lf 35737953558553) (lf 1008901982364893230) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810589) (lf 1004413778718703654) (lf 1810589) (lf 1810589)) (node (lf 3195157) (lf 6789203541226405904404) (lf 3195157) (lf 3195157))) (node (node (lf 84628054252200188107194376) (lf 756690501989793816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1153027620231119008) (lf 123157785346106) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528037642281) (lf 1004411580500721714) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195205) (lf 120952453562410) (lf 3195205) (lf 3195205))) (node (node (lf 6509830173) (lf 1117012562409111576) (lf 6509830173) (lf 6509830173)) (node (lf 61028197523471) (lf 1008923972597448790) (lf 61028197523471) (lf 61028197523471)) (node (lf 16712130803) (lf 1044943978019749958) (lf 16712130803) (lf 16712130803)) (node (lf 3539313) (lf 9002902918560800620594) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 8560226100085774745656) (lf 1106053)) (node (lf 30239724216359) (lf 10469408796) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027448465) (lf 122604673400840) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445145505848) (lf 1099000918584492112) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5033385995) (lf 14362001443) (lf 5033385995) (lf 5033385995)) (node (lf 1466419) (lf 113260972589096) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 127556167467020) (lf 66526426882073) (lf 66526426882073)) (node (lf 1958079) (lf 936830091722391564) (lf 1958079) (lf 1958079))) (node (node (lf 14161207443) (lf 783705507516235792) (lf 14161207443) (lf 14161207443)) (node (lf 105565532897448) (lf 981890277923356724) (lf 105565532897448) (lf 105565532897448)) (node (lf 106390194929471083827036192) (lf 122609103093802) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3522847) (lf 9002893894868871446548) (lf 3522847) (lf 3522847))) (node (node (lf 15944730714125) (lf 11677319192) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687948871) (lf 8043744292016778559552) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449731119) (lf 1004423675531460664) (lf 7449731119) (lf 7449731119)) (node (lf 3195219) (lf 990893079265738800) (lf 3195219) (lf 3195219)))) (node (node (node (lf 10000343173) (lf 123158389325848) (lf 1044949469739221052) (lf 10000343173)) (node (lf 1384489) (lf 864776897878818844) (lf 1384489) (lf 1384489)) (node (lf 8929206034056095482002) (lf 1004411577682149384) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302812229816) (lf 747672307484426248) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5301723143) (lf 1008926176385433690) (lf 5301723143) (lf 5301723143)) (node (lf 33538661834773) (lf 1008901980485484590) (lf 33538661834773) (lf 33538661834773)) (node (lf 50033349713947) (lf 1004411578487455764) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248821441) (lf 972878680487821324) (lf 17248821441) (lf 17248821441))) (node (node (lf 85771907383428) (lf 102264245534736) (lf 85771907383428) (lf 85771907383428)) (node (lf 137451705688218) (lf 1008926169741606964) (lf 137451705688218) (lf 137451705688218)) (node (lf 942187) (lf 107764957872176) (lf 942187) (lf 942187)) (node (lf 3309873) (lf 9002812839971183280166) (lf 3309873) (lf 3309873))) (node (node (lf 990879889489084564) (lf 1008906378532012056) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 58829979639883) (lf 123159664394326) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986896979) (lf 120952655151164) (lf 7986896979) (lf 7986896979)) (node (lf 3539291) (lf 936857579513495600) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10134560903) (lf 107214061666350) (lf 7969903275824812474438) (lf 10134560903)) (node (lf 128104447402121) (lf 981870488190664732) (lf 128104447402121) (lf 128104447402121)) (node (lf 16443449493) (lf 12818137100) (lf 16443449493) (lf 16443449493)) (node (lf 70926889558109) (lf 747672308155727880) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 26939175854089) (lf 79172353589264) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617327796375) (lf 864786793483468846) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567320846489067610) (lf 105014500917286) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3326217) (lf 81367887331348) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346057) (lf 9150512881256066826256) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581247) (lf 12214829110) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 120959097602096) (lf 16040927463) (lf 16040927463)) (node (lf 3506491) (lf 111055640854570) (lf 3506491) (lf 3506491))) (node (node (lf 1269903) (lf 917528) (lf 1269903) (lf 1269903)) (node (lf 1810635) (lf 9150548944137946316878) (lf 1810635) (lf 1810635)) (node (lf 68727597867061) (lf 1044942878508122180) (lf 68727597867061) (lf 68727597867061)) (node (lf 3260771) (lf 1098997064119550000) (lf 3260771) (lf 3260771)))) (node (node (node (lf 9740061028098481635332) (lf 1008913531129298998) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130854635823246) (lf 783718702461075496) (lf 130854635823246) (lf 130854635823246)) (node (lf 48934106488855) (lf 122608700391436) (lf 48934106488855) (lf 48934106488855)) (node (lf 974943) (lf 7674674271766769500168) (lf 974943) (lf 974943))) (node (node (lf 936836693155233928) (lf 6420223621556246741008) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524279136281) (lf 837769590141796404) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 990896932522786854) (lf 778327) (lf 778327)) (node (lf 3326229) (lf 7231952420594004721684) (lf 3326229) (lf 3326229))) (node (node (lf 3959660571) (lf 963856087935844376) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 8043744288718243676218) (lf 565315) (lf 565315)) (node (lf 13282196226605860044840) (lf 1004423675128807474) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3342661) (lf 972888576092618794) (lf 3342661) (lf 3342661))) (node (node (lf 4362346513) (lf 123153624596504) (lf 4362346513) (lf 4362346513)) (node (lf 114912858300615) (lf 1117015860944175200) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880279) (lf 1004418179181199434) (lf 16577880279) (lf 16577880279)) (node (lf 3252619) (lf 891813885987225656) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 107212048400400) (lf 9003002001051137835064) (lf 1138823)) (node (lf 100617059377319) (lf 85770228891676) (lf 100617059377319) (lf 100617059377319)) (node (lf 63228026216531) (lf 105012487602184) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905775325369) (lf 1044957723190165586) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 111061010333835) (lf 917539) (lf 111061010333835) (lf 111061010333835)) (node (lf 92487031319405306755432466) (lf 11275206696) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1549304248486510616) (lf 134155384815628) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8658067577) (lf 972868784883023884) (lf 8658067577) (lf 8658067577))) (node (node (lf 1220629) (lf 837748699420852240) (lf 1220629) (lf 1220629)) (node (lf 136352328261800) (lf 105561438289972) (lf 136352328261800) (lf 136352328261800)) (node (lf 8302034753247350751392) (lf 118760074313770) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260711) (lf 9002947938064399990804) (lf 3260711) (lf 3260711))) (node (node (lf 51129505521685) (lf 100059182432280) (lf 51129505521685) (lf 51129505521685)) (node (lf 12027736546106338197510) (lf 9150593972437638709312) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407076245678) (lf 1099000916973879352) (lf 131407076245678) (lf 131407076245678)) (node (lf 3342675) (lf 108856349261872) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221666949) (lf 878301993364799516) (lf 1044953867785797692) (lf 13221666949)) (node (lf 31338833174537) (lf 117658213859356) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564352149) (lf 1004417075240370184) (lf 14564352149) (lf 14564352149)) (node (lf 2056315) (lf 74770817318920) (lf 2056315) (lf 2056315))) (node (node (lf 11745239183) (lf 136352529055856) (lf 11745239183) (lf 11745239183)) (node (lf 64325524332597) (lf 7084369475098456277038) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357895706) (lf 1004417076045676564) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3219847) (lf 127550328635404) (lf 3219847) (lf 3219847))) (node (node (lf 5838675991) (lf 864770300809052176) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504349) (lf 8322416692) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892547) (lf 122608834625584) (lf 1892547) (lf 1892547)) (node (lf 3309875) (lf 8560118003799113007142) (lf 3309875) (lf 3309875))) (node (node (lf 270359) (lf 12482723864) (lf 270359) (lf 270359)) (node (lf 12175256455500754599946) (lf 123159932829786) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896691) (lf 134155384815676) (lf 16577896691) (lf 16577896691)) (node (lf 3342685) (lf 972888576092618800) (lf 3342685) (lf 3342685)))) (node (node (node (lf 13355835527) (lf 426019) (lf 7969930299621600002122) (lf 13355835527)) (node (lf 1044936279962468488) (lf 1008892086760243228) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16443285653) (lf 6375735308) (lf 16443285653) (lf 16443285653)) (node (lf 114852675792889672658288700) (lf 74770012258312) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 26939175837705) (lf 6420169578360718196752) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651826838) (lf 119858445107246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 860288695038050342) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 801722100888240148) (lf 3260685) (lf 3260685))) (node (node (lf 48929945329673) (lf 963849493416689680) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 1116992771199991862) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 134153237332016) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 134148203610154) (lf 3350935) (lf 3350935))) (node (node (lf 1826967) (lf 981897974504865816) (lf 1826967) (lf 1826967)) (node (lf 1810629) (lf 9150593980134220103758) (lf 1810629) (lf 1810629)) (node (lf 13724918087124272316468) (lf 1098986069003329604) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3211625) (lf 7674674294856513683506) (lf 3211625) (lf 3211625)))) (node (node (node (lf 92918464454789) (lf 13087752250) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695688745) (lf 981877083783725096) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215151126) (lf 111063492804620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105595) (lf 972852292208787464) (lf 2105595) (lf 2105595))) (node (node (lf 1812111379) (lf 92368640737296) (lf 1812111379) (lf 1812111379)) (node (lf 31339638497305) (lf 981884780365135924) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827031) (lf 1099000915765919782) (lf 1827031) (lf 1827031)) (node (lf 3522841) (lf 8117396136133673811988) (lf 3522841) (lf 3522841))) (node (node (lf 85232590957988797898440714) (lf 1116978477548142616) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1614019) (lf 1008908579434659898) (lf 1614019) (lf 1614019)) (node (lf 136355080093864) (lf 105015708975160) (lf 136355080093864) (lf 136355080093864)) (node (lf 3293511) (lf 828760191729549360) (lf 3293511) (lf 3293511))) (node (node (lf 12953329821) (lf 783712100559470620) (lf 12953329821) (lf 12953329821)) (node (lf 8191291231262545068174) (lf 122604673818632) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577650871) (lf 1044946177043005514) (lf 16577650871) (lf 16577650871)) (node (lf 3506553) (lf 972878680487854136) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 7969876246530466807864) (lf 286725)) (node (lf 1008911880453062800) (lf 8264925057125391384604) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 62128917192783) (lf 122608700391487) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528306077753) (lf 1004418179583852624) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 92368641532036) (lf 1116999922454822970) (lf 92368641532036) (lf 92368641532036)) (node (lf 62126769446953) (lf 819747498674798632) (lf 62126769446953) (lf 62126769446953)) (node (lf 8191327264458147414166) (lf 115455096930316) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056439) (lf 7969903241739952013320) (lf 2056439) (lf 2056439))) (node (node (lf 5570256915) (lf 783705503489703952) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023577) (lf 864793387331960884) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555800609) (lf 12818284586) (lf 53332555800609) (lf 53332555800609)) (node (lf 3490077) (lf 909808493555843092) (lf 3490077) (lf 3490077))) (node (node (lf 12550627475) (lf 864783491727163416) (lf 12550627475) (lf 12550627475)) (node (lf 178127595151426) (lf 119859653066816) (lf 178127595151426) (lf 178127595151426)) (node (lf 8255266891) (lf 891817741928415288) (lf 8255266891) (lf 8255266891)) (node (lf 3293515) (lf 101159096746032) (lf 3293515) (lf 3293515)))) (node (node (node (lf 873778601320824964) (lf 107214866432024) (lf 990899676335603772) (lf 873778601320824964)) (node (lf 100617059360903) (lf 8043618171436002656284) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512453668770955282) (lf 1004403881100640264) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905641238713) (lf 1098997069152944216) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1206980094371930122) (lf 1015875) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 133053390700723) (lf 1116985074618597416) (lf 133053390700723) (lf 133053390700723)) (node (lf 136354476007638) (lf 122605479002132) (lf 136354476007638) (lf 136354476007638)) (node (lf 8658034785) (lf 118753161773068) (lf 8658034785) (lf 8658034785))) (node (node (lf 10182728842672787832836) (lf 79172353818640) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550665770) (lf 917556) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876645) (lf 134155384815658) (lf 876645) (lf 876645)) (node (lf 3244331) (lf 828753594659766310) (lf 3244331) (lf 3244331))) (node (node (lf 51131384569869) (lf 119852807651352) (lf 51131384569869) (lf 51131384569869)) (node (lf 127007486173319) (lf 117661569302606) (lf 127007486173319) (lf 127007486173319)) (node (lf 13577312605488242360368) (lf 111057050353724) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3178841) (lf 120952453562416) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2617319431) (lf 107212853706780) (lf 9002947964452679057476) (lf 2617319431)) (node (lf 57727649128457) (lf 10469998620) (lf 57727649128457) (lf 57727649128457)) (node (lf 14161584277) (lf 1044957718224109576) (lf 14161584277) (lf 14161584277)) (node (lf 8255332443) (lf 6124985639985762959368) (lf 8255332443) (lf 8255332443))) (node (node (lf 13892706439) (lf 783705503086870544) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 819750798014988334) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1004421474092253204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326211) (lf 1044956066809085964) (lf 3326211) (lf 3326211))) (node (node (lf 14429642899) (lf 119856431841296) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311901) (lf 864791191529979958) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 114362027737136) (lf 7852564549) (lf 7852564549)) (node (lf 3506487) (lf 7674728331454972461094) (lf 3506487) (lf 3506487))) (node (node (lf 86441664369572614215221262) (lf 105560632983576) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893197963) (lf 136354475212896) (lf 13893197963) (lf 13893197963)) (node (lf 16577880243) (lf 1004413780731969604) (lf 16577880243) (lf 16577880243)) (node (lf 3473761) (lf 990906273405468720) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13745036271623) (lf 13087146036) (lf 8117540284307098763344) (lf 13745036271623)) (node (lf 26941189349415) (lf 6715398561528040243240) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098999269451923604) (lf 101161445556236) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1056887) (lf 936823494652854280) (lf 1056887) (lf 1056887))) (node (node (lf 82209907429036952849072136) (lf 85771570872336) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339772813337) (lf 963865985285799982) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843421) (lf 1004410480183771174) (lf 1843421) (lf 1843421)) (node (lf 3490065) (lf 972858889278455828) (lf 3490065) (lf 3490065))) (node (node (lf 84628054252200188107210772) (lf 1116971880479064080) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 96718788228421268019740704) (lf 864793390553235514) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9076870068535266164902) (lf 122607492366386) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522881) (lf 972878680487821354) (lf 3522881) (lf 3522881))) (node (node (lf 2214830105) (lf 981902372551442456) (lf 2214830105) (lf 2214830105)) (node (lf 61028197556295) (lf 9150566962934502342742) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147479) (lf 1004418178912763974) (lf 8121147479) (lf 8121147479)) (node (lf 3457393) (lf 7674728338052042227762) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 7748569360841078079544) (lf 155659)) (node (lf 1384581) (lf 819740897712701468) (lf 1384581) (lf 1384581)) (node (lf 1513262256791076880) (lf 127558314950719) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 113643749955258445950943288) (lf 1044949475577888848) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5033271307) (lf 13087801408) (lf 5033271307) (lf 5033271307)) (node (lf 11216124826914795094032) (lf 8265006128515753967656) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1777753) (lf 122610042732556) (lf 1777753) (lf 1777753)) (node (lf 2023647) (lf 81367081844748) (lf 2023647) (lf 2023647))) (node (node (lf 12013707411) (lf 95667175669776) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 102262903357492) (lf 136902151184567) (lf 136902151184567)) (node (lf 106389051217826615441096736) (lf 108864469516330) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3440927) (lf 1044916484390223892) (lf 3440927) (lf 3440927))) (node (node (lf 14698373275) (lf 95661001654296) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259480481796) (lf 12885917760) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584210991) (lf 1004418177973239864) (lf 7584210991) (lf 7584210991)) (node (lf 3211601) (lf 936849882931986480) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 113262784528408) (lf 945870276460675132) (lf 1409392645)) (node (lf 1035923583082487942) (lf 105563585773596) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16309248211) (lf 882780300131205128) (lf 16309248211) (lf 16309248211)) (node (lf 136904835801273) (lf 1099000919389798492) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3154255887) (lf 981902379597906006) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286643) (lf 864786790262145070) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278171) (lf 882810540257738772) (lf 51133398278171) (lf 51133398278171)) (node (lf 8657838145) (lf 1098976173398310924) (lf 8657838145) (lf 8657838145))) (node (node (lf 10182836931263069331460) (lf 819734304535265296) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 104466155454618) (lf 113257214492724) (lf 104466155454618) (lf 104466155454618)) (node (lf 942183) (lf 122607894986800) (lf 942183) (lf 942183)) (node (lf 3178801) (lf 936839987327270950) (lf 3178801) (lf 3178801))) (node (node (lf 85837127663781805736230924) (lf 8321925144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035941177349128326) (lf 136353267253326) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990771) (lf 122609640030268) (lf 1990771) (lf 1990771)) (node (lf 3391835) (lf 936856480001851440) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764917767) (lf 95662008336430) (lf 9002983993249698086980) (lf 4764917767)) (node (lf 15637749927) (lf 927827292662120476) (lf 15637749927) (lf 15637749927)) (node (lf 14832836757) (lf 105014500835340) (lf 14832836757) (lf 14832836757)) (node (lf 16846119099) (lf 7674512142180183867400) (lf 16846119099) (lf 16846119099))) (node (node (lf 9346855575561) (lf 9663873040) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 105564793733166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 1099000914557960212) (lf 53332555816989) (lf 53332555816989)) (node (lf 3227913) (lf 7969741118750436147220) (lf 3227913) (lf 3227913))) (node (node (lf 963870385950048390) (lf 9664692240) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516155) (lf 123157516910646) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 122609640030256) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 101158828245034) (lf 3359035) (lf 3359035))) (node (node (lf 1564833) (lf 14362001432) (lf 1564833) (lf 1564833)) (node (lf 14832771275) (lf 16644014200) (lf 14832771275) (lf 14832771275)) (node (lf 9224480056519836713138) (lf 1004421477313478724) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3162467) (lf 1098993765584617520) (lf 3162467) (lf 3162467)))) (node (node (node (lf 79790579942186610048679940) (lf 927848737836482614) (lf 9003056061838852423768) (lf 79790579942186610048679940)) (node (lf 91277957943850287122137102) (lf 8264925063722461151272) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65426915254355) (lf 14965768204) (lf 65426915254355) (lf 65426915254355)) (node (lf 1007727) (lf 6789203534629336137736) (lf 1007727) (lf 1007727))) (node (node (lf 936836693155233928) (lf 702640714223419408) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524816023607) (lf 1116988373153480750) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 1004417077253636134) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 801722101559345172) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 783712100156669976) (lf 1269787) (lf 1269787)) (node (lf 140750441922720) (lf 12483166266) (lf 140750441922720) (lf 140750441922720)) (node (lf 13282196226605860044900) (lf 1004413779524010034) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227973) (lf 909834881834975274) (lf 3227973) (lf 3227973))) (node (node (lf 2214797329) (lf 119855089664024) (lf 2214797329) (lf 2214797329)) (node (lf 100949364644900102929465358) (lf 9150593986731289870426) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130791) (lf 1044957722384859206) (lf 16712130791) (lf 16712130791)) (node (lf 3178869) (lf 9002947954557074407474) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 9002947957855609290808) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 981870486713958428) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15101206673) (lf 1004384089891045384) (lf 15101206673) (lf 15101206673)) (node (lf 113643749955257345633878072) (lf 1004421478253002834) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5033517067) (lf 14362894422) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 117659019165736) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769369) (lf 127550328922124) (lf 66526963769369) (lf 66526963769369)) (node (lf 1827007) (lf 1044916484389896204) (lf 1827007) (lf 1827007))) (node (node (lf 12013756563) (lf 9150368766067990708240) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 1008911876090232884) (lf 136352328261814) (lf 136352328261814)) (node (lf 141302345441489) (lf 114362027737130) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162407) (lf 7969903248337021779988) (lf 3162407) (lf 3162407))) (node (node (lf 51129237069845) (lf 1008901980485435416) (lf 51129237069845) (lf 51129237069845)) (node (lf 47834057990151) (lf 8265105220901695832128) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911055) (lf 1044940129259290680) (lf 16040911055) (lf 16040911055)) (node (lf 3227987) (lf 1044936275599491120) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1122437) (lf 13087146008) (lf 1098992666072973372) (lf 1122437)) (node (lf 31339370061863) (lf 9150449837458353291292) (lf 31339370061863) (lf 31339370061863)) (node (lf 14832836819) (lf 909832137216704520) (lf 14832836819) (lf 14832836819)) (node (lf 9187586568371679461560) (lf 74769609359368) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5301985295) (lf 1117012567442522202) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299827) (lf 95665028235310) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626072694811) (lf 909808494965243924) (lf 67626072694811) (lf 67626072694811)) (node (lf 141303889002688) (lf 990893079265738764) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1237015) (lf 105562780467216) (lf 1237015) (lf 1237015)) (node (lf 35738222026805) (lf 119854284357684) (lf 35738222026805) (lf 35738222026805)) (node (lf 876579) (lf 107758515421232) (lf 876579) (lf 876579)) (node (lf 3162419) (lf 828753594928267302) (lf 3162419) (lf 3162419))) (node (node (lf 120957017759898) (lf 100063074762776) (lf 120957017759898) (lf 120957017759898)) (node (lf 50033081278475) (lf 14362214486) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255332435) (lf 127556167467068) (lf 8255332435) (lf 8255332435)) (node (lf 3178845) (lf 972886377069330480) (lf 3178845) (lf 3178845)))) (node (node (node (lf 11208302727) (lf 107214597963828) (lf 7969939304621831503942) (lf 11208302727)) (node (lf 12416524425) (lf 9150566931048665137180) (lf 12416524425) (lf 12416524425)) (node (lf 16443482309) (lf 6375686156) (lf 16443482309) (lf 16443482309)) (node (lf 68727329235005) (lf 6789149491433807593480) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 44531361898505) (lf 1116971880478343184) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010591510958326464662) (lf 9150449847353957941294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567305453124927516) (lf 122606686961702) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3178765) (lf 909808493555695636) (lf 3178765) (lf 3178765))) (node (node (lf 48932092846103) (lf 8265105194513416765456) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564859) (lf 8043708257722201391158) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 122610311200816) (lf 16577798375) (lf 16577798375)) (node (lf 3522875) (lf 114354578391082) (lf 3522875) (lf 3522875))) (node (node (lf 1564827) (lf 16643981336) (lf 1564827) (lf 1564827)) (node (lf 14832771269) (lf 963883578277150798) (lf 14832771269) (lf 14832771269)) (node (lf 66528306044981) (lf 1044942872669577284) (lf 66528306044981) (lf 66528306044981)) (node (lf 3309923) (lf 1044956066809086000) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9740061028098951421958) (lf 107214598438966) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1071961176664227982) (lf 819747494782468136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 47834326425623) (lf 108864469516300) (lf 47834326425623) (lf 47834326425623)) (node (lf 909407) (lf 7969822176946659196936) (lf 909407) (lf 909407))) (node (node (lf 114359947894920) (lf 756683905725431824) (lf 114359947894920) (lf 114359947894920)) (node (lf 35737953542185) (lf 864791188308672564) (lf 35737953542185) (lf 35737953542185)) (node (lf 778319) (lf 1004423674323501094) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 7305739396888977145876) (lf 3375385) (lf 3375385))) (node (node (lf 6107144219) (lf 981870486713761816) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 8265105217603160948794) (lf 581699) (lf 581699)) (node (lf 13282196226605860028456) (lf 1044940128856637490) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162439) (lf 1044946171204288554) (lf 3162439) (lf 3162439))) (node (node (lf 6509830161) (lf 136347495825432) (lf 6509830161) (lf 6509830161)) (node (lf 131405666967751) (lf 123153624727648) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880247) (lf 1004421477716131914) (lf 16577880247) (lf 16577880247)) (node (lf 3375481) (lf 909828284765143096) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204359) (lf 107212852920344) (lf 891820483057057852) (lf 1204359)) (node (lf 96218610196615) (lf 100066027552796) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033618214931) (lf 122604673646600) (lf 50033618214931) (lf 50033618214931)) (node (lf 141303956283625) (lf 1099000918718709842) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944059559947) (lf 917571) (lf 15944059559947) (lf 15944059559947)) (node (lf 133603213631667) (lf 136350717116456) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101272279) (lf 860278798225293332) (lf 15101272279) (lf 15101272279)) (node (lf 8658067569) (lf 101158828245004) (lf 8658067569) (lf 8658067569))) (node (node (lf 15944596496403) (lf 864770297587728400) (lf 15944596496403) (lf 15944596496403)) (node (lf 1531963) (lf 13825065012) (lf 1531963) (lf 1531963)) (node (lf 9445746397716005191840) (lf 122610311200810) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3309863) (lf 8560280123490093989908) (lf 3309863) (lf 3309863))) (node (node (lf 51129505521677) (lf 102258474123288) (lf 51129505521677) (lf 51129505521677)) (node (lf 12027736550504384708614) (lf 1008911877969543232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856913489) (lf 107764957872188) (lf 62129856913489) (lf 62129856913489)) (node (lf 3359063) (lf 111055640952880) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1613957) (lf 13087506460) (lf 1044956066809086012) (lf 1613957)) (node (lf 57728185999399) (lf 119857237147676) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832787653) (lf 1004418174752014344) (lf 14832787653) (lf 14832787653)) (node (lf 8389615731) (lf 882780298318807048) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892722831) (lf 13087244400) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864341) (lf 100067235512366) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139091) (lf 945837291984273428) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227907) (lf 936856480001851404) (lf 3227907) (lf 3227907))) (node (node (lf 3691175955) (lf 9150449830861283524624) (lf 3691175955) (lf 3691175955)) (node (lf 68723570860085) (lf 102266795671606) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990851) (lf 111063492804656) (lf 1990851) (lf 1990851)) (node (lf 3375413) (lf 882796790993616934) (lf 3375413) (lf 3375413))) (node (node (lf 778273) (lf 963872580610506776) (lf 778273) (lf 778273)) (node (lf 12175328513094792527882) (lf 14630649946) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 891820491177246788) (lf 16846332147) (lf 16846332147)) (node (lf 3318163) (lf 990902974870536240) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 1597492) (lf 7969939306820854759498) (lf 13355901063)) (node (lf 10994520702000933650442) (lf 1116978477548830748) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1098999269854691524) (lf 14965669900) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 14020102025499227422780) (lf 909801896485928968) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 44531361882121) (lf 702640710196887568) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 123156980039726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977949) (lf 1004403883113906214) (lf 123709890977949) (lf 123709890977949)) (node (lf 3293453) (lf 828743699055116308) (lf 3293453) (lf 3293453))) (node (node (lf 48932092846101) (lf 981863891120898064) (lf 48932092846101) (lf 48932092846101)) (node (lf 35738222010417) (lf 100063880544310) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911015) (lf 134148203995184) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 1098976173398310954) (lf 3375425) (lf 3375425))) (node (node (lf 1564815) (lf 1008919572671741976) (lf 1564815) (lf 1564815)) (node (lf 120960239354052) (lf 1008919574550937678) (lf 120960239354052) (lf 120960239354052)) (node (lf 13724936101522781798452) (lf 1099000917779185732) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3260777) (lf 9002839868166017318962) (lf 3260777) (lf 3260777)))) (node (node (node (lf 756683911430455428) (lf 927848738104918074) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 35737416622097) (lf 1008898681950601256) (lf 35737416622097) (lf 35737416622097)) (node (lf 103367511432038939215052822) (lf 111057050353676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105591) (lf 990866690986704904) (lf 2105591) (lf 2105591))) (node (node (lf 3422724115) (lf 8264898028930557345808) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119913) (lf 1008906378532012084) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827023) (lf 12818186282) (lf 1827023) (lf 1827023)) (node (lf 3244315) (lf 8560117993903508357140) (lf 3244315) (lf 3244315))) (node (node (lf 10537361555) (lf 85770228695064) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 102262903799866) (lf 1630403) (lf 1630403)) (node (lf 15638249640) (lf 122607895019576) (lf 15638249640) (lf 15638249640)) (node (lf 3342663) (lf 97860561813552) (lf 3342663) (lf 3342663))) (node (node (lf 15100813469) (lf 6715398554930970476572) (lf 15100813469) (lf 15100813469)) (node (lf 8781650092566125297806) (lf 122605479125012) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2039929) (lf 1044957722653294666) (lf 2039929) (lf 2039929)) (node (lf 3539321) (lf 990893079265771576) (lf 3539321) (lf 3539321)))))))
set_option maxRecDepth 524288 in
private def p30953 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191432e87c110221d3c15c8329869e0ca2195c34f065512ee27984ba88f313d423c447d89ea11f223dc4f508f511fe27a847e87e713dc1f943f189ee0fc21dec37907790f061bc83c087770de41dd442786f6109a288c4f10a211436278850c8a1f13c4287513b83f244ea549c24d152543be2b290eea1ff07dc87f50dd8d5e4372131c58904c545a61009102a1eb173487a50c186ea430286cc1ff21b1436e1a790da8d9b0ddc36650e189f64382139c35b04e5100e27f8402898313ec26043cb87020f2a1fec4ff07f90fee27f83fa880313fc20042d986b20b6216ec35905b90b7e1ac82dea2cf0d5c198432f86ae0cba21ac38308690ec61bf83b0891b13f4246448b89fa122a244c4fd09110b5e1ac82d685b70d6416d5165818242221d9c37f07650ebe1bf83ae87570dfc1d543ad86fe0eb2242c4fd0909121e27e848686d70d541b5436986aa0da228fc4f90a3d132627d84c8898b13ec26244c389f6130a263c4fb098d147627c851c8a3713e428d452189f214828a3c37f228d42ee27e90baa1930d64864516382ce45863e286f98ff61be2386c70d038d457e019838ea2bb443c1c7515b8a7617928acc7470f471f2c3d147458ff61d128abd0a9053545561159153802a08428a8c5dd229f0e3c8a6c7730fe5452e07f838ca2931bcc3f9514780c215941d95145818a0304013513b89e21abc2884ee99dd23e9c0d08ea89d9f3b3c89d898905da2a1289dc30322753b3e4e18b4305e22a3274ec175035539460f687cd03561c263b487088a2b13c428a4e339d9e3d0c0d08e9c95071f143fcc7fb0ff126c64d88a83130e0bbc4c24a83860e0bd454149b186120bcc18289b095132a2472881a5034e38ca728ce510342390a8a1c55b0af92a267268e3d034639fa1c6c375006604ac887838c931b2a244c6514187060df42324b4993ae01b44a6433386ae0cca549c03700ae01fa395c75d0e552a26549830305da2a22549ca9305e22d224c6c9b9131a0bac4e4513f80ae08c22b1c5630abe1a6214dc20d053544f61418ad6a27726cc17589c2a273153c024857300ea44de3f086d38f7e1b4a89ac37f0ab20eba3f2c55b04591cb63f2872ca26702bc137433586ae0cd2898c183036d44be34e85d50cb944b60fd80f284ef0d6c13b512b86aa07f41b451298a8a15ca12fc20b011a097a893c273224b16642a0512388da1272890c49509262f1a88fc5450719447639186d69c7738ec73080df1d3d38ee07080e31c752c6e76f8e6102ba3e4a581d087223a2c6c57b830716052c6e17682f51635447684389ad133a0bbc4d0511b807604d288cc6870cfa18e288bc69f0cb9426e1bc85892136098a88ac3570b7e170c19842638416025c13151138b8211823b9c7bf0ee5444601f82108de71efc379510f8eea1bd63ae86f4a21b14ec32850918aca42421b6c3550d6a08141b6510b8d6a105c2905109881a1aac2c787c70fd21f9c2d451078d6a08141b751058b1e0d4c14180af04d9440e05e80f2a2031a8c1b150ff89e21aac2068512a1fb08041b750fb86fe13fc27e83b28a471ad42914737812e098207bc8010e6d03c607b81cd01e143e601d8210921b09f4143890c8a4713e41028522a1ef02fc07750f5823610d2167c351059d43ce31d876ca1e300b40148ebea1bb0d3486e438b805a0e2a877c2d3212143b6013909305420b6a875c8110e5943a60e781df01dd439e3e190e590121c0a1b8c35506e1438e10080f687ff13fc06483fea1c3192c21784c4a1bf1d943e4c7cb0f9143760fc8366a1b719240bd8328a1b313e4274851ea1af084401f803b08d143562e6811b0551434e05e81bb840203b20dcc1b9039206ea868c2b901fe04b2366c55300a20e7a31dc8030d9918de31d867f0c6d433e0c98134a19b1e7c40886f6870f0dd41c3438f86ea0e3a865c03701011b0636087f10bbd43262fe814d05b5431e06e80a48f031e04400876aa18b39dc06e8f92a187007400b8080a183151c019838ea17f172c32782aaa17b040409650bb8bfa053424450b983da071c288870b10221f0285bc37b0b62040421346f18fc61bc285ac1c70f5e202438650b38f02200436b50b1827a179c0b58615215f1bec3e587fc810f07340e582770d1a0b72042c087002a0212856c4f90a4542ae8558134a14b001c00290a4a157043408581e2a1531cdc40087ee87ff166c1ff427586b609d2853c4ff0b36100a852c5b305351c8627f83fe8d931b24390477d8f7e1df23f2c8110fc91dde40087808d771aec3bb472390021c8a3ccc6c10f31428e2a7839c8fbb15cc35ec6bd0fb942862b9852f0bb1427e1278210a13b1e0c3fa87968e331c644018738a1370efc394c6c50e511e1e401871884e30d6c13846c58d8a1e1a38bc8010e2d1cee39d87278fea1c9a84cc5510ae5425e3e386e58fd21b9284ac1470296009a849c149028a009a1b7c35506dd42460308230a11f1d3c408880486cb0d341b2508d821e0aa2845c07b00fa009a844c6850d0209d2843d08721120c0417489b0a113421c5a482e71391421e17d82e305f226e2842c10f2107170c15450818396074c0db507f839a07540db507d85a60c5a83dc53b053e08ca83cc6850cfa060c1995077821e009c29f82aa92170a2c485507585f20bec41c507385020a2c48b438986ea0e22838c1f906c5) (ReplayFast.packedGroup 6 0x20a929c6a703e6125c8d5425384a61602928c1f1068a1a8c17c8362a49f0d5c0c181e2a49b060c19a524b929a2f2c2058baea49313b48d491d7004d2f862038bae92ab25545fa896708122f824aac955081a102c5ee495592ca101c4aa52478b3603242005243929a490c5e552238286488a922c3c707bd490e2068bc68ea31d443b051f9a3f20e3a8bfc1f922fd44160fa91050d5a43ac3af8366a483050c2f581c70e8e0b3a387c70f01c91b8e0fb84f101ce1b8c37286c70f8e054c28a470588521222068c175069e07a438281a901a2037437f86f902c51c1638287010df21b1c06a8162a47f011c10d52258b36489291ec12303ce06aa91dc6430cbd48e614185a8a41f483c0d55237852e436a916c143245948d608782a4a467053424552318a2248be868865ca45b13d41a785eb052e0b3c3a4867aa45710d423351958d424652113c277043e089c18c5229a28a09da910d22108521a1c262522787060e042615225819209da911c5eb059d488621484c309120f2484a521f8f82144a90ec0352437020490cc01f026948561e29214a42f1ad429052158cfa1a04263921383aa1c825bcc6450c862de2904c30d06e219fc3409208a4231c240d6520f8e0e1d52906c6b509ce1482406c1750c8a20340d6520b8a8a0e3a381c4d30e05481e10e827304e21a349035209843a09dc903c1db05b9481615382a5022e4382901c429217548062b28061076144ce0649132a3ff0e3c8fec0a523f71b843ba51f98ae647de35e876ca3eb0194109856904b9473e1ab91cea3e700d48518026a3e3434428851ef8df21d8c1b351ed830a137c0db447b892604f428a847b0f421f128f5c7af0f8547a61b281ad23cf1c1c3b251e589d644c28f1c25921f147868dc836f039207348db51df8d1209d20bfc17f0302422a195c175065547760bf8181004d0cae1a0832aa3b704ec0b551d9830a06da387c6e50e1d475e0bf81310369475628a916102d9474e12790f8a3a317d434c51cf8c9a0ccc2e3c5c70d3147362ca826ca39707f489851c98d0209da8e3c765238b1f2428a51c3830646da8e0c031015146fe02c8080a37b0d1c3518364a1db0d0487651bb89a61a8428951b98cfa1a0419a81d504e944261419108a36f09d43448334a36b05d4195c645065546ce1b291b18cbe46be3f18760a35b1f543d0847ea31306148c4516fa2de16a28d5c51522c205aa8d4c1330365469e16e8b02a34b43ac37151a380fa03c28d0c36322da05aa8cfd09305b9467605b83f0a337193c26450ed8c8a134c35090eca2fb1034145917ca3330d948c180e4854719340c382a306651c36872870c901b197c384c7091019465e05e912ca32b43b428951938ab608ba8c8c13d02d542e60ff90b8a31f0614263518d83aa03ba8c5c17709a2190c25e5189878a131a8c3c3c50cd3063c32784c68b5b1a3424545a78b5a19a42d351858d5a0d928c1c6e70ec9460605e8274a2ff1abc1b2517d8d5e0d948bdd0df0a2545e63b387eca2ef01448bac6b90ed545ce10184170a4145c601b8210a2df1fac28a516d8df61d928b5c5130fd71f243f551338b3609d2137c59504dd1ba607386e90b55449e01b8082a23f1e643b8510b8c8612ea880c51121db197c868c7e30f85425e87f909701cd42e62758520a1631dcc38847138e561c4a851c05300aa078a850c6c30e21426e0e387d68dd31ba43f650718a8e45424d8c0b101cd2636350890d89a6144240bc11b0b9a0aaa40ac35921d9204e27890b89023150c850480f86b6449a404c4952161201e016911e9007025c84d480186a644ca198c35b06611fee4d8898c8feb0a2448647f189f2442a3f4c34d22010e2e1ba838a8e6f162439b4087839e021a3e5c37721451efe01990d086cf0d341b3426d86a609b2130c20b04c10f0e1bc83c28a2713c4289439986ee0e621cfc377073d0b461a882d08437082410d42178412085a10cc209043109be1a9826e84d70d4c13543bf86f20efa166c35105990b2e1a882ca864f0d3c193429d841a0a723d9c34d20e10d8e1a6836286c30d341b0476980660e22212c37b08490e6e1bb839a873b0ddc1ce43a186ee0e82210c37b0841108e1bd8422897313cc25c44bd89e612f21f7c4f707dd1c2e3b4870a8ecf1da43b347578ed21d5a3a4c7690e911bf63b486fc8dd31da437441c78f96071a383c7cb0e0d1e2e3e5878a8ebb1f2c3d946e78f961b9a37dc7cb0df5004e3ae80128eb71d743ad46e18eba1b8236ac75d0da91b0e3df86c28dbf1efc36f479b8f7e1e6a3f3c7e90fcd1d063fd87408f431fec3d047e39012201a3d7c8090f5d1d4640487508fa720443e946c790221b1a3d6c8110f591e7e408879e8e9f20443a7474390221d0a3ecc7e30fe11eee3f187ba8f571f8c3d547598fc61d620bec7f502f91ee63fa87b88f071fd43c147338fea1cca36dc7f50db51ea640187a88f1f200c3c7473190061cc238ac8010e291ae640086b88f2720043c9467b902e19ea3ebc8150cf51f56409867a8fa7203c33d45398faa14e23e8c7d30a711f3e3e885388e2b1f3c29c47138fb214e2388c7d70a71071e38981c68e1f1c440e3470b8e2a071a37fc70f038d1b1e38581c682fb1bfc0be40138d8e004a361c6c300251afe35f80128d731ae4009470383da13c428987c310121c0c0ba81ab100e)) (q (ReplayFast.packedGroup 6 0x30ce62d83d307b20bac9528235186630da62dc2eb254a1f946168d3525b631c406e87e10dbe4b6261bc1df039e03b43f282eb258630dc6088c3b98b632040718c7c986f0bac96189531a8e01cc36786db25b130ce17592a503be073c07692c3186e0f4c61d83d9186530ee608804918ed30de61680491b7d30ce17592a52586254c0248dbf05d64b0c6f281df0d2a100434281cf07ba148494c495383be1a542008c33184230ec61b85a101c20f8c4a94d8781e6168407089529a770bac1ad835922a90c6e17592a5070a1f9417592dd0636311461092d7071e1dac3ba876d0e461b8435e92fd0ae2168461d83d1183a30dc6088589012e0294141826086370bac1ac835b25f64be417583850fca4b741c592c31b0e34ec97282eb070a1f9496e838b0eea1b54024831b00e5361e97c82eb070a1f9496e838b0eda1af43ba86e125864c0c68782eb25860d641ad83551bc215c42bb8549045a092c9718d869bc30bac96185a11bca0f446f08c77012e431a981d2f905d60e143f292dd07161db435e87750daa0d6c1aa80490a9e01cc2b8930185064bfe1458acea5f30bac1c287e525ba0e2c3ba86d5258637b46ac804925fe4be403952ff85d64bf61ac835b25f708d48aa4c6585060a2c4c9431b85d60e143f292dd07161db435e92c306b20d54632824b063617fc9588d5925f3037464a47e585d60d641ad824f0fc94bde1aa8b02a5eb00b41c790f300e54bce3be87108e2716243898262a5e3092401687750eda1b5435e807505ea44a2972c54f06b20d543b686bd22524b8e2ff8b02a5b74b0c6df854f0496360411a92dd0ae6181c96d4c659b0e34b4632804925c94b7697892e325ba3482971c35906b6092c8aa52dda5e2365c96e8d7725c636da978c35906b615142a1915525b7092c6c08d9f1a164b6c971c2af25c54a9612692a4a5df04f492b92eda15e059a396c28324721cb440052eb8fb21772974c04900e94aa69548b10a5cf181c59452e581ba01ca971c35706422c22970d1fb19e94b7e024815b00e94b761ab835906b60a9c152853b003e08ca96dc35706b2376c95d8d68a5b3023405252d7a5860d641ad85490a9e08cc02b8c32a5ab1e8c3eb52d38b120efa8e2c24b21f11d1e8e287469a8f037406f8d46a5a3125c5f24cd58a860ae466a52cf873e14bc21252cd873e1094965c7990ef54b262498bee92cb125424b895692b7256c46b849312c933562d98cd4a58f18144eb4c7d8d2a10140ef8401192a31dc63e8c5b258b0f8c2d08952a5870d641ad92bf8aca01841195159a3ce06aa67dc16100e933962a7839899c301641d84cdd812e16241e04cd9811e02a266ac6050bb9334655e82f51325327e1ab8359023617341564c4f82b6261a60cc12b22921772175c35706b20bac6688cd519c2313c0148031005e30646728c9f04ae48d466e8cd90566117467d4ce1a2b233441758c4f0052338460c835f04ae33728acd15906b60d54557891f05062c628acc35706b20d5495f923519b24b0c8ac8b06a5870bac0ef81cf01da095c670835f19b9334666892bea5832c6413f8ab6a57f313c64f8357039e075c1aa8ce103620684509835706b20b0415a8cfb19b24aee2e182a699d70ce45874cd199d633ec1ac8357246a336417581df039e0d6c1aa8cd119c2335415b8321160e2ab41af827f19ba247412b80ec99eb02340544ceb989e33440468ce119d602a40d392ba99d70d641ab923519b2073c0eb83550dae1c8c6708cd119aa313c190826304be33ac1ea8cf5036e069c5088a2305024af61a28a60a577116c67a4a139426284419d8a1ca573181459452b78bfe0c5a95ac54f256701241cf52b18a9e44a2957c60916514ab62dd810908494aa65588281164d4a9e57c89a305da2c428accce106423342175c2eb06b20d6c1aa92a715ee29dc9548aaa85d70d641aa831505d529e68ac847e85d74a9c1aa8cdd14f20bac17889a094f3260c1768a78a5570d641aa8314a54f4a9c66c835906aa43e464f82b1062a3372954c27919a94a9e1ab8359054a006410852a586b20d6c02b822aa473163c91c5271892a49c2951c3450fd14a861a786450fa54a7e0e681d503614a7694e8b1106762c2294ec33f068a2d8a94dc33b028617ac14b82e3059e1fa43a1875ea5334a6494d8bab0816252294dc40d080e250a94cc94b175a10245e25297942a2cac1a08b08886714ec1d784330919171e2e585c6a52b191432f5293a28a09d2948c51f251f19fc245528d839a1c82917c4cd0c861a840f691bb069248ba945c1fb036d4a26023802d00ea43cc1c45287831e193c26252318d4248c2942c6b10c694a0e05c80bb004d4a0627492798d6249e28c1d18306cd49fe0ba927d8c8a0ca290bc205242d49ee35084cd0a2549e60ff851ea4ef1ac4273851e85a317ac0a182d0a4eb0804937c31324dd49ce26981aca4e304f42f3847ca1a34344331526f8d660dc2406c341101949b63e287c70ff21f9c30a86730b451d263a487cc97c32f845e5526b880e290a934c48f092e124424289ce82330bd408c526782de131a932c2f5027617a4168526393a649868908bb4a4bf053424651ab83e646aa4bfc4cd12fd46563219194a4bb07cc0b5525ba4b22ee424b89cea4b3124424989d6a4af179c30841198276494a08ac119022a078a92ac017003a) (ReplayFast.packedGroup 6 0x27d67188547071e1dc43ec87750dea1dac07b837507d6303c27e84fb13ea38741c190f51af208342d992d11c5641f421e8ccd05721efc07f85dd03ce065c14d8bd909a6177a5ecc4f909fa13bc27d84ff17ca2f640a1927101664b8e3d086fea0fb0fac34184f909fa1a3c27d8e250c6241f49648be6a0fb13e427e84fb20f94b4671884fd09f60e0c87a8d790b661dc43ec854707d613e421b93551c4a177483ec49525a127d67188547071e1dc43ec876b0f260fac2d88421084e040466689f51c564b8c83e85d9092a4d0a971ce3107d61a0c34782e10c664b8c2499343889e3892971c4f909f62fbc22786091c4941f67158ccd1c620fac34184f90d1e13ec83e8b35089e17543188beea0fb04f40f984930d42458c28849f59c62106c265838508be151c1c785b10ee227d46adc6571b7127d63ec854709f213f499185d893d7016487d49e589fa13fc98f46c18d821dc24bed2e30ee911c62e182aa88df03846ad441d97c22f1a1f5d34d07d638942278ccd089a38c421b8e1d0202112c6ec803321821dd437a812b13ca27d41a48db887d74d341ee934d09da123c4f284cb20fa303c34184ef0d1e37649a98e3113d618c42a3864313c64d0c350849112fa20e41c3817703da1dc43ec841d0bba0d249aa8e1d08ca11c4237811d03561c043d686c70fa60fac25e535589fa13ec87a84431af20ae4666441d89fa13ec20e85b31c3a43d46bc5343a6a638c4347848f0d0618c427c9342a6a737649a6907d08b611046668e1d08da37bc3b4876b269a4d4c1ea8dfea6a713fc27e914719f208240808dd900660dd464c808f0d724d4602083aca68b1bc4995c7710ed127d6227844b086e11346668dd91c3a38c401990c102024caa4f1c4f909fe278a05ac3d71bb102ce05980b50d71278e4ef849113c527ae27c84fb13d641f4341868f1c4a18c49a249e5a69a0f6c70881e109f2074427f89e513ea102407988d8a69f46bc32d534d9c5613e427d897703a207640db534b89fa13ec994534989fa13ec27f83ad003a0f2a9a3c2df062d4d1624889eca29345242ef534393ea26a42ea89f292ef25dc4f7d34313d6134c4f75343899e13444fa5341894e389299fc371210d4cf631984a6a39b02dc8e64b9786e22e5a99bc0ed08314cae8878126a4c31aac20690ff0b571fac2d5507d89fa273a690c5ff09f213f424b926098b332642a2907d191e4cac9978d210c1a31a499b838f0ed61c5c62c533b80ae020a62cd0f9238a095c62f8c53182a31642a880472673099c10c5337805a305498ec25721f13486995932f19321514690931ca663044421a532f846a43e2995d07d191e3264341868f189a4cac64e86310c0a2ca41608c6ea657313464c907d265e17fc0198545071e1db435e932b26394cbe997933116514cbe62680330a8a0e3c3ba86f5191e3134997933726634cc4637533789f213f40959335892e4cce24a8b32a663313415a8c63234f170c2f2507d9932151434181d118de4cac8d38c4d00660e3c3b587750eda1c5c37a86bd263a17fc9979333193a113464981a5025a0ad415d8c6318d20dbc18e831720fa4cc2999c5ff0d0607443038c6906de0c7418b824b2663095c1638c5325fa3052997c4fd09f603e408080ff1912318c2e68434a34f3264637854503a207642278455087a324c0db8c9d1912195c2d891a7071e1dc43ec85df056e318c996c10f2235469e0ee868303a21a3c0168c1522e2095c126837118d218cc8d3532b846a317c123917118294ca61c190f4a64f0b1c14d4de18ae23784039532589f213f4991c5ff094d4c8663d914718a54c7e02c83aca63b151427e84ff256231ec8a3909918a54c6e3508662a633193c0c78334a14b151c3f787f301ee1dcc852838ea3671a8c32191b2a62f0cdc15c90da8b7316e4322829ca62b2a0c288526b950618424bfd26b147525de4bb897f12f14c4e8fb8570a623183411f8572a31b07248c649658d6245ca4adc96512b54c3e02882188b0318bc2c0530d8a6a109a985c68909811e6e3cd873ca6130b040d090bca60f061426453058a9e01241ce47e58a9e1f92981c42725961f2a118c2d304614bf62a8923ea5f7153c2b952f985a60aa2972c79d25c71bd4095525f8bfa497a96ec18b065d4b6e10c828f25af1ccc38d52c5853a1efc952c3410bbd47a61b191559a8e1842707d1bd0d8e1d7a6fec1eb23d137b608485bb084d37960ae80749bc30a0c10c4dbf8d5218441b38d478ece1ffa69dd1291a431f843b983869a2f1d9c1b34d138d520d9a025c2090122012c0094d0f8956109a364c6c90ee93256297829a990300cc0964c55846e315263ec15b071931de1ab83592575316e1ab835924693156133835f051931161778307132130ee30385dc986f023c25583c09823153c024857100e6102c1ce47e580921f924a9c073226e15c23f2c3e307390c6e0af812a85d70c6c17592a50fca254c016802918e1254e616803118211f9617592a50fca4b0c1ec83d321d230dc6228953182130de3f282eb258600a461d4c33811e029260ec54f0ae10c6e18d8c330fca0bac961869503be073c9528cff01da342c6908c1d1a1e315406e83d907a6100468b92c51a2530ce69d831b0fca0bac96192a5186637546f68c45192a0f641e98d47011a383c6fe92d907c6162436b8777077d))) (q (q (ReplayFast.packedGroup 6 0x1db435e86bb06ea13f427d8c990c1a367422f8d210a7635e41c190f51af6083438a8d99238a33f26dcc03504a24cea6ccc4f909f61b342dc8491076a2ef26bcc4fd09fe0eac6f84d6f8a8a14bc2a8854f1a4600c427e84ff071e1dc43ec85d90cae356e67191471b49348e27e84ff19fa451c6f849e389f213f427f83b517ba2f5424989e29a4313f427d93309a3713f427d85350b5e30dc9988e1e993300ec10882352251311e6fd83eb011e01347178c471932374c2a1838f0eea1b846fd808f09f213fc1ef8419019a0292666c4f909fa129a64cc04d1c5e150c341868f088e114c70d86311c461814607837909f213f427d84ff193211b46f5914713ca33dc6218209008e09042b987db0fc21ae4369841f259201d264cc4fd1771311e6078001000a00c40148dd31886111c22989e51c36388c6f585b108da4b32607c4fd09fe15442a78a3199ee451c6f54a27808213f427f83ac87d701341f58ccb1972023c513844519661514018838f0eea1b8405481a71959289e66581d103b206cc66084ab0d161a0c0e881d909f632b419a836f034e289c5188337142d1bbe2558dec87d7013422e844908aa1bbc046820b07d6388c70d8dfb1ba60dec2c4854500620e3c3b587750f26256c5988d75021216ec21280130e2a11b4020854921f637aa1f5c04d08ba112422a86ef011a082c0ec868b181e37d46fb8dc70a8a00c41c7876b0eea1e4c623853519320fac6b74c99889237d41bd84551bee13f427f8109084a004c2368041075a378a623c79306f60234105895b166235bc08485bb084a004c38a846d0082152487d8de2981f1a2c0ec8589181e37342558c370f0a1e646f683eb1ad5303e2c4854500620e3c3b587230eee30dc4ad8b311ae236bc19082629663170c4fac10f0555256e34581d906691bbe34581d91a1a345468d8d1f0a8a00c4255838f0ed61e4c6f68d0507d7170c08783350555013602683eb166227d466686ef089a303a377cb310dde376464c8031071227d47158ccd0eea1b844ad8d2293eb27d43778dd9193200c402683eb0892116c22a8e1d1c5638941c4876b0eea1dc43c986e10f7602a426b800f0926108a598c9f50dde376464c8031009a064c5988ccd0892446c70e810f1af20e2488f8dec966327d464c804d07d613e427e84fb0346048c715844d1c4a2cc42498b3493eb01341f589f51c56116c2268ccd181f38940af815d1b32311c599c25722e127d63778dd9193200c44fa83890eea1b84047804d095638742248ccd034602a2525c7750dc202a24facdff13ea0f5471549f59932348c3778dd900620e243ba86e112b6333464c8d23011a1bbc6ec803109f613fc1e580a9002e008c867495b99321bbc6ec8031034633d23dac7f90fa91ec65da8407176d1d5e3b883888ddf01342228e1d08a238941f5845d199a057462389e51bde11b422b8e2b09fa07440ec8c990366068c51e45b980a2154c1ce40b58b62452485e407f880e2f32026ce31009a376464c80b50b72389434786830c6241f403f83d31bfd01fe4f28def07d601fc715843f1c3a11b437783e307ae3842377c4fd09fe34845ea407f811e27946f7837700720df41f584fd09f612ac70e90f5088e35e4666820d057203fc01781a302be04b46cc86eb0dde1ae436d804100a2028c67c80cd04a201fa2dccc9903a2076427d844b0872114c7158e1d199a06cc0d183d31bfe142e2558a3e89b313ec27f83e30956292a05ac04d1bb202d46ff84d9016a37fc0268dd90d061a3c7128631079a311c64c83eb03c213e427e81d11c2203bc06f895a89b3311c2858e2b193207840e881d908a633340d981a3079a384407780df11cd02d664c8c47009a37640e881d909f6136405a8e2b0b7210e42298e1d199a06cc25581a3147d16e61f58e2520fa05742558ccd088e387205ac04d0169142e2dc83ea89b3311c64c804d1bb20fac0f081d11c2203bc06f850b09b238ac2dcc44b08b238940ae8ccc89b312ac26c8e1c8a1713ec4a344d987d6111c666815d08723892026c04d00623262237c36f063901367188547071e1dc43ec85b90b62013423785dd058236e2237ce310b72013427c84fd07d617fc2d88547071e1dac3c98101084a12549a0404d9c6216e42d889f50a8e0e3c3b887d90eea1b841f584f909fa3334237804d0bbe1d5c715844f266a3892026c46f199a38c42dc841b13ea151c1c787710f761dac1c2837507d6303c27c84fd09de0c042ea850b1c5612bc69187b109b2079c22f848f17da082c09e85e7083e059c37b879f0d8e11fc048804d0d711ec62ff83eb09f213f424b93408a1738c42ea83eb09f213f42278e25092a125c5f6446f9c6216e42d889f50a8e0e3c3b887d90eea1b842ec85dd0eae3334715864307d61a0c27c868f07b611bc70881e702ee0d2422781ab1c4a18c4383880b0cbe1a7c2858bf488df0f6c1ea8c991c2237fc047846f01451d5e27d84ff095613446ff83cb1932022405445b993ea38c42a3838f0ee21f643b580f70eea0fac60784fd09de13ec70e838321ea35e42d9804b199a10f42218e251c5616e46ad85d88b7338c41f584f909fa125424b85b90baa2fb22dcc4f909fa2cca025c5b30dea151c1ba82b90f7e03fc2ef85dd03ce05dc2dc829d0536134425d834102761ec43da87450eae1c2c932804b2369) (ReplayFast.packedGroup 6 0x7840ec83c11b8e373469c850706f216c401d8da3013a0cd4686820b0b121c4c3e883210e4e35ac39b810f20ee0a9413382110446339a1e0c443009a150c1f3804d0a861a4c34581e10d0607440ec836f04ea0cd41f4838f07821dd437083db014a03846d643c1809a150c221838f0eea1dc437087d9014a0f0407085b107b6381a1f4c08f011a34521e0c0a501520f041f4834716ce0a0c56443e98782177c1a18b6887cf350c6a7808f0b620e3c699876b0eea1dc439186e10fb202a4681826307830cf4952419f81b600440cf845b1ac1067e00880db033e116c701419f833e0f7422d8dde833f023c026854508b60f6c70a838f01c247f20a0c0dd23fd04fe2a8804704820862082c1f90d5e0d9c86f913a81b7004465c80db07b632f41f18cbd009a07840e884ff1b0e329a06dc01101b600c40268545071e32d400884ff09fa451c650876d0d7a1f7c1ed8cbd027e04142b8413f8476329a082c5a1194d036e1ee8cb28023013427e81d103b213bc27f83eb0022332c65c8bff0366333c1bc808f0a860f9c6598031071e1dac3ba876d0e2e1ddc36a86e10d7a11a424787df08f20f0429b85850b0e041465a914713ca328460b804701b6090435c912900ea086c09f86010c0e180c37e8166820b333c6658cb30a8600c41c7876b0eee023c0e881d90366123c23c83c10b0e161429b8535077a0de427e84fb07d205045d9854300620e3c3b58397020a1ae20a0c41b08cd04160a0854300620e3c3b887bb0fb22ffc27e84ef09f633041c190f5195204140cf85e70bb2195c656419f88fa1e943d0870b0faa067c28484d688f31f7c2a18031071e1dc43ec87750dc21dac35d808f06f22ffc27e84ef09f612ac2588cc1070643d4654820d0b661b1430086030e2a16141da87d70f461fbc23c847d009e0e723f7c4f909fa13fc5e984cf14911f7e27e84ff0aa2153c650914719691b162d985d909a202a21f3cccf009a1a0c27c868f07ce331c31886050fbe29142678bc687cf10e466084ab07b207840e884fb197a0a6465a89e5175e305a14cc4fb09fe0f8c5d4401187d6311c00883e70d8a114c22386830d1e18c414c84fb1c2e12ac5e046c5988e0fac00883e7088e013422986c50c0a385c25581e103a213ec27f8ba90fde37a44f28c4107b238245d7c0ef01be251a3f7c3e307b23822362c4f909f638a470f84ab177a13f427d84911765195632a86070c0a364a32ace290c1a36721f3c04d1c061b1432a860507cd1b16341868f08a618c232ac29907cf114c6fb429989f213f45e392591771004662383eb009a0a6421e801106ea1514018865507ce37d470185b1071e1dac259871504163452259c4fd09fe15442a78ced228e378a1f3c031009a15141ba843d09fa13bc27f808f180e302c70f87ef100e1b143b587750eda1aec38b87770daa1b8435e83c1077e036c2588c1f07ce379c8a38cf10aa2011c97e8219251215cc2b885e90b1e04ec30184b287cf153c02483e7175e0e7a60fc2471a9d301e0188c3713db1e041c747ef809a151421e84f909fa30fc4f2838f1bce1db435e84a70fde17fc67892b10476353a32acc4707d60a640088031009a151421e86551bea023c1c7876b13da30fc4f28de7180e01443f78cf0980f10f44f28de70d7637d470f84fb0f960ed46d78657178527b621e89ed01ba353a5d7c57300ea180430192d524e127b60188545071e1dd437080a3034e36ba362c0310a8a0e3c3ba86e1019e029206dc031033e036c051465587d619547018c470532004402685350d891bf637e867a93c7107c1cb86b88fdf1a0c27c84fd0d1e129c6dc86328d8b00c42a2838f0ee21f6427c84fd2646176432b8da88cab0fac2c48d270a6a0fac6238299002200c40268545071e1dac3c984ab084e03e40e881d90caa00d40db81348cab0fac6238299002200c40268545071e12ac2c4808f0eda1af43b887d90eea1b8427c84fd09f6307c5de93230a6a14b42ec857309a6274403680a2802313e427e8dc726460042283c4fd09fe15442a7847399ce451c6e140119bbe10f46e6804d091e150c25585b106f2301c27784730842109c00881410a0e30dc3c286c50fb21c442ec854b0a9a153c32986552359141e2c48d0c88e71e4c3f785d90cae368a14ccc4707d60134341868f0c6232646e38ddf1b9e181414c847319ce141c6e787df89f213f427d8be717de124c4f645078aa20824302854306f212ac6e68d2113c616bc3e786bd0ae6141611a917088e7377c6e78605180e13f427f914708e6370a259c4b30962426a239c4f909fa13bc27d84ff08e50a660268ddf1b9e18140478379180e1a3c341863109f213f427784fb09fe30c4014829919ce451c6e18473975e2f1c5e08bb907d20f9c2838505096612c423a847321350a666e78ddf0c0a150c27e84fb0412154412080470ae61f6c3ef87170d721f6497e845f070643d46908d6b0b5e0a642ee4c9987d6311c02684f909fe1514018838f0ed61aec68d8c990c0e18146c98dd916663104120804725ea033406f84191c1137660268d7919e637dc6dc8c41260a0f8c7048d6f1b33091c6a94d6f8092151427c84ff0832033497a4c99806215141c7876d0d7a35bc64c4d7989fa13fc67991471bd1346e0268d1b0aa2153c6914d1b809a38a40188545071e1dac3bb8e031a36)) (q (ReplayFast.packedGroup 6 0x11cc1ba823116ce201c3b686bd0eea1bd43b5856900fe00ac3d28c070fbe11342a68deb0fde056c3e8824b0422005c377831905a60f9a377c79309f613fc37783cb1bc51fbe25a8127034a141a3efc5d108e60dd41188b67100e1db435e87750dea15a403f84b50056011427c84fd09f613fc6bc815d139e27344e989d1071a049c248856f13b2101c91747a5896a2d9c01584f909f610ec2208d791bd605744e989d1099e049a2b5c5ff2252091c69e454d84622d9c02285ff0c5244a412487d08a6713f427f8d3d228e335a298c629199911ce27e84ff08e50b462dd829b084a0b442f58a78896b040407f84b5180e17341f3450789fa13fc6ad423193ca08c225ac4fd09f603e40808435180d12ce27e84fb0b6216cc60390f507cd0c6e15f92e6859b040418d40458a9215442a7804516ce27ac2a8854f008a2d9c118cce9024309348b840458a9e15240228235048e454c87d8d3c811710d42324045808a123c2a785510d061a3c2b4808b0fa218e40b08b68812318c4963408b808a2ffc2a8854f02ba1524045811d03a2076439381b10342317c4b6408b8a9e15243f740458ad201fc2a785510122348c53e8d791492141c01682cd12be1534292852f0a9213bc15c838f0ed61dd43c986f50daa0f9c9a58c07011604042128127084e05dc022823522a643ec1188ce8811715442a780911a460b3415c83e72696301c6bc8a490a0e00b4292838f0ed61e4c2978121084e05642a785511af2292428380911a460b34090808b12be0544277854d0a5e00b4292838f0ed61e4c15c83e72696301c212847f0f4a1c2c25784b5181e0f5425943e789fa13fc5d7408b805a14941c7876b0a9e1544298853300861ae404587268123153c2a88d791492141c016895f0a9a149429785310a6613f427784ff08aa1f7c226843b071e303c603876b02021e4c2128427095e15ac0ac815108fe1e9438580430d7202441f3456b8aa2153c6bc843b180e1134607852f14fa11543ef81011492141c0168525071e1dac3c98427095e10943ba86d50dea18a44af854d09f213bc09384cf008a15ac4f9404580f201d40f4804500864b8c23f4a7d8ad201fc2a785510fa20b342a482bb0fdf1fbc6d24a498a9e154466587d1149211446914a49859a15a415f807e859b15442a78a49059a326428347138dfa33a205ac1a50cae02d237ec24b22210b36524854f0aa21bf46bc82cd1a4618a42a785510dfa33346bc454b806e4cea166cbff0066153c2a88a490a9a152c292852f0a9213f427f91510c0615ac3898033071e1dc43ec85df22a20b844af84fd09de13fc8a3824b14fa1f543a28c091ada0b341698a76981300cc1c7876b01ee03fc14d9265071929f612584fb0c8629f24afc4fd09fe30248a38c008dfb153c2a886fd1a46123c4af46fd9492153c2a885250a5e152427e84fb188e301c1c190f5089211142e087df0a0e10d401980f9003e0e3c1c690fb0ed605746748c351ada03dc37e4c47988e2924665c54f0aa232662a4803f0422317e12587ef19d1316631d86ec8dfb4c9c37e4c478a4a14bc2838c4708b61f7c0808033071a0e3c3b58793084a124c27c8b24988f106c247856908c2306e08e807e949315a4524807e975f35b48a38cda949329242a785511af21f440af868f0ad21a0c31c8b698c1a275a524c5510a9e1f445b4934b14922d9c5ff802b180e04045d74c0789fa13fc67891471bcd2ffe2b4807e94931a0c27c84fd0d1e15a499e8b6914921f7c22885072696153c4f28de717fe04042a789e5089a303c603812d034a3692603c52522b92ffe2a8854f0ad201fc017872696d315442a7854903ba1a3c16d8a490fbe2da46748bff0056301c61a4bff8aa2153c5b48ce903ba1a3c16d854917fe301e126913e97ff29243ef854f0aa21f445b48d6d01fe2d9c5d7c15b0a9e1544292852f18fa04ac28386f308a21fcc61d8d2296d315243f74b6789fa13fc61a91471835292622a85690d0613e427e868f2679257e2e8854f0aa21a0c34785690c624ae46bc47ef89fa13fc1d547d189fa13fc6c4914719bd1c9e27e84ff26411c4e1d58ce88dfb094489f46c58e2e1b2a300c20b04ce1cda2ecc4f909fa161e2c2933313511616248849713490a6625582988a73316463a407f80fe001c62c83dd18e914262a882670592085a258c2f908fb059c23cd16d06c501fe003807f18b231d41ec8c8480ff001c626804d18b231d46498c5f0b42117463784f909fe327432b8bf700fe2f8a003c04d09f613fc00383d507a20f4c1e58089096211e468f8d0d241611f468444b1809a078427c81d103b213ec0188dd31b9634e407980e10b42257c4b181b7099e23ba23cc4fb09fe0f2c04483d307a20f5402684791c1a372c9058dad08fb1dd437083ea88f313ec27f83cb01120f4c1e883d5009a11e490587750dc24b6407080a91a66069c6ab447983a207646e98da3036e069c23c80e11a7111e602681e103a234e407985a111dd0fae0d380a887d347dc89443e79a22451c66943c18d7a44a21bcc0a90326446a0cfc2352221036e2d885dc80231dd437092d88013043c09a40078022036c221804d033e001c004803107ba371c6e685071b46116c2278ddf1b9e150c2d886051a1a162438985390fb2176419f85dc833f004406d83dd009a067c2a184430d16) (ReplayFast.packedGroup 6 0x2ed207cc6bb00661514051804b188203e46b78c111c1103e60518d98816707cc1c9804509de1a3c934815d092615bc61f8bfd073210942c684070d5616d42db87d3243d01c6051804b0ad208c42a28033071e1dd436a86f50ed6013c34184f909fa1a3c27d84ff139e27444e689d310560e5c128839f00e203e408080ff1c2e35c492c85c325f218e2038c39706ee13bc09380b30d7207b40bb83b707ce30346208e1725d201c423b82470812027c38743e789de11d42368c0b216a12e21cfc4f913a613fc4e684fb13a213f4019838f0eea1b5437a85d10882170421a8c4301f201c41c68127081248bc4ec4251823a13f427d84cb099e118409385c101f210d2118c0a3009613e427e84fb1b9e2ffc05a8c3102ba273c4e889d308da373422089d9099a374a0cfc251010502d6090804e814711442b4807f016a028c21d804f009637340808121186200ac0cf8d8502b64b7c36886f102560aec6d1419f80fe092c63a811d03a207646d181b1034227e205ac0a3009e067c0908c31048e34e2051c0b504620b841f3804b0a8a013c022856900fe04840198101071e1dd43b686f50daa1af496f8573182a113405181a3024e0c0409640b5846202d402742318a6208c40258545009e15a42598c6900fe04841258033182a0e3c3b587750eda1aec36a86bd073d12ce02285450ad2001c017838f0eda1af49928572873f01142b985710d4a047424785d109f207440ec804925d230441cf815924ae1ff422687c9036614544fd812314fd0f9e02585450876123c2e8804f008a15a46448007005e0e3c3b587750eda1aec36a86bd07ce12cc2b985710d4a048461f804925d20e7c9388507a4ae1e7c3fb44b38876048460f8c3e87cf15a4003802f009615141c787750daa013c259824907cd12ce01792df07cf048461f42998496084205ac249048a02d2118c04f1a5e091c0908c26816b0484611404f8ad201fc1188ce70ad20f9c2a2838f053233dc05a8cf1009e33cc2268cfd0eea1bd4629930919c50a661188ce70ad20f9c2a2838f0eea1b8414c43e58bfe179214ccc5303460a62168c4ab261a30da14cccf519a508c61ec80b519e2013c679844b19ee012c677829907a633b205ac04f19e615a421c8ce70a8a0f9c21c8ce709fa13ec1c190f519b613e421d8cfd057216cc168404f8ad2013c67380b500fd013e2b4807f0ad20f9c2a2804b18020ddc02284f909fa13bc27f838f0ed61dd43b886bb0f261bd43ec87ab096633dc299823119e211b42128423112a2e9c5da839f0b6a191c059804f07ca141c0918b2087cb049c891860b02ee07b40e386c70fae1f041f28512846313f427d838321ea1104118453389fa13ec08080ff19e24ca466d4507809613f42b4850709da28f2283c48f0d0613e4347846d224233c422086308967047427c84fd03a2076427d84cb09662ecc5da84cf036628f2259c56907ce012c2a2838f0eea1bd427e84fb08da33c41c190f519b603fc25944b584ae020a259c4cb023a13e40e881d918a606cc0d18a410926049a1f3c03300fd08c666d8cd519f902d608e84f903a2076427d80b519ee314c0d981a3148228fc0cec4cd148d02d6025848f0d0613f4347856908ae18c405a8bb9087e11b4678419781fe16cc8ab8cd4816b33f43028cf281473654621809180564b7a025c04b0a86348c2a284730ad201fc1188b6709fa13fc22b8a3108a235e40ae802b0fde1bb4888863b046a1c9c03c80dd0a65012e1188b670ad201fc01584fd09fe012c0518d23012235e42258439180e065c0ad87d10e26451c67b8507058202d20cbc04b012235e421c8c0708960df40518d23096608c45b3856900fe00ac341868f2222065c12587d10c66181c15f89ac832f12d46748cf70fde4d243758ced0f26343a048c0a31a4615a403f823116ce1a0c347848f02ba0242051c04b04622d9c2b4807f0056011427e84ff08a2115c6bc815d0146451c6f587ef0dda1af48888235049615cc30687d0814708c45b3856900fe012c2288d7902ba115c0158cf70fde1bb431d911119d208c45b3856900fe057401584fd09fe08d49a88074809708c45b3856900fe00ac27e84ff08e60dd440387750dea06748a380a3180e012c21d84411af233dc0ae87ee8097028c60384ff09fa06748a3847306ea08c45b388070ee21f643ba876b0ad201fc0158d230096065c67b40a389fa11cc1ba823116ce201c3b686bd0eea1bd42b4807f096a00ac27c80a307ce049c0ae8d790a9a129a1f3c56900fe141c0d087268147106c27e819d06fe11cc1188b670ad201fc015811d09f2348c23384650966028c168d32322a1028e1188b670ad201fc168819d09fe13f48a3847306ea201c3ba86e10056048c1ea872719da14cc04780dd01450b46239856900fe12d42b5419d88e60dd41188b67100e1dc43ec87750ed615a403f84b5005604743778d23009637ac0cb8c0708ca123c0ce83e705a215ae1c682c10a0d0b46674837504622d9c403876d0d7a15a403f804502b61f4412582d30ad60c620cec375100e1dac3c980f7057231f41c6815105a1065e2b4807f09fa13ec1c190f5086e0f9c66a8d788097348c37a80f708e60dd425a811d12be13f427784fb0996119c1c1841b21ea12cc1f3820d05721efc8a8838d0bbe0a6c0cb819d0096134c5ec46ef99d2)))) (q (q (q (ReplayFast.packedGroup 6 0x4b7e2ea86a70a1a4b5e3e287c30ff21f8c308866d225d2bce0e9848c958f2bb45798ab91c3a2b1a96ac70903554b4609e90cea59b191419351f1a3e24a52964c7f90fc6196e2ea865aa58f1a848d552b9868e24c2958c43909194a969768610a4ff0c0470e892ca2c7125c35385148a1f458c2875277829a0b7a939c6a70baa43462698a7f069243420d4c1f30a2a1f0c87281231bc6089c0e080dd035139467288512a1cf439c288526b8d4e2a9a67cc6ab19f1196e32d866d0c2149a63f1931aa4b301641fe52418d5647b23dac6430f6948ce09d86a5023249742d086fb8df61ff4053522f89ba146a90fc1c909894336866816aa423134c1a38db8a41b101c2d1c1f30b4547fe273851aa3db04ec8d551d5827626b28bdc6af22f61eca8e3c6a7237546f62f3847ea37707cc3a351b58d5614528d6c6ab0a191d1e93284970e8d46a620a80f0a3432d445c582ef1795466624b8b8c8b471aac2d1851488f307c4091834308f205a2857d0af02d5465621484a68743154c1d05191892e1a9c0b590af0c2146260a682dca2fb154c98750ad839642b28abc1eb22930d1c3f447af8f5e1d82890c203082e03ca86cc177242248ea0dec12302c505b624f90d882d305b40de8168a23f07040d5510582e61b0a87dc745135943de35087028efb2cbc4938409167108662a980510efa086287acb8b16a20bb44ea4b5d830e422a498c6a9219d232e4988b5d11920ba44654b5d85ea0c0448d493192622ca417388d6936f26dc5948b0105ea26aa4dbcb5d06020ba44db4b5d96ba0b9c4fb4f3d938e0c045d04e798612271a72bcf3d1cf208ec72b4f3d848e08e479e42918dde4b5c14850cf83e2468285ac055091941f653d8989024627e283bcadf15c626545588e1d157d3b0e030822e9c632754715cbcb092e2f12714c3631c4b351c30a46bf8d4e17a41f7c5d524d61452092c5d524ad02562ea869d016213dc0f786110ffa1fdc37d878b038e4a843e9816702d60fbc07e80950c86048c092806702fb05f435f4e23925e38760f984970bd204ec35385150f8a385637c87450ff226b40b382b90c21384634e85d50c2138262f4813b2135381e35381f3092e1452701c6c9181d1df638f877d0d9937fe16f83149beb12548c84dad83f236b26f7c4ed08d137a60918de3a2c614526f0c167038206a26ecc1db01d936e689d90df0f6536b635791c70f65366625284189b2b08041b84003800602ae36d871a814f17a430a40038156000c0534d8780b244d26b7ca830a29356e1af82bd162134f605e82708b471f1c3f385a29a472a445538307131534862ea82fb2005346e0e481d501d934460168047027e1b140394d0f83f606c2681c0330b6641c267cc13d235533de02c83ae99e716cc07f829c99e3045c1544cef806233b6989838e99d30fdc3f74cdf83f603b266dc0ff033d335e5188cd3808e1dac3ba876d0e2e1b5435e8de0999715148fc4c7d8a8a31f264cc4a524ed323e24a92ee9913449413a4c5f89ea4902113c1f323a90316062822698a707d48cc48158a7e205261dc5431875142611d8508988f02341f54c1f899a4652396c58f0e5930460f692728e070cfc38145b583da16d2607c54522bd065e15c8196981b00bc9844c0b80620e3a604c28b2209300627691a897ff07dc8be47d182921f421f3c41507cd2ff612092fc97b30d0493f4baf83d646f25b4c20524192d9e0ff91ec94ff07b48dd4a7d89ca46223f8c2010fe11cde10587368f671abc3d94533882614ca53cc4a52501013e0278cf8949307240ea80f2946315141c549fb8a8e0e3a4f9c3c701860ff24f5c5fd246527462aa85570d31273e0fe836e935b17a4167496d977a251c2048ba892bf0614262489583fe1472418c039010120ae02f83ac900f074c0e581b28867007c0a384328fdf15741d747df80ba078a3e8c22305b91e7e3cf87a58f4a037c0718ea68f4b39040708e688f3f3f14393ce8901ba3b0a389c1fb0176078a387c25701091bbe2a882188da3096c8b8464789fe02fc0f1460b83e2059a2dac4cf0a2115ae41885408a9b07ac0fa81f11185094624882508a6713741e2850ba42a14840e481cd098e12e634487208967081435a851e88ef105405f8475840203ca1f3c1fb21ed0e7e0f681aa873307dc204927a84a31a9c92b42318f9a1d9c86e419f8b660a6a051c4f909f62ef451f84d3178501c602581d103b215a40518071088a067c6478e17000e047422b81b30ad2001c71181a309f608c41e6850b1bed08c670484d907a637da0cfc071088a067c11884571c3508c6025807108da115c2b4807f033e013c09084fd188605744e7419f809601c40cf846d099613f40e881d9046228f422e81b2846311b427c84fd09f62ecc2678bb4833f132c0388445009e07440ec85691912001c0d1811d036608c402b803904a2057c0cf8d8e84a3074426581d90ad201c42228c89000e04740d981a312e508c661f80f982ba25ca038c56900e201fa05ac5c1086901c605a807081670a2407340718146047402780710166132c23084fd09f6170421a801901f231040ad82991b2503e627d85c109fa10d400c815f02ba0a6461340b380e2028c05984411c46057462140b380e2012c118854500660e3c3b686bd0eea1b543b587930d7613e427e80f902ba30fc23681010166) (ReplayFast.packedGroup 6 0x24c6498896692eb2b844b7c27f171524c64778969125e439c49346ff836e113c0d846959b5a270a329c297241d05960b289d502ca1a0487e897a8c8f27344e9419b80a24b6a0b2c1650d0245ca0b2c97500ca1a040b28e2b0336273c79e86470d2a4e94329937c8d2b38ac032868d17ea2e843578aeb2699194e575938c8c8f25d40b286810336273c79e8e2b00ca1a249268bcb274a191c9bd8b9b16b22dec09d83371261191e0fd80650d2a07cc5758647257a05fc0d881b7023a132c8b081688c8f07ec05f8647225a05fc20288671c3a21da0cdc68121fa066a134cbe3264a2cba0cdc97502ca3cf452f8e2b00ca162c346939503364dcc4b781372699066e9d2939f0276066c5cd8a5925722fda0cdc13b0bd20d4427881f324ba464437b86f90e861f4c3e292650a22194c5d18a6115e224c4134819b0dfd297e34090fd02ca25d452f8bf51c5601945d086af1e7a11e45944a0b89a647c20b2c681235236540b2938f24c64e3435286811b2a25d4032868d24662bac9a6939c82cb282c4ba91a90d0236543468165269a2c0a505c6812352365450593470d0246a46ca938ea353095c4ba4aeb826e47d420291aa941725d40328681141643f493186a5272e4aa423c9382941743f45948aeb141646a498953a98246290a9c2ca5916722fdc8738b5882cb47d42028b03029a0194448934702c94df6346934c82cb2bac35581f30a2a1f1437c813702ca0474276880692df25bc4df8763164e1be40de939696bb062c5ae53718d5a0d8a9a6c257049a0b729a3c30125514c4e35584791719498e9c6849712f546a69be8aeb270a46624f4c1f3232126fe354836292eb1a0487e80f1082e25d49878dd91a361a2434684a724c60cd49a8859d269a157c2468817268d25d6078841701e24c3c2028dd91a361a24346833523524d442ce934d07b64a2c9b8848b05c24c4a381c13b05951616248858513d226fc3818974a6f74dec58b539f968e2d7c510921116b14e569cf8a0d27294e9e05f83fca74b1a9c3548b9a9c531aa471453a38176018a9d0c42d09114e4e0fc81ed03e625c29b7cb2b164a13345915313a726224498992a9272e4dbc2698dad171d4e7e50d8b19068e2cf29cacba3069228d2989d2a9272e4c4c9b7d397141a0d245c7531391224e4c9ca936f02464c4a78cc15b1e314e6e4f58890a72722449c98b88a6271aac9894dd9839637629bed39b13ed4d6e6d6937c9e7b4aa479e935b17954e565e68b8b272a27529a3d34704b94e765a18281157d3f6e15a8fde946f400c77982b91fb5282e5058a36a7372724140899aa7331aa40f88c8ea72f4e24517497b93860a044ca496f83d607c44bd828112dd4d6e18382fb13560a044c7525b8d1a496a9a6c68d0fde018400f825d05564d32931c0f10d1a02fc1fb80ed0396496e246935b07064c32448d25b24c5216e3e888148c2f4b8c30b4829905241d45948307104520a642d8891060220a29cac6a3223d28b619b8343068a28b29b7c9d726de2762519c9c503ce28ca9c9c9d3178e2c945208bb50d5211f609e847ca69b4d3418b5391860e0bec4d1538fa70a2e329c6d37d17114dce9b98b9aa6fb4df45e2538b8d521ab45e5538994860a0450241af86864d4c8f381aea70f2b8c1408bcaa70b0a045714a0b94160a0452f5383945e2e3c9928b88a7030d0c5234d21868a34829bfc7230c014af629e859c941b4af41408343068a283295ec34325792bae5fa8b9d05022baa9bec28115bd4dee59c828115694de602e83aea6ef105c0785375852e488a9b9cb1917464c9451a53718aaa157c12e536f92e64c944d1536d88c211a49b5c5c10bc94da627084c0a3eb072c8fa508fa11e4a529b3c54525e9439e09181e70d3a17549a447098c8613440bb870891c7238c47086450bd2439a409c4cf02ee204a9b2c4e1250d4d8e0e582daa6c30bd4555535f827617a40f985d51c3a038c8c850e79c2a1f52608c4d321ce30429aec7a30ec94bb60f392ec939b101c4e6535b885612329acca211c3a286a97ec4e325f92a0e17a8a829c2b04ec2f48e14a6af132c23353558aaa15fa9a9c1eb06860d8a9a8c53b0b39447e091834303ce447c1b1534d84960b7a88fc7630eca1be4383911e8e1306ac384912ea69304ec2f492a4a687072c244534184d24cf60ba86c6a66b1a8409184d3262543ee87d86fea5db048c976533389da03c40798a4923ae06cc01a9282a3eb076c0795155860e49442ea9154950707cc8b18a8323e94cc619e80d0a3eb125c35391f4a64f10ac24453258d3a07b496b5161a2c2144237dc1fb017e1054079442f885e0f142604167892e07cc09d86a51c3a048c2d086fb02cd4c8624b81f309e217a409d83510d4a4b5c26985110f8a1f0437c874525421f4c0b389ad24ca18fc08f802b053a011c03986d30e794c6e27681b8a5af0d2496b531383ce14443e287c30df2439488fd11f02cd4b5e26985d525ae1442907cbd9068205d4907530f8aaa15ea986c5970a814b9e24f92e6a6130be423e4205840a49ba97ec42f12bd45ce273917288fb07c423e52ef89424b9a6f4c13b03e60b9c6f4447d82460d0c23e52e788561224242814b075d4b8e1c1837f090948261c185cd0a81021e1869209043a021a8fad1bb023247d4053466785de029a30bd0950915184e30b86670c25)) (q (ReplayFast.packedGroup 6 0x2b4e35586a117452a3e5698a8ea2f32f245c48347148145be015838ea2db15146054ad183de2b428b5c5f5264d458e35293a4a2c30bd48ea513d8b2a4672219c5f50865441632592fca16b17f48c44ec38aca3b0a4f1c37713c542be9139220a11f016485a4b5f96be46d283bcbc5177e133c5215073891a129a834c2030a4100460188011071d3f6656386090c1a3f6279ec019003e020a678ccf11e7a2b8413c8b8a9e7b09f41438ace86c345b41b04e2383a613123b7c7b90edd351e7c98f971cc23c9c1208b7e95d302f4076455f8abe08b22d2c5a516192b4e5698279050e2ba22d4c6ab22d616a268bca8d153e0c1c4c44a8f9a8e2a3a56fce2316191fb656f86ad03e2345c3f64f2d9cc23e5c1208f269e3315741fb859c9c8b2a5454d8407153916968bc85a49c6f02f40774e359c464612323c64713a9388e8bc8ade9bc3025c9694d1184ce34426b7c55f045d34461208d10973716c42ef4ad3973609f45694d4795460a045374cf194d62a341408a9c89232a7c54d8491152d2dfe54f8a9b092e26225bdc03320e128ce02480471e5925e64bc8a3296bf1aac2d54b4da562129a5a0c2f5269128ce9c98a32873f05dc267839e95872e245618b8a961b1ab41b34b018916224256fc6ad0b511fae5a884071699169e8d687eb0b4d2b1e7c98fd30c0e3f52561c40717052986355916e9443125c5c44a1b83f21abc28a90df22fd169635685a4941b072c0ed80ee940f290424b897292f34e4c0f881eb12f1271e21684a6935b19140ba865e8977190c0bb84d10975197e96a865e932f04442e7419b8aa6066a4b7c48f16bd258e19a8cf122cd0fbe35383ee84a3175435384911ade09424acc92f141a0d246f04939935a24c60e08328925f2b1c145892e923b3acc06e8e74921b25041a4891e812b0c0424a85e7027a02523eac81724bd1d1e028821a88fb04f48579256814f1a0405389cf12dd0cae0ff91e4814f1a04053896f061a0daa134c69d092e24320d4c49508f9059e1808497266905961418ab081ab423c19540a7814e441c4ba80d481b3072c28f40d582ca441c4ac40a78d02029c170836b1605029e3a3816702ca1a04053891306d6096412b824b04d203840718e451c6a38dc2d0826715d1029e0b28b5902ce07dc3a381650d121f5406c868106de072424b86a70d120cd40538e1d01aa0a0c9ac8b41067a06a2053c1f722c61f0427880a71602286c55b8b0d06a204ec057933c8fab1d1c0b3816512122e6470e935f081a2b1a3a3cae702cf05944a489c702ca232c11a896302ce2b0c5ac88cb092e24c4465858b080e1f520b3c1651196271c4b1816702ca233a0b3c68106de07240f2868912722dfc19a87471c3a059c4704747a2c61f041a986a709e2246c46f891d02764d043a349638d4e231c9c9890915da24e424b85e90276387470a876316f616844b146f785062b7a134c99704d238ac5034269850641da06cc409081a036407186a7092e1bdc1348a6126be28823eac93906a61f525f8cae712992dfe711892695873c6446449099586242251cc33d067e28e25afc61711211c261a4870896970d245be41af824606ba56cc5d50d3a07d417d92a31a8e495a568c1f103ce2392563c92f04fe2bc2329c1230ca527fe80a8605202d24ce808906b0c0e41a2471cb1d05d22d2a427cad9155e0cfc564484d83f21452409cad1128116d620689d484d3125c0fb86a7024605a437c87c50b6a144426581f70d4e125c96b812309e209a45af8bf10276461c9988b7e8def14042788ab716021df450d8353027605ac40986f7166e1b1c27083c524cd035670e849703ee1a9c28089ff25ae2b1a053c1f722c61f143fc87450f82125c35384f10506213c42689fd15560d4409d9233237647540538de301aa019c035813f01fe1b1c882871e8fab07cc24b86a709e2059c47488e111e617a470a88e30f8a1f5428886430996461c475416783e6125c35392d702ce24ca78cc4970d02273c2c588df1236249c919932112512d1e3f1865895872d1c1458ac291bb0a0446e4e8996220c044e14c6598ca3a2449f830111993a2617c82fb11ad3196594891f060e23225a3cc65168d38a64ba89589bc328d4501c283140524be5d1828315b124ae2f482ef1c510e8602883a0921324ac484892e98cb0a0c55e4bf797ee0d141a388de97ef23cc1a1892897eb139c2334be383921482561c27f15852426140890895db2bb44834b99a5820a2c1418aae95db249c140891e9583079c0918de0940f4e141418b25140e2b048738aec965f4c945e64ae797960a0c5714ad192320a044b449c782ca25324b7c9c715a20a0c4b74ad1938e4bfc57049c782ca25624b1c2810d4a239448f92ed0c29256649b8b2f129524e648a88dd1212059c483491192b224e4488491392c6244a4acc959050609fc5cc496397c60a2c4e3495995a20a2c57349139226258a49cc939050225624bad30112e92f8e5cd827f15d12cbe140890e933326645978ba104fe2bba597d073227926665978966918f266463288cd0502231a5bdc93d124e4d4c47749c785062b4a4ccc9c711aa09fc4cc4997932e27c414188d2811713840454b59919e275414189949227244c140893a965f41cc49f4aeb8222117a512c33f1449297e1b889cd83960b724bdce891e324042393c7a50e4d) (ReplayFast.packedGroup 6 0x31c41758357039e075c1ac835b0642097c55d872505921e1c6c08be721f232bc0d881a114012f9e175825704b230b409f8dd49747008c00b813497230bac1338d0a944f07c40fa88d293b72e8c74781a51d4124e649c840503c213e40e884ff01e64a6249cce0d19260f646e98b91009a151403f8033071e1dac1e88dfb011e347c1ec8dd3172201fc0198939009a01142a283750416162435c8715144e276c6f58e2f00a201c25eac20b011a1ae25c8c3d91ba61b44621802d07121dd464986d118861b845c88bd497bf0b9c4844bdd8256316403a4bd788da1b3226fc4fd09fe137a5ead2d91a3d2ece8fe838a972303746ab4b7588da4ad2528cc0b229a2e6a49cc10101fe24e24edc5b30b6224e66ba934b1c351e4635182fb0fd21d8c96487608e8716c4213473f8a5a1c8c13042c385d20a5c32285d50e861cfc16147438e861d3c49c467189a607b4918466b94e2437c8dd450b8bc615021fcc3f90a162dd226fc55907550fe61fc84f709e62ea42028b7509be19c40e48791176610a4335479189ba2dd2338c40516ea137428e44df880a0fe427b8b7509be28ea335c40516ea148c1fc87910ba219c427b81bf0cd613d45c88bd713b60d1c26d8bd5060e294226fc4df11292ece262867d0a3506360c692fe8edf1dbc26b4b958c96466c2634b759abe0fe62028bdd07f2138490a4a51a69e26fa4f3c20106d10fe627984f1177a13cc27a8bb3093e10145ee867f25c60fe4273851d039a484c2a0467589ce080c28e43f997ba4b5c358879116ea17442e183f90d6a123c24f867509e606fc33584f517d22e545f38a5113ce47a25bac3f917be4b6a528c4f309ea0d1c19d8a5120f22dd28d7c65d235e26fa5efcbdd25ae1e442e0867f080a2f7a96bd30107f31e442e08bdd0d0219f420283c507f148be8d7836487f30fec1fc872097bb48bc2708bdca45f48bc9804bdda45e4c0496b8405078a10a45ee52d7a5ae48be2738405245e127c28d522f8a664b6a4f3c4f309ea2e5418389e68c9f16fc2e0895e831f063c3278332835f0be40d752138b2e0e8c200509da13a0ef28cdc3810a811e4620287912336484c91784050f22466c90993130cfe136c38281cb0a394c4e27b84f5174e484c299919aa5ff0624013521389ee13c45d5919b242610a496bc4f509e22ed2909d19b078a10148cd84e117b912e60e981db097213228ffc3c50e410fe60ea83f90991466e27892ff09ea13cc5d991ff233546c68d88362a3371e44202919b17bf12240e58bdea3ff1e44202867f23fd466e9808791080a139c28d851d0cfe072c1c184f709e613d45d98ba90856122c1d1854097bf139c28e4bdd8982130c3449212965b063c8cd47918a1613dc278879117be4b5c2508405264e2cb499e8b2d0a164654993868926d12cb628593008f23142c3c884f309e24b5c59684a126262fba596c50b25ae1e4427b84f1268212845968bdca683101499392d726824cf61fd837f26794d0699392d70d1210a49b452d789ea13c45da850b89ce127c96d9327080a142c24f92d6a67b0fec390848107460754264864b8c961502993c4f509ee4c9c1e28ba7093e13dc2789327078a2eaa596c5d516594c9e96d849f26014c862a38c0aa627175459a530389c24c0627984f117794bfe2798bbca25b02fc89651bf807246fa3c0c78107852f5627b84f509e22f545e992fd8d62146a4f6c03113da0ef21e1c4f709e6025c2c483c2896b00dc25a52f1857e30ea976c4f309e213942758bbca5b713cc27a8bb2a5af13dc27a8ba6877b13dc27983bca5ab13cc27a85b10841339627b84f519c90ef604783bca5a7068c26b52c189e613d40808422a57b0ef4692c7770f6d1e463c88e01257a1e3427b84f1081e349464d52bd89ee13cc3bb83bd011e326a95cc6bb2569357e27b84f1175534960708d5e873701241cd47918f220f4c6ee47919936357c070803109ee13c420787910dc24b6469252b18b760a6a12fc32104ce097a933c02900e5498e2a880470ed64bc438b923e97ff134c1a38bfea4671aac289517b881a102c59650fb83f245ea07dc0fd01f603fc87d520f80c2483a910c6810801483e2b283aea3e317e42454d938baa29ea6c8c9f900da25ca3a8c5c90b8a1a6230ac5f50d32172424645b78b7e16f434c442f8c9610ba193c13102664512137c751064d02de05b826e895b364c6c881e286cf1abc0fc83670ec61fe42f386150eca1f2428a813d23e20c1c2f386af03f213c41a684070b42167c08283670ec61d7c37c87a10fa6182c86e92710b6e12b40808049260547c618386af03f2494c92e85a123dd47962f785ed0a81460e0fa9182a3ab179c24a8614a37b07d403682852307460c07351bb85162c3286ec13d092a46f2548c6b31b2929c635581f7081a1452480c30721b901e62f8848a80ef01e4000807688f30be423c48f591ea29c4480827f152146d62b08698a313095c8884b99a53a4622576cfd5056e3e0a534cb9915d923d6534828b050223d2534ca69050623ea8d6c413248d46a6593892108162c7a8cec1f51c6902d623480b508c146460fa8364a3132e3c19b8b72a30b460c072405d80ba0fea712c53b26f101761d8805d0e4124c67128366825f1d8c3af87450e9e24c4167407180e20132094c12f000a04a28bfc5590afd2e8e0d181a71dc1))) (q (q (ReplayFast.packedGroup 6 0x3dcc760858901ba4b6440d86d701e20f6c3bb8c3720b11ba61af8653911e0e66359836a85974ae43b542c385f220b20bdc53f004a0df41bf83811cd23ec47db8fbd005a47ec11a817b10da217c1548f83052e0b0c365876b25d20b9c7c9825914623f4a161c72304c63d620bdc37d070600940bd85d108be4504276911a82f7217c8fd8fd5058604740bd8f93105a009417c911b2256223a161ce6923f614fc773882d02b63e4c0d5c3110bc905ee170837f0706497c188830d112e228c44793991059050e2a9874681930324447820106de1a048c040c98192223c45f84cb1036050c0d5883f02f62184433858d058621241449107139e219435992610ada2ca2161c81b02f6219c0fe84cb24de21a459485e90d3e0324430858d09ee4784883885910ca4a843e090fe82f70b1c40d84cb01920e041c184eb23c244ac4e782e10cfa1a04359930702f6032416188bd1176221c5bc90ff067e0b2a161c801104e221443f888308163872059c1ef00da02ca128c6a504a106ae0a1888f035622fa128c0b108161634144856d0dd106ae40d84cb0356207c89581fd019247841b788230d66441c41a81f711560b0c1288876858707dc45590ff0f861f8c128887b10d621e4322833f225d0946170853f0a7a0dfc1c1925f0ad620ec1288838855b07f493741aba3c20324265881b058620f443d885710d607f488389cf067e0da443a86b311560b8443c849725bd050e44788bf1036132c064837f070607a48f08143055a0e64161886f10ae21ac27b80b1067e048c1a781750c8a06ac38087070d8e202c09b813d225e21c443c85f109190e6600d887b010e0842156c14323c2206c06480250a7e0b1c1568193073222b476e8888873307a4265839910fe216427b80b10692194c0bb84e11101194e09d83510e1a48f21ccc1e9099605d4329886109ee02c464987cd09ce1384432839910c5050e40d80c9028602c441741439036050c41282c3810e47ea0a1c0c9058647840a18175104d0b0e27b882e828747841a881e91076209c1a08143038e1d545ec82971045050e29f853d06fe0e0c09b81430ad612342f888390586208a704c68d04e522664198b2d104d21f61c0838310fa2cb444c48c186fe0e0c09d813d116321d492f88b0917f223c064910706fa0e048ae48b9894247aa324c53f06fa0e0c2f2845e82f722fc44488ad1172230441d887b0b1a1a941a7817b09ee02c432481ef1c1147a6012837d00360e0c8f448ab881210344554841907a497c42051fb80360842876d0ed14fd3b7627b8869052e211c012801b107604d409d812305ce4cc476e51ef8cfa0dba8f5c5f125c547a609a8460a3b70d0494a40c98b360dfc1c080c908050086010801b0101474612d90f8a34b061491350a78192429a8cdc30f06d51d260f982690e9245828ccd091244933ae8cc89c294270d1c5094a2d942628b4675426f8c8a09ba8aec41907bd453e91287ef04ed45365928497134545261ea872081ab0d0406a490f84fa243a47fc8ff1545444e88982dca24f2a741418a6aa22715842fe8ce0a1b327e487b8a8a9ca307b42678e50897f12fc32850cd80b2449a857c4e1215d29be2699149068e49a43b048ff91fe0a0c5374a0983b645aa0b3c34902cd26064c082831189173e33e85ce84ff23bc13f8a08a113073484450798be24e82837c68d0d0218e273cc40d21ed272e10180f29377272c19f89ba9c6b0b9c5624a7394e60a0c4814e2f8d1209ca5efcbdf118d177e8a785de9c4f17c4244493da3f6245601887f581c24b6213cc7f5122a09ec13c893c922b24541428ad49c433cec1338f669c3716cc14e4e0d806237f62a2855119d9022e04584689bf719fc9a14deb806603fc0af8ddba68a04aa6eac0e11ba700c404680a50dae1b84391877504c2149e293838e9b631dd43b449e1881227826cfc817219136061448fc89aeb3f147e486051f9535ce24a813d219a43726b4c0bd04ed355e8ae81289aa317f493b4d3587d228c268fc551262133ee023823d19f534761fa882a99871c94398828e993f14ec2bd4083806a015c12a808299171aec9824b0f85da0a0456f41ad82ea0d040d64acd89a243623eac7d5219128e617691da9447444c2f24a019b6228046618357039e075c1aa8c8b03620684509ca13145a28e45114a019402097c22c835706b248d46b98acd1c4e0adc7108657161e0c8468e4acd9402117412f43eb811e0faa500cacd070a28046b98c77193e1192500cdb11a3a0c845668cc319160d5c0e781d71b6206c45004acd9a3a0bac1ab835b06aa316c6d88d73064235441338aad15920d14566432989fa4742165c2970f8a1f043a2874f06520704165821304e5342e214936498330a2c2058e34886316c40808c188313062421884c2995f3d3c7be83211f0d324e1a8813b0e1531c6351817709a237f225ec51323d612f262cc66d0651200619f82c2842b0a2410a80af0b1e20048d280e694e317cc31c45ab8506163c3558a71081a16aa621c169185b07c48f74be982124ac25f3c5790a812e862a2854720dd2e461828e7893ef27dc1818ba08afb14f42be489589d6225255dc9eb1d8642d2508c2af15e9280615a81a1142127f601781a10151097e6cf8d35039e075c1ad8d0b172231c412f8d6918ee316c6ed8caf03620b040d089fc84bf) (ReplayFast.packedGroup 6 0x57c734401b90be0b0c010801b094a226c29e84cb0c820b0c450839f00361aac44b80c9105a04f437481f30a1e46ac3598123107e43f40fe926f0c7d03262dd80c88c8322e400d458b8d560b2a29ec8410586008429e889b0c8247ec202801b0d9e223c189858a8d9f22841cf82c303f236b433583451039190600d8641111e49d48fd4641880a22841cf82c30c8236b4140834506860cdc42a88471112197605e91c28ca707ec37f464984ea07541974641873e0b0c118463f903601b442542318d5e08c2309c2411a69162e1cc801a8ad7100c20c439f873e20b229fc5f3269914f6252801a8a230d340bb8e0e873f0e7c17c885e8a1b17cc16e441f8d4214421cfc2e10ca6006a1cac6410c7e1f3a1c1c5e905de18421c0c30703e246ea1bfc28b15bd0df61ca841f214108c6118884c859707cc6f1429d8a8a303c2a790b08193206c20688a0804b07ec574401b915203241a9885f0586008429f853d053a006c41c88250d3a38443fb8025106a127c2b584f505961f4c95086da8597163c41b40258586209470887fd0f921fdc34e835306fe0e042789325103e21644198643099a1f4c286858b0b2a101439d401b90be0a7429f85e505860df41bf8383073e197444786cf0d3a17543da81f3003621642768467023a192464784cd0a22416c82987c50df21fe40b48613059628c200dc69d058600941be801b070604d441784671c22132c98a47b5873e14fc2f2802506fa006c1c187b5026a2fd442147b590be03241cf865d111e1b3c34e829d06a60b0c42c88a10b1e20640df81ef1042215c45a87b51c21208635a90fd1035206632e888f10be0e7c36785d50d3a0a7416180210a7e179427682c306fa0e0c233811d191e206442b88c12549206624f88968d9f21140fe885110320b0c01081f30d9e0cfc44381830dfd1b3e1618859116e133428887c30fc648ea32ec39f10be0a7429f85e505860d1492887630df2219c32e8844873f217c14e853f0bca0e7c44786a30d9d0e7e29f85e5003600940c9813510be0a748fd82c306924cd409181e700420e7c18688190d3a17548738c8f10ea127c4384819a20e22ea1cfcf0106da175445d429d85860e041c182e11052206441c836d225622ec42286a103e60d2426981230a221f0c872839f10760a7240cc2e105861754180836d106a44ac40f83490ce2191436dc6431079032642f86db20ea0324410830110a51b6e42f853f0bca0b0c36d883910a6032435188628cbb216432e88b7117613346dc46db90be0b0c34e85d50db60d1443285e715b2495c8aa88190ffe1d9c9a987b3103e212441a48658586008429f853d10ce15ac24f88651069219e1a282c303e21e42432c345058607e43c84863a4a21d8c3b286f90f921b3c422865d10b222ec45b84cd22751b3e161802506fa006c1c18193223e04d49ab465d85860df41c188450cba1b3c233849f023a22cc09e860a904b14fc29e837f0706179c2f4856b24be2092430c2fd06122ca242cc4e3234912be257927090af0dfc1c185e70bd222c2424c4e91091214634f869d1179212620b884186fa0e041ef483d87020e0c44c483b86823a72417c37f0706179c2f488408c930b0c1bf8383191e4d24457925f10e50dce5a387c28587123c161837323d61922413c6b10a3d1c8e2c68c1886e70dcc161848f0e4647a239dc3fb105d1c8e161848f0c920b0c247927911351ba6265888f0d5e07e428987cd0ece217c95188a88b770dfc1c08405080e4e9c44941098b760422161c4e711360b0c44b848f23d6139c416889b092e228a32ec4e9108915f61a3923d23ce494210ac06d04290de68ac919086e7225c161c49310590a764438b2d116d098e32186a30cb905ee2f982d8804305ec1be802123f6096c12b904d200e098c82786370c0e2ca415e902484c70df4010817b23f6095c803853f05861792010c29d070240b414e817b0a7e0e040109063166640341318fbc804300840188547071e151c14e83830702417c2d8802102f61dd43b886f50fb2303478b931d201a0af461d85dd20c217fc12d857c853b0dcc14e8021011e00c40128c0b0eea1b841bc437382f6048414e802100620dcc1c7808f0ed61dd439186e1015227f47198ed90c023b9a1b9c08f00620dcc1bf8383207240a47858f4322be04041049176853b05ec29f854523f6096c12b8ba11fa6406c81e82638dd21792084c10906420a7439d82629047060c19742c386fa208a010c01b042200840bd825710be279c44782c31d69208e81286e91f610086010817a8eab1acc87e4747942628b2367c37d070613a422f417b90be05ec45186cf0a7e0df445485e50baa413a0bdd1fb07060df436790490702410c29f802510be05ec80383130622223c154886d1fd20a5c43e84ab209613b427388a9107e484444d417b86fa1b3c0bd82e10dd24092386c6a118211b6e06488508d9f1b3c36d870d10be223c1a288a88e1b05ec1ae80c910a20a0c45046db80360844386837f0706206c6ec8487112e03c41c0841511260e5c36d8e410e8e023c743474780620294370877507111b6e40d80f111421054449858d082e226c11a92f50a8a483441646cf8036084411a870d070239f4816802d00921d1c03986cf0db630cc75d47479cfa05ec06e8eba8e1b0dfc742802d0706415c1c0905502f6)) (q (ReplayFast.packedGroup 6 0x154c944871705ce48fa106c0f5041a1b44613420d990a067c22a80f51b3a151c63d8049005a0e2c3ba86d521f208d40398d2f01ba31a20cfc6d1033e03d42658d4708ce4d2c64284f909fa35241068cab199e32a42d982b304ab4c8c838420da69603d41068d9d1ac6151c62f420da696083415f82b11af508369a584f909f6083407f8c251af6056c2a389ef1aad083612a820d0dd61dac09590c10e73056c6244255984a35ec0ad897c841b03dc12a85b3041a336a12acc4902b6376a106c547218225f43b882f525d5067e0ee80f50d1e132c6a3846726960b6c63d837709f613fc6c28cb31bbe35ac15f820d01fe352c0cf8c310092056c09586eb0d7202241e58dc7011e31d20cfc0ff01ea361415f8c7b04aa339c2a980510592067c39c8787043608dc69c4d4b8da235266a48033005a305a6a4ccb3005630c26a3cc850c4a333263dcc8518f618946668c8498f7137c6e180f51b12132c6f8854718f6119c65a934b21820afc6b6876b0ee203fc2d980f70fb225f466d82f50bb931ee2a38c8509be10f46f38d4718f60e3c3b887d91736195c6d24c7b89be00c463d4d4781ea362415e8da49a33058411e9288876713f427f83b29977057c0198dda876715641d94bd788da2f5c96592ac990b32140f0869304ee1a0c0e880f506e21b44608ccbb1c52304265dc1e103a203b2649c1e103ba13e427e81d103b2224458184ac982313e427f84191821322644884ac990b093c2ad80f50d061a3c8a1850b0c69320e64182fd05ee270a641c98905f22a325bcc1e103ba07440ec8b788c2700d409a42538ab615fa07ac0f504261a5c345868304a603d437e8613099611a4638d1e31835094e45f80710c4e094a309c613014701fc26581d103b204740d980a298bf0e1c3ba86f50f7e064c0514c5989f213f44484c378066355a0cec773181d028e27c84fb0a7a028c267819c9867037c5d9461389f213f431784a681eb184c12c8257183603d403f4c198a864bd207ac1e109f2074427f8c19266e078427c81d109fe03d494c8c3c9833132c0f084f903a2076427f81b301da106494c8c851a96068c06e88e697cf30ac0ae8db28c27132c0ee84fd0d1e13ec3098be7183630648888211003202d418a8629234e0b7a60cc6130d1e07745f38c1b1bfe132c27e84fb265244442334c11a532352a5fac493177525f6860803312f9184e3098be7a3c6132c27e84fb2222084400c80b50c5e160a309c4cb03ba13f434784fb1836184c18782df22224ca45d0d1a708cd184e027911122e2013402281e109f213fc0dd841925320c646e58c3d0bfe184a5cac23b0482308a5bcc4ad1882056c6634b5d82ba057c6134b47808e22b2258c1f109612cd6317831c86c717ac1718297025e0d8a596c13d05952b4e0238049009528b62d885b30f4f37349a58d6a893711b40ae810109361e9c35d8793259d10c615f815b0861109608084248beb17d40a38486942728642688b3491eb1c5c35e8bfd058e23d2258c13d096120860bb88209417125496848b9815e22e245dc4d1117526b6214848691eb4adc2b947df80be1f7a43fc87f0365230645081b2917f084c2b1855b00e11d4e3a987450e0522f60638026917705dc88587af22ad12f60bb81ed097922e620681f7212d17d624289eb0bea0aa2006c001001a04aa45bd2f3073922d60808426916704ec16548b18faa483c85a48af8d1a1a04319457789b6127c28f81cb0e0915d62bb85250ae922b60158de4915715748da401b803648a2454c01b17cd142e00d850a9147006c5ca464b8036192a0c6c01b03190c9e00d83269143006c8ee489b8036479244cc01b233d225e00d8b5c82ff006c0bf489380364c32447c01b2665222600d9292910f006c941488580363222441c01b2491220600d912490ff006c8f9480f8036203a43ec01b212521ee00d909490f3006c84540278036009a2a0c01b0a8121de276913090eb0cfc91b42cf8ec61d7c3a2874f059d21ce2c38b2890e3292404e486f87be10e4260484183da2102386c1ed0e191d1e1ae874690db00c41c4486b868e31c241cc23d24c519ae0fc866a83531aa40d445ed8bda20e2419c5f510651b3e35886ce90d3128483c48678d66466a432c1f9144d218e0fa91ba90bf1abc569442f89c210ba42dc3f9197521661fc8d4890af0fe46e4485587f2382a429c3f91a3121461fc8c82909b0fe46f9484b87f23812424c3f91c25211e00d9144908b09746a345858d4e161232dc69d0cb5210e1a089ac90831a84505483f85d23852148c23b052120f61708fd883530c1c0d441af83e206ba41dc5f710b520e629d92ee906f0ba4873483586924cd2419c53b25cd20be35090d0905b0d4462f48158bee2052134c1e704d1199e354866690530c0470e4825817e1c82410c4d12479207e1fc8daa903b1e0c6f0481b830a13949454819806233d216bc2d905ae1fde33f81cb06e11f3e18983988f6b07f48ec473b8d0207341b847239f020c847ab46e98162460a2d4c1f9080e16a236dc4eb20fd1b3e2738665894a146a331c1f50e45198618191bc859f31641674641865e07248f791668c7f198c332866084ab156c12a913e8b7716cc85285dc8a7b2f2452084d11779143e34686810c610e7e2f785668587276c77442799d7240cc0d18f08819309e447a402182b6) (ReplayFast.packedGroup 6 0x1514019838506ea082402282e1012e028c49c84ef1846300c45f8ad30a6235844fd92f50ed61dd43b8876d0e2e1e4c37a86d50fb21af43778bfd00ea15cc2b8858f015e17a40ac81510c0603ec35c812d086e05cc6a7909b1736190c3a1404b88de003c69c8c3103c21a4c125827704b2013c04b81d101da31d406e890704ce3432007c071077201fc0268c71012e028c49c84ef07aa0f746a4853901f20dd42a2844d086e11c45698a310ed61dd43bb87930dea1b840078c051b5236f46d7808f0b62040452890bd0e8610944be8b7b0d721a7432181e7032a48ec0a885e70a6e082440588050fa60efc02583ed038d003e04b81a1025a003c4fe44719856312461f8c0d221e303a07cc1d103b206c427f80a312720f5402681e10a72368c6188dc703420f6c0778dcb01be236c474824107c611ca038c3b900fe31c40e881d9222214e40d880711b46373c61881a101f101c61dc911108e231c46a4804d008a1a0c3478c590bfe18c46658b9500e111c61dc804d0a8a31c48888539014624e41ea8d4900fe36cc6fb808f071e1dd437089fc88df028c1ee8938877311bc8888c7103ba1a0c27e81d10d1e13ec1b78471063a0c5431383b905bd11c634181d106de2cd2237c1e104220054349827523250ee6994846487670dd41bb8dc2871708ec66b422f89fa13ec6129329187d06ae0288209020201141bb84fb09fe303c14e876b19a61e4c35c88b501120ee41e58c3882f305e441641439c06050a0a0c2c7256d03d60518939089a115c6e74097845e028c49c809701ea11049a58d7a81eb025c07a822f014624e40a08d7b1ae2359c5998c2503560134038838b07ba35aa1c5c241008a03d4638822f195200ac2a28a3119a634aa0d5c0f518e208bc654802b02020dec12c9111042235ac00a83b318c635b40d08049071634120a0c09701ea31c434581d903560cd40a086d104b244441088d49002a00641d984711be2333c70f8c9d1a4e31246ef8377009204040d0838b97aa1b5c40c41418d16076419a8097014624e41c583dd00fe00bc237804d0282387c6938c491bbe0dec080820b011a2b4c8ba8a3088df2ccc07a438b8d16076419a8097193a050607a85c3028106ae04b8dbd0b8603d434581d9066a050623882a7003206ac108409781ea31c427e84fb02824ca404b807f058231bc27d84fd01ea31c40a09329012e01fc1608daf020216c41bd804d0a8601140178d09041602341c587110d862b4c5998c2a8717028c49c858907aa36a20a0c22f1ace0b04654409781ea0964108801507661b4463891111a92025c1608daf1856368c6378da506f604042a38049071e1dac5ea8d08812f03d412c86d118e244446a480a31272305c6598c4d0a8e0f5465c8ca3194e025c0a040f5845e03d434581dd03b21a3c6b1838b1b3a35fc1608cab00fe474c16e84de871703d41178d630b861a3c0ee838b00e2084c16e82a90032084434984fd0d1e13fc2a0825d263e159a1c5c0f5045e358c4ad85c303ba1a3c23882a70032427c16e422f81ea028c49c822f056e0ad41c5846f08b632aa1c5cccf0716306a237c46f00fd08be07a80a3127208bc15c8d7f1b7a2ccc615802b08de01340388241008e14c45f380750daa1dd451884571b4511be31382590d06074423748bf809a308c69c8d53008e15148b790f311591a5e05184571271136600a92188717478c6ce422f81ea35fc65691e300fd03d60518939071603d422d8ca7057634ca07ac38b01ea1a5c349868b03c21a0c26c88bf049e084400a8275045d13660e880f50da2078407682e10d060dc434982771c510e2e1c5821309b225b415982bd05c21a3c0ee82dd0d16076426f8d6692db0b8426c868f03ba0e2c10982dd0d1607646de82af1af6137e19a923489b30b8434781dd0716084c16e80f50da21a0c0e884d909be312439c823d130a0b8c1b8898689bf0afc15e8cac89b307440ee80f50da20b84347838b04260b7405189390d260784341823506e209dc84386350896136426f873913860b8c4d944df81ea1b4415f8cb3182e151c023897525e9136665382bf1ac10e2e07a838b057e0af462f8cac871703d467e91d3199e0aec6de40f580fe0afc15d80f500e236f207ac38b0d1e0b84341863303ba084c16e80f487170b8434781dd04260b7434181d105a218e499f42d18146113449c40f583a24cfa051c0f50145067e15c914a81eb132c27c81d103b213ec642819f08a606cc168838b01ea25da1c5c2d109960764642819f08a607440d983d907a60e2c36884df186a30e460a84d918790b46642819f08a60f641e9838b19720b4465e40f589960764642819f08a607440d983d907a60e2c26f80f502b636246c58c691b1a13660d184d88e73367439c8cce871732140cf84530872330407a8d8f0da230fc0ad81d1099613e40ec84fb036625da168c4ab033e07441ec81e109f213ec27f80f312d908363bb879305a1067e642819f08aa08346ef80f51b0a132c0ee81d10d1e0e2c1598d6b23a64cb416e89ee9427284c26984cd142d0836106823521f2067a106c6d1041927be8989234841b08341c5c4f909f64dba106c20d13de0af4615820d057a151c0cf8c7b005a0e2c3b587750e2e1b5497482e70286317e8e98ce293df0834642819f08aa31ec62490f9005a093c1c48cfd0ed6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbac0b985408d271dd40b086d500ed06be35781ae8d1f1284900468b8d0e19f4319468380b2483c8a7414f829e013a338c04700e5120e24183ac8cab15146764615895629522ecc54519dd171e023855112a516de7448b8c8b0f043c013457180a649622b7cb2926c2263a2b3c2e91689158e8a68b288a972a442c145398c96130229bc05523ea020229ac899160514c628682dd0a5b155c2bd4425893e1092295c25b2221109e29a842709520f2a27fc3e3128513f6367929889f72c4c4d282ed15f513e628580448037020400f801a89df2e0c2058b8a89bf2a5c54d8493131112b632584c6825b04040d1802f041a1bac0964491902e19a499443c9910e009c21a818d07920272239cb27163e101c592447189a6133451f418b831611be0c3802688db00a486344258a3a146c0e5928e87db0c4490343b99c0e437c48043b5818602e420c43b3831646da1cbc40711a50e2e08d85cd25f10df62d8842486f700b46194371805e068c85e43678a864262168c7bf221e27ea01ac03501210b3676192bf0622432212ac645068219c20dec1eb05f206f2117c1fd030606c20f1c04f11420242003c0070fbd078600388aa83bb001c43f41d9800e18520e8c0070ea106ae00385b6833f001c3894195800e27420b9c0070b8d0566003924e822b001c08a412b800e473a051c0072145025e00385628123001c855407f800e1a62027c00703c501360fd888e808b226c31a400f8a5a0efa003c007001e01fa003c007001f1b440074007814624e41ea8045000e00cc026920b0eea1b841c2804f0a72023c4fe80a501c234ca027c0070066013490587750dc2011400383851a8614e448a8d1480970c1c1b340458122011402584f909fa129c0e881dd03b20784256800f0d061a3c01b804f269a0dc4649404f801e077434181d10d1e4cec16e83710ff5012e599800e808b01140078b3305a2003c341868f0da218e2022c5ff000e025c05189390d061a3c02286330c6a113c21b804b009e330466785b1189a00c4838404f800e003c04b81dd0d060744347812b16f616c40278d8e8257003c0ee868303a21a3c6ce804f86e23b3c2a582dc8097096c007404580960b842ff80070c5e013403f80450a8a00cc1c7876d0d7a15bc048800f00ca025c27c84fd16422c9467c89a28097003c341868f0da218c2003c0a312720f7400786d1001e27946e183b30096377c516809709fa13ec02680450a86013c0ac8dcb16462c8442e8c75072e04ac003802f02e6371c1da871106fa1b0c07f87a682e7028c1e7893882b3003c4f28dc3014624e41f183d51b8d03d629d857e80971a5c27c84fd009614c46e78891009614c43138158809703d42478697014624e42208dcd001e025c34184fd0d1e13fc2ec8b290c72361c6e1846d009626920acc00f0d061a3c59986388257023468640fb82ee3942048c0970096268a027c09709fe2c7a025c09709f213f459084931649003e007804b009e024207cc547033d02466ce8097014624e427c84fd012210dc22784a71b1e32ac22585ff0b622dec6c2409183c2077434184f909fa07440ec868f0c6a3222027c04b014624e404880f9089610dc2278d490256013c1218d610bfe025c07d8cb3198216c483840fb848617fc69c82430a8e10c46a7404f81f6013c4c4412b999a03e207dc0a3127203e4227844b1a9210dc048804b001e025c27c84fd02b61ce46598cc10b62095207cc04f001e03e407d90f916f103ee07c8091009e025c6a98243130503e607c800f0096013c048868f0d0618d427c84fd0c1212441218d6081f31a3c0078683009618d404b8b28812313e427e8091094e012c62480a3127210dc61f85b1089630c42a3844f1a92025c2ff915081231a3c0078683009618d404b8c49255e3102038c5b30592336c85492f0809f003c34181d106e2012c007809703ba1a0c347804f0c6a2ca4581865505ba093c026404f8096003c34981e10d061a3c0278633049e09dc608404f814624e421b844b0096003c04b81dd0d1e2ca458182dd049e013403f86071892377c70f810118f9012e05189390882003c04b844d08b6115c0258c27182e30c461f804f1881012e0518939089a115c22d8d490882003c04b81e103ba07440ec804b1b1e36142568cab16ba04046ed404b814624e4226845708b63524220804b1982373470b807119f6301c04882431a9d01c636a8db08097028c49c844d08ae116c6a4800f012e012c0388047047a34646638b7902022f72038c00f014624e422d844d08ae3524025807106f6025c0518939198e2de46bc8101071a0124095852b0a52149437586bb0f261ae41ea839d116a0edc6fb4071814624e422d804b012e13f427f816100e232848a38cb508da2692038c097009f040465d404b814624e422b845b012e32cc07a815b059a1bb431d87a919f611cc2ec9122801f025c051893909f213f4007823504b2092c026807f009e011402580330a8a01c407c844d071631042c391f881f3003c11a825900fe092c027804b00e201342a28033070a011463880970716312407c84651882106c3028d03045d03e6025800f04b201342a2824b009e08d403f8071006601141c582e1014624e421b8c3f0b6204042a28033008a0e2c04b838f03560e345bd876b0eea1e4c37a8425217a079c6b94071809a) (ReplayFast.packedGroup 6 0x2aec1158ec3045a052c8f842ff85fe30e2430c58f14c10bfe43082ff134530e661c8a9e85fb26241738a8485cb0bf417289b285ff218417f89d6822f045c19a42f195f2268c1788a7a8557044c1554a2199d6288255bc86105fe2ada5c0c33d06922e02650c89307f5065e81a8f09206e065c7f14b0b96160cec59d4b9f973e2e3c1a48a2e8c33188c0d58618993b069474b4c93971a15b45c54c8986762a2a5cfc345270107860f083b0917729045de88bb17912e66323812312d12d96561834312d129de5b2833f173d194694e8b9916551866328861883c344340f049e1872e10344f049838c961312318c6910d0a18c2179cb2905e62ca453b82f51305321633f836a99073b847d582b91efd309677282c11f95044e0898c2494e31ac45384c71863a0c5435885f30c6130fe399828c8c671a44342863285e70c241794c3994f60c044c44b9184520e7a578cb2504622c42577cb251346124c5904ac79522249a55bc2e513712a0626e8964931726044c54a65a6a206aa505c2a105bd24965888b8f138620d4517492398e200cc0188e8e8e770ff439d83fa8efb1df48bd8923080e24924cec50b115d249e61c8c83187e2c42483d31f19c2165c41248f78b1e169246ac1110c25234635989ce84fb09f454088f70506299213ec27d04f60a2455b427d924e09f4483439791aa0e5c46845ad8d6617cc50542f385e626720ecc5ad03b11fb65e589d70fda2e32553c1cd080529ce8198ec503423c6a533d199248d27de6918b9113ed09565508a8b153609544fc4a59971608c45e24a4f80b233a24f4c6870cfa18c24bfc5e9027627a223ac88708e925a64bf8a40922f245c539483d907a2b1c7cb86051f31259e1418a669233259c13e82891231259e4b4827b15e123be52788ef0812296248bc96704fa0a2448b496795de09ec4b34a7394e62a9a63dc893080131d6440827698e33a8c0178ee298df408475c8dd31ed531a617b8d1698c715b47cb48718d5221c2596c41510492c3e7c88e9f1f1a3e540968ede94bf17dc44c47298e6e1ca466e4a0b861e297a038c2bf00e126362498b2c897b133c25e4871860e282a434c0b910e114460f58510876707c458742d180660b421c1c6a9070507b60f6898c818303041d94147828e21a204bc213012d161624b858486f307a41bc4bb3805a2eca288c4f30a21317e352926c961f163c58745a98b1a16a262cc28b233929be0f68a6e809712540254c4d861224fa624d0c904524822620d3192651261e0f38986987f0c0c4d14be9a2a6464a3a3c747187d1e6e6f6879b17d121f643e82da987f4a745c74c3d9386048c517493d927a0e1a61ccc8314f530d673f8fa7048e40fa264c69d235d12b6264843f095930ce17c89d69603123c58049b5986226a417189b498630bb417c8afe98574a9c17182f91365309e5a789d305da2e22612c117009d308e5cd8a9b21f62a3260dc9f915420d1c5464c17a0023e1c1238e72982b395c7964c0d971245e46064c118a7a459a606cbc908e23032219c2a508660a9a606c6a323611fa6351934f0fd1223e4478bc8980f21ec2444c05948a2f3c87b8b709807285458883471655144e35083730a25066e133819a91c703ac074804e80ff238c03f4841868221025f3c1f10f230d143c84bdda69e0d9204bc2eb012d2f0e6a88ec324bd171e2a185c6973b11c47d3453d853e0c52238c53d08e2291c2678bc297372a8454d84d313f103be10180ee972b06342614b7983a6027443e409b8046026c0514a5193f226245508a7b106a2a6a4e4c6a12201067e0fd90e9141a4634077814f833e2942051c0a3029d07660ec91f10a810bde4308b7905ee0bfc4e44b7996f22ca252ac14714a92de6184830513412d7631984510c71171e12085c6886300ac2184b4581fe2f52241ca8d04622a6a003c0070906013a031c06311412cd650f8a45105225ca589d1f104652bee098888719bd28864e28a2117392b4e56982b3057e3bc2569cf1d05623fba4cdc5f705b520b64168948925707c449549918bee0b7a402c1ab100915be2b78991060238d24c8c99113352b160ca857e94ab10b42434a518172220a516c68d0d0218d233ac4170ce9285e32688a893fb15648f849efa00a181c82349e5913618c24c8c2e9132112d603d84b493a317bc11949c78aa2153c79c49bd830e013c0898332934b06ac2f2498782461c224c2d0c9240125de1e3872092eb2e3c58885d51719223e5b68b4f111e2c920efc1cf03be03b24b6cd9f2175256e00383b092a72a346d68a9a9273148c1ed84b2922b123c9cd45f5a1aa17d2480c64d0a81234e5e488d3179d238e19485f90a81234e59589d910522d52416c82d1241232600f90ca8acf159c5ce48bf8bd20ba41f748b5923e2324176891a9157238c5d2488f90022f1a43fc9d9137a20044d9485d87b611a2416c8e7129e233c0b3894c903307cc466480583a2119a3fdd1810d0236522fdc2a30a8117de2fd85f70a8116662cc850b0a1d1f7e35286a71789186630c862300fd1efe6d68b42803735a400d47a796860b9c4e14751a192129a3a1c879110e027239ccac505da266a389cc291a0e34446db4711912e0cd2377c9c720e51bb61b4836b039a4722375cd1b1a1d1b0e3618eb88cab15442d086548d87038406e8e7a8d330af459446978426)) (q (ReplayFast.packedGroup 6 0x25c18b85ff1c52065a04bc5f7012d188e30c88fb0ca213b483f91c28c330994899841918dd0d8e6128fa0815702ac72e8e3918463992055c3631f663cac7a98ea317fa00a40558cf486c700b41c4876b0eea1c5c37080a91d362ff4755410b9f563a847d48e631f363ca499080cb8d922ff204bd32d2236042c16f4025812e03c42028d1b019a009417080cb0dd625e431185d10c320f6c1e88acf14de11843248cf1041e0c4486a8b7d065e1fb4263863d0fd22e2485783628fdb11c4786857d187919267508fa91cc63d447cd808d0a8a2eca311c0970196217407841e19e223c0c7878c191c99032e04b80f11bb2346c0ef90f90076471411a8afb265a136409a80cb0c920cbc088850b08b617fc31181470e8e0f442a484c303c211c452e8e7f1a6a40fa065c13502220f6c22f4097812e4c6c0658097004a43e48e2845b046a420445d85ff0622421441187ec9177469c32440cb812e37bc04b802521f2471411a80cb0bfe27a492687ed9c5216ee32881979e523a847d48e631f3615440cb40cb812e04c48e2802505c20c5c27685f72102117c16f88170b9a4c6421a8419253238a46ba87ec812f009410385bb019618642ff80970496142c47d85491c52248c45d4713999e1c4a04bc6230bfe081c06585d105c2032428589230a92025c47d88bb9f52398c7cd8f290482332a04bc979012e18f447d8a6f1dc23e947318c3d02ba1fa44ec46199446469c18e831707aa17dc107824b1975032e01d91c5265a136409a845b0046042c086832f0e8e192438980910a16032c2cb8619078a0622389c2eb04be34c45f787128c93264418b45bb8c92119401285bb117627a418890d522ce1d1c6598e29190522ee23483db1c5220b447d895a8b77119423480c9063a0c5410885ff13d20b1c00c85bb2632304421a83db253223ec7d045bb8e8e205c7d48f9b1f563dfc64185430b751926103802521f200ec8e2932d09b204d411a802302160434088832f08be1d1c1ea8991062e17fc2878631028e02441ed80cb07f638a41d88ea11f52398c7cd8549032f00a4665402585c2065c68d8d3d01e200948c0824b080a1a2444083db18220f443a38bf7098e11c461a41979176192423484ed032d2e460e681b08c93282c669859904962e420cbc8bb08ca11a48998a0b19a61664125838b0c920c543a382c707b64a640cb903094170c7418b820f0496382450548bb80764714139868d1416334c18b457d92f243ec5e488bb14822ef44e98c0d096e15f2669c59904e531be94c8fa10d8631ba5d8cf451cfe409c7b68d11207d265e139880f04e21a343448847021e265a505c80f04e2076c505884696e744542f24251979e2a844a789d9176209445e64a25a52e2dcc5128a4696e70d2419e8b72999f0d541ab8746999b2e2c5e68347148527065e78349148926ee4dd8337068a270229ec31505be14f43a34acf91f619449458d0f066a116c4f44a5994b208c44308ace9723142c18a85651721157e5e68bc9080e2ec202dcec30456157c02d8402998f194489888fa86c7217c1b18b8f105e28ba1b1c1f90fd22d545b983631775330647e8a9d081a2a6a65ecc7b253127c61a2856293bf06e483f813313be078a21ac541086a0e8c4f549df894e10f41d2848c872f0e5c4ef840b13e11f5e2c787d686f7151c1bd4cbb956e0b7a65cc7df0d421aac5fd48bd818622f265ac05b08012b7e02f916a956b08c459c8adf156923a620388e894db163c2c68a6c842b2ac44d18b2712422be453d81ef042932ce5938cad0b9324842068b24897f172425f487b813a21ea3f6cae31796163c3f64cad93462ac45938b1107662be2655d235211a32a62e5924c994f2c5c57f8ab513520ecc59c4c6b9e3e06847634be38cfa2f8a626c94f179a102c5d84b7d971e2b945e68b55076627621bdc08d06f52bce57984c296172a144c48a9d151a0ecc5354a77a6ba43724d7cb0b14ee0d1419b8b7c80ff19fc03f499f933e26bc19d89a096172c2c58b41d984264244175848b0cfe076256fc58f15bd30ce0c284c28ad70f442b54c2b8ada317a03fc6870d1a01fa614d3192409308e436803125c129be5888b25142a29bc5954a5da04a3cfc80f8fe117ae408a514ca5d067e28a2526c8ef11da102c5264c038d0e1a34348807e97ef306c6114bef985234c406e8c6a97bb03747c24b5b96b60afc1598eee96b73c441588fe48acf159c17182fb16b51b0e36180e101c638f24adcea11f42037c731412b82561502218c6070a8610c20c8c3b112b600740c848c5a18a3ad2181c30311892de650d89b48f4f4a9c61587a6883f1a8c5ee43738d420dcc20f48058942201491545b78b6e4e446198b28921b2fdc48688e491f72e7c60148db91f6236c1a38904956f076c5bc4327839a0c9c0d947f7856e0b0477642f38fee2adc17948d789a22fba181c8d70606313246bc8cd060a235a58dc13111110bf673a815d1df5008658d82fd0041328e47e8a8d152a198c54e4c39840638da415d20f10552aee1598b2880433e4c0108ee6923b38ec48e8f8e920717dc16e482ba16a0eac415856105b91fde3fb8988918b2314481830711f51fde54282f5153d178624287f7090d176e2fb82d885fb05840af8e4885e327542b689d684a301b40f7825085cb178429485da845b0bc417282fc8297) (ReplayFast.packedGroup 6 0x131c23880cd04960cd4512864882334a7c8a481b88167009417080b310ce1acc18989cf06de07940e581cd0282047c20292991982299c08c848f13ca05a4206822f13aa290c5938ae100da0d2413d8e6282d3233c249850b2426251208cc119081a2f344ea8a43106a2c9a08fc141023e123c0b489e4828325240a08a9a82d317442478169045e094424981d9105e290c4fc8a3d051201b428580791cce0e8c20c41d9891e0854577859903b209da128c973105e268a117c48f13b22f345238aa116562fd403682890246389c2248e4882d3239c4a7882f1241047e528811f129205065e28a4113a62f24592828900da0d24731411f8232047c03681410d4247b41138af90246287a0a0cbcd24822d5208fc9d513b225cc4d1828909a60d24530866f13910466473894f119e20d449040b3804a0d5408c89cf03fa19fc33e82f101664a6453e814104a2047c3d284ed2102277a0a0c9cf0cfa4a6453e81fd061a050443b888e8283047c2068b27179a2f2c5a8880110ee2dba08fc94f119e25344a3892103e6190c26685d506e502ce1aa81fd139e19fc178814104a20b840a0816903ee273c34d85150f8e047c372822f153e2f2c5e78b4901660714963422f8a2a1f0c3f187c50ff208bc30885d507de196c336833f0cb2132c26687b523962daa308cb27185629ea117cbcd18562a820b4c94b119e253447e856d1c0e125c62f4141939e19fc34d81fd06aa0b8418688d305e205044a489d3178e223c5928b4f03de1754117811d168105060b4814085e3123c44884ed037241fc840813303c62c048b583a90a8105a60fb89cf0d3605a41788b5302760b2c21ac11d26350bc60fb89cf0d3614543e387e70f861f8c3e287f90d020bc441f865b16a20cfc91c8b3f23c22afa178c1f70a2a1f1c3f38b2715f222cc91c91c7023a2ac4109929f04ed05a64d989d70d7e268a0a0c8cf129a49fc4904119804a04640b48251105a05042068e3084a30bc44a4414185c20504416416985c20c3441681690ac62244718840d111e29044e98bc70e122f220b4c141169e29044e98bc7164a20dc5e44141881a2c9c5e68bcb264a290a08cc02505c220b408c82f1063205a42478563112224545bf814d240642ec8b5842d0a8210d42f28565083209444cb85d5138205020b4c1f71972294428a87c50f8e047c37c86e500da49740b481c501664ea459342f195362f144e98bc700da15b41448e6c823f27544c482f118be275a08cc2e1061a234c5378a59094e28ac53788d3197207dc28a8a2914ba1f143e389a316522c9c57c8a150ff21f9c62f85e90232471c3a48841023e184491c813f0e32386a537c8d30ac6224452e888f1482274c5e387099a1607a40918709177929760fb8b3524e60d246028c1f1a162f0252cc8d30f3e0f6c9b6811d145228ae5a78a4113a62f1c41b8b249453234c65c88b3166a49cc41a89d69167268c4598af89447068c0d38f0e93d3211c13849979e9a41b41208e8c8c331864784903705723f8a4c8cb8114c60cfc515496794520cf45a548d791ae2fe24accc3515120b0c1238c6a91772a8454f8a7b153649cc4fc46499762192230ec967150d16ee40b8466832f3f1c76280dd1d15050636185ba82172bb47d24069971e2f341408ae4804b00949bb8069004a0cac085831d0afa17fc7318fa91e5209040cb410b804a042c034832b046a083c0a08e29032e16ec2ff83d1062e14f655b88ba8283203c2f18a0a821700949bb814100d2009429e80c9062a0b1c195810a8a7b05040348025063a0c54638861d058e15f440782710216076c36d853c828300949bb895900d200940a081ff09d629e418b8e29198e0b1c085414192b201a411a8e2911f6065c0a0810a92b30094505849b894a126a389c46908be044488d42d394d2256448640698496009403484eb21f206e2034c069049600949bb80c91d860c5447d82d31d423dfc7ce8f9b1cc63ea41bb8049006228c43b590f91ea22d14770462989d606e224dc6b113c90cae47d832b0ca101a6012850104961c4c87c9133132e0c7418a8629250208a42a088fb0d9215f42e08ca31cc63e743248ee11f463e94034849a8e27009438984a51321265e1018ae89323092c18e4713849631c4012457d8afa1c4c4a58287126d24962d0894a9247002c5d9485d90c22c623f6c133163515f647e8a8d05162a720f0cb2716220a2c49040aba40242ec95f4025815603c42028d1b004a123c170865303c218a422685e516e643843a3857c83c302ac68d80250ca603c420280cd091e0b8447d857d07b60f4432490e109860624263843d232a10a4344918119e208d41078311079232b402081e126b630f22bec57d124a2e222bec4711b7215f459247e987fa0fec0638d6e8e270a241428b8a8d9344cc907880f1c4a09c231ec03b238a265a311c24b21dd186630c8ef105823fba30cc2b5056e3c722ddc95b0c9102ae01280ab089a115431485e50d6e2dcc0dc87470e2618645328e29085e2e72055c0250c4618f427681b9087a43e48e28131046a38a40558317195617fc41185ba815706e48e2803b21f2064c1638311021602ac25386510112497c92689010752009a31ec623004a123c17089790c7a38a447d8ea11cc619244ad80df07b629641618a408c7b43e48e2911b265a08d4086832f0e8e))) (q (q (ReplayFast.packedGroup 6 0x5ac9388093096e041c192806700d605f2076cac30c8e10744b4847322c611e205dd17101e102e601d820122e203b486980b90176161c0dd8111063211620ddd171037511668b8820101da02fc22c8501023a0b843f89171040203b405f84590a020474170830f09be162a3f8ca5713122a7454a8a97080e263218cc14717860c6222cc4590fe22a6a52bca570d5649aa52bcaa30d4a2a9222cc459004929468b890e28b17262454e8a85152a2a6c09d84070b15293616c85c30a811fae3238ac305da1fac618864680a3154c0288a228aef2f7c534451f89b610a42bb851f0d0e487a525c2b919e508ce95f8cb5046528f61d1848a946f0d441a68b428cc7290c4738a3b0cc628ba503ca07148928ae4a380f0945301cc89b92fa8b9f19fc2e74a11942226a40f88b168f631ec45d3414f9bb2346c0fd814f19bd288e99c8267187e1c6a50fcbe1092e191a50acb8b14862efc4358bcc942307cc0fc89a08b8f00ac2e34a0b85560b7a4acc5510435120e4ac8482940727e4522856d148527fe97290b693df018401349e580261e241df49df8c4a160a4edca41143628ba4e2c7e9091921964328a9a8377221c0dd482f905e28c2360c5470d8126ce5e58a43165e2f124acc8650462324a432cbc70ada2f1240cc865103124ee43289b303de24ea42ec85d12b126ce43288191389269e3508514932f15448944991804610b460345f593d617d24bbc21d24490e1e2a28386903307dc40c49719cca037c751454d8a9a25c24aec4f109ea13dc5e9495b90f601e24a3c3d9004925067be8f87056a3b7a499cf8d1e9e32bc401492f8592284237fd07f0dfd246680085a11ff1232e8008ff31d62383479b446f865e4b74237485d9196276a332c83d0d7e2ca20cbc66512b900f60cb885d00791f9e3f38c0a845308a40bd48b7956e1432085c49f02151d0e2808cb88c9701f43a1437786ee22da256c64b095913f620284fc88fb125423e429d86ee0a72488cc49216920ee41d8905844a1502477c7d905c9133e2678a5b14c6133452b48eb956e240a39cc73915ad23a61b5908906d123667d08ea5034e3f1a46bc36b06d21a0494648cb9512091c5118c9d1d7921ee0e981db10f5231e2fb8840916723bc526840d116522ee43781a7034a3a42459c8ef11d22932450c08d19ea44741304885914206da37fc5c910e506060c086fe90e704cc0988026899f235c26984cf17e5045e1548117054d025e04b8a7290df3bcc7ff81a31d61217607180e11c8515be2b789b7108f0a0c465437b9f123a7c7a78e611f320dec7c74841956e0b6a41fc15f02c2393a031d07f2102018c0db4837908e2212391c7231f4120be645876a90272ad4557885d162d1fa633f8c028fcf00c45254609926618244ff47a5800620f2304c6090c1a41b2384c90106691afe38486be8eab27bc822474996b628da06cc67f01b11c667c38f99056e3df2384c7091dd60aec7d54709857a0afc77046c3827a4c2235fcf871f320b0476f466f82260a92332c8f3128223640d4896a85e30fec1fe868105e118f64378189217d17260c0809c8a0f1c841fe8597076110962e6811b09350ece2e48b2686232cdc58a8afd134e0ecc55942799eb6200c7df4003884a009433680030d620f643324003804a0f4c336842500060f640dc803f22221bf412b831104f20b0c283427992f219bc31e8a6906de244c1698619183e08bc13c8c2911d519be94c83ff1c5119b61ee80248cb30a2c5014649948228f42498972825b3a847708f9f1f4e04b47d1405ba122429c02d463d901e27a41518747045e09e4473462f87fe3b0c3f4442588fe009400183dd058606e41ec83d30c5e00e40408571084918be1ec850791f608bc473449b917a224c390447f941638a2212c2c3148e10941f78140884b3e841f7c8e71486102c51d41419f96195c7e3410d892a179c09e850708fd042e085843f0849042e24284870cfe42b204bc14104f100f673580df1d51000e87c91e3004a00f41ec8447012e114c08e82e10012064c44a86fd04ae18f465582c7062242ec4488003118e244c488899907de217c0f98c8e812f192401283d907a600f41ee84530dfa042c31e809720fe225408683110a1e1c8494c8fcb1f423e0415b8cac821b0c5c85d8890812f04d404b8189021a0c5c197849b0e8e2e72085c10b0c5d192631e8e288c83483c1ff80aa800739a47e98f311d4e1e7c0018bfc82133e147e78f5d02123f02317cf591f4a3ef47c181091f9905964908165164d18b64a78b8f05162f32308c5451a75166645e84008b0b009c45e8976804b2ccc012455d8aba338225fc6c9257d1246253919515e5119648c8a7515520a0c48243ef933229a42ea836e86e71ac485c436f925e204a18ac80f054627a2178c1cd0a41079607180e11c7d022e4fe80790af500960458355004a079431786270c5a0c3c18991e321ae119486a8641097e2b12128c873132216144b3422f8d86256a045c025011618bc10ac2590b050766248845e811700940ec831503ca189c8f18211003245fc07a89eb011507960ec85830049076612c802482d3456c2bd4141834a069c74a40b395d611a2012c025220e02ca08fcaa121b22a6a059c025016606ec0ea90e307b64a2c87e867d07a2131c23884050eaa047c45d8c35066a289208fd0fd0cfa) (ReplayFast.packedGroup 6 0x45c48fa807b06c22ccc1268473009a10742fe867f0d1a17c46ca8d6901d917f68b88473083a10145998361009a093403d91f5037a019432385fd0fde35a44f380ed88e62e64076848f143e17149c684471dbd191e2029171166601342398b99083a06f493a814716ca446c77945fd969a122a1b0d17104ae279c8b886d106c206f420291f500ca01ec2e285fd091a11cc20e848f046a01345618473241e191c4b48b6508f21ab446545fd891e101433f85f11b2a013407645c58912121c2b083ae86c317f48b88405037a1b4412b836124ea1fac250863708e61124026844112d22d944374361880a45c412b85fd00fa01ec8fa81bd0da201941b080bd232e45a43418655091647c42e2854086c31014026842d12d211d41b08655891e03b21b0c7eb158608d420291f50c8e24c432a8a1f271a2d3c239813b06c1195675a8f93200e3cec80d80310ca917f68b8840523ea06f42fe934c837b06f48b8841d08e51cbe9b887b2837b06f43fa8968837b191c3978ac30f6204f403288090ec61be40de847290132b0c8ab855e8f671ecc5e2472f8e5e11ca20ec64705f20c04561927508391fd6202804c8e5f1014026917124ea10743d886470fbe2244032896903ce20243fa82570e5d1fd62d089b286c307c41a1836103791cbe25388911f2516d64e985b5119d19260d386488d5f458c5e386af17191c9e5c4840d1715128e25185970e42030c1fd83a3074e20941ff87f512be24940e681d504ae1cbc012872711060f7428e882c92bf165c41283fb0aca15641d3895e8feb165c39081cd07f60e8c41283ff0fea38a24afd0cb04b924960e6926f1c511fd69379107094d1cbe71481cd24de148c44844a38b2e1c840e6882509461cba13dc94b15c209ec54e472fa22203240128368894748942b2924680031fd401280011ca63bac780895f1d3203742518edb1e220234397892492bf3c8c0008e531dd63c0412187f51e2a3a6406e82918a8a0a423fac3d90fea1b44729895f04b2128c780495f87a61fd43688f1d0afe4d542c1855907f624f607884fc924b094c76847f58fea00047294923849218340b091388feb3bac74c8f2301ba0f640328f1d0e6b03c4492429192464bd2000ceeb127a3c541ec8f1d1db63c4474c917101c21b4479185a104ae09347808ed106be099c62a82910e6a000436f87f4927b24f478e86d11e46151476d8f111d3202343f381a712bd24f63688f230a8a3bac76d893d1d31257e1ed8f208947093c7758e991db63b4478880dd011a1cba03cc4a300f11a5e4dd899e8c43190c26689c88b3707540e681b2873b3acc0d18efa8653432434b90b4859b01842b283b1075e4b0c31085410b7e170c194859b0599003e3bb86bb00920f8c007839c87971a244af83ca92fb11c47ca495386d237ec1b54931a57e2c4a485c25722550ace7bf8fab05663e1a47cca2508e240ea47ac30d22562e8c996830d190a21f238cc76b11ea1db2237c46f1046136230ec61d11f1002e38c82af057a002a477c8fb1739239651a865911c922162ea90028d530d641ad83551afa15dc698469386ae0d6c1aa8acb12162b22292c39f0a810bbe5948b0505de2c721e4c18319560cba198c115079104ce0fe813311090c168ef8330850b1aa41828285126101fe03f84848437430415f88ef0ee101de03b8e5f0436095c7b1824d006e279c3d388b70b6d086e03b91711cbd01de52b806500ee254c7b740778d2609647b189e7046a01dc7928047019a00b403986cb0e2e4bd4292821b058e1e9a349cf7700ee3c9411a8047019a25f49b38f6e80ef01dc76b897d1ede295c1278f770a8a092c7b18235005a03347b489e714b23de422a838f0d263dd252ccf631ab63d5203bc97d1ede295c1278f7704963d8c11a80cd02b601dc36a87751461295e7b48a5921f2295a52cc97d0049295e76b8f551ec6279c121835f189d28ae127825292fb01944a9c3d901e11cfe0a684be8b1f0ac46f542e9857e25f210bc04924cd002e757800b0b1e39c48b8824d1e6a08d47c280e11fde1b447f8821707b23faa10bc5511f0a254c7ef80310a8a0e3c6fe876b0eda0a0c38b86bd22fa085c8948fed05d21b24558400b8b1e39c43688ff112a63f7c00582451f09002e2c78e710da23fc47f289531fbe002c39f824d1f0a3cd41af855114463d7a39fc58f22e239c2005c58f1ce23f940058001014a1b64398917112a63f7c1268f851e6a31547af472f86be090c0238c5504ce288c39f872e8b1f00a47f28f5f17ba4b6436c873114563fac888823512a63f7c7c2835f18aa0a4c79a824f1fe216842c74a2b9ebe00a45ee92d90dc21dd436c87311fca254c7ef8a311fe23e14121835f18aa0a3479a82651417093c5f44953966639c47c28eaf01ba254c7f88247004a444437e84ef1e6a15440238f5f14460d74001495384b220be88880248fef096410847f182ba30da2c0c2590ab216022c7c3d91fdd162e02c84a1120e0202277c257145512de5508c8912a510ce40b925f086511667eb8e6b105e3ee21c0c7f71fb63c02192d0810a190c663688cde8377326420c417d86b218c418b415982b2282a0b5c4a525f904462778936820f07c424a85e7060e36fa049c6b122e501ae18386a50bce12542c780af03de0d4c09e84f5070230243b187650ebe1be43d081c70fa6)) (q (ReplayFast.packedGroup 6 0x1b5c3bb8de11da9080e00783551e1a3b841ec8f090b42080c78585031789080e1aa8203001e0d6486683d307b2016401c81b91e1a114421c858b00022e5412b8ef30c0e133a1accee11d26393406e828706af0f647844287880a1cd2101cf051d263b841ec83d31e123c1c07085a107c62eb49d3894a801f0d54770910707b2003c101910302c5003e1aa83d31e0e3a4c77083d91e1203840078e4d106201642b884ff1e09003e1aa8e9307a63c1c0478ee107b23c2407091070a0200a423686d70db218ec3c7840f082224dc00783e10b420a1c7828f0f00e6010489a435586aa441c78681b906ae3c241e8841708263c1c77081630c5a198c13284d10e523b521abc355220e3c0c77081631daa09946ea8e9286ab3c341aa83571e124a641ac83c5037211c21acc3df06af0d5420283d108323a4c0dc8f07011e3c0c01883e11e1a3b840128ed506ae37841b583690f121a6c33e81c90e561b842638737014a41dc133872c86af023c1f08ee11daa44cc6f0891306de1e2426986e123810d567818f0d019a3b541aa83d11d2606e4783803125b21b5c3bb8cdd095211c21aacee11e1203c40769133004a279c0b14305a56a4ba424a92fa85d709d434480c0831f063c1e2930a824b0c0409242b386a61f5a0c3c32f03aa0c12060c0c1066a061c1078027043f087c4f4400b80160aca12fcfc91f1e3f2c18d8ee483bf3f242a78fb483af30b430541cf82b6068c09441b5879a100a0d8c68315a215320bec81b04be077c696880b06ae0d5469887470362073c0eb817d08a6112c0da417d86aa05f212fc1df1a5a2ccc61081b106ae0d54698845108ba2804652815d0d2d077e12f82eb1aba077c6ac82e103621a14348863508a63294406852b089610e46108d551a9a00ac0ad874109560f4c69f42eb83be356412f8625140206c42958c77184234a40b0845d194a0ac44d1425f86b24bda0efc35706b2097c69492bb0ad2097c6948c5b194a0b840ef425f8362097c22e856905c2357431986071575097e17582c90ad20b840d886850d2232945ae825f0636357212fc56905c206c434283590d2211445ae8a010c1a057c4dc41b1903606c4696835906aa1e9a0efc1df1ab906c6599881b05d606c42a8825f06b20d546108241256e34d20efc633063506c61ad835502c633fc0ef869306ae073c0eb835503621d1a0efcdb71016077c354469398b6210c3498db71aca202c0ef88191af91a4e175884304ce316c1ab835b06aa1a4c6bb8321159200941af8d968d270d5c1ad835503be1a4c1b7833b109d210e62d82eb06ae0d646ac8d311a52202c190892f1a59206e1ad835502c52066175835906b60d541648908901b0afc696880b84b24aaa0efc6d103bd06560ca86389013181c12492fa85d3056c1744805917a0ff2160c4ab12c1085e16082168d8b011c4568605226e0d9a10bc6571439035606e823901aa1b1410b436784820d9a3b0c0330d810356024855304724ce2021c175252a203406a880b17aa010c0e34741820227fa397cebf0342408236dc54701fe16cc96246c18d8227ea32fcd9111cd19360248a28880f101c703463f847a3b2231ec02d19f518c61ab89bc8bf300644c8406986ba01a228fc5f91479143e24f851e89cb24ec280881889c7138431e447b900a11a218cc64d06690b160c284e314fa0f142998bcd0d1230cc0c48bc506321a840c7841b08520b144a58bb7080607dc1c9847b13a90c660c284e3080a1fd494c8a7d078a1a240c491ff058b073460088bc83c713943da418f878a2cb20b1ce2900d22e2c4e18163031e2e1c5889121171e1b6c34f8643145e30f447d81e702ee134432f418f82c638a40348b8b19e2206c9bb8417150223ec36882570b6e24620b1c069171e38a4034816316c6063c0fd8876831f01a4588816316c6270c9c681f3171628bc5cf8c3d09a6078c0c78b8683c7134c35581770c86197a0c7c18f09c24cb478641639c5201a44e1938d03e62e2c3558b1102c61014561912d145e30f4269884282c701a45888e2919e243dc51781fb110613b40db406980d24aa2049c82b13d501a671480691012024c9c38307068a058c9c6849702ce36b43fa938882c720240348093270e07c40b1848f0f21058e33a8e28812720240348093271a21bc0b185d103c64e2426992a924a21d843f1863e83c738a49c68cf111064aa440492510ec61d0417c81fb0ba21cbc26581b3023a0b120b1c09310de38a49c68069101207c4678850f03f64aa417c92510e5e1d8c26586f9110606cc08e804d1802475c20288871b5a337c18c848f00ca01ec3188163026e078a441c17f1a351cbe3fa90fa8a1f024c4378e29271a01a4351880903e2143c1408a0509a6220c3978db921f61d842478493080a1f8c56d91f5247617c43828adc9107220c404450f9c52024c437938d00d220246788a430a1e220e17c92a88a1f134c6dc90fb091e124c2028bb7234603c40a380ed0da201ec287858490df01a41a292a89013265414089d48127024c71447ef894a18e23f5c6b10c7229c44e847e985c624b23d9c6a50d3e2f3a3d8c5db16051a0e0f381e903d62332241c4831f2d19568b893768c8f41ec2a08225055117f645d886f1d6e068477e44738fd2226c253441d824612c21b0d2170896148a0dec893104903b60de840500ca) (ReplayFast.packedGroup 6 0xe6e041807307410e26041807309ee13cc1c481ff036606141cd438980e6201c1e184f709e613c45de8bab0c9e150428f843b138904ce0418073078613dc27984f509e204cc1c484cb079a0eec5de8bab176a193c0c28541112606cc1d18aa6877704cc1d0c1ff0366061427b84f30737104c5d4438980e6020c1eb813303260014664802f079a37e41de90b319b104ce00283cd078613cc27a84f1026632dc2288445077a331465f87850f321eac21084990b5e0f92099c3d7079a0f0c2228389034638646fc909d2581020e039800510ae216c041813310aa0e3e0d1838989ee13cc2788a3b148214cc51f408381062154099c4570785020e0c9885b02661edc041413387861e4c9608445109501ce1e1845b000a0f0c039845d1ba213c401d90f90d92368469b8163034e1f3c88388f514820f244474073878601cc22e8dc080e70f0c039845d10ad020e27984f109ad01ce099808300e647446174073810600a4024839b0efe1b5469b80dd265e01ca099c0831bae33943bc8783077a0f446e2408388ba0f0a002c3c30776312c002845d18e500160028635190e149c1dd8c4b09e613d4278932d18c237b43ce87950f321b543d487710c7a126464b860d1462319c98e8c12800b001463c852f0776312c428819301060e240168c1300b2293c3f6813302c63172041c52f192213cc278876e800b020c35d876b0ef61e641dd8c4b078613cc27a8449190e10842118529000a0e3a041c3bb18960e841cd8ce518a2304c0418c968c7b149c1dd8c4b0da2474c8f18c1318a218f463345278a4e323231ac3bb189611241e1452787860eec22a8c4a877721441e184f709e618d4639803307a231fc31f8c8d0876321c96087970f321e0c3b88527077518fe31a8c730a5e04741e184f509e2123c23085c10ed21dc43d583e5093118d61ec88508a5f0f6c42843a189ee13d41d043eb811e13dc27992bd09e613c496943c387d60f0c1ec885107a6213427984f107ba0ef442a87850f321eec96a84d71096068c223885a87870f0c428885707d6151c4f6884d0062151c27984f1071e0f543b8863510a913562a389fb20e21db429787dc87870f0c012863f07d613546c183db07a237446e283bd0f1219746d044d587860fac27984f109a9197632b81a70cb913562a3803107b60f441c7876b0ee21ddc3dd83bd1bf2135c0d38da687870fac62b8c6d07b60f446488c7f0cae0f0c69284d48cbb1d6c6d0835f057a0d2a31fc3eb18ba216468083d91a6e151c42c863f0cb919be0d387e68cbb0f446a0463f8f02302a26ac4f309e2135231ac7bb09aa195c40f43eb90920f646ee884907b60f447168c9b1c0200c41de87890dc20fac6dd439b89ee13d41cd463384ca01a203bc08d011e01da316c1f523090dde02c859885d70bac3a341958b120dda0bec17d03290cc60be8330813705f404d415982fa056203fc17d00fd053e0be814e8a9b05f4337447b82fa11ea0c8c17d03210aae0be82aa822705f408944ff82fa299225bc17d11c5028e0be80a2800f05f400343e782fa269201ac17d006907460be81d0835705f40d5417382fa05ca08ac17d022902460be8090809f05f402742318516103450d41dd8e0a10a471140b990ca2a8454e81dd017223f466081f707ce13fc54584b7046248ca27fc3e710ca02e447e81f71982077455084ff16fe269a27fca9f10ca1f0c3f18645153a364c25b9117067e29ea25bc4cb099a1ed454c43e78172330447e81dd153a2a84432874314062e6c53f87c30fc608c48ed8a8a846347848848a6a81732a7c5508865131202e4501816714f502e605c81dd9542219454684ff16fe31a49088a03096e060c0ee82310cba058a0eec17d03f62a742d08e45020a0f9c2658f3d24aa077225bca8d0fea12da27fca8d153e21942be8cc10772262205cc9e722e202e437544cf83e228e2237c83f12f50d6e4409180846f08dc31f8e48846f090c11b8e46802f005c1ad440f817a095c66f436f8496083c18a42eb817a0baa1adc02313d109ee25085f10e0908fe0058b28847b08d413d8289121d08ee11a9171047a0d6c1228c15047e08ea1adc36f047608f472d823706b50dbe11d823d04860d6e60a823f870a009211dc23d046a08ec123823922223d2211dc23d046a08fc11d91111cb108fe11a91111d0508f611f823506b6092411e8f32847f39b411a8e55047e0d6e4178c1486b3030418a822112010c867d7802506420d648104321a0423dc480290f900760d7c00e8fe706420abc1ad836f11d2061c583436f88de2c1c55687cf13ce211a1adc03b11ea481c5838a6914920cba00ed0f90076170c842810f106e0d6c00e822314bd0d6e22d810f210a170c4fa90f9234e191c192932c86b343e401d8025200a0d641af85c3210a043c47a8f71106e2b5413389051e8d0d667f3900506be0abc01d8b1911ea1f3c4db435781ea31d40644355849e450a007c3db001d080e007820307b63c22101c00f1dc210141018f0307aa00947498f071de600c4070808f014a1b64370863b0eea45b4787835506ae3934121807311fa011c1278ecc86af003c74982031e0600c477080e107aa3c1c04780a50dc21dd48b686d11e1d0d5636880f084070f74007c35506ae3b841aa8e9304063c3c2958e4d001e1014078929907c20f4c783808f08da)))) (q (q (q (ReplayFast.packedGroup 6 0x287498c8a12833b04748d3825e81b7047412d825701b6113412f40db889a096c7e484c106e23ebc2a285ff1f960afc10d8fc7086e3f0c06d819d0fe5086e10d84c38cae3e821b8c439089611447e18fc71f9616c415f8c3b0fe61bcc1b88ea489833f140af89a308df0aec7d042fd92f611bc17e44ad8ad61002143cd1f23ee482a123c94d17960a2c5c641a782fe194a000c2bd05760002070c9e707321bb42b740778ae220c2018c2471cee0484018828720363cec2a88f93047640442d08eb501c217648034031848e39dc1ec81a71f263ad47b3900722e20f44018824d201a3cec300911d00ed069e1ec83db07a2401c75a9019201a00c425681a71f263d9c7108589114112b61238a931ced03867c980e1149240441238e770cea03b40268f9320220a1c80d85a107a60f7425184ad20ee4062070d011050e406c2d080e11d690a1e12386d11ced091e75a8247203613048088287200e3e4c7b38a2b1c423752143ceb50982404406f8247203600a4888824f1e763e4c75a8f6707a60a1c96c44c1848e406c75a802900ca3e4c4628f6714563cec96c83d1050f1b5c9bf900c848f3ad4123901101be01941438f92848f01941ec90071f263ad44628246834f069c7fe439793c20e5a242c73f2401020e26d808287130e247524483923e2c6455785ab162d11b625292848863130c5f184c087c719f429043859dca3e3c7e48e671f9610c47e14327854a32a415441fb83f62302149c6cf0b050a3e38b80f7192a48fa11bc1d5064d0836080820c834700bc0d1820c81ab3b7c1478e911dea0e1472580dd048e3bfc5158e91070a392c77a80d51df60f4477c808f08da1b6431d80dd00623b2c11b8670851f03541ec8efa81ab3a4406a8ef5080a0a3c1498ede851f0a3c72580d50a563bd2147c0d51dea0f4c77c8edf011e11b436c863b051e3bfc06f806514563b2c11b804724cd0a3e06a8ef5080a15a41478ede81ab3a441f18eff1dbe035477b8ed31baa09941338ecb049e3b0a06aced3070a392c76f83e31dfe375406a826514163b2a1f1c3851c96037c76f8247848e0a421c2c6d11dfe3b7c8b8823507c63bd41c2855109050e161c284851df616842ec8e90893348244cd44859dea12143688efe890b3a441e88ef9011e0f6c2a285fd0fcd0f8e1ec852b05270a3c725850505260f8a241c24d1d950f8e77f8efb0b423a44070c0e112950a4e1478e4b1dfe3bec2d080cd22e20f4c77c8ed3049a3b2c1338cc30e6d0a3e77f8efb01c6091c2d083d31d223be4047846d0db21cc4147863305250906120899684731f941f1881d0ef104ce2028132846f08dc72582391d95108e2d982b916f510861b0929887f31acc1b58235105d0fd63369216865342d4112832887d70b84107824d0a690f9639c8c4519a10f5e50b91188787167c0df43bd84821b121ddc4fd24950a162b685ff051208d42c183bb077a08d42ff80cd0b0615b4352828900da0bdc4e181f50b4a2c343398763050a1fe4247860f0ba21e921dec3c3019a0ef411a85ff0b0615b414483db128e3ea47558fd72256069c32f43c3819a0ef403683c3046a17fc2c1856d1b010f0e2028b690b690ef611a85ff0b0615b414483bba2e239b21d0cfc90492399a1cec50d0f4d029620a85550b3a28ac69e4077819a01dc052439b8ac20ea42fc80268613014c201422792062c0a106c20d0dae33620e2c65911b90706144840d03ee1a9c036849706122d7c92982270cf207140e086e2855712dc07480eb112e0aaa1c7c39d20250e260d18ee4856731a42414005800a0aca021c0050085034600280d0838f00140e3437f800a1b1a1a0c0050e150776002867a837f00143e941858b0e21f2079c5510e3102fe07880f3017e03b2099c6fb01b303b407840738ca2208c47d400f930a12fa002c00507a20612002c005001e0ef43bb876b10da01ca007c00f01b201cc00284f309e237e465b81a309ae1eec995400f89ce13cc2788bbd09c2003c0c284f709e210545d5400f830a10641e29187026613c400781bf12ce2862007c0d9030a00146d3800f07d636d20dfc0d9000a06840d38cc8826703640c283db037103660df813301b20614039838507860fe433b84f509e2116c22484550cd213042618c330d0e19f40e481d30e0a25745298bed16ee10541a0895717d631640128b96837f4c04099c18508260f0c22d8455037e020c09941bf8786116c22a84b3089213dc27984f513ba2f445c990bb037e0bb45ab41bf89ee13cc1e1845b08aa12cc5c9818507f219dc0df841712a20dfc5ed40d983ba06141e184f309e2112422a838901b20e3c1fa8485090e1a1c0e984c517790e3e0c281dd0786112422a83891abe036627b84f301b20fd45d480838a1e19fc04140d9890a03642434389871204ce0c284f709ea04ca1c4c4f309ea13c44ae83c517c907761e781858786061442d845b103e21540398005006213cc27881a709ae1ef43708c4710a506161e18185109611040028073006213cc27888550346135c3dd8756830b001496087970f061ee427984f1077a21341ea92d310a9020e33e81dc80e7020c27b84f509e201cc5da813388262e9a039c073026632c4002818507120e3c6e84389810613dc2799303082613745d44185a5da0f0c27b84f309e20e241cd8bbd1756193c0c283a31145) (ReplayFast.packedGroup 6 0x40047ff8ffb0bfa3fdc7c385a10c29036e1e983d9165a46fc1fd40cb8d7e04b2044c675106101d6076929880e300e48df90c312dd010e0bf928a80670164184402b88320f1c2014029917a06d200ec9c116510036014911100563f140198e67001a3b940ae801d1f9600a422b8fc726360e244b94033805200747e58457001a3b94599821b033900a601986d1005100ce014800d1dca3ebc019802b1f8a3f242a28b331f1e0a1c038402980ea00ac7e2800d1dca399c0ae8faf01e600747e580291f0200b47c782110032420c2c18867124d00a600e8fcb00523e3c016c627042900a67d7802b001a3b942c78fc4803b17440068ee500563f1400e803f222200a4733802d0fee092c7e483bd1e5d00b60158fc5001a3b942e8801d0052399c0ae8f8f057e268a014c00d00561b448c4863704bd00760068ee500563f147d7801d0da23f24302842301b63e0200ecfaf0a8e00342e88e671d4a0d8c0158fc5001a3b943f881a11f41003600e86d100563f1400e91e31f1e399c0b08fa1001a3f2c15e89a2803b00ac7e2800d1f963f243028fa1003a3e3c31b8698803b3d5c75290f9046a00ac7e2800d1f9618148e28b331e5e399c2a8802906ce0dc43f083dd0dbe236467a400d88ba00b40218fc9001a00ac7d08f8f003a3e0439182af16122ca488c9166808743e47d091e3049e3e3c00e8f2f0bb63e0416482af15f100b62ff802d02d23f22016c45d00563f143068f8f001b2ccc006402b81f200b4772802b046a010c7338faf001a3f2412782591e5e3e3c0ad9288805700ac772802d887a00b2015c0431cce00ac0ad8f8f023a00b421b80ca805700b421d8043023a03e40068fc91f96022437887d91cce00ac016848f086e3f1c07b80fd01963e3c2c182bf0bfe186c2368129039e0b944e981a50e1902263b880431cce00ac01680891f9610e44fd8fae81f310e40164089887600b6021802d1f9611440068fc90c4a02242c140f79dca0e2409340898086399c0168fcb08aa3b940448f8f02b611440068fc91f5e03ce11a824f01ed022626a802d9f8617440218e6701e63ebc006802d1f920ba4772844f23c63e3c2d885d11f420af404440f39f86010c7338453007e112c7728fc7005603cc3fb8f8f057e056c3a084ab07a63eea079c04308a6112c2e8838501973f1c7728389042d02267e58faf0a8e05042ef4075801a3f22021cb33008501c60908f2e80873e3c0218ee500ea00dc108812100e101d602180db1dc9010e3688fc908aa3f2c2298b3308d500367338faf0ad228c40068ee50076010c7c0810f00ea3e3c1d088391e5e02247e590f90b86421459888370446191a044ca3110723cbc3b686bd0ee21eac3ec8545098220243038fc51f6a05841474075821e00ec7d78a310a8a15a401682991e5e08ec2a880cb01e60b1c84192351f9600241b8844f2395010e0068ee51f5e399c021808901f201d47e540f9856e3e82044ca310ee21f642a2802d00ea3f2c2d985dd0d821814261849d1f8901d67c7803b14621db435e87750daa1dac3c986bb0a8a00b42e8845521f20a6422d84491f8a08d47978fc3060a03cc0238241255a12cc03a87df0219010e0068ee51f5e399c518876b0f2615142b4802d074220e4797804307d23f2c22a84491f8a3f0c49192ad02be3ed2021c2af1f4100367338faf023a00347c0804301fe3e3c1588c7c801b3ebc7338a310eea1b5437a8569005a02247c783a102b601d4237800c81133ebc51887750daa15a4044830b1f8a03e47da86231e5e08ec5a340f994621dac35d80f916ea3f0a044ca310ed61e4c35d8569005a3f2c09f8fb503be012495987cb01f23f0c85b85b10112082c7ab408982020f843c989e3053a02241db84271f7503e62b490d507160b1c797823b0285010e7728e67008603e40ae84d51f8903e67728f8101fe3ebc2a2838d056a3e8207bd2891e5d010e7728f8101fe3ebc7338a310ee21f643ba86f50ed603dc01683751a8a13c42d982b908460b4407c8a4b0db6132c3b0860302a2079c021413f94621dd436a876b0f261c5c170802d0ad20dd414a862309ae3cbc11d8fc30412032c023813f020242dc1be93670d7201d405781ef02f113c67e38ee51f5e3e042d982b909861d8226bd0d50c460b1c5fe8f2e89ab0c2c7e544c18c0e2044261849d889e3f1a235d17102423cbc2a88f8f046a181c3088fae81b7036c8b8407180e23cba1f4c60709a90dc67d78fc5241618141f440cb819628c210bc30b1f9604747e38fa10372085a185c45100490ba67e186d11f960ba408086d11cce3ebc01983750b023ed475290c100921dac5ea8f5685d33ebc7e181011cce0ba47c7429b8ab215ea147c49d02bf11ac90040719f020ac407f8235059201c4733802b02b6011c14786cb00e901c612d8fc91f0201c47c082c9056208d414d8fc502be1834185874b0e9a1c5c379800d12b10a6e2b482e104260974226819d84ae3e3c12d8fc9049a3cbc7c080711f8e0b24158811d033a05ec582816b15fe134c0dc8a0e833b3cbc7c78f81059203fc1588b290bca18342ed85af0b823f14582829b1f86114439e879b1f5e1bcc2688c8080e301c47e540db84ae3e3c06d819c84373e3c10d91a681b7095c7c780db04ae13047c7419d84b6095c0ce821b88de05ac7e3811d0f9e06e47d081a50e8e)) (q (ReplayFast.packedGroup 6 0x22e54e856922fe4d54045918109be26245478a6d0b45058632a86b1104e18e40e6825306ad036e01283d107b602e406d81612502259460d8ca282c32a74202814322e2346c6ec81612232131c5468a9b15422a5454c84cd0b5105869aa82532302058206dc025153a0f441ed84050172104c20a80db22fe4d54129856b214e076c0b0c50d1615036e31b91190ba22a3447e8a9b154207d45ff89f9231e2a6426681608173007403fc025003a010418991108083007406d804080bb327c14d8ca0808300740128041003a24e41e983d907ba273c0f181b90cfe1a0422e8447210241fc244872111224a6482e906720d640c459990650cae1e7c1604041803a009488880b9003a036c49c805d2532017400e802507ba251c06d8939166601040e78891140e01fc2238096839f1e7c4164041803a009401f824b16660c3411a83dd128e036c49c835d039e15248ad820d11220eb43cf8f7b1e960104511420d8ac214ec1cd85f917460aa404b8619140e1e7c46f41cf8a820ebc56f83aa80bb007401283d3128e128c1ff8541014e1c84504805c8173007401283dd07a6251c06d8939028600341f083b302f211c47d38fd104f20cf4503405782f620b4022c4710079007600e836906d61a040e681cb008a015c23b857f039e24e425680fb047609dc4818a9d153e2dfc05c861d13020bd401840fb9d8642449008911217501161cc801d01f6011205cc58316fe02e47e940fb88ee14ec49c836906d6072c0e6867f0a3e03f4038856505ba0bca038c8930ad631ea022c057127201c44f3814325320e644f38583008a456c30440579272015c038c0f70831015e00e893913ce4a642bf81cf22e2083487c82fc808b23a448b401d808a0dac33e867f06d207244f3912b003a24e402b83d307b20f748df8071098e1cec94c847120cd015e4f3801d2256015c107921b26d9007649c804501f60dac33e8681225623a41b481c90396073419a801d13ce085c12e821b0ad6159425f84990155086e4168a25045d085e0168712803b03ec474893907b60f5400e80f111ae050c94c82fd16b103ee1ec80f107ba0f4c022893922560da41b588d70392072c33f867d0286131c10b857b049e27f448180fa842f09749078335160223e2022c1cf005a0112106c9d7119e262414289d480af0f6c1ea80f722e2015c220802d039e17948d3915b0b7a083484790ca841b148c67080fd0e76050c09082d701c1073e359821a80af00dc1ed83d501ee01148618523010214dc02c80570ae2240c0a1836b01c219fc30b80fc803b03dc1ed83d50886009427084ed08b6487407880450a46007464f829b039e32840a140458d6601120e7c5230b060a6c12781810bc203ee07080fc803b03c408e85230c6e235c94c8609003a2f3c5e08bc7148a2f2c34f80fa834b18dc006883d248505a61d9820c805b05a430f85790c4a00b427c418f8f4e058c7c34133a1aa205c85a8c40824f07c453b8d12820b085c5d7404b9792125c0d2894f04b206944a78bc9092e2e3c18380310482012c1dc8dad02c6103c175404b84822f345e484970bfe157c02581630b4204cc4bb82eb039d012e5e48bcd171e0c1c24b81270096132c5dd810508e210a40c742418bfe0c720d2cbc9092e06945c783070cd62f320d2cbc9092e2f341208bc90bfe10340d28aa1061a234a0c7c18f0abd04165e48497171e0c1c1dc84050d4e041408e8c4300ca067c12f894e820b2f2424b8b8f060e041426581b884bf10345e6425981b6090601883011655071647281c504fd08e61ec800c846346fc5a640a3912e18c4051422397960c1c5c5421f860e04ec3338383099e49942e3860a800300043a4421b913618e210bc7af2315024601d8090842b127c948420d94d20032105cb8f129e2f241188bcc840707e43c841fb83f207dc49f41e585de22ac17182fb16c1077e7fc8e731fee3d8480082391fe9073e5e78b8f16aa24ac4ec41c185ea25fa0dac349104106962b681c08343005410f417d8bde05f2000c0010701067606d854a8107127c041419ba49a060c2e5832e830300ec47a409b83022e8a04cc099013506260f2897082f7101494c8179878a0624217849b07220f7a0b0c6430a25057e69e816282bb24840adc7e9126d050e20c9299001905064c2817a827f2f344a7828315c904b6096801f06ed04b62c281fb119104a645783fb00e900a60148418824f2f240828b8e821b376428640ff8be6226207ec891094e00c207cc6a3245e098a07bc0db13cd03ce27f85e481b7251c06d40ed896a45c206dca5104ae03c205fc405017d032e0e69220807314ac01c83d907a603b48b883ff07ba2ccc079845108a610e406d88af014e032a079c5710a6e020441293a7037a45ac2ae40ed87ba0f6401c80ed01e601d43678b690cea146c8b890c3119219fc340888916660fac7148f8681e70f647b583d91d720f4c815808f001a0f74819852b206a00e42c48b3302423fe47a088eb04ce0984394872509561e1c81790d50a123f8a076c3d907a60f74229843901e601d424f8b69094a14ac01c80ed019a02ec4348907046a2ccc0908a5f1606400479b8ff51ec23e1c2d0819a81e7080c8198eb92056025c817802f041903b61ee8453037210e4228852b07a60f6401c807509fa10842188831000614dc02b89031606) (ReplayFast.packedGroup 6 0xc429580570c6e0074113404d809a45c40468057166614ac86588c9034201ec10b800c80f745c402688c9166614ac86581a100a600fc29b91bf011a015c31b807b112238a4273883d0086492a03dc10b22d632f2026d171011a14ac59980570c6e01ec044804d1442158c50383430071023604c83610a562ccc02b8637007e14dc448912b1602121c4d685f514aa158c33f868d088e10fc2388d950b32068c046409986c214ac59980570c6e00fc02c91bf0a6e224423b85c5085a11d2046cad3202501f63a3831505a5015e02b808d024201f42228451166600fc0ee85e50b7a14dc24480fc80af0234090807d088a115c22e84510a56334c599906f007e14dc2868057009a04b427e809880af2ccc02b92870f4e058c4be40999c520032046cb3308ba111403e9171024244ac228803913ce1f3c1b4836b12a646fc8ad91a70392073433f867d0d02293419984010346003412880e1006101f622b845106c24bf428d851d112a19f40e491a70666015a021c51b0196147201aceb3011a3d92003c6d90d7a1b743ec852b202a405c2a180d5007e3acc1ee83d32026402c11d8101201e10e4018860919aa4bec7ee9009084a173408d882b0551001628d851d0cfe4d8a000d171000e000424783d907b6117c234804311a900068b884ef22e201ec07480eb000200d443983d10b9100061ec817f000a001c3688637094245c407480eb0002044c43c807d01320f3c233814d102d01f607580e922e2001c368868b0002044c08a864b0a9a074c29f4001800e0002002c417000a26ac8b8817f24ea268407480070da222bc13a898f0502101450888611351001620b917102fe49d4508824b014603a400386d1115e09d431b807b00fa10140328259034e063425b813704c246ac28a90f50f8a1f2437c825f04c62c1c5578af70c8a00142f584a109f5098e1768af515560cec1408a1a84c32c5c4d7826084b3217c58b86ad1671069e8b8817f24ea284412580a301d2001c36888af04ea101403281a7096e220c3a3825902762bfc582862115f9069e0bf824b014603a400386d1115e09d431b917124ea10140328137034e0962130cc27219d097e58284cf1639096650887470622329c31091ab160a0bb458e40a381d2001c368868b0c6e45c407584a1014505368b886d1000e1a2c45788970666045425b829f05aa053468e8524849705fc8b8807d02420f4445b417f882e092c357806502fe09645c489d3148211e45924259882e092c0bf897901da16dc07e86af22e2105420280650a2a1f343b38259235647b409b84b7112e1d1c45887be84b3270c4d1935312e505fe20b80ed049616dc07e86af22e2105403d807d01d610140bf887709da230425b86511162047409b888f05961a52125c0ed01d60da2120c30101f904568b880e901d6225c318864a800f001c1e8917107b201ec03e80e901d6456c2f283db0b82105c20a8043075e00d49b684a710f62712003c5e307a245c403d807d01d203ac20a800708760454198864b12b6090467b400781d203ac8b886d107b6010c01a85e307b21184003854104961a24090839e8497178c250917124ea000c1ed804301d203ac1ad824b014608ba125c3d122e2000c03e85f3156e21042e182aa800f10548b8807b01d203ac1d78007048315840e991711106016444b80e90aca453c075800305ba0da4117c747031d086e52188e7051628ba10bc6370c122662106c17b08e1078e0b0802d00b507768d387b0839f146c28e867f139907162f287470b7e0cca0d1c9550efa22cc1cb8123060203520b0c02d13bd052e0ea81cd07c61312083cb8b081624da080c1010345041614b875310e9031e37c87a10ff201fe0938df5009201fa04bc1f1068e011203fc6a3069a475486e81070bce150c60e854f0ba61f6c35e86bb0e2a0e543e5859103b9011608284bb095646ca012c0c70b36030c439400380fe009400183d302c2142c22883dd08ba20bc0168045128e052c37e8cd3037206bc04b81c5001906be94c817b11f6128c5ce407f800600940228317007e1bf41e9853c80af1d1c01c4003808a0584001404580fe01142298024808b00940b0882f029601141898b33128e0f740dc8056808b01fc0b0866d004a114c0dc882f02960c4c1e98451061a06bc2478b33128e025c30c84e3008a23b447888c311e623840f988be835f20bc189814b00fe129c599894702c20094336845308720f4c1c884730372248401e847109222e541d4853882c3251c59980f0829720bc12b9377029600944a383f507ba114497e851d0a36469c18b81cb0cfe0e4414c82de829700941ee83d9242e000a06dc2f9035e140c560408b952a23f42058a9c80b7009404583db0172036c0f1805b04761b442bf93550aae05849bb8d1b1bb20434945848b029505861ed8161250243e401082c312e505861ed80b90ad6076c83f848b0a1a052e76780311f2a3a7c3248f8680b7022c06d81e307a20f6c129889b223241bc31c86b102c210642b590a700b607540ed814b05b6131c99490f908c105861ed91711a3643e4945802110ba25ca06dc3d107b602e444d816101b6057c12981ce83c745fc07d823a81b703240f1841881170f441ed80b9004a036c44d81610116105406481e3a14e03ec912408b880a10648b88dd90116073e837918102c5))) (q (q (ReplayFast.packedGroup 6 0x253c1b6894923c224d4899929921ee248201fc0171716007454e823d23c22dbc8998bcd00060db48958bc5253243b4521401786ba00e41ae81e1007e01ec2be801700d201441f6815d129e4a8c3b2878b0ec61d144969133046a01bc14a818680df252c4a1858d0d9209949118703128a084c10c8271015a076c1f880792531014601f807b1296005c1ae81e10afa08d40348265126a0cdc89983ed128624b40ae858d052e4dc403787630eca1d7c3a2878b0e9e4dd491b803902761c0c16782190386014203dc35d03e200e2037c35d03c200fc4a7829705c60cdc13792a2807f0d740f0807d007e0cdc14581f5002e15f411a806904ca44cc1f68bad16a202c41718297179a1914951929b0ec61d943af812f0e8a1e2c3a78673246e4b3401c807b0e05005e03e806906ba15f4046821d00de0a2c0f08247179a005c6a88bb715b2125401c401786ba078412382fb00de07d41458bcd0baa00fc19b86450992132c4df875f0e9e01a42be808d043a005c4bb8295102e021c86d8a43177e30cc1e58272811b01bc145835d03c2091c5a8807d007e20045e6406f80d201bc0c3835d00d215f4037836f06ba091c0f0894f234e3482037c06f06ba15f40348003240d022675680dd1cdd021e14a833902ea0a2c93e874f0ebe2c9c1ae9251007101f6034818706ba01a42be80c123721a241968273044204aa03dc21900a31ca41f9403f96c60a2c5b7401d803a0224043803f00a201ea01fc051007e007410282ad12922d3c03e8a4102760b9c04e8b6c810f014400e808900f608145924051803a021c186836d00a10226883807da3c2014203dc01d011100fe00e8b5913a6021c8f0820500fa268a00ec7cf011a00fc04391e100fa023401f91e1010e1f3c03d85012532026400e8b5316aa028e70387c30fc61f143fc8301092e0cfc32d401d80f6140494c87cf011a00fc04391e10132106409d82e710520a5c4a6809d148a44ac4e788d30d02459419f80c51fc6007498d409d82460cf4068409996e220a459f408d8f9e01ec0b289a323c207cc046835102762c7c4908b2716122ca405884070b1a1aac2f487c50f821d140df837f06464582046c08715f10226883888e80fb21fc4eb407ba26600fe09f803f220e014201fc16516b201f41868313007e2fc42ea807b01122afc141892c8113125c2ea86a103e610d45a0407b92962d4441480e3038100fe280816516b200fc0b3807a80fb2d642808165225600fc0b3839900f72b9c416406f925a253449089351002253a028cbc50dee252201fc8e714860a0c50240399386275414588ce804f03dc0138001001a04840af4027800203c2004cc3d1621000600189e700a2000401c8d1b1bb2083c00480a52302282c01683d9082e0f4401f806f0aae15e42ac83db27461c4c377802680df002405291811416000c0008dd90a6200e468d8709045d014600480a5230206740b1825307b200040018583080a043465690f903c61afa004c0510012000c56382fe801301440018417080a01ec00480390ff601bc5fb407b80a2000c11d90f9007241f406a400980a2000c20b8405007201bc54e8989153641f435580d5131a00ec26c8009152e4324115406f8002000c07b88fb182d0146000800301ee083c01c825d046a346c1ec8417019a0f4401f80510f4e015e001883a80a323ec8008eb11ce60a447f9404d8b6e00c201fc3b5013900e6000814e806b097487c402f80c219041d783c713dd007601d85868037006c364801c803700bc822801b001a000c8029021006a29a415e82bb208e0c8478940358006401400d800d06d21f3c1b581cb0ade19fc16d8181234e3c4c18d9046805f411400e801b001a433476180c91d023d1c11d835d0aa2011c75f8f7101ba288a00ec039000600d4017801b001a03242c1825322560db41fc85ad08ca007447f898b04fa1874350848f1bd227e201cc003200a00d4017801b001a4114122912711f900d601c8035007e095c802403f85c200d4017801b001a1f3c1b583690ade19fc0e5934c807300bc0b1800c806b3a04017801b001a058c001912b06da3afc3e780dd105900be001801b001a40140178ebf00723a041218034807345c4017d00504ca410411a8039049e096c7a392071d02011c8be871f0e361b4c399801b001a3afc87880dd005e01ba01cd04104ca00e4789820f046a40140068ebf007e09347a3831522fa1c743ac88e920421cbc1af929d05760d2a01fd00500360034740825d01ba0874474815c807341142a78235001a0c8475f8755208e150c2b987db0e2e45f47a3824d1d0243c406e864c806b037447e402f851a0bb417c891a803703340068003200a03c48fa80bb1ee240844f3824d046a0d7c7a38d3d00a2099c4c99041155e444c1738abc800f015c599852b000e1a2c457804d094a04842258453007e45c400d83d3037200e41cc858b0e8e04a438882d30019001e0908b33007e01ec003802f07a623ac581402f809a114c22581b90072048421c8057166600fc1e9807d0d7e2c3a003c04d08a6112c0dc803900f6048459991f5149245c41e9874712060c643888b03037a19f42fe800720d225a2003c04d08a62ccc06a81210896015c1c780351d66001c01780a880f72ccc4f38b33009a0d8401f836b0a6e19fc118404d807e14dc0908b33009a) (ReplayFast.packedGroup 6 0x17e1a48b2680bb290c0f384d102ee00243518045068e2ebc013876512961b9c0588379136205442884051808a07c4351800906ba33341b2876514861d743e48a7f00b9013e00480450d460d7466680271296314c02f80b1175901160f886a300120d7466683650eca1c1c3b186f9148601140278bc501b62c9a027ca4300120114435835d142a10140f886a3199a0d943af874f0ec61fe43a287a10df21d9c44e889f0106136c5db816b1796088c438807f035249c424a806d0836087c943879b17b22dba022c1f10d4600241ae8ccd06ca1d943ae8a43008a013c20281f10d4600241ae8ccd06ca01445d680611296037c03486cf179501a61ae8ccd10e2020c5db406189ba12a428084050ebe43ac3b2878b0ec61e8400480cd002203bc61c8a81082202b40a58ae117961e3420d8595239a02dc35d877724e2337436683f2809f07c4351800906ba33341b287650f92290c5e2826903da2f2c2498bb7009e2efc13d8051080a01d4506929880bf07c4351800906ba33341b287650e0e290c50a8533178a134c0d684e1230e2dba028c1f10d4600241ae8ccd06ca1d943ae8a4300a201765e28533008b01145df4051880a07c4351800906ba33341b287650f92290c13481ed1796123c2498bb70be2013c5df83c50e0a10a425c404f8eba025a01ac11d02a200d2024c00101e2004600486d1019a03b40278011000247d40768027009204841ce85b680233e247cb8e9f0a8a00447a7404f8002001a024c20106da02fa01fc3d9000d00f65bf8c69006100e65e68bbf0d6a00e44e78a4280732f2c593898713a900d606781b302de071a017d225028500963c88203144d007e004800c803b48042b28485097e1264244400f8722101400383d3003a101400f83610d9e0094364829b001d009601283d3003a101400f83610d9e0eec01a80032352042c01c891d005e24340cb802d110900e68d482fb022100d600180850b06022c11d920f005e0c0c14289f6805f101448e8937080a077c626834707dd0096202801f07ba0d8400e83d305e201dc20286cf00ba0ffc007c4050d9e000c012800f0aca4afc9008541053e127c4b64025880a23ac12e823b160603247c3891d11b5007e00183d3003a0f741c88405005e4a6446b820d07fe0f840bc8207004a007c02f83a7074a01840c88903063e09e447d85771ffd0096202800307a64a6446b801d040e001c1ee820d007a0ffc1c880250e42141c346889310f610ac244804f0942062c3a38fff1f4e029c181402580060f4c00e83dd07221014017929911ae083406188bd004a06bc2a040258a76205415180250e8e2c0c7ff402f880a4a6446b83ff194220144f9801f054620541174025803e051c1d8401d87ba0f4c202800300724a641c88025003a0ff434085970372114c223813100ee13e4017805d006900e6202889508a606e200ec0250e41006e11d825d1981005e00d9171049a005c170801d152247d41ce401d803645c401b801705c2226c04083990fa21e9a00dc01700123eb47d9801b1cca0924024801d0efe1b54751818924cd0076732930507c224f200bc00900063e22004c009000203dc0b180bd01e2272c0909225004e000406c400980d2005c00e805116860024123803f146e24dc2be8163007201bc0f08079081644cc5c14079911a222c49b8b8f10022d8c89986c91706163404a8b85093e17d40c3406f97121c9c5414069803a11fc004c01d002e00245b18051168624dc01c813b00d2086c0f087a7013901a600e801700122d8c5c780390afa058c0348221042601445a181e10f4e04145c391050a81002600e81630afa01a41108051002e000c3d3806f0012035401d85fb026901be0c191c307922e42034c003003a014400b8163244a2e0c083857d00d20974107831503c22d0c5b1829700de10643d388c9054a3f72037c06911361ac43f74069803a058c2be88a9002e48940288b4303c201a401d831516c648d414b806f0f4e007400b857d126e096c044406f802e00740288b43007e2e0c2c682e1171e1a7c03d4069803a07840b1857d115200fc00b9225170616340288b4300d20b8401c8b8f0d3e01e461e806f16c601ee2f68645245a2e1203cc03f003a005c5c7869f02c648945c181070bda2e144c68b8919320734138406980a2007400b80690f4e002406a4069803a058c2be88a9002e489401f806f171e2d8c34f8645003a078401f8017170616340288b430f4e48b42f68b8480a300742be816307da007400b81630afa0874034806f16c60d3c0288039171e091c01f897717061634083888d111624dc0f08095170a354440b849f217501a600e81630afa08744bb8017126e086c0348b6300721d1c00485b701a204f45c28d510d9210ca034c01d02c601a42be4051803a091c028801d03c2005c5c4857d02c625dc5c18107043a2e3c0378b63014600e2037ce2f2499014600e857d02c60144034c36f240d014600e821b03c2005c5c4803f126e2d8c73c8b8e803b00fc00e805111fa0a0c535806900de2a7c8838cc115360a0c53591e1151629ec55080a3131101be8f088d1061e29ec1b68cc1023d01a600e8051007e23f41418a6b23c22a2c542806911a227e44c48a7b045a04ec04e4069803a014454f8a851312441c54d8cc1105229ea028c003007e0a2411e912b11ce)) (q (ReplayFast.packedGroup 6 0xec0c28023013e030c0158598813f002403d405f8bfe010402f409da41242ea04cc00704b9025e19a83db0b7500e601c807c80930124088400f8092003a04ac0490b6900960248024811b01248d4401b8092006a045c04924850226024820c810f0124256408580920692038c04900e1020e0248168810301240fd407f8092082a03ec04902b501ee024814280f301240dd402b809200aa03bc049090501d6024856a80e701240d8406f8092198a036c04909c901a602483b280cf0124626406580923302030c0491169017e0248c6480bb01246cc405980924a6202ac0492495014e024841880a30124494404f80922482023c049126d0116024894e80870124467403f8092252201bc049129900ce024896a805f012447340298c86179c1e191d4802300247c34007800e0024008870f006e02040298059010a096c46490c3024200bc07f8033028600fc3d386b300aa00a4021839f08060f3c1e2850b08f5010e2cb899c8053001c008870f006e020402c808504b62324014868d16b900fe008870f0012013c019c02f14f20484008870f006e430c01780ff06da1e9c0408059010a096c0048f97138e17fc11a8047007e1db41e08f88805f0174028801102420024021802f000201944168033008a017c1808bc711722b8a02fc9d311722652019c011006e0204021800902860174238842f078a224c019405d80a216dc008870f2255015601b8011010a242c90d405180221c3c0048043009f050c1f0803701020164042825b02423e5c7938f8b0b721aec3b5803f070e3e22023c0110e1e0024042825b1f2e2324309803f01aa303c7c4404380221c3c004836d0b6e00fc00380430a2e3e2401b808100b23e2c0908f27010a096c7cb8235070e1dac35d87170b7245f41f08265008e03cc7cc4047802200043d9870f00120db42db803f1f1225d409080110e1e00dc0408059010a096c0048f97138e3e2c7938007080a08d403283870c221dac35d85b90dd224842ea894e80870044387836d0b6e00247c48031024200dc0408059010a096c7cb89c71f163c9c11a80431f2e20f43084043a6d6469c7c88bd71ef9001e00480110e1e021412d800d008e001c021814324960db441e85b7234e012e0398f868087001c0238011006e020402c8009001a1c3c02a88c90b321a34245804b09ce010a025c5b5248609041d94047802200dc040805900121c3c02a88c9000e011c1b685b706563e1a023c143094e496c2cc40078022021412d80370102016400380090e1e08d486181210bfe03fc00b804707321e9a023cf97138e44a43f0877322da3a7a022c009164a22e4558403980021c9c20682e3169d00d60048e62804f2f3c02589d8802707bc4e14001964e00d4521800106922f32000c001004e00d483b801300123e9a01ac03503fa004c0138bc500022efc004913116de2c9c5e684cd067e3e9a01ac027178a2e2c0fc8001177e00245e684cd00ea46ca009c049004e2f144a581f7179a132c0008bbf001213b40098b8b199a46ca009c027179a252c01a84ed1486007c94c8001177e2f140fb86a12266004c5668a4300be2f32009cbcd129600d42768a43003e034c0138bc500022efc0bb81f715c20d4c009837f0e0227540008061177d004e0138bc509da290c5e6894b03ee00d400f8409013e02840698ae1002607b4247813713aa04f409d8e2b02ae054c5db8b511c4e0c3c22180d480270d4c0008bbf09da290c0bb8027178a2f3435084cb113a227c00487c10f8643ac3d6837f0fc6462c25d8103002604e44ea40138026476c3c48803077e164c1364035804e2f144a581f700022efc5e686430d42227444f8009080a106493d84ed07c21f043e387cd148643ac3d686e50ece05dc25e90ed09762ebc5b78803171647845708353015e09ac1a080e501ce09b40238103013e02842c989e4804f2f3401c8b8b004e290c0f58045179600045df800909a20d1c07c85d5164d009e01a8027129500d60228bcb00722e2c4ea81f1001216dc68987650dce2f3444e889f009e2edc24f8895080a00d44d88068806b002444f889d008a2f2c01c8b8b179a27542db804f176e127c44a81f11a261d9427481ff069a00d40aa8413175a02c40e3816f036d00d64ea8009113e22740228bcb00722e2c5e685b7009e2edc24f889508262754004889f113a01145e5803917162f342db804f176e127c44a840502da19fc0f88d130eca1e2c27481ff27160d345d68833016218b401a81d7026e04ec10a8b510726483c89e8159046e2b82027c1f11a261d8c3fc87a10df21d9c6fa806d00fd00e602280010071011627384a514f200045df84b313aa2e2c5e6805d00a22eb2000c079179a01ec6668001001201e403d8b8b0d4646443b286e7069a290c0f4806f0a662eb40588083176e136c44e889f13aa01dc09e8045009e17fc3678c99038e19844d8809f014207240ba817103322a7403386b921c22dbc3b587db0cd221b42ba83cd1152414203dd10700dd01e65b3806e80ef2f2c34e89d503de227444f8009171616dc8c888710ec61d9c03680c680df00040668009028613845e68001178a01bc1629187148643b45b74075868a2c9a000c94b01ee2e2c0008bcc804f00440a740019296275401380110002067c022406f819a13840bd406988262eb2030c1b5164d) (q (ReplayFast.packedGroup 6 0x2e142908125027a11f490a87fd0ffe035c5c387a3095e0d02004c48f0012011401b8be7008500262db87b303260024431875f0a661d3c00888a7114a2f3c4ec849f177601ac0938ae5072646b2008c4eb03ea07fc004848f068a1e444eb8bc1093e190c5dc841f09624c5c8988b70801716dc00087b3009e2cac5888b291346218c299849f069a1d8c3af8b2316421fe40144007800e002c02a808d00b20014247910700ce01245f3879103ea010a005c00700b212940024007801600140018007001a007c1ed85190022005c087803b21f2017488d80990536018a00bc003002204cc1ed83d9000a01745d04011801a001428c83db00060db400480110c520b0c47d806e80230014087803b21f2446c04d8057064d003e1b6800c8017000c006836d001a007c002851900f2007c1e8800300160024025400b98d22c0c10788c6800b003400280030016226c942400b801a441c0078355001615a400b8003193e14b440782d9255200045888b031562013c0fa88f68017000c00280170012002a007c005002e000c0048637107a08fa002c005220e0032002c003000a003c2f28c9f00220f641ed83d100122c0c7c48f971f2a3e3474f854500410046006800f000a005c00184e7112a147458181c9038a0042007c019005a0034004800f03c60a4a00cc003223241bc00686b102fa06ac2a04005802e000c864899b03a6072c0ed8149028a006429d85c1001a139c002898307b20f4405a86ff0121006600b8003133605242ed85e50a8208a42ad87eb0019005e00680170036000c53891a7003a139c44a87130012003a00bd0d5002e14ec2e18019054a0c9c38481c903aa02440114019a1aa043c011401780060db415482a7211a045c00c821106b20f5c0b185e50cca2c0c00b80268047139c231401d80060f641e883db0826024c0ec401b8006006c2f99285005a00ac367401b8af6000c2ad801709ce073a00bc29b0bea160c01683d907a20f6c0ec400f801e08e200ac727008d003600a801d091e000c00b912b001a17440b0843b0bca469c2de875106d22dcc0e584a7091a12fc11d809904a900360048003002e44ac00a801d00f60da41b581c9039a129c33e8681010e12041d185410b9e4cb435f8069001a0f6404b4017802a00740018017001201ec35b801b001a01a40188b030ea2008c8d388930bee000c3e8800d001e083c35f8815089e4912018c003004e11548d38940804f00340078003000e0dea00dc00900f644cc004807b002e005400e8003004e1a3498788931e32026400d87510fa20a8432387d5094d006e0018009002a0f44202807b07c200742478b0315e224cc8d3801a804f002420280150d6e005c00e848f07ce008c00d806d1606204a011c0030652129a00dc00907b6101400a801d091e006c01180270ace46841f2808110c1009e0018f951f32195c7c3402380662fec5fc81e50cd62e9200dc00907b20f441ed80150006006c2eb85d503ca3e2474f8f8d1f2a0086047866f1f0d006e004801500062c0c7cc40178012007400a8583091e000c00b84050565005e00a85830006003403282f70002318c0454015803a000c011800922e201ec1f090f9042244441cc9133002a008400680830d7e058400d862f1d8635bc1ea80170232022422c402180460024001839921f20074247840507b60082011c00900f60074001820f073244cc0118083004e00b451586bf0016043c2278135064a0c9a013c009004600340078003073201ec8998083041e001c11a801d0132009c16689f3002e015c01c8f971cc224741488e9e804f1afc00588af021e1a3c2cc40238006007401380230d1e0262011c00900f6009c1fb802307a2101489980030732083c1f0801d091e15a431588a9145605cc0e888b7001624cc03b89b516f243d42d380350211009e011800907b20f441ed807b00060e641f08027115228ac01840358cae0af459d8b3d157216ac02840318b5e001c01888fb03361942018c0351e523e6c7a88f9d1f563e7c51982090aa6151c0ca402780060e6403d868b115e021c0ea907f098e23ba011c00907b610140018399003a123c22a8021858606e447d89da803b009c001801d004215e40168a2d0046014c1ed83d107b202e41f08009041e02cc22f88bd241201d40a087a71265008e0048023003a009c12d8020804700340078095017200740138021005a000c1bd806900460be4393401d804e0074010c00900420034015c3d900b500868b88003012a43e4010401d8056000c1078099004e226c00e809f13e6015c8998003073241bc88c823308020fec2cc853b039a0f548eb8963045d00ae00180270732083c04c906f00a60f6c899889b003a01d4061907f11f6015c0c74027801202e401580031606009c0188a21000627c47c3402b8082000c004807b01721adc015803d001a0fdc02680fb22e231a4422404d800602641949200807b00ac00480b90082000c2028085007a481c026403d81f608ec01e404d8006026411280ab0b821502015c0b9000600aa020c00305360104015c9150099008e02f8037004602e403e80608047008c001800922fe094c07a807b0a1a076c03840238be6000c2bc87d10046050404e83b08047000c0168a2d0be61f44011809f000628b401583fb07aa0f4c234402b87b60f6423440238006) (ReplayFast.packedGroup 3 0x70002104c0064001803e000c007800d000a12940048007000a1154226800b03720002004c007000a00240088001094a002a000c07311f600040028013171e270c61e869f093e12945c285b7171a25d464740138002001424786ad00261e4452389d9093e06a45dd4013802612944eb4013891e127c2528bb9083a2912008c8fb000200142478069002a01fc35680250116128404a82f90022103452086c3176900460178835007d00260068001080a001c002848f00060dcc0ff87b30b6e002c0048b8f171a011c4ba89c3093e13a40098d9b203a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30953 : (runProg 6 (evenMask 217) (s30953,get4 s30953 0) p30953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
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
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h36 h76 h82 h86 h88 h90 h100 h102 h106 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u86 (R u82 Z1109 82) 86) 118)
  have u94 := (R u118 (R u86 (R u82 Z1120 82) 86) 118)
  have u70 := (R u118 (R u86 (R u82 Z1121 82) 86) 118)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30953 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R Z7640 u94 94),(R u1 Z3 1)⟩,⟨(R u79 Z792 79),Z5090,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2028,Z5890,Z2028,Z2028⟩,⟨Z3073,Z6627,Z3073,Z3073⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4496,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1191,(R (R Z5232 u90 90) u120 120),Z1191,Z1191⟩,⟨Z2217,(R Z6074 u70 70),Z2217,Z2217⟩,⟨(R u127 Z3250 127),Z6841,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4781 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,(R (R Z5518 u90 90) u120 120),Z1410,Z1410⟩,⟨Z2454,(R (R Z6295 u85 85) u88 88),Z2454,Z2454⟩,⟨Z3451,Z7117,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z646 79),(R Z4922 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5707 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2697 u100 100) u114 114),Z6454,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3661,(R Z7494 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4064 u76 76),(R Z7690 u94 94),(R u65 Z27 65)⟩,⟨Z950,(R Z5124 u120 120),Z950,Z950⟩,⟨(R Z2104 u42 42),(R Z5974 u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3109,Z6674,Z3109,Z3109⟩⟩,⟨⟨Z258,(R (R (R Z4580 u36 36) u100 100) u120 120),Z258,Z258⟩,⟨Z1277,(R (R (R Z5276 u36 36) u100 100) u126 126),Z1277,Z1277⟩,⟨(R u106 Z2271 106),Z6108,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u63 Z3267 63),(R (R (R Z6948 u70 70) u88 88) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z462,(R (R (R Z4816 u36 36) u90 90) u100 100),Z462,Z462⟩,⟨Z1452,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1452,Z1452⟩,⟨Z2504,(R Z6338 u85 85),Z2504,Z2504⟩,⟨Z3506,Z7169,Z3506,Z3506⟩⟩,⟨⟨Z688,(R (R Z4968 u76 76) u90 90),Z688,Z688⟩,⟨Z1791,(R Z5750 u120 120),Z1791,Z1791⟩,⟨Z2878,(R Z6495 u94 94),Z2878,Z2878⟩,⟨Z3719,(R (R Z7515 u88 88) u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z88,Z4168,Z7734,Z88⟩,⟨Z980,(R (R Z5153 u36 36) u100 100),Z980,Z980⟩,⟨(R u106 Z2168 106),Z6012,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3126 63),(R Z6726 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4732 u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1307,Z5439,Z1307,Z1307⟩,⟨Z2342,Z6148,Z2342,Z2342⟩,⟨Z3324,(R Z7004 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z525 15),(R Z4858 u126 126),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1510,(R Z5595 u120 120),Z1510,Z1510⟩,⟨(R (R (R u113 (R Z2540 u81 81) 113) u114 114) u117 117),(R Z6371 u88 88),(R (R (R u113 (R Z2540 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2540 u81 81) 113) u114 114) u117 117)⟩,⟨Z3566,(R Z7346 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5001 u76 76) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1896 u38 38),(R (R Z5781 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),Z6535,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3758,(R Z7545 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4392 u90 90),Z7809,(R u65 Z130 65)⟩,⟨(R Z1046 u22 22),(R (R Z5191 u120 120) u126 126),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2184 106),(R Z6051 u70 70),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z3202 u54 54),(R Z6794 u88 88),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z369,Z4755,Z369,Z369⟩,⟨Z1394,(R (R (R Z5470 u36 36) u100 100) u120 120),Z1394,Z1394⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6250 u94 94),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3380,(R (R Z7084 u88 88) u94 94),Z3380,Z3380⟩⟩,⟨⟨Z585,(R Z4897 u126 126),Z585,Z585⟩,⟨Z1627,(R Z5652 u126 126),Z1627,Z1627⟩,⟨(R u113 Z2634 113),(R Z6400 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3615,(R (R Z7423 u85 85) u94 94),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5033 u76 76) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,(R Z5835 u120 120),Z1977,Z1977⟩,⟨(R Z2991 u42 42),Z6570,(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3799,(R Z7578 u94 94),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3875,Z7653,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5099 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,Z5918,Z2039,Z2039⟩,⟨Z3087,Z6636,Z3087,Z3087⟩⟩,⟨⟨Z194,(R Z4512 u126 126),Z194,Z194⟩,⟨Z1201,Z5245,Z1201,Z1201⟩,⟨Z2238,(R Z6080 u70 70),Z2238,Z2238⟩,⟨(R u127 Z3254 127),Z6864,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4800,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1414,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1414,Z1414⟩,⟨Z2470,(R (R Z6308 u85 85) u94 94),Z2470,Z2470⟩,⟨Z3458,(R Z7121 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5713 u36 36) u100 100),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2719 49),Z6460,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3670,(R Z7502 u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4080 u76 76),(R Z7700 u94 94),(R u1 Z36 1)⟩,⟨Z961,Z5134,Z961,Z961⟩,⟨(R u106 Z2110 106),(R Z5986 u94 94),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3113,Z6688,Z3113,Z3113⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4588 u36 36) u100 100) u126 126),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5311 u120 120) u126 126),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2295,Z6120,Z2295,Z2295⟩,⟨(R u63 Z3271 63),(R (R Z6955 u70 70) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4825 u90 90) u126 126),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1470,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1470,Z1470⟩,⟨(R u49 Z2511 49),(R Z6350 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3524,(R (R Z7309 u88 88) u94 94),Z3524,Z3524⟩⟩,⟨⟨Z692,(R (R Z4975 u76 76) u90 90),Z692,Z692⟩,⟨Z1811,(R (R Z5763 u36 36) u100 100),Z1811,Z1811⟩,⟨(R Z2883 u54 54),(R Z6504 u94 94),(R Z2883 u54 54),(R Z2883 u54 54)⟩,⟨Z3726,(R (R Z7519 u88 88) u94 94),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4200 u90 90),Z7754,(R u1 Z92 1)⟩,⟨Z990,Z5166,Z990,Z990⟩,⟨(R u106 Z2172 106),Z6028,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3140 63),(R Z6734 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4737 u76 76) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,Z5443,Z1343,Z1343⟩,⟨Z2347,Z6155,Z2347,Z2347⟩,⟨Z3328,(R Z7054 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4864 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1519,Z5606,Z1519,Z1519⟩,⟨Z2594,(R Z6375 u88 88),Z2594,Z2594⟩,⟨Z3579,Z7359,Z3579,Z3579⟩⟩,⟨⟨(R u79 Z742 79),(R Z5010 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1906 102),(R (R (R Z5785 u36 36) u100 100) u126 126),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2955 113),Z6543,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3762,(R Z7549 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z147,(R (R Z4420 u90 90) u126 126),Z7824,Z147⟩,⟨Z1135,Z5211,Z1135,Z1135⟩,⟨(R u106 Z2188 106),(R Z6056 u70 70),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u63 Z3234 63),(R Z6801 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z386,Z4760,Z386,Z386⟩,⟨Z1398,(R Z5503 u120 120),Z1398,Z1398⟩,⟨(R u106 Z2387 106),Z6260,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3399,(R Z7091 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z589,(R (R Z4902 u120 120) u126 126),Z589,Z589⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5662 u126 126),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2647,Z6410,Z2647,Z2647⟩,⟨Z3620,(R (R Z7436 u85 85) u94 94),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5046 u76 76) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1990,(R Z5856 u126 126),Z1990,Z1990⟩,⟨(R u63 Z3025 63),Z6584,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3830,Z7592,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,Z7668,(R u1 Z15 1)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R Z5103 u90 90),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5954 u70 70),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3094,Z6644,Z3094,Z3094⟩⟩,⟨⟨(R u1 Z206 1),Z4548,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1207,(R Z5265 u120 120),Z1207,Z1207⟩,⟨Z2248,(R Z6087 u70 70),Z2248,Z2248⟩,⟨(R u127 Z3259 127),(R Z6889 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4807,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1429,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1429,Z1429⟩,⟨Z2477,(R Z6316 u85 85),Z2477,Z2477⟩,⟨Z3464,(R Z7127 u94 94),Z3464,Z3464⟩⟩,⟨⟨Z669,(R Z4953 u76 76),Z669,Z669⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5726,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u63 Z2820 63),Z6474,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3696,(R Z7506 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4100 u76 76),(R Z7713 u94 94),(R u1 Z42 1)⟩,⟨(R Z967 u81 81),Z5143,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u106 Z2116 106),Z5992,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3118,Z6708,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z309 15),Z4680,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1291,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1291,Z1291⟩,⟨Z2303,Z6131,Z2303,Z2303⟩,⟨(R u127 Z3296 127),(R (R Z6971 u70 70) u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4836,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5572 u90 90),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2516 49),(R (R Z6358 u88 88) u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3546,(R Z7315 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4980 u76 76),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1815 u100 100),(R (R (R Z5767 u36 36) u100 100) u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2920 49),(R Z6514 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3737,(R Z7526 u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4332 u36 36) u100 100),Z7763,(R u1 Z104 1)⟩,⟨Z1004,Z5178,Z1004,Z1004⟩,⟨(R u106 Z2176 106),(R Z6039 u70 70),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z3175 u117 117) u126 126),Z6744,(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨Z356,(R Z4743 u76 76),Z356,Z356⟩,⟨Z1366,Z5458,Z1366,Z1366⟩,⟨Z2358,(R Z6234 u85 85),Z2358,Z2358⟩,⟨Z3355,Z7067,Z3355,Z3355⟩⟩,⟨⟨Z567,Z4878,Z567,Z567⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5614 u36 36) u100 100) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6382 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3591,(R (R (R Z7400 u85 85) u88 88) u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u118 (R u102 Z1953 102) 118),Z5823,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨Z2965,Z6555,Z2965,Z2965⟩,⟨Z3767,(R Z7557 u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4448,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1176 u85 85) u88 88),(R Z5219 u120 120),(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨Z2193,(R Z6062 u70 70),Z2193,Z2193⟩,⟨(R u63 Z3239 63),Z6817,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4766,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1402,(R (R Z5507 u120 120) u126 126),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6272,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3417,Z7100,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z619 15),(R Z4910 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1657 u88 88),(R (R Z5670 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2670 u36 36),Z6428,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3637,(R Z7446 u85 85),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5051 u76 76) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2002,(R (R Z5867 u120 120) u126 126),Z2002,Z2002⟩,⟨(R u127 Z3050 127),Z6600,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3847,Z7631,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3976 u76 76),Z7678,(R u65 Z21 65)⟩,⟨Z940,(R Z5111 u90 90),Z940,Z940⟩,⟨(R (R Z2081 u100 100) u120 120),Z5966,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3101,Z6659,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4572 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1238,(R (R Z5272 u36 36) u100 100),Z1238,Z1238⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6092 u70 70),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3263 127),(R Z6900 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4812 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5539 u90 90) u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2498,(R Z6323 u85 85),Z2498,Z2498⟩,⟨Z3500,Z7153,Z3500,Z3500⟩⟩,⟨⟨Z680,(R (R Z4963 u76 76) u120 120),Z680,Z680⟩,⟨(R Z1786 u36 36),(R Z5740 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2850 127),Z6484,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3703,(R Z7511 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4116 u76 76),(R Z7718 u94 94),(R u65 Z65 65)⟩,⟨Z976,(R Z5147 u126 126),Z976,Z976⟩,⟨(R u106 Z2164 106),Z6000,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3122,(R (R Z6717 u70 70) u88 88),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z328 79),(R Z4708 u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1298,(R (R Z5430 u90 90) u126 126),Z1298,Z1298⟩,⟨Z2317,Z6140,Z2317,Z2317⟩,⟨Z3317,(R (R Z6985 u70 70) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z517 15),Z4853,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1503,(R (R Z5581 u90 90) u120 120),Z1503,Z1503⟩,⟨(R u49 Z2524 49),(R Z6364 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3555,Z7334,Z3555,Z3555⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4989 u76 76),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1891,(R (R Z5777 u36 36) u100 100),Z1891,Z1891⟩,⟨(R u49 Z2930 49),(R Z6524 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3745,(R Z7535 u88 88),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4376 u90 90),Z7787,(R u65 Z118 65)⟩,⟨(R u82 Z1011 82),(R Z5187 u120 120),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u106 Z2180 106),(R (R Z6044 u70 70) u85 85),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3198 u54 54),Z6769,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z363,(R (R Z4750 u76 76) u126 126),Z363,Z363⟩,⟨Z1389,(R Z5463 u126 126),Z1389,Z1389⟩,⟨(R (R Z2374 u38 38) u42 42),Z6242,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3373,(R Z7077 u85 85),Z3373,Z3373⟩⟩,⟨⟨Z576,(R Z4891 u120 120),Z576,Z576⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5647 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6390 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3602,(R (R Z7406 u85 85) u88 88),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R (R Z5020 u36 36) u76 76) u100 100) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u118 (R u102 Z1962 102) 118),Z5828,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R Z2986 u42 42),Z6560,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3774,(R Z7565 u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4464,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1187,(R Z5224 u90 90),Z1187,Z1187⟩,⟨Z2210,(R Z6067 u70 70),Z2210,Z2210⟩,⟨(R u63 Z3245 63),Z6826,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z406,Z4771,Z406,Z406⟩,⟨Z1406,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6284,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3434,Z7110,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z633 15),(R Z4917 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5700,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2682,Z6440,Z2682,Z2682⟩,⟨Z3645,(R Z7467 u85 85),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5063 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2016,(R Z5871 u126 126),Z2016,Z2016⟩,⟨(R u127 Z3061 127),Z6615,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3860,(R Z7636 u94 94),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R Z7642 u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z793 79),Z5091,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2029,(R Z5898 u88 88),Z2029,Z2029⟩,⟨Z3082,Z6628,Z3082,Z3082⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4500,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1192,Z5236,Z1192,Z1192⟩,⟨Z2224,(R Z6075 u70 70),Z2224,Z2224⟩,⟨(R u127 Z3251 127),Z6845,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4782,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1411,(R Z5519 u90 90),Z1411,Z1411⟩,⟨Z2465,(R (R Z6296 u85 85) u88 88),Z2465,Z2465⟩,⟨Z3452,(R Z7118 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4923 u76 76) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5709 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2699 u100 100) u114 114) u120 120),Z6455,(R (R (R Z2699 u100 100) u114 114) u120 120),(R (R (R Z2699 u100 100) u114 114) u120 120)⟩,⟨Z3665,(R Z7496 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4068 u76 76) u90 90),(R Z7691 u94 94),(R u65 Z28 65)⟩,⟨Z951,Z5127,Z951,Z951⟩,⟨(R Z2105 u42 42),(R Z5976 u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3110,Z6676,Z3110,Z3110⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4584 u36 36) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1280,(R Z5307 u120 120),Z1280,Z1280⟩,⟨Z2274,(R Z6112 u85 85),Z2274,Z2274⟩,⟨(R u63 Z3268 63),(R (R Z6949 u70 70) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z471,(R Z4818 u90 90),Z471,Z471⟩,⟨Z1466,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1466,Z1466⟩,⟨Z2505,(R Z6340 u85 85),Z2505,Z2505⟩,⟨Z3517,Z7171,Z3517,Z3517⟩⟩,⟨⟨Z689,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z689,Z689⟩,⟨Z1808,(R (R Z5751 u120 120) u126 126),Z1808,Z1808⟩,⟨(R Z2880 u54 54),(R Z6496 u94 94),(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z3722,(R (R Z7516 u88 88) u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4176,Z7743,(R u1 Z89 1)⟩,⟨Z987,(R (R (R Z5154 u36 36) u100 100) u120 120),Z987,Z987⟩,⟨(R u106 Z2169 106),Z6016,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3127 63),(R Z6727 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4733 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1310 u18 18),(R Z5440 u120 120),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2343,Z6150,Z2343,Z2343⟩,⟨Z3325,(R Z7017 u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4860 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1512,(R (R Z5598 u36 36) u100 100),Z1512,Z1512⟩,⟨(R u49 Z2543 49),(R Z6372 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3572,(R Z7348 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,(R (R (R Z5782 u36 36) u100 100) u126 126),Z1897,Z1897⟩,⟨(R u113 Z2947 113),Z6536,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3759,(R Z7546 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z139,(R Z4404 u90 90),Z7811,Z139⟩,⟨(R Z1048 u22 22),(R Z5192 u126 126),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2185 106),(R Z6052 u70 70),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z3203 u54 54),(R (R Z6795 u88 88) u94 94),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z372,Z4756,Z372,Z372⟩,⟨Z1395,(R (R Z5471 u36 36) u100 100),Z1395,Z1395⟩,⟨(R u106 Z2381 106),(R Z6252 u94 94),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3392,(R Z7085 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z586,(R Z4898 u120 120),Z586,Z586⟩,⟨Z1629,(R (R Z5653 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z6404,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3616,(R Z7426 u85 85),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z757 79),(R Z5034 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1978,(R (R Z5836 u120 120) u126 126),Z1978,Z1978⟩,⟨(R u106 Z2994 106),Z6572,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3823,(R Z7581 u94 94),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3878,Z7660,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5100,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2040,Z5930,Z2040,Z2040⟩,⟨Z3088,Z6639,Z3088,Z3088⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4513 u36 36) u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1202,(R (R Z5248 u36 36) u100 100),Z1202,Z1202⟩,⟨Z2240,(R Z6082 u70 70),Z2240,Z2240⟩,⟨(R u127 Z3255 127),Z6865,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4801,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1418,(R Z5528 u90 90),Z1418,Z1418⟩,⟨Z2471,(R Z6310 u85 85),Z2471,Z2471⟩,⟨Z3460,(R Z7123 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4934 u76 76) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5714 u36 36) u100 100) u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2806,Z6464,Z2806,Z2806⟩,⟨Z3686,(R Z7503 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4081 u36 36) u76 76) u100 100),(R Z7705 u94 94),(R u1 Z37 1)⟩,⟨(R Z964 u81 81),Z5136,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u106 Z2112 106),(R Z5988 u94 94),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3114,Z6692,Z3114,Z3114⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4640 u120 120),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5418 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2300,Z6124,Z2300,Z2300⟩,⟨(R u63 Z3272 63),(R (R Z6956 u70 70) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4827,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1471,(R (R (R (R Z5550 u36 36) u90 90) u100 100) u126 126),Z1471,Z1471⟩,⟨(R u49 Z2513 49),(R Z6352 u88 88),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3525,(R Z7310 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z694,(R (R (R Z4976 u76 76) u90 90) u120 120),Z694,Z694⟩,⟨(R Z1812 u100 100),(R (R Z5764 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2884,(R Z6507 u94 94),Z2884,Z2884⟩,⟨Z3729,(R (R Z7521 u88 88) u94 94),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4216 u36 36) u100 100),Z7759,(R u1 Z100 1)⟩,⟨(R u82 Z998 82),Z5167,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u106 Z2173 106),(R Z6031 u70 70),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u127 Z3162 127),Z6736,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z349,(R Z4738 u76 76),Z349,Z349⟩,⟨Z1362,(R Z5451 u120 120),Z1362,Z1362⟩,⟨Z2348,Z6156,Z2348,Z2348⟩,⟨Z3351,Z7056,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4865 u36 36) u100 100) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1526 u22 22),(R Z5607 u126 126),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2595 49),(R Z6376 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3581,Z7378,Z3581,Z3581⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5011 u76 76) u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1923 u117 117),(R (R (R Z5786 u36 36) u100 100) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u113 Z2956 113),Z6544,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3763,(R Z7551 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z152,Z4424,Z7826,Z152⟩,⟨Z1150,(R (R Z5212 u36 36) u100 100),Z1150,Z1150⟩,⟨Z2189,(R (R Z6058 u70 70) u94 94),Z2189,Z2189⟩,⟨(R u63 Z3235 63),(R Z6802 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z397,Z4763,Z397,Z397⟩,⟨Z1399,Z5504,Z1399,Z1399⟩,⟨(R u102 Z2389 102),Z6262,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3412,(R Z7094 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z590,(R Z4903 u126 126),Z590,Z590⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5667 u36 36) u100 100),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2656,Z6412,Z2656,Z2656⟩,⟨Z3632,(R (R Z7437 u85 85) u94 94),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z761 15),(R Z5047 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1993,(R Z5857 u120 120),Z1993,Z1993⟩,⟨(R u63 Z3037 63),Z6588,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3831,Z7596,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,Z7669,(R u1 Z18 1)⟩,⟨Z917,(R Z5104 u90 90),Z917,Z917⟩,⟨(R u102 Z2058 102),(R Z5955 u70 70),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3095,Z6651,Z3095,Z3095⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4560 u36 36) u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1208 u22 22),Z5266,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2249,(R Z6088 u70 70),Z2249,Z2249⟩,⟨(R u127 Z3260 127),(R (R Z6890 u70 70) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4809,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1438,(R Z5536 u90 90),Z1438,Z1438⟩,⟨Z2478,(R Z6318 u85 85),Z2478,Z2478⟩,⟨Z3465,Z7130,Z3465,Z3465⟩⟩,⟨⟨Z671,(R Z4955 u76 76),Z671,Z671⟩,⟨Z1765,Z5727,Z1765,Z1765⟩,⟨(R u63 Z2821 63),Z6476,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3697,(R Z7507 u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4104 u76 76),(R Z7714 u94 94),(R u1 Z44 1)⟩,⟨(R Z969 u81 81),Z5144,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2125,Z5994,Z2125,Z2125⟩,⟨Z3119,(R Z6713 u70 70),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z315 15),Z4688,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1292,(R Z5426 u90 90),Z1292,Z1292⟩,⟨Z2304,Z6132,Z2304,Z2304⟩,⟨(R u127 Z3297 127),(R Z6975 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4837 u126 126),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1496 u94 94),(R Z5573 u90 90),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2517 49),(R (R Z6360 u88 88) u94 94),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3547,(R Z7317 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R Z719 u70 70),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1817,(R (R Z5774 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u49 Z2921 49),(R Z6516 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3739,(R Z7528 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4364,Z7765,(R u65 Z115 65)⟩,⟨Z1005,Z5179,Z1005,Z1005⟩,⟨(R u106 Z2177 106),(R Z6040 u70 70),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3183,Z6747,Z3183,Z3183⟩⟩,⟨⟨Z357,(R Z4747 u76 76),Z357,Z357⟩,⟨Z1369,Z5460,Z1369,Z1369⟩,⟨Z2364,(R Z6236 u85 85),Z2364,Z2364⟩,⟨Z3357,(R Z7070 u85 85),Z3357,Z3357⟩⟩,⟨⟨Z569,(R Z4880 u120 120),Z569,Z569⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5615 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6384 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3593,(R (R Z7401 u85 85) u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5824,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨Z2966,Z6556,Z2966,Z2966⟩,⟨Z3769,(R Z7558 u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4452,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1177 u85 85) u88 88),Z5220,(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2197,(R Z6063 u70 70),Z2197,Z2197⟩,⟨(R u63 Z3241 63),(R Z6818 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4767 u126 126),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1403,(R Z5508 u126 126),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6276,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3418,(R Z7107 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1659,(R (R (R Z5671 u36 36) u100 100) u126 126),Z1659,Z1659⟩,⟨(R Z2671 u36 36),Z6430,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3639,(R Z7456 u85 85),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z765 15),(R Z5052 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2003,(R Z5868 u126 126),Z2003,Z2003⟩,⟨(R u127 Z3051 127),Z6603,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3848,(R Z7633 u94 94),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4012 u36 36) u100 100),Z7679,(R u65 Z23 65)⟩,⟨Z941,(R (R Z5112 u90 90) u120 120),Z941,Z941⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨Z3105,Z6660,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4576 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1259,(R (R Z5273 u36 36) u100 100),Z1259,Z1259⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6099 u70 70),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3264,(R (R Z6918 u70 70) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z452 65),(R Z4813 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1445 u76 76),(R Z5540 u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2501,(R Z6328 u85 85),Z2501,Z2501⟩,⟨Z3501,Z7154,Z3501,Z3501⟩⟩,⟨⟨Z681,(R Z4964 u76 76),Z681,Z681⟩,⟨(R Z1787 u36 36),(R Z5747 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2852 127),Z6489,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3704,(R (R Z7512 u88 88) u94 94),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4120 u76 76) u126 126),(R Z7723 u94 94),(R u82 (R u65 Z69 65) 82)⟩,⟨Z977,(R (R Z5149 u36 36) u100 100),Z977,Z977⟩,⟨(R u106 Z2165 106),Z6002,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3123,(R Z6719 u70 70),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z331 79),Z4716,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1300,Z5431,Z1300,Z1300⟩,⟨Z2318,Z6143,Z2318,Z2318⟩,⟨Z3318,(R (R Z6987 u70 70) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z518 15),Z4855,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,(R (R Z5583 u90 90) u126 126),Z1504,Z1504⟩,⟨(R u113 Z2531 113),(R Z6366 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3557,Z7338,Z3557,Z3557⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4991 u76 76),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R Z1892 u38 38),(R (R (R Z5778 u36 36) u100 100) u126 126),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2932 49),(R Z6531 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3746,(R Z7539 u88 88),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4380 u90 90),Z7793,(R u65 Z126 65)⟩,⟨(R u82 Z1012 82),Z5188,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u106 Z2181 106),(R (R Z6046 u70 70) u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3199 u54 54),Z6776,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z364,Z4751,Z364,Z364⟩,⟨Z1390,(R (R Z5467 u36 36) u100 100),Z1390,Z1390⟩,⟨(R u106 Z2375 106),Z6244,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3375,(R Z7081 u85 85),Z3375,Z3375⟩⟩,⟨⟨Z579,Z4892,Z579,Z579⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5648,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6392 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3604,(R (R Z7407 u85 85) u88 88),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z751 79),(R Z5030 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u118 (R u102 Z1964 102) 118),(R Z5829 u120 120),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R Z2988 u42 42),Z6566,(R Z2988 u42 42),(R Z2988 u42 42)⟩,⟨Z3793,(R Z7567 u94 94),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z173,(R Z4468 u126 126),Z173,Z173⟩,⟨Z1188,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1188,Z1188⟩,⟨Z2211,(R Z6068 u70 70),Z2211,Z2211⟩,⟨(R u63 Z3247 63),(R Z6832 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4773,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,(R Z5515 u90 90),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6290,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3437,Z7111,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4918 u76 76) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5702 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2694 u100 100) u114 114) u120 120),Z6448,(R (R (R Z2694 u100 100) u114 114) u120 120),(R (R (R Z2694 u100 100) u114 114) u120 120)⟩,⟨Z3647,(R Z7469 u85 85),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z786 79),Z5069,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2024,(R (R Z5872 u120 120) u126 126),Z2024,Z2024⟩,⟨(R u127 Z3062 127),Z6616,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3861,(R Z7637 u94 94),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,Z7645,(R u1 Z5 1)⟩,⟨(R u79 Z794 79),(R (R Z5092 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2030,(R Z5910 u94 94),Z2030,Z2030⟩,⟨Z3085,Z6631,Z3085,Z3085⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4504 u120 120),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1199,(R (R Z5237 u36 36) u100 100),Z1199,Z1199⟩,⟨Z2236,(R Z6076 u70 70),Z2236,Z2236⟩,⟨(R u127 Z3252 127),Z6851,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4783 u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1412,(R (R Z5520 u90 90) u126 126),Z1412,Z1412⟩,⟨Z2466,(R Z6300 u85 85),Z2466,Z2466⟩,⟨Z3454,(R Z7119 u94 94),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z648 79),(R Z4924 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,(R (R Z5711 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2712 49),Z6456,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3666,(R Z7500 u88 88),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4072 u76 76),(R Z7692 u94 94),(R u65 Z32 65)⟩,⟨Z952,(R (R Z5128 u36 36) u100 100),Z952,Z952⟩,⟨(R Z2107 u42 42),Z5980,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3111,Z6680,Z3111,Z3111⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4585 u36 36) u100 100) u126 126),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5308,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u106 Z2280 106),(R Z6114 u88 88),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u63 Z3269 63),(R (R Z6952 u70 70) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z473,(R Z4822 u90 90),Z473,Z473⟩,⟨Z1467,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1467,Z1467⟩,⟨(R u49 Z2509 49),(R Z6347 u85 85),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3519,(R Z7299 u85 85),Z3519,Z3519⟩⟩,⟨⟨Z690,(R (R Z4973 u76 76) u90 90),Z690,Z690⟩,⟨Z1809,(R Z5752 u126 126),Z1809,Z1809⟩,⟨(R Z2881 u54 54),(R Z6500 u94 94),(R Z2881 u54 54),(R Z2881 u54 54)⟩,⟨Z3724,(R (R Z7517 u88 88) u94 94),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4184,Z7751,(R u1 Z90 1)⟩,⟨Z988,(R (R Z5155 u36 36) u100 100),Z988,Z988⟩,⟨(R u106 Z2170 106),Z6018,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3128 63),(R Z6728 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4734 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1314 u18 18),Z5441,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2344,Z6151,Z2344,Z2344⟩,⟨Z3326,(R Z7018 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4862 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1513,Z5604,Z1513,Z1513⟩,⟨(R u49 Z2544 49),(R Z6373 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3575,(R Z7349 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z735 15),(R Z5008 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1899 102),(R (R (R Z5783 u36 36) u100 100) u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2952 113),Z6539,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3760,(R Z7547 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z141,(R Z4408 u90 90),Z7818,Z141⟩,⟨Z1129,(R Z5208 u90 90),Z1129,Z1129⟩,⟨(R u106 Z2186 106),(R Z6054 u70 70),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u63 Z3232 63),(R Z6796 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z377,Z4757,Z377,Z377⟩,⟨Z1396,(R (R (R Z5472 u36 36) u100 100) u126 126),Z1396,Z1396⟩,⟨(R u102 Z2383 102),Z6254,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3395,(R Z7088 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z587,Z4899,Z587,Z587⟩,⟨Z1630,Z5659,Z1630,Z1630⟩,⟨(R u113 Z2636 113),(R Z6406 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3618,(R Z7427 u85 85),Z3618,Z3618⟩⟩,⟨⟨Z758,(R (R Z5035 u76 76) u126 126),Z758,Z758⟩,⟨Z1983,Z5853,Z1983,Z1983⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),Z6574,(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩,⟨Z3826,(R Z7587 u94 94),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,Z7662,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5101 u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2050,Z5934,Z2050,Z2050⟩,⟨Z3091,Z6640,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4515 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1203 u22 22),(R (R Z5258 u36 36) u100 100),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2241,(R Z6083 u70 70),Z2241,Z2241⟩,⟨(R u127 Z3257 127),Z6868,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4802,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1425,(R (R Z5529 u90 90) u120 120),Z1425,Z1425⟩,⟨Z2475,(R Z6312 u85 85),Z2475,Z2475⟩,⟨Z3462,(R Z7124 u94 94),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z659 79),(R Z4935 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5715 u36 36) u100 100),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z2814 63),Z6468,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3689,(R Z7504 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7707 u94 94),(R u1 Z39 1)⟩,⟨(R Z965 u81 81),(R Z5137 u126 126),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u106 Z2113 106),Z5990,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3115,Z6699,Z3115,Z3115⟩⟩,⟨⟨Z300,(R Z4648 u126 126),Z300,Z300⟩,⟨(R Z1287 u81 81),(R Z5419 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2301,(R Z6128 u94 94),Z2301,Z2301⟩,⟨(R u63 Z3273 63),(R Z6959 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4828 u36 36) u100 100),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1492,(R Z5562 u90 90),Z1492,Z1492⟩,⟨(R u49 Z2514 49),(R Z6354 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3536,(R Z7311 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z695,(R (R Z4977 u76 76) u90 90),Z695,Z695⟩,⟨(R Z1813 u100 100),(R (R (R Z5765 u36 36) u100 100) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2885 u54 54),(R Z6508 u94 94),(R Z2885 u54 54),(R Z2885 u54 54)⟩,⟨Z3733,(R Z7522 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4313 u90 90),Z7760,(R u1 Z101 1)⟩,⟨(R u82 Z999 82),Z5168,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u106 Z2174 106),(R Z6032 u70 70),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u127 Z3163 127),(R Z6737 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z353,(R Z4740 u76 76),Z353,Z353⟩,⟨Z1363,(R Z5453 u126 126),Z1363,Z1363⟩,⟨Z2351,Z6160,Z2351,Z2351⟩,⟨Z3352,(R Z7057 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4866 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5609 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6378 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3586,Z7382,Z3586,Z3586⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1951 102),(R (R (R (R Z5787 u36 36) u100 100) u120 120) u126 126),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2958 113),Z6548,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3764,(R Z7552 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4432 u36 36) u100 100),Z7831,Z158⟩,⟨Z1153,Z5214,Z1153,Z1153⟩,⟨Z2191,(R (R Z6059 u70 70) u94 94),Z2191,Z2191⟩,⟨(R u63 Z3237 63),(R Z6803 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4764,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1400,(R Z5505 u126 126),Z1400,Z1400⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6264,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3413,Z7095,Z3413,Z3413⟩⟩,⟨⟨Z591,(R Z4904 u76 76),Z591,Z591⟩,⟨(R Z1655 u94 94),(R (R Z5668 u36 36) u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2665,Z6416,Z2665,Z2665⟩,⟨Z3633,(R (R Z7440 u85 85) u94 94),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z762 15),(R Z5049 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1996,(R Z5859 u126 126),Z1996,Z1996⟩,⟨(R u127 Z3045 127),Z6590,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3832,Z7604,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,Z7670,(R u65 Z19 65)⟩,⟨Z922,(R (R (R Z5105 u36 36) u90 90) u100 100),Z922,Z922⟩,⟨(R u102 Z2060 102),(R Z5956 u70 70),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3096,Z6652,Z3096,Z3096⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4565 u36 36) u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1235,(R (R Z5269 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2252,(R Z6090 u70 70),Z2252,Z2252⟩,⟨(R u127 Z3261 127),(R Z6894 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4810 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5537 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2479,(R Z6320 u85 85),Z2479,Z2479⟩,⟨Z3467,Z7136,Z3467,Z3467⟩⟩,⟨⟨Z676,(R (R (R Z4956 u36 36) u76 76) u100 100),Z676,Z676⟩,⟨Z1782,Z5738,Z1782,Z1782⟩,⟨(R u63 Z2826 63),Z6480,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3699,(R Z7508 u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4108 u76 76),(R Z7715 u94 94),(R u65 Z63 65)⟩,⟨Z970,(R Z5145 u120 120),Z970,Z970⟩,⟨Z2135,Z5996,Z2135,Z2135⟩,⟨Z3120,(R Z6715 u70 70),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z318 15),Z4696,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1294,(R Z5427 u90 90),Z1294,Z1294⟩,⟨Z2313,Z6136,Z2313,Z2313⟩,⟨(R u127 Z3300 127),(R Z6977 u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4839 u36 36) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5577 u90 90),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u49 Z2518 49),(R Z6362 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3550,Z7331,Z3550,Z3550⟩⟩,⟨⟨(R Z720 u94 94),(R Z4987 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1885,(R (R Z5775 u36 36) u100 100),Z1885,Z1885⟩,⟨(R u49 Z2926 49),(R Z6519 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3741,(R Z7532 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4368 u126 126),Z7771,(R u65 Z116 65)⟩,⟨Z1006,(R Z5184 u120 120),Z1006,Z1006⟩,⟨(R u106 Z2178 106),(R (R Z6042 u70 70) u85 85),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3189,(R Z6765 u88 88),Z3189,Z3189⟩⟩,⟨⟨Z359,(R (R Z4748 u76 76) u120 120),Z359,Z359⟩,⟨Z1381,(R Z5461 u120 120),Z1381,Z1381⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6238 u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3359,(R (R Z7071 u85 85) u94 94),Z3359,Z3359⟩⟩,⟨⟨Z574,Z4881,Z574,Z574⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5616 u36 36) u100 100) u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6386 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3595,(R (R Z7403 u85 85) u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z5018 u36 36) u76 76) u100 100) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5826,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨Z2978,Z6558,Z2978,Z2978⟩,⟨Z3771,(R Z7560 u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4456,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1179 u85 85) u88 88),(R Z5221 u126 126),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨Z2198,(R Z6064 u70 70),Z2198,Z2198⟩,⟨(R u63 Z3242 63),Z6822,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4769,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1404,(R Z5509 u90 90),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6278,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3420,Z7108,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z621 15),(R Z4915 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5693,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2672 u36 36),Z6436,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3641,(R Z7463 u85 85),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5053 u76 76) u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2004,(R Z5869 u120 120),Z2004,Z2004⟩,⟨(R u127 Z3056 127),Z6608,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3854,(R Z7634 u94 94),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4048 u126 126),Z7684,(R u65 Z24 65)⟩,⟨Z948,(R (R Z5114 u90 90) u126 126),Z948,Z948⟩,⟨Z2095,(R Z5970 u85 85),Z2095,Z2095⟩,⟨Z3107,Z6664,Z3107,Z3107⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R (R (R Z4577 u36 36) u100 100) u120 120),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1260,(R (R (R Z5274 u36 36) u100 100) u120 120),Z1260,Z1260⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6100 u70 70),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3265 63),(R Z6927 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z459,(R Z4814 u90 90),Z459,Z459⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5541 u90 90) u126 126),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2502,(R Z6330 u85 85),Z2502,Z2502⟩,⟨Z3503,Z7157,Z3503,Z3503⟩⟩,⟨⟨Z684,(R (R Z4966 u76 76) u90 90),Z684,Z684⟩,⟨(R Z1788 u36 36),Z5748,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2855 u117 117) u120 120),Z6492,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩,⟨Z3706,(R (R Z7513 u88 88) u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4140,(R Z7724 u94 94),(R u65 Z70 65)⟩,⟨Z978,(R (R Z5151 u36 36) u100 100),Z978,Z978⟩,⟨(R u106 Z2166 106),Z6004,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3124,(R (R Z6720 u70 70) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z334 79),(R Z4724 u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1301,Z5432,Z1301,Z1301⟩,⟨Z2319,Z6144,Z2319,Z2319⟩,⟨Z3320,(R (R Z6989 u70 70) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z519 15),(R Z4856 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1506,(R (R (R Z5585 u90 90) u120 120) u126 126),Z1506,Z1506⟩,⟨(R u113 Z2532 113),(R Z6368 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3560,Z7340,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1893 u38 38),(R (R Z5779 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2940 113),(R Z6532 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3749,(R Z7541 u88 88),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4381 u36 36) u90 90) u100 100),Z7798,(R u65 Z127 65)⟩,⟨(R Z1021 u88 88),(R Z5189 u126 126),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u106 Z2182 106),(R (R Z6047 u70 70) u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3200,(R (R Z6779 u85 85) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z365,Z4753,Z365,Z365⟩,⟨Z1392,(R (R Z5468 u36 36) u100 100),Z1392,Z1392⟩,⟨(R u102 Z2376 102),Z6246,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3376,(R Z7082 u88 88),Z3376,Z3376⟩⟩,⟨⟨Z580,(R Z4893 u126 126),Z580,Z580⟩,⟨Z1606,(R Z5650 u120 120),Z1606,Z1606⟩,⟨(R u113 Z2632 113),(R Z6398 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,(R (R Z7410 u85 85) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z753 79),(R Z5031 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u118 (R u102 Z1967 102) 118),Z5833,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R Z2989 u42 42),Z6567,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3794,Z7571,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4476 u36 36) u100 100),Z179,Z179⟩,⟨Z1189,(R Z5230 u90 90),Z1189,Z1189⟩,⟨Z2212,(R Z6070 u70 70),Z2212,Z2212⟩,⟨(R u127 Z3248 127),(R Z6834 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4774 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1408,(R Z5516 u90 90),Z1408,Z1408⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6292,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3439,Z7114,Z3439,Z3439⟩⟩,⟨⟨Z643,(R Z4919 u76 76),Z643,Z643⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5704 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2695 u114 114) u120 120),(R Z6450 u94 94),(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩,⟨Z3649,(R Z7489 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z787 79),(R Z5088 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2025,Z5874,Z2025,Z2025⟩,⟨(R u127 Z3063 127),Z6618,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3863,(R Z7638 u94 94),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,Z7647,(R u1 Z6 1)⟩,⟨(R Z810 u76 76),Z5098,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2038,Z5914,Z2038,Z2038⟩,⟨Z3086,Z6632,Z3086,Z3086⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4508,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1200,(R Z5244 u120 120),Z1200,Z1200⟩,⟨Z2237,(R Z6079 u70 70),Z2237,Z2237⟩,⟨(R u127 Z3253 127),Z6858,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4799 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1413,(R Z5521 u90 90),Z1413,Z1413⟩,⟨Z2467,(R (R Z6306 u85 85) u94 94),Z2467,Z2467⟩,⟨Z3456,(R Z7120 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z656 79),(R Z4926 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5712 u36 36) u100 100),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2717 49),Z6458,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3668,(R (R Z7501 u88 88) u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4076 u76 76),(R Z7693 u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨Z960,Z5133,Z960,Z960⟩,⟨(R Z2108 u42 42),Z5984,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3112,Z6686,Z3112,Z3112⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4587 u36 36) u100 100) u126 126),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5310 u120 120),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6116 u88 88),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u63 Z3270 63),(R (R Z6954 u70 70) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4823 u90 90) u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1469,(R (R (R (R Z5548 u36 36) u90 90) u100 100) u120 120),Z1469,Z1469⟩,⟨(R u49 Z2510 49),(R Z6348 u85 85),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3521,(R Z7308 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z691,(R (R Z4974 u76 76) u90 90),Z691,Z691⟩,⟨Z1810,(R (R Z5762 u36 36) u100 100),Z1810,Z1810⟩,⟨(R Z2882 u54 54),(R Z6503 u94 94),(R Z2882 u54 54),(R Z2882 u54 54)⟩,⟨Z3725,(R (R Z7518 u88 88) u94 94),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4188 u126 126),Z7753,(R u1 Z91 1)⟩,⟨Z989,(R (R (R Z5156 u36 36) u100 100) u126 126),Z989,Z989⟩,⟨(R u106 Z2171 106),Z6020,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3136 63),Z6732,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4736 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,(R Z5442 u126 126),Z1341,Z1341⟩,⟨Z2345,Z6152,Z2345,Z2345⟩,⟨Z3327,(R Z7031 u70 70),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4863 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1516,(R Z5605 u120 120),Z1516,Z1516⟩,⟨(R u49 Z2549 49),(R Z6374 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3578,Z7355,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5009 u76 76) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1901 102),(R (R Z5784 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2953 113),Z6540,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3761,(R Z7548 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4412 u90 90) u120 120),Z7823,Z146⟩,⟨Z1130,Z5209,Z1130,Z1130⟩,⟨(R u106 Z2187 106),(R Z6055 u70 70),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3233 63),(R Z6799 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z378,(R (R Z4758 u36 36) u100 100),Z378,Z378⟩,⟨Z1397,(R Z5496 u120 120),Z1397,Z1397⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6256,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3397,(R Z7090 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z588,(R Z4901 u120 120),Z588,Z588⟩,⟨Z1631,(R Z5660 u120 120),Z1631,Z1631⟩,⟨Z2645,(R Z6408 u94 94),Z2645,Z2645⟩,⟨Z3619,(R Z7429 u85 85),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z759 15),(R Z5042 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1989,Z5855,Z1989,Z1989⟩,⟨(R u63 Z3024 63),Z6580,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3829,Z7590,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,Z7667,(R u1 Z12 1)⟩,⟨(R u86 (R u82 Z902 82) 86),(R Z5102 u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5942,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3093,Z6642,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4516 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1205 u22 22),Z5264,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2242,(R Z6084 u70 70),Z2242,Z2242⟩,⟨(R u127 Z3258 127),(R (R Z6887 u70 70) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4803 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,(R (R Z5531 u90 90) u126 126),Z1427,Z1427⟩,⟨Z2476,(R Z6314 u85 85),Z2476,Z2476⟩,⟨Z3463,(R Z7125 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4952 u76 76) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z5716 u36 36) u100 100) u126 126),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2815 63),Z6472,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3690,(R Z7505 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4092 u76 76),(R Z7712 u94 94),(R u1 Z40 1)⟩,⟨(R Z966 u81 81),(R (R Z5138 u36 36) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u106 Z2115 106),Z5991,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3117,Z6700,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z308 15),Z4676,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1289,(R Z5420 u90 90),Z1289,Z1289⟩,⟨Z2302,Z6130,Z2302,Z2302⟩,⟨(R u63 Z3274 63),(R Z6970 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4835 u120 120),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z5563 u90 90) u120 120),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2515 49),(R Z6356 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3545,(R Z7313 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z697,(R (R (R Z4978 u76 76) u90 90) u126 126),Z697,Z697⟩,⟨(R Z1814 u100 100),(R (R Z5766 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2912,(R Z6512 u94 94),Z2912,Z2912⟩,⟨Z3735,(R Z7524 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4315 u90 90),Z7762,(R u1 Z103 1)⟩,⟨(R u82 Z1000 82),(R Z5169 u120 120),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u106 Z2175 106),(R Z6038 u70 70),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u127 Z3166 127),Z6741,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z354,(R (R (R Z4741 u36 36) u76 76) u100 100),Z354,Z354⟩,⟨Z1364,(R (R Z5454 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2352,Z6168,Z2352,Z2352⟩,⟨Z3353,Z7063,Z3353,Z3353⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4867 u36 36) u100 100) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5613 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6380 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,(R (R Z7399 u85 85) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1952 102),(R (R (R Z5788 u36 36) u100 100) u126 126),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2961,Z6552,Z2961,Z2961⟩,⟨Z3765,(R Z7556 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z162,Z4440,Z7847,Z162⟩,⟨Z1154,Z5218,Z1154,Z1154⟩,⟨Z2192,(R (R Z6060 u70 70) u94 94),Z2192,Z2192⟩,⟨(R u63 Z3238 63),Z6806,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4765 u120 120),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1401,(R Z5506 u120 120),Z1401,Z1401⟩,⟨Z2401,Z6268,Z2401,Z2401⟩,⟨Z3415,(R Z7096 u94 94),Z3415,Z3415⟩⟩,⟨⟨Z618,(R Z4906 u76 76),Z618,Z618⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R (R Z5669 u36 36) u100 100) u120 120),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2668 u36 36),Z6420,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3635,(R Z7445 u85 85),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5050 u76 76) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2001,Z5864,Z2001,Z2001⟩,⟨(R u127 Z3049 127),Z6592,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3842,Z7617,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,Z7672,(R u65 Z20 65)⟩,⟨Z939,(R Z5110 u90 90),Z939,Z939⟩,⟨(R u102 Z2071 102),Z5960,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3097,Z6656,Z3097,Z3097⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4568 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1236,(R (R Z5271 u36 36) u100 100),Z1236,Z1236⟩,⟨Z2261,(R Z6091 u70 70),Z2261,Z2261⟩,⟨(R u127 Z3262 127),(R Z6898 u70 70),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4811,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5538 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2497,(R Z6322 u85 85),Z2497,Z2497⟩,⟨Z3498,Z7147,Z3498,Z3498⟩⟩,⟨⟨Z678,(R Z4962 u76 76),Z678,Z678⟩,⟨Z1783,Z5739,Z1783,Z1783⟩,⟨(R u127 Z2849 127),Z6482,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3701,(R Z7509 u88 88),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4112 u76 76) u120 120),(R Z7717 u94 94),(R u82 (R u65 Z64 65) 82)⟩,⟨Z975,Z5146,Z975,Z975⟩,⟨(R u106 Z2163 106),Z5998,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3121,(R (R Z6716 u70 70) u85 85),Z3121,Z3121⟩⟩,⟨⟨(R u15 Z320 15),Z4704,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1295,(R (R Z5428 u90 90) u120 120),Z1295,Z1295⟩,⟨Z2314,Z6139,Z2314,Z2314⟩,⟨(R (R Z3316 u120 120) u126 126),(R Z6978 u70 70),(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩,⟨⟨Z512,(R (R Z4849 u36 36) u100 100),Z512,Z512⟩,⟨Z1501,(R (R Z5578 u90 90) u120 120),Z1501,Z1501⟩,⟨(R u49 Z2520 49),(R Z6363 u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3553,(R Z7332 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z4988 u76 76) u120 120),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1886,(R (R (R Z5776 u36 36) u100 100) u120 120),Z1886,Z1886⟩,⟨(R u49 Z2929 49),(R Z6522 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3742,(R Z7534 u88 88),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4372 u90 90),Z7782,(R u65 Z117 65)⟩,⟨(R u82 Z1010 82),Z5185,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u106 Z2179 106),(R (R Z6043 u70 70) u85 85),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3196,Z6767,Z3196,Z3196⟩⟩,⟨⟨Z360,(R Z4749 u76 76),Z360,Z360⟩,⟨Z1388,Z5462,Z1388,Z1388⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6240 u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3372,(R Z7074 u85 85),Z3372,Z3372⟩⟩,⟨⟨Z575,Z4890,Z575,Z575⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5627,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),(R Z6388 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3596,(R (R Z7404 u85 85) u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1961 102),(R Z5827 u126 126),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2980,Z6559,Z2980,Z2980⟩,⟨Z3773,(R Z7561 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4460 u120 120),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1180 u88 88),(R Z5222 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2204,(R Z6066 u70 70),Z2204,Z2204⟩,⟨(R u63 Z3244 63),Z6824,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4770 u90 90),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1405,(R Z5510 u90 90),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6280,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3432,Z7109,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z622 15),(R Z4916 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5694,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2673 u36 36),Z6438,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3642,(R Z7465 u85 85),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5054 u76 76) u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2009,(R (R Z5870 u120 120) u126 126),Z2009,Z2009⟩,⟨(R u127 Z3057 127),Z6612,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3858,(R Z7635 u94 94),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4052 u76 76),(R Z7688 u94 94),(R u65 Z25 65)⟩,⟨Z949,(R (R Z5117 u36 36) u100 100),Z949,Z949⟩,⟨Z2096,(R Z5972 u85 85),Z2096,Z2096⟩,⟨Z3108,Z6672,Z3108,Z3108⟩⟩,⟨⟨Z249,(R (R (R Z4579 u36 36) u100 100) u120 120),Z249,Z249⟩,⟨Z1274,(R (R Z5275 u36 36) u100 100),Z1274,Z1274⟩,⟨(R u106 Z2269 106),Z6106,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u63 Z3266 63),(R (R Z6947 u70 70) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z460,(R Z4815 u90 90),Z460,Z460⟩,⟨Z1447,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1447,Z1447⟩,⟨Z2503,(R Z6336 u85 85),Z2503,Z2503⟩,⟨Z3505,Z7167,Z3505,Z3505⟩⟩,⟨⟨Z686,(R (R Z4967 u76 76) u90 90),Z686,Z686⟩,⟨(R Z1789 u36 36),(R Z5749 u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2865,(R Z6494 u94 94),Z2865,Z2865⟩,⟨Z3716,(R (R Z7514 u88 88) u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4152 u36 36) u100 100),(R Z7727 u94 94),(R u82 (R u65 Z71 65) 82)⟩,⟨Z979,(R (R Z5152 u36 36) u100 100),Z979,Z979⟩,⟨(R u106 Z2167 106),Z6008,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3125 63),(R Z6721 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4728 u120 120) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1304,(R (R Z5433 u36 36) u100 100),Z1304,Z1304⟩,⟨Z2327,Z6147,Z2327,Z2327⟩,⟨Z3321,(R Z6994 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z524 15),Z4857,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1507,(R (R Z5588 u36 36) u100 100),Z1507,Z1507⟩,⟨(R u113 Z2537 113),(R Z6370 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3563,(R Z7343 u94 94),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z730 15),(R Z4996 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1894 u38 38),(R (R (R Z5780 u36 36) u100 100) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),Z6534,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3756,(R Z7542 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4384 u36 36) u90 90) u100 100),Z7803,(R u65 Z129 65)⟩,⟨(R Z1044 u22 22),(R Z5190 u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u106 Z2183 106),(R (R Z6048 u70 70) u88 88),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3201 u54 54),(R Z6785 u85 85),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z366,(R Z4754 u90 90),Z366,Z366⟩,⟨Z1393,(R (R Z5469 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2378,Z6248,Z2378,Z2378⟩,⟨Z3378,(R Z7083 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z581,(R Z4895 u120 120),Z581,Z581⟩,⟨Z1617,(R (R Z5651 u120 120) u126 126),Z1617,Z1617⟩,⟨(R u113 Z2633 113),(R Z6399 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3614,(R Z7422 u85 85),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z754 79),(R Z5032 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 (R Z1972 u70 70) 102),(R Z5834 u126 126),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R Z2990 u42 42),Z6568,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3797,Z7577,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4484,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1190,(R Z5231 u90 90),Z1190,Z1190⟩,⟨Z2214,(R Z6071 u70 70),Z2214,Z2214⟩,⟨(R u127 Z3249 127),(R Z6835 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4780,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1409,(R Z5517 u90 90),Z1409,Z1409⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6294 u85 85) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3445,Z7115,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4920 u76 76) u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5706 u120 120) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2696 u100 100) u114 114) u120 120),(R Z6452 u94 94),(R (R (R Z2696 u100 100) u114 114) u120 120),(R (R (R Z2696 u100 100) u114 114) u120 120)⟩,⟨Z3651,(R (R Z7490 u88 88) u94 94),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z788 79),Z5089,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2027,Z5882,Z2027,Z2027⟩,⟨Z3071,Z6620,Z3071,Z3071⟩,⟨Z3864,(R Z7639 u94 94),Z3864,Z3864⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30953 ok30953)
