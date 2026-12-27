import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s13962 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 5369266218) (lf 155653) (lf 155653)) (lf 1425552) (lf 2105473) (lf 1004423672578670604)) (node (lf 24740957888517) (lf 31339772813353) (lf 3211591) (lf 1004423675531460664)) (node (lf 14429642887) (lf 9445602264933595545760) (lf 7084252369413516525592) (lf 6789140486433576091660)) (node (lf 4362346525) (lf 68725718605853) (lf 123157516566572) (lf 801730898189238308))) (node (node (node (lf 2483101701) (lf 1098976173398556722) (lf 2483101701) (lf 2483101701)) (lf 64325255864371) (lf 3326221) (lf 1004393987374891044)) (node (lf 11745222791) (lf 864792845495992472) (lf 3211609) (lf 122608834707526)) (node (lf 720660063086346376) (lf 14430036103) (lf 1008908581313396760) (lf 9002839847275296391180)) (node (lf 417827) (lf 843877) (lf 1008923976355463220) (lf 846766895268331556))) (node (node (node (lf 4765048839) (lf 1098979471933505592) (lf 4765048839) (lf 4765048839)) (lf 64324987297813) (lf 3211559) (lf 1004411579695415334)) (node (lf 12013707411) (lf 35738221977629) (lf 3506545) (lf 134155384815704)) (node (lf 8043618171440365453450) (lf 12470512451469747699730) (lf 1008901984511967260) (lf 6789203541226405904404)) (node (lf 88858040197222780681601030) (lf 7852679219) (lf 1008923978100293710) (lf 945846087607533604))) (node (node (lf 9731907719) (lf 134702859460757) (lf 3391803) (lf 122607492431922)) (node (lf 10537345173) (lf 105565801316508) (lf 123154966536208) (lf 828737101985300488)) (node (lf 86441664369572614215221262) (lf 103367511432038389123694614) (lf 123157516566568) (lf 1098959680724205588)) (node (lf 32438747504683) (lf 2007225) (lf 1004418174752014344) (lf 945847186716393510)))) (node (node (node (node (lf 155655) (lf 6936804531906789441586) (lf 155655) (lf 155655)) (lf 92487031301390908245950482) (lf 2105569) (lf 122605478952980)) (node (lf 10537246859) (lf 35737953542185) (lf 3342663) (lf 1004418178241675324)) (node (lf 48929945346057) (lf 680003) (lf 963853888912687128) (lf 747674508521160716)) (node (lf 12953329821) (lf 15101304989) (lf 123159127375916) (lf 801730899531415588))) (node (node (node (lf 2483200005) (lf 891813885987291192) (lf 2483200005) (lf 2483200005)) (lf 29140480991253) (lf 3326229) (lf 122606552907812)) (node (lf 9731956877) (lf 103916399648923) (lf 3391835) (lf 1099000917913403462)) (node (lf 828750302635262088) (lf 50033081278475) (lf 1008923974476415000) (lf 76971720081420)) (node (lf 88255274378863047984037892) (lf 13060808270625687224354) (lf 1008911881861595190) (lf 90164920090660))) (node (node (node (lf 13355786375) (lf 108857020432452) (lf 13355786375) (lf 13355786375)) (lf 103915996995749) (lf 3457321) (lf 122606687289382)) (node (lf 12013756563) (lf 68723839311901) (lf 3309941) (lf 630578720528236552)) (node (lf 85837127663781805736280084) (lf 119861130453138) (lf 1008908581581832220) (lf 828743699860488212)) (node (lf 100617059360903) (lf 68727329300533) (lf 123159664525398) (lf 91264028852262))) (node (node (lf 10268844169) (lf 9002857885867424645268) (lf 3440961) (lf 1004418177570586674)) (node (lf 12147990677) (lf 516143) (lf 1008892088101863440) (lf 6936804508817045258248)) (node (lf 1564833) (lf 1108007568553951382) (lf 123158187737128) (lf 747687702660694052)) (node (lf 24741897609229) (lf 8389615675) (lf 1004384090159480844) (lf 891803991590617126)))) (node (node (node (node (lf 1204357) (lf 828760193877082162) (lf 1204357) (lf 1204357)) (lf 102266796671155) (lf 3187075) (lf 122605479165972)) (node (lf 10537246853) (lf 101717107974297) (lf 3244369) (lf 122608834625604)) (node (lf 48932092846101) (lf 1459221259480481796) (lf 864774695634173976) (lf 7305712370893166362636)) (node (lf 15100813465) (lf 778319) (lf 15033401388) (lf 828752495953510436))) (node (node (node (lf 10000343173) (lf 1098979471933341752) (lf 10000343173) (lf 10000343173)) (lf 33538930286613) (lf 3473693) (lf 1004418176631062564)) (node (lf 10805715081) (lf 1548349) (lf 3162467) (lf 134155384815690)) (node (lf 10537361555) (lf 1802380) (lf 837755296490520604) (lf 738671708118220820)) (node (lf 1474725) (lf 6912794663) (lf 1008911882130030650) (lf 1098968476817063972))) (node (node (node (lf 13355901063) (lf 115454224449604) (lf 13355901063) (lf 13355901063)) (lf 134702322573477) (lf 3359023) (lf 14965833770)) (node (lf 29138736029715) (lf 68723570745373) (lf 3187075) (lf 666607517010395144)) (node (lf 103914654638229) (lf 16443482261) (lf 123155772211228) (lf 828743701202665492)) (node (lf 100067236438150) (lf 2023543) (lf 1004384089891045384) (lf 801731998103519270))) (node (node (lf 5033271307) (lf 93696104730989123407757334) (lf 3547567) (lf 1099000916571226162)) (node (lf 5838675991) (lf 1564847) (lf 1008905282241593360) (lf 9002839845076273135624)) (node (lf 1826971) (lf 189121973370904) (lf 123159932780584) (lf 7748380198661611896868)) (node (lf 1433647) (lf 1056879) (lf 1004400582834143244) (lf 1098969576328855590)))) (node (node (node (node (lf 80273610948740) (lf 891810587452407858) (lf 80273610948740) (lf 80273610948740)) (lf 1482805) (lf 3178761) (lf 122605479329812)) (node (lf 9731956871) (lf 12416639129) (lf 3342675) (lf 14965997636)) (node (lf 84628054252200188107210772) (lf 12027736546106338197510) (lf 7896017195049270280216) (lf 6936804511016068513804)) (node (lf 8265006124671490523280) (lf 1827023) (lf 123156980269102) (lf 7748461263454904713252))) (node (node (node (lf 11074183301) (lf 945857082321141816) (lf 11074183301) (lf 11074183301)) (lf 64325255864341) (lf 3178789) (lf 1004400584578973734)) (node (lf 5570207763) (lf 33539064438813) (lf 3408241) (lf 134155384815696)) (node (lf 14698111123) (lf 62127843434513) (lf 864776894657429532) (lf 747678907372978196)) (node (lf 1368103) (lf 202318730371182) (lf 1008926176184057920) (lf 90165859663908))) (node (node (node (lf 9739988966106397196292) (lf 134148203937860) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 101716973625493) (lf 3424567) (lf 122610311200810)) (node (lf 10268876947) (lf 106115557138589) (lf 3506557) (lf 738665111585325064)) (node (lf 121508719730837) (lf 16376283284) (lf 105557411594280) (lf 1098959680724041748)) (node (lf 31338833158153) (lf 16577650871) (lf 1004403881100640264) (lf 828753596270444582))) (node (node (lf 84671925944459) (lf 9076653869361651925158) (lf 3260741) (lf 122607895134264)) (node (lf 14429659287) (lf 11806492703664705568800) (lf 1008926172962832400) (lf 6789068428839538032652)) (node (lf 1826959) (lf 122060556427474) (lf 819754091852234796) (lf 90165322530852)) (node (lf 104465350049934) (lf 2105535) (lf 1004411577950584844) (lf 101160975794218))))) (node (node (node (node (node (lf 286725) (lf 115454224400426) (lf 286725) (lf 286725)) (lf 1573008) (lf 8658067569) (lf 1099000914021089292)) (node (lf 9887652990688889487364) (lf 31339772813337) (lf 3227975) (lf 1099000916973879352)) (node (lf 14429905047) (lf 565315) (lf 1008892088638734360) (lf 738667310071709708)) (node (lf 4362346521) (lf 15101305051) (lf 123158187737132) (lf 7305712384087305895972))) (node (node (node (lf 4630585349) (lf 1098976173398622258) (lf 4630585349) (lf 4630585349)) (lf 33538661834789) (lf 3178773) (lf 1004400584444756004)) (node (lf 13892968591) (lf 1531963) (lf 3227993) (lf 1004418178912763974)) (node (lf 828750302635278484) (lf 117661570228358) (lf 837753101896597528) (lf 846753701128798220)) (node (lf 1351717) (lf 942181) (lf 123157382823988) (lf 846766895805202468))) (node (node (node (lf 9597689991) (lf 9003002001051137835064) (lf 9597689991) (lf 9597689991)) (lf 103916265447603) (lf 3309863) (lf 122606687174694)) (node (lf 14161191059) (lf 68723839311925) (lf 3539313) (lf 1099000919389798492)) (node (lf 33537050976269) (lf 12470512453668770955282) (lf 7084360458003596869660) (lf 6936777493816350752788)) (node (lf 88859811084653856798556166) (lf 7718199347) (lf 123159127654478) (lf 9002956954059747770404))) (node (node (lf 10268778631) (lf 134702322458773) (lf 3506491) (lf 1004411580500721714)) (node (lf 10268876933) (lf 532543) (lf 15032713251) (lf 74772696612872)) (node (lf 1319067) (lf 118211661586583) (lf 864793387331960872) (lf 6567788577942053109796)) (node (lf 10994466657705893576714) (lf 2105529) (lf 122604674023432) (lf 91265371242534)))) (node (node (node (node (lf 77978150488493595035746308) (lf 828760192534904882) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 102816619602099) (lf 2105537) (lf 1004400583371014164)) (node (lf 86321394720901) (lf 35737953542169) (lf 3162443) (lf 122608163684412)) (node (lf 48932092846103) (lf 178127595151426) (lf 123155503185944) (lf 747674509326467084)) (node (lf 15100813469) (lf 1810589) (lf 123159664312364) (lf 8117369123332002562084))) (node (node (node (lf 4630683653) (lf 101160439021624) (lf 4630683653) (lf 4630683653)) (lf 64324987412517) (lf 3490073) (lf 1004411579561197604)) (node (lf 9731956873) (lf 855787295844221082) (lf 3490139) (lf 122609640030282)) (node (lf 1269787) (lf 1486230763019452426) (lf 1008926173499703320) (lf 6567779561946705330196)) (node (lf 88255274414891845003001860) (lf 7852564549) (lf 963870383332311094) (lf 90165322743844))) (node (node (node (lf 11208351879) (lf 945864778902454340) (lf 11208351879) (lf 11208351879)) (lf 103915996995733) (lf 3162411) (lf 1004423674323501094)) (node (lf 14161240211) (lf 33538661785629) (lf 3342709) (lf 6051198663690790535176)) (node (lf 85837127663781805736280076) (lf 16443482323) (lf 837755300919853084) (lf 7305739396888977145876)) (node (lf 12215238823) (lf 1675403390463279156) (lf 123159664623702) (lf 91264834158630))) (node (node (lf 684626317392527492) (lf 1499191) (lf 3473729) (lf 122607492595762)) (node (lf 12147925125) (lf 1581247) (lf 123154966315024) (lf 828737102790721544)) (node (lf 1826977) (lf 1108007568553853078) (lf 105561438289960) (lf 7305658340891777351716)) (node (lf 33538124898317) (lf 14020102025499227619388) (lf 1004392886252634124) (lf 9002902911963730853926)))) (node (node (node (node (lf 1138823) (lf 8117396152626348228658) (lf 1138823) (lf 1138823)) (lf 100067639189650) (lf 3219847) (lf 1004411578487455764)) (node (lf 702640716170477700) (lf 12416639157) (lf 3162451) (lf 14965882948)) (node (lf 48930482233353) (lf 1459221259480481796) (lf 123155503218712) (lf 801717704452358156)) (node (lf 12953329809) (lf 1843423) (lf 8322416684) (lf 7305739405685070168100))) (node (node (node (lf 11074084997) (lf 891813886658396216) (lf 11074084997) (lf 11074084997)) (lf 64325524332597) (lf 3490077) (lf 122606553071652)) (node (lf 720655664502898824) (lf 35738222026797) (lf 3309923) (lf 122609640030288)) (node (lf 10537361547) (lf 44535523139655) (lf 864776894657396764) (lf 738671708655091732)) (node (lf 1351812) (lf 7584211047) (lf 864793391358541882) (lf 891802891542118436))) (node (node (node (lf 13356032135) (lf 5906186308) (lf 13356032135) (lf 13356032135)) (lf 134702322573461) (lf 3457327) (lf 122608834625578)) (node (lf 10182728842672787832836) (lf 106115557187765) (lf 3219847) (lf 6789140484234552836104)) (node (lf 103914654638221) (lf 16376365266) (lf 123155772309532) (lf 9002839851673342902292)) (node (lf 31338833174565) (lf 7986667575) (lf 1004392885984198664) (lf 801731999043043366))) (node (node (lf 5033517067) (lf 101717107957927) (lf 3178821) (lf 1004406083345154104)) (node (lf 10268893331) (lf 11806492703664705601592) (lf 1008906381753237520) (lf 846751502642413576)) (node (lf 1237135) (lf 23086178328) (lf 15033303080) (lf 747687704002871332)) (node (lf 11142328850567594852390) (lf 1007727) (lf 1004403881369075724) (lf 846777889042399274)))) (node (node (node (node (lf 1089541) (lf 1098976173398458418) (lf 1089541) (lf 1089541)) (lf 33538930286643) (lf 3211529) (lf 1004423673115541524)) (node (lf 11745239183) (lf 12953526453) (lf 3408215) (lf 122610311200836)) (node (lf 84122774184073) (lf 12027736550504384708614) (lf 1008905282778464280) (lf 828739301813977100)) (node (lf 303139) (lf 140752589668572) (lf 1008906384169156660) (lf 828752497295687716))) (node (node (node (lf 1105927) (lf 101160975990840) (lf 1105927) (lf 1105927)) (lf 33538661720085) (lf 3195173) (lf 1004403883113906214)) (node (lf 5570453523) (lf 68723570860077) (lf 3441009) (lf 122609640079442)) (node (lf 12550627467) (lf 184723389923344) (lf 123155771654172) (lf 828743699055067156)) (node (lf 30239724216359) (lf 202317723713616) (lf 123158188130368) (lf 945846087204864036))) (node (node (lf 9740061023700435124228) (lf 134702591025317) (lf 3473719) (lf 134155384815658)) (node (lf 10537312403) (lf 105565801365684) (lf 3539325) (lf 6936723444023752441864)) (node (lf 6936696433977169445004) (lf 16376365204) (lf 15032746024) (lf 9002902902068126203924)) (node (lf 1333096278779019300) (lf 2023669) (lf 1004406080123928584) (lf 828753596807315494))) (node (node (lf 1155085) (lf 9076653869361651925142) (lf 3293509) (lf 1004418177973239864)) (node (lf 12282159251) (lf 12953559225) (lf 123154967003152) (lf 666609716570521612)) (node (lf 8191210140627507527822) (lf 122060556427418) (lf 864790088797028396) (lf 90165859401764)) (node (lf 12953444497) (lf 2023647) (lf 122604942344204) (lf 1098979471933243434))))) (node (node (node (node (node (lf 548869) (lf 5906137130) (lf 548869) (lf 548869)) (lf 1466419) (lf 8658067521) (lf 1004392886789505044)) (node (lf 86321394720907) (lf 35737953558569) (lf 3260743) (lf 122608163520572)) (node (lf 7896026202252887867526) (lf 581699) (lf 702645113075236888) (lf 738667310608580620)) (node (lf 10805813401) (lf 1810651) (lf 105560632983596) (lf 801730898994544676))) (node (node (node (lf 2483134469) (lf 846777890921480248) (lf 2483134469) (lf 2483134469)) (lf 33538661834773) (lf 3195157) (lf 1004403882979688484)) (node (lf 1187857) (lf 94905178124558541550665754) (lf 3277145) (lf 122608834773062)) (node (lf 828746454143238280) (lf 1630345) (lf 1008911879848329240) (lf 846753701665669132)) (node (lf 29140078370853) (lf 827427) (lf 123157382922292) (lf 9002857874867945439268))) (node (node (node (lf 10134560903) (lf 103359999148092) (lf 10134560903) (lf 10134560903)) (lf 101716973740197) (lf 3326247) (lf 122606687223846)) (node (lf 12013723795) (lf 35738221912093) (lf 3178869) (lf 5460866824533992112136)) (node (lf 51129237020685) (lf 14698602707) (lf 1008906382558543900) (lf 9002812830075578630164)) (node (lf 88859811120682653817520134) (lf 2007157) (lf 123159127752782) (lf 1098968476817227812))) (node (node (lf 9731907717) (lf 9002857885867424759972) (lf 3350935) (lf 122607492481074)) (node (lf 12147957909) (lf 516155) (lf 15032934440) (lf 6789203534629336137736)) (node (lf 1319063) (lf 1108007568553951430) (lf 981886979388424232) (lf 6789149506826970382372)) (node (lf 10994520702000933650442) (lf 140753999134904) (lf 1004423672310235144) (lf 1098969576328691750)))) (node (node (node (node (lf 1106053) (lf 828760193340211250) (lf 1106053) (lf 1106053)) (lf 100617462112403) (lf 17248821441) (lf 1004403881905946644)) (node (lf 9731940485) (lf 31339638497305) (lf 3195211) (lf 1004423675799896124)) (node (lf 31337759285257) (lf 178125514752004) (lf 810731499300421656) (lf 76971182997516)) (node (lf 10805780625) (lf 778331) (lf 119854284357676) (lf 9002812838871671652388))) (node (node (node (lf 4630814725) (lf 945857082321043512) (lf 4630814725) (lf 4630814725)) (lf 64324987412501) (lf 3375389) (lf 122606552956964)) (node (lf 9731940489) (lf 104466222637210) (lf 3318163) (lf 14965997642)) (node (lf 3959660571) (lf 1486237360089219082) (lf 123155503775768) (lf 6789140490831622602772)) (node (lf 88255274414894044026257412) (lf 7852564517) (lf 123157517041718) (lf 945846087204765732))) (node (node (node (lf 13355835527) (lf 108857557303364) (lf 13355835527) (lf 13355835527)) (lf 134702859460787) (lf 3195179) (lf 1099000915765919782)) (node (lf 14161436819) (lf 68723570810925) (lf 3252619) (lf 6789068426640514777096)) (node (lf 103914386186389) (lf 14832787605) (lf 1008911880116764700) (lf 828743700263141396)) (node (lf 11678310534) (lf 1675407238955302964) (lf 123159932960858) (lf 801731997700866086))) (node (node (lf 1138699) (lf 31339772796967) (lf 3506497) (lf 1004423675128807474)) (node (lf 6641530511650192507012) (lf 1564859) (lf 810727101253910544) (lf 828737103596027912)) (node (lf 1269911) (lf 23086178390) (lf 123159127375912) (lf 747687703063347236)) (node (lf 33538124849165) (lf 114852675792889672658288700) (lf 1004393985764278284) (lf 945847186716442662)))) (node (node (node (node (lf 1204359) (lf 9002839868166017318962) (lf 1204359) (lf 1204359)) (lf 102266662445202) (lf 3285391) (lf 122605479264276)) (node (lf 5301985295) (lf 106115288719513) (lf 3277139) (lf 14965932100)) (node (lf 48932092911641) (lf 1630279) (lf 83570400264216) (lf 801717704855011340)) (node (lf 15100813457) (lf 1827035) (lf 1008905284254859310) (lf 828752496356163620))) (node (node (node (lf 10000375941) (lf 891813887195267128) (lf 10000375941) (lf 10000375941)) (lf 31339638464533) (lf 3522845) (lf 1004423674189283364)) (node (lf 1204243) (lf 35738222026781) (lf 3285391) (lf 14965997648)) (node (lf 12550643867) (lf 14899863694) (lf 123155771621404) (lf 9002749779680795328532)) (node (lf 12080947332) (lf 7584211023) (lf 123157785575482) (lf 891802892078989348))) (node (node (node (lf 1122313) (lf 134148203823172) (lf 1122313) (lf 1122313)) (lf 103916265447589) (lf 3162419) (lf 122609640030250)) (node (lf 10182836929063844724740) (lf 106115557187741) (lf 3391869) (lf 6936714436824497684488)) (node (lf 103914386137229) (lf 14765670548) (lf 98959536521256) (lf 846758099712180244)) (node (lf 22542605918217) (lf 2023639) (lf 1004393985495842824) (lf 9002812839971183280166))) (node (node (lf 9597722763) (lf 100617327796375) (lf 3195205) (lf 122607895085112)) (node (lf 10268893319) (lf 96718788228421268288241696) (lf 1008908580776525840) (lf 74772159954952)) (node (lf 1826967) (lf 51133398278219) (lf 15033401384) (lf 828752495148089380)) (node (lf 11142328850567594852366) (lf 974959) (lf 1004406080392364044) (lf 101159633616938)))) (node (node (node (node (lf 872488965) (lf 9002902918560800620594) (lf 872488965) (lf 872488965)) (lf 31339638579237) (lf 3260681) (lf 1098983322371915796)) (node (lf 13892722831) (lf 12416622745) (lf 3424599) (lf 134155384815684)) (node (lf 88520954912905) (lf 14430101703) (lf 1008906382290108440) (lf 828739302619283468)) (node (lf 319523) (lf 123709958095008) (lf 1008911881727377460) (lf 8117396144929766834212))) (node (node (node (lf 2617319431) (lf 1098979471933440056) (lf 2617319431) (lf 2617319431)) (lf 64325524299813) (lf 3326245) (lf 1004406082137194534)) (node (lf 10134659219) (lf 68723570860061) (lf 3457393) (lf 1004423677276291154)) (node (lf 14698111115) (lf 184725470322704) (lf 85769423519772) (lf 81369766379540)) (node (lf 56628003282983) (lf 202318730371152) (lf 123158188228672) (lf 90165859713060))) (node (node (lf 9740061028098481635332) (lf 103915996881045) (lf 3522871) (lf 1004403883919212594)) (node (lf 12147925139) (lf 105565801365660) (lf 3383707) (lf 747672310303211528)) (node (lf 8117288054694580748428) (lf 1761367) (lf 123156979630120) (lf 1098959680724090900)) (node (lf 1333096278779019272) (lf 2023609) (lf 122604673859592) (lf 891803990382641190))) (node (node (lf 24740957888523) (lf 9076653869361651826838) (lf 3342661) (lf 105015709204536)) (node (lf 14429642899) (lf 12953559201) (lf 6641530511643681980440) (lf 6125057699778824273932)) (node (lf 2214830105) (lf 122060489244826) (lf 123157382332460) (lf 6789203550022498926628)) (node (lf 12886327440) (lf 2023615) (lf 1004418175020449804) (lf 103359462211626))))) (node (node (node (node (node (lf 90119) (lf 134148203773994) (lf 90119) (lf 90119)) (lf 32439284441139) (lf 8657969217) (lf 1004393986301149204)) (node (lf 9731940491) (lf 31339772715033) (lf 3293511) (lf 1004411581171810364)) (node (lf 1253401) (lf 614467) (lf 83565836828696) (lf 6789149493632830849036)) (node (lf 10805813393) (lf 1843421) (lf 105561438289964) (lf 7748434241857140441124))) (node (node (node (lf 4630618117) (lf 9002857885863061717048) (lf 4630618117) (lf 4630618117)) (lf 64325524299827) (lf 3277077) (lf 1004406082002976804)) (node (lf 44531361882121) (lf 94905178124558541550600218) (lf 3293529) (lf 1004423676470984774)) (node (lf 828750302635278472) (lf 1622152) (lf 1008919576429838360) (lf 76971183210508)) (node (lf 24741763391493) (lf 942183) (lf 1008908583326662710) (lf 891802890871013412))) (node (node (node (lf 11208302727) (lf 1098981670956761148) (lf 11208302727) (lf 11208302727)) (lf 101716973740181) (lf 3424553) (lf 1004418176765280294)) (node (lf 14161207443) (lf 68723839311917) (lf 3277173) (lf 6789032397843495747592)) (node (lf 85835946946058649289785356) (lf 14430134419) (lf 7084387479601361141788) (lf 6936804515414115024916)) (node (lf 88859811120685952352403462) (lf 68727329415221) (lf 1008926177660452950) (lf 9003001990056021557284))) (node (node (lf 10268778629) (lf 9002839869819446395028) (lf 3408193) (lf 122607492530226)) (node (lf 10537312389) (lf 516151) (lf 1008889889078575120) (lf 9002812823478508863496)) (node (lf 1319055) (lf 999917328870719638) (lf 102262903357480) (lf 6936723459416915230756)) (node (lf 33538124898341) (lf 8389615707) (lf 1099000913752653832) (lf 7748524314949199642662)))) (node (node (node (node (lf 1138821) (lf 7748461271151486107698) (lf 1138821) (lf 1138821)) (lf 837769598330101906) (lf 3162371) (lf 1004406080929234964)) (node (lf 10537279629) (lf 35737953443865) (lf 3244363) (lf 1099000917242314812)) (node (lf 48929945329673) (lf 1459221259480481796) (lf 819738698689380376) (lf 76971719868428)) (node (lf 12953329817) (lf 778327) (lf 15033303084) (lf 6936804524210208047140))) (node (node (node (lf 9463472261) (lf 101160975892536) (lf 9463472261) (lf 9463472261)) (lf 33538930286629) (lf 3391773) (lf 122606553006116)) (node (lf 10805715085) (lf 104466155454618) (lf 3514795) (lf 122610311200842)) (node (lf 6107144219) (lf 1810573) (lf 123155503874072) (lf 6936714443421567451156)) (node (lf 12080947332) (lf 6778560549) (lf 123157517140022) (lf 90165859614756))) (node (node (node (lf 11208417415) (lf 1098987168514752580) (lf 11208417415) (lf 11208417415)) (lf 99517816152213) (lf 3457325) (lf 122607492284458)) (node (lf 1220629) (lf 68723570810909) (lf 3449251) (lf 6936642379230459625480)) (node (lf 103914386186381) (lf 16443400341) (lf 864776898684125212) (lf 828743700665794580)) (node (lf 12215181446) (lf 2007221) (lf 15033401456) (lf 7305712385186817523750))) (node (node (lf 2885787659) (lf 93696104730989123407855638) (lf 3522881) (lf 1098983324385181746)) (node (lf 3691192343) (lf 1564855) (lf 123154966347792) (lf 828737104132898824)) (node (lf 1269903) (lf 189121973370904) (lf 123159664312360) (lf 747687703466000420)) (node (lf 1351112876580175884) (lf 14020102025499227422780) (lf 122604942082060) (lf 91265371340838)))) (node (node (node (node (lf 1204363) (lf 9002857882564526833714) (lf 1204363) (lf 1204363)) (lf 102266796662930) (lf 3350935) (lf 1004418175557320724)) (node (lf 9731956875) (lf 12953526455) (lf 3293523) (lf 122609640030276)) (node (lf 48932092846089) (lf 47834057990151) (lf 1008901984243531800) (lf 9002812825677532119052)) (node (lf 15101075617) (lf 1827031) (lf 1008906383766503470) (lf 828752496758816804))) (node (node (node (lf 11074117765) (lf 101160975941688) (lf 11074117765) (lf 11074117765)) (lf 64325255864357) (lf 3490079) (lf 1099000915631702052)) (node (lf 3422724115) (lf 68723839311931) (lf 3375473) (lf 122610311200848)) (node (lf 12550627475) (lf 122059683840142) (lf 85770228793372) (lf 6789149498030877360148)) (node (lf 12080947332) (lf 7584210991) (lf 1008919579114192960) (lf 9002902910864219226148))) (node (node (node (lf 22541666230281) (lf 5906235460) (lf 22541666230281) (lf 22541666230281)) (lf 103916265447573) (lf 3309875) (lf 14965997610)) (node (lf 10182836931262867980292) (lf 103916399665309) (lf 3416479) (lf 738665111048454152)) (node (lf 121506572181645) (lf 134155184259220) (lf 100059182366760) (lf 9002857866071852417044)) (node (lf 31338833174537) (lf 2023607) (lf 1004400582565707784) (lf 828753595465138214))) (node (node (lf 10403029131) (lf 135801968418983) (lf 3227973) (lf 1004411580903374904)) (node (lf 12282175639) (lf 11806492703664705601568) (lf 1008923973939544080) (lf 74772696825864)) (node (lf 1564815) (lf 104576584825608357357961242) (lf 123156979630124) (lf 90164517224484)) (node (lf 11745419407) (lf 2105567) (lf 122604942295052) (lf 945857082320945194)))) (node (node (node (node (lf 1409359877) (lf 1098976173398507570) (lf 1409359877) (lf 1409359877)) (lf 31339638579221) (lf 3326217) (lf 1099000914557960212)) (node (lf 11745222795) (lf 12953526425) (lf 3178841) (lf 122608834658374)) (node (lf 101715094446217) (lf 13893165191) (lf 7084387477402337886232) (lf 828739303156154380)) (node (lf 352291) (lf 140752589668512) (lf 1008919578308886580) (lf 9002839860469435924516))) (node (node (node (lf 4764803079) (lf 945857082723811384) (lf 4764803079) (lf 4764803079)) (lf 64325524299797) (lf 3162407) (lf 122606687125542)) (node (lf 10403094675) (lf 35738221977645) (lf 3482023) (lf 1099000918718709842)) (node (lf 14698373275) (lf 1728595) (lf 85770228826140) (lf 1098959680723828756)) (node (lf 56628540153895) (lf 7852679251) (lf 8043744299713359953998) (lf 1098968476817162276))) (node (node (lf 84122371432583) (lf 134702859460773) (lf 3359035) (lf 1004406082942500914)) (node (lf 99516339658901) (lf 103916332548252) (lf 123154966274064) (lf 747672310840082440)) (node (lf 221199) (lf 48934106587207) (lf 123157382332456) (lf 1098959680724140052)) (node (lf 1333096278779002888) (lf 2105589) (lf 1004411577682149384) (lf 91264834371622))) (node (node (lf 24740957921293) (lf 1515577) (lf 3162439) (lf 122607895248952)) (node (lf 12282159239) (lf 17248559293) (lf 6862891440528599253016) (lf 6567779557548658819084)) (node (lf 2214830097) (lf 1810525) (lf 963870381587218476) (lf 6936777502612443775012)) (node (lf 1573038) (lf 140753998954686) (lf 122604942458892) (lf 103359999082538))))))
set_option maxRecDepth 524288 in
private def p13962 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9cc0e748d1881a03520d6c02d035912c6258831288ab02ec1e1834287fb02ec22a43f987f20ff41f248cf887e070a466c4b10681232e1df83ca919300f446148c786660c1a209c413060d231605c80d49187008c189886d00b523062088473062522fe20f805c917b0bc417581fc917700fc02e4451805a11440d5408380de020a1c8c34102c310542424095872202540b041d185de0bc402981d091730ebc0168451035922de0ec88b5822e0172196c073065922ce0668216916300e40d948af805a15fa456c3c301760d02455c11101a9115622a820891530f041e548a785d6229617881fe91470a74072812289a700b418584d3046522863a7883d04821e5a44fc02103b20eb411b843b80ba10ec0d5489d807a008c02e886d06190a9609683e90549121e2048486854f0b440f082a68aff0ebc189420d81f60064106827a819703bc078857e818f032c063817a88c704d416b815a88c3060c161840505160bd2073c2ed026a05ea06dc38b01ce036c00c40a381460cda071c46108cd036606c80e30031057601780928263118c0a440db8262036c0ae420f8182083a44dc10306d5226609e837a912b0054076489186f605bc222414b886a052a231c43308c5220601a809290fb0cfc1ac486b81ee048a228c4d30625022e0458450826704c4099801889bb05ec13a81f8896f0b2425b42a7825a0fa415344db880a136617b84d787de1356250846681cf0244073815c89a710f423e44d181ee09ea21ac43509b5133e02381cc896f101417b438982de02ca0c5c18b07120e720f2c46509b105de18a832682bf12dc0bb845f02be07921f8c13f06f50ef618e833687770ef41f883ba899b101c17b44c7832a121a25fc335040112f6448830a896b22441e644b388de130a215c42b08d9057e0af82a68963105423c44af87ce0dda256c3e707dd011623d82e48087010c022817a89570eac44a44a9830a2262195c31d06d506be01981ae817f00d405f430f846e220217cc303061d0b8e171887c85cf0c0c43541f585c60be20f2c2e903e9067e0cf81e483c7067c0f1427185ce09c20e2c19d0389070e0ce81c2838306740e041c7833a071a183c307065507ce17481f28357066c0d541ad833606b217ac2e305e90bce17182f288e300ac186434186120d0218cc305063111be238846e88bb11c422e4161895e0582219c4af0865119625784aa885712bc215443d88ca10f2210c4650841107e232841e894f12b42534497895a125a252c4bf0979114e25f8452889f12fc2274449897e112224ec4cf0939128626b84d48927135c254446189ae118222fc4dd08bd124625a84c6891f12d42524437899a1242207c4cd091d0ea626984a0871b13441c6400b89a2002a1c7c4d109250e3625883a885cb12cc1d44161886e0582005c40f00150a9617282a4854f0b941534377871a0dda1b0c38f06c10cb6183832c86870c241a1475386061d4a18dc305063507e617881f886f30e541bc433787320cda13cc2ef04f109f6177827c855f0bb4157436b872e0daa1b4c39706d109ee177827a86cb0e5c1b24367872e0d9a180c2eb06010df61ca837c86f70e541bd439d87260e721cdc393073516fe1cb85be89170bbc245489981c2048243fc0b90621115643f8454888f133c2234459899e116244bc891079522561e588938626224623d84c8911f02dc188488d80a60c8a445c1b3001a073a21ac47108690c46181802b01aa10a418842ab85da0aaa444c01500d5221e02381ce841306841044885831a049a156c2ed05591bee1af83708df31bec08b810f0df11bee38f810d0df51cee370873b021e1fe223dc4ad08f5220e0b1816d024d22061d6849310ff134426283ca806f00dc0db442988fa10362328428832f0bac2068197060112e626a84d7097121f620282f490f7098c0da487987320e5c191439f881a0e7a43bc117021e1d2243ac3dd07c60ffa439c4d108a9096612c81b5807206d21cfc393032e0e7a438c09d016504a609481d903ae1da2094c7d703aa1e42092c12502ca04a2437c0cd069109be173826e861f008c187805910db106c23a486b80460c3a434c04d01460c8a228c39702020064098817a82ef1374228416982d205dc059442f89ae10ba433c18f01f2049a19ac39901460cd2432c0370365218e07b818f052a049a430c0cd04250c6e1d880410635217e02d843b8876106e269841a90bb0cfc1a9485b882211ca185c30306150c4e181831289170f64081827a8353122c2688472823b009c0cf81e9075e06a208dc11d023605ea3a9c3ab00560c4a2dfc3d902060da2213c4b5084d12561ed83df07fd121e1c9839e809f013c0e7400384be09543a940018006000424340bf81da005c05e80af012502f605f80bd02f512361298808890f0f04104444587320cd220bc41708891206256848688ff13442454411882211fa225c4d10895104e209848c889b0dd41af85be882b105424a441388261202220c44109a6113221fc4d1087d001600280010681040607e8101003103ee07f80fb003103ce07a80f30031209e02981ce85ef0b8c17b48098182084a119c19b0351086e10d880910b61e9410e88168437209c119821b045e1e3242dc221046e1dfa404c809104f209c113823d0ef9209e3cf8223102920263c788090456209a186c3030619) (q (ReplayFast.packedGroup 6 0x342066c0cd0b7d0d1e1ea834684c70f54191425f82aa14f212ec65904be1d8412e884684bf098c12f87548cb31f143d182610e6518d6394895b0e09186e4468326897312e41dc4601822e22ea2f2c03d0bc90346068888c8bcb075c45a445d845608f41208742885f10bc114823b102d10be3ab82230e8910862058968877b07b445c42e7885e051a154c2a9042d094604e83bc83c7117426141c381762582068c5bf104d020e1eb827a80fb1adc06886350d360b9c30080270cb21794053825108fa10342108083036606c401c82190c36070c0f1807d01ad196606880330c69094634d82e70c0208ce013830c83c7086418182330d860eac0f188970ea508ce0e1821901a218d4128825f0cda1a340d0814301ae108c005823300661792269c0d512120172173c0d110ca18d2068c69b0cb2179411983af0662034417384d308fa076421e8681035a08641f086c3048208f4115861b0d1a19b401a815511e2030405280ed020e0be232cc6af0d6e0c9435e86a68107020c32c464b91b20d4a21cc3af09a508ce1cb8399007a00fc47640d18d5e25b42f2869b075e00b4181819b072e0e6432c81e703d201cc34686010d6e10e4173833308e611f4353841f111a192c119803d12b6230c02e800b0432029408380d10882186a4b6c96d00921a9a4b6c69b0d6e1abc35ec333115e11cc23f87ff0cb110e60d488ae846707540e985e50d0202b447841c3817202dc0e141e387820efc0e1c66d11c21af2037c06f04660e840e181e2846708cc21c844b03c50d961ea8364827b0db41b980f106c104e609e813883230e1c0c8496b80f60cc24b4c29f031e0c0209cc1390031135e14e812485eb135c17a4337813a0cda4b3c47506d92596247848492c701d422248c983aa23224b0c3c30411017e02f8884924b0ce42cf439d85de0f5c1ff419183220e7219ec33d08ef10dc23b4457878202ec4928457068119fe16382f68cfb19fc33e817a8657102c14d8960863b0f5418e832b02e60cda4b0c2d90311257e18e80a286d70f541b5403784be00da1cdc409073515ae1a48354829705fc168807f029514c615b8530850b0a3c142851c8ac714cc2b582bd0ac524ae00f831289bb008c49542f185e213724aec7e303a61eba3fec1e90ff923fe47f847292b70ebc228495987560c2a4abc02b005a1cc20e3c041038d224e1d5802b11260f320f9c1e103e51fa64ab845283e706ec0f9445b88b61fa24abc4b312951ffe03983068e4b1c943d181e90ffd255601184aa808b0efc022495183aa25420d4c1a9060d254e377879b03aa1f6a36ec95312aa1b7436b495583ae07643b749538fb21e5c0ea86ec8dbb074c36e4951807a217a4a7c733021a1e6a42fc02110be06aa4a6c02b095525161d588c2830306044a24453880e07d20f9c27108a607ca4a5c40707711d1e0878746899b101c1dc84b309992526043808d01f5251e0b28173016506060c181810a05116e22d82b70592152222dc5b5056a154a1f7c0cd06b104b61f4812d07dd0dde1f3812f07020dda21ac12b028d0fbe21a83ee838b01040e2445388a6116a486c38512191fa62a685b1057a16f21b4c03f007a1fa21a3c34706d12516292817d0a99250e03b807502f50de61c2837892830c8c19340ff84f609e407f81cc8a7b00d40764131854a0af4096813088bf14f41648592886b10d40a442a788be0a9a49fc387073524f605c8340892f0ec424b42e383020b2417144938926119a0a5c12f029612b249dc26d0f0124c603b8930827f04fc157493980a607322d5c0f101de16aa49bc385068a0d4a49ac00d11c51e163df82210f09156614585589263053c0494441806a24c20e1c441038524ce05e80ec926305540768017012521b643682e682bb02b40ae491980522462174c027062502561748094854b0af415244b7830212da497c02d062524b616d82e1026b04d4157492b87560c4a44dc3d9113524a6026817a924f061c04c817a83130624180492587820822491c241045a188a490c10f0a5123361af83c30176233248fc38f068124761af88ac852b0a54091491b84be06c248cc235035524560178914922f245c311823b0cbd245e11482250c4d245602389049227005c00880929223043c28148d785f6235a479c397073223ca477c397073223ba487c155110122ae05c88aa921b0d241ac490b802a073a484c41b084917561cb83990bbe22342ea4907872e0e6433b888d0c752416056806a887700f421d490384e60842480c61710de182a47fc411063523f61af85fe88570dd433c41198516046421582f491f70ce42c448f9818203b247bc33311cd23d617d825705c123ce310888d0c5523c617d820291df18fc44686908c930e5c1cc8649111a1a9246cc397072a2362476c64b111a1a9a22ac37508a9094e0608253042923ae43d8630835b0ebc0d6488980222222474c263006d239e02083b106310126024887891cb11e418641fd814a07f2468c8d108f9238e009809291c30e5c1ca886e91bf075444e48dd8a0614ac1c0852e88eb0ea423a48db880e0bca46cc0c30691235e13982a091ab09540d84033806606ca0dac25d0369147e034820289930b2415e851e80030eac26284c910e611ec000831289b310141f384d88713058c1c44195832a121a24bc0410385115e24b845691a7) (ReplayFast.packedGroup 6 0xdfc0ba839707f60e540a2866310de0d4c43d848d04a618ac13e82a3115e256c23981d9089607342ef81f10062194c478819e828b001434880370856225c0ba83fb040a09ec069862b10f6073c354864100030eac136800081af00dc002842b112e0dfc0ba83fb002a0304061887904f60d4c348866310f618ac10e80d392b6074c0ec8641110e177a01bc00508560dfc1cb83950ad60d5405a801511c221e434886130cc6087c22686a4800b10ac44b837f02ea0e5c0b583fb072a0014470827b065a048c2b5801501ae00dc30886610222115413681cf0c7d00de06b839706fe0e54196856b016a0d6c00288e10856105c3058111005611c42268235046211f4311865f081a00dc06981450be1105e1bf832d06b610ac20b8219043e08744868604882f035c1cb837f072a0cb42b58015016a225c0b5817502460fec00288e104f610ac20b844d0c0a073c303826d08aa045c01985d088ab0e4c28e444d822200ac221c8d108e1105e06b839706fe0e54196856b016a05d444b83fb000a238413d842b075e256c0e981d9082e181c44385d0882f044418840d7872e0dfc1ca832d0ad6005405a8011112e05ac0ba8123000a238421586990cd6186410f802b01ae0c340a2847d0bfe103406a89050ff90dd625e83ca865b236400241c58442087431b400586fe0d541a9887b000a18cc34c88af08e611fc1bf835306aa1ab41ba832d0cad001622180050d2e22bc239847f0d561acc19987ff0ca90016221837f06aa0d4c2158005112e21ec0e2817507f6105c13d825301820c541af832705460dfc02380310032073403681f1066224540838371093e123c2258479033e22bc328444386fe0d541a9842b000a21ec1cb83990899105e1bf835506a610ac002887b038a123444384170c6218a431185d3123a008c20a88e4882f105c34b86690bc208740ec895a882f105c33085dd123a045c01f81d9004222fc24c4417805a22bc239847d071e107c48e85d7022e00fc3a141c5912e05d41fd827d0c8e188431f848d115e233431c400586fe0d4c1aa8315112e05d41fd81b904fa1234002831b082e23b43d1869704da11540e2844308f622bc119863111d217f220bc37f06aa0d4c44b83fb02ea06e413e848d0d3219ac1368489061611cc21f81c503a6105a244c69906fe0d4c1aa83af082f21ec319400586fe0d4c1aa841108e6001434c88af046618cc47485fe800b10442398485082a225c1fd8175037209f42468315082e1e8c330866906160c341d18004882f121420a8489082e09b448e81c508ab074c475442b912e05e40ba816b02e219f422a842b0cba171c31d88ad02c219ea456c8d91159171e44b842b02ea0fec13d8455062a221c193442b88aa225c0b8817902ea05ac33e8397072a21bc33d835f112e0e4c1cb83950856171a22ac8ad112e0dfc0ba839707f60e541cc8677111a09f422a865d124721bc246835288ab225c33a8677064a176433c8023061a11cc1c788ad08aa236433d48ad912e19d40ba816b0c1a11c423e840d06fe0d54470865d072e0e542b58015016a0044015812306b622b44828330915b225c0b8817902ea05ac33e87fb01aa0864114890d0c4905861af88ed02c222b2228c89702f205d40b581710cfa1144319490d86fe0e5c1ca887b036e00442b54451891a1a6433583af043a11423fec17902ea05ac0b887fc921318cc11a861891ff21bc351486d90da1a3c111867091e301b400c44298c7a07542ed40d78056035c214830c91db0d7c18d48db86be23fa45dc37f0661225e1f084fe90db08ac11e865e8c970e541cb850110de192c30b44ff86fe13fa40bc3bf0782205c318486b872e0e54332886f0d55205e47086228ea71d4c01588d08ffb19f42f1810d0c311fee08781110bb11f1e33286670666198a3d2c3ab112e24ba08cc18302311e8e334835f0cc51d0e0ec805c8d771a2c319823d0d810dd61a786ad06ea1aea325c6bf048218c2280c5010c3e1814115860a8a03248c33882290c6d13fe325835a89930efc1e0869711c2198215bc4c909fe0adc280408388161d0c041478b85b207fa3bfc0c104bd1d061208740823303c408c42e387020b8a3b0c1b304cd1d5e028892882970e040a544938f4a08b43bf42e3825e12bc24982e286730ce4275434381720d0a226c39511e618cc316862f0c620ccc22642a585920a92179c2c705e51966158865885df102c177466d852619b2154c0c90551017e07a805e857b24341ad412d857a04b204ec09d088912e620184b88e87059418044b9897212b2399c1d70ee512ce4a584b311b51c1e383870103aa1b1a394c38b01d20d6a391c7fd0e450a961c082a4870f100c1f541e1870e0d5a0afc1e1076e057c1dc4001878200041e5472187ae09f222ec02308b91b0e3fc86bd83d21c7a35bc163055911d623a830c8d5f0f5c1f243ed8f3e1fec0f4872085e7101417942a587ce10141f640e381c60a921fec3ab07820ff213cc3d704f10c5e408822b108102ee05d830d08e611fc1c7800b060e0c5c456406f804a01ba353c3ad10b11a6e11584aa88bb21b402e41c587620712217c45d085d1a363e3878b04421e72340c16703f119b6105808285df0a5c1eb82ef04f605d41ff4299853221aa32cc659047a10ba32cc6590e6a089c3954659844a08fc3c640d1866a))) (q (ReplayFast.packedGroup 6 0x1404107861f1242179a107c025036a086412083ad077e083c46b8606841f12040cd8305041d0896240819b060a016401281b5003a0864002807d02b2114434e8661075a0efc469863f041f0ec417241fd8c52055c07685d3038a18c41af801d0c46016431b8817023e00940da8219000a01f426e847308220e3c476893d0c421814469815908a1047e076817502d6047c09041c190f2177a0abc1570c32047e012800500fa056447a81b481db07040e2805906b2071402c8025036a007410c800500fa0564018811f01da23e405a86710c4619a433083bf075a00b425883408383071401281b5003a0864002807d03820564018811f11f219ac19287a28383070430c80590c960d7c19286128383071402c80cf06b1055e02c86c1048218ca069c3510ba10096012805987c206d2012c02504a618dc34780d30d8200743388225036a1a74016823100b2179c19286a90afe11cc20888ed008e1932069c1e70cb5016601282530c6e1a3c11d861f003a19c40da821902e20754069864c804b01643458059003a197c12986270482183c11281b50432001403e81c100620c9408f88f90d0e055c2fa8685004a15fc239841111da18f4023c04711a5070602c868500b2094c31385db09ba11cc21f83ad003a197c0da820f04d609cc31e8429007a070446181f1052e07f2107c05904a6189c120860f003a0d3c32f405984a608f4314823f0c0a007431181b5044e11cc208820f0c4209cc4698887001a0162113c3ab003a188c0da8219000a01f426e85d30062047c47c815705d217aa107c253047a18cc112822700b20c941074227801a21e4107c8ed0c55016611e8253044a18a411f8605003a188c0e28219000a01f435d8059071623e2069c273055a083a02cc5d309ba11e4247847d083e11cc208802302ea041c2548227007a23b406980590c5617ac05288e310f1089e1ba836e844b094c0e286310d7e08f434441c5800a01f419f834b069a192a0dac27d038a0e541cb801d0cba21bc33d819f0c1a05c40bc817502d619f433a802b04a618940da83250cee0d7c111c9670afd06d61d785d90ff624ac23c848f0df6237c483401d838a086400e8227044a088c0da81b78896187a0dac1b1000a0d5403e401d840a086400e81b50362245a0dac01d045208b410281c5043205e40ba816b02e20fec0da827b0d06189433e832d0c7606dc0e7432d838a001403e834b0cf60cb40b08676865b086443c81b7801a06da0dac01d11aa033c10281b4803b08140e2832d003a183446a81b587c2140200ec1c5085600740da8624803b0714002807d06a210ac2258159069a086412c86310c66105c2f5801d0c520eac013845110f210e43154451801a225200ec2590bd6001403e834d0c62041c08f85d3003a18a426e847308fa0e3c20f891d11e6034e01e80d300b1112e34182590c6d10e6258891c885708ac002807d06a205640e288f50d05105e002832f00f90cb60e286730c1e0cb443682590c4d0cb60cf860e838b0714129c2190361071620b8909065a067c002807d065a0d2c21581c508720dd411a83970732094c446861706be184a21cc1d703a618c42e9835f064a18aa215c1c5051a09fc0ba8393072e05ac20b81230a51105e0cf832c86eb18c41af88f2838b0714196c27f04fb0fdc1fd83e4838b0714002807d069609fc0ba839702d609f40678235024618cc31888f302220cb21aac3510c0909f61cb839904fe0fec0ba835504fa2234002807d06960e4c1a886190c2e184c1af856e86ab0714002807d069609fc0ba839702d60e640cf812304a6223444383550c32185c30985d106be045c2844355838a067c1298887000a01f413f816b02ea048c1a58397046a18cc31888f30ff60cb61af850884a7181c11a8620838b09fc10c800500fa05d41fd81b904fa0714129834b065a08d410e86190c2e182c10980150c2221e41d7802d0c262304476432d84fe0fec0ba81b904fa0714002807d04a60d2c10c86330c621814088821f0c46084c00a8879065a18aa129c2530c6e08e43024253846a08dc30f41c584fe0fec0ba81b904fa067c129819f038a188c1a7c21910110cb647689650df5094e11b865b045e08c621c869c845f001403e81e9065e180a0cfc00506a201f206bc22d111d034e053862e80bb017401580230ba10176308801f0bb900de31888c50c09001644b8175072e0fec1cc842b000a00dc069888d064a21e413e803b01ae13fc1a7887b033e08c402e802d115e11cc43982530bc2175c11785d4854709b40e1425383b222d4228405d8d3223bc2ee81d3022e008402e42318832107c439847d115e23bc3308697045f09b410e81c2833f18cc31488f30ba6051608b81d71139035e1bf8397072a248a069c037000a10ac44b837f02ea0e5c1fd83950d4a1a4406b803b01a621bc1a9887b091a18ac13e802d115e011c23e85df083e22da069c0050d2200dc215889702ea0fec13d8663033e034c315887b0d520eac1e0837481af00dc002842b028a035c331819f84420874354887b0c55035e0a28219000a1a4406b80370856225c1bf8175072e05ac1fd839510de0d4c43d848d04a618ac13e82a3115e08bc239847d0d0e112c21e8653033e049c2ef877f03b204742fc419f8062073400c81f100da067a0a2c0050d22035c01b842b112e) (q (ReplayFast.packedGroup 6 0x11f4208838f081a0124356869f115623b448e86790c86011c3324049803a007c015803f061a11f4206800b064a0124455800707c219da003c01f007e00ac1868473071e11fc208802506be0ccc003893c8093007c015830d08e611fc0058325004a1a9419987ff0cad00fe01b800500fa00fc01b801f00921afc470867100b211cc2384059816e009401b800b064a1aa4199801d082221cc23f88f7000e193402c82088093002c1928025000a01f41a586a306660124239841108fe001c02e80d30cd1001e1d3800681a702dc00583250d46009400e841110e623dc104864700b309ac443403f8d620d2c3554037807e0f1401b403f803e0eac015831308e611fc005832500b2007c00e803e80bb11fc0058325040a016602c8025072e0e5443587ff0f8e0ccc47f4007860e001c18c405981da1952024c471003d00de067887c804b1ad401b802506be1acc00f801d000a01f41a5834d11c21ae43338615007f0f044a6403780160c943504025803a0e4c1cb85a100160fdc1fd83cf07ca0a4c443801f0d7219141d5831b10b60c2a010c0330015007e005801f00c6008443c8690804300940108694804b007c00e8175072605ac1cc88a30b3d007e00f869d0992002c02a801d07ee0e4c1fd8399004a167c29383e505260a6c13f83250b8615b444385b70d2218fc203818303ea239c2348485088e12440ef83ad0795009634a800b00420124348402186661a4a00fc693000a01f41a5869700160e4c1cb83990d320c94348869506be0ccc2e0400b803e177400f800500fa002c2f38021069a0092005c00b005a007c02c85e3003a001403e834b0bc215fc23e840d1156034a010c01f0bce17841df811c803f016400f800b03b20074010811712b61a7402c800b03b200744ad83ad113e035c01f88ee8043016400581d9003a256c34c401f80b2002c0ec801d12b61a64002807d0696016400581d9004200740cf895b003a1a5c00f8611083a109c455401f8bca1804477400b8016001403e801f0c0a0d44005811f0ba5007e00585d30c66001403e80cf003e0d2c470805d0c6d007e00585d300b218cc08b8629003e033c00e8631006e02e443f814508460e8c1ba891e80b3016434c85e3001618cc00e8327062a19240ea895a80b3035402c8156823b002c2e985dd005a04720abc00b0ba6001403e8157078a17740168025069a17841df811c804b002c2e983c50bba00b41ac833f004a0f0408e415787c2179a02cc05901a9050e1af845680bb188c3028629021e017202cc00b003a05c402c829302ae050c1d1881707820efc0ad8177021e035c0bc86690c8e090c4698015055a085a0bcc397072a23841a4890b0c7105de1cb83951201056e002807d069a091c334415780160f840ab86368287002c00e89550c5200841d6815a80b300741f081430042055c1d680590992056e1e584cb087a06ac0ea817711dd01661f08157075a008400e800500fa15fc45c84ab08f20f041df8491079a016417d815b077a079c19785ee80b30074002807d03fe01640ad82c705a20e2c2a1415b8d12238432f4059800a01f40bc817502d605c416d82e102b207e4157812100b1055e00e869d117208bc32d41438016047e00e8637102e255431440d78042075421d40d5801618942ec801d072e0e6433a895b03aa186c31d405d8756035a005c00b023e09f2005c00500fa0d2c08f801d06a2002c2ec85d10bba17840da85e28017001403e835100ba0d2c08f801d02f205d40b58171001619ec33a867d0c1a1fec05c84428017001403e8351023e05ac0ba8123069600740b8800b0c2e0434432891b0bfa1a240ad8143079e13f2005c00500fa0d4402e811f003a055c005803d03ae051430c87fd0172134a005c11f000a01f41a8805d02ae06dc184801d0c321ff432480b9062200fc06a83a507460e842118411071e002c18c834306521ab20dbc16b02ea001403e83510246055c00e83970732045c0db8607111a184c1af83cf0a3106de00e81b5817211320abc00500fa0d4400e86110d320434455842508360ea42f286fb11dd047e0d8825502d609640b8886502b60a6c14e82450556096c13f81a300ba055c32f868f0782047a0abc05d003a055c1d181b5062611e424881c10ce206dc2f386c1016e043c18841c1874600741e083cd0c16175c335810f056d06d634e83c10cc1055e02e8393023a06d434c861102ae17da0dac01d072612ac0db86030d82055e0a18910823f007434284ab0d1d047600e85dd0956179a076c8e10c9d0166481827305aa0a8200ec253003900961cb83950bae21bc2f0401d803a071402c8358803b055c08f80250432001403e815908a2007443c862a803b03b40ab8025023e0864002807d02b211440e08157004a047c10c800500fa05642288059036a007443c86630d521a443bf88d309ba17e4320847d03aa10f408e865282af047c07681c500b200940da801d0432001403e81fd02ae19a432585e102b211443bf80210d2e17f42bf847d11a610f432381d5023a19520abc15703fa088c012800500fa083c0ac8224841f083c0ab88ed023e07f411181b5003a086411384510cc2234c31f422782ae07f4111822580b21a74120861084470d7c0168222841f07f408f841108e6083c4578224841f055c1af81fd023e03b402c8393072e) (ReplayFast.packedGroup 6 0x1140f2858f0406160c0c187e9013a0ed42c4404988160bac00f40458092102c022805d01de146c0cec2870b3503be20582ca818724b413a804680930114024851b051e1672024c04505120a3429240458092011420588a705e1012602280490b3a169417984670942168c20383c50b4a0b1c1f583f30965011602480450186146c20583e500ba0f442cd80ef0b461694201813f0b2a07ec27880570dc2079c0f486e90d8e0cbc220835a827f0edc0dd83b903c609c2061c0490a36080c0ff8049018504de413804f06d5030e2ce85a30b4a060c17982c708d21fa424e83f507e60ed426d859f06fe257c19b85a1062a03c442e8360808b06c402481370186146c1f283d500ba1b4c05e805709e207ec16081cb0089030e02480c2826f102c061c1b1040616742d282c704621e3a024c2f5009206940d886d30f3e0dcc247847909ba1e42024c1a505ea0fe40d886d3017a0124101840b00ba007c1ea80570f3e138427b84df09e6030c1a687910f320eac26e83bf06be11cc3c9838d104e06fc3b240c389e61e7415b821b0efa081c27a82d509f613a409f838109f101260d282f5036202f41fc8049081607ec160805d003e072c1ea80458eca064c0fd8137033a1e7c36980c3069a1e443cc83030756011426e4137837e06f42cb40c386a60c9c061825f033d01260d281b100920b8409b878e85eb229c01542f187b6007a165c05d05950bb6420831700ba090410980c10ea10b762df8827009e0d9a167c3df003d0a2e1458568859b102c10142cb851a0a06140851c85870794205805d05860b26164828d0502143a164c5070506155a162c7330db10b0e286855505430a1c2bc42918f36209411e884083cb079415082908313102c0c442c18326102c18042b98d921bcc0f586e2856f084c43080c106ad0ad6452802e856701f41c583308557201c42a87e500e6213a154c88703f1035e32c80d685470f0c3d24153879e0d6a0a7c153029e007211fc3cf0e51034606889388423031411f41e58af6143414785548193084c06480c503ca0842150c28d05121442149c5a3124a13c2148c5590a0d09f602e81ce84ef0274131423b81820fba06dc26901b6099a0d5c1ab047509ce2dd82350b9d061e2b983390ad901be0f4806e826f04dc0c34083852e020a07ec0fd068d096e19a893884b3201442987e3109a01cc42b41b78ef606dc3de42558f521da43d387ab00e61dda129c26711660d6208dc11b1141093e13382a904d1091e146859c848b091414582890a15091628d828f0abd090e1be834d06f508fe064801c83570a3c15b81aa847708fc11d41ab851e06ac291423f8ac60b2415a8566847714dc2988532846b101417a41ab856a06aa0c3c235030d011e170804705b5061e29c82cf0b0d037e06f84d6811f061c04780b2846b0b0c160853e83af08d40ec81d70ecd08d636a81d30db508c602482e0825304a4375409983b2074c36f4097812e026406c422f880a0fac26a846081f705b403c80fa845b258c19142278e321e3c0f487f282d31c940b4870f03ce1c120b4c1eb03da1dea066c8250e3e07ac3fc4049811e061c0b48947071202cc02480cc833f0e240b48871033d089639381e91001041601b810482eb0b8416e820b02e9088e4a48946841f136c26c83e90ac908363fc86bd0f3508261e083bf101d07f63fa871b03d21e420f2c2ed0039010e012804306b1077e16e82e104160aba0e2c33d05d105ee124817a83830ebc46441b78ee61ed403987b8835b0c8400c407380e60ccc20988f682e305c40d685470576153a0dac24904aa09ea0d6c2b3058e152a0d5c2b70a0905c616282d1057216ca09bc2bf05960b342a7411b826e046c11b875e82d705c40b541a99136221a06dc20b05b9033604b80da811703342454085810a022a0cfc005064505ee15782dc82f3102c02e41778f3e1df4116872c82eb0a4426841718df21b1408886c882d71be4363415b82720dea0abc117021a1d520a2c6e90e8e2092081c8a704ee007a02dc3d9020601c41064023804600f402d413782361cc202dc05b118610641d088ce823f0cec23b830c820b041400e411d815e02a400e411b846a08e43df40b986be02e41df839111d903b638581d30e39039e09d81370031011e0c3804681af10bc249872e81ab00cc13440d3868a0de2063c12f08060b441c084ad03ca12ba05fc221054501f6018807c816f02dc05ec0bd022e043c39640bd8da6044436540b7929e1b62002c0050ead01f6002893280e300144a1405d800a0e7202cc005023501260028926808f00140734043800a031a01fc00505e100de0028042805f001443a402b800a1252012c0050179008600280be803f00141ff401d800a05ea005c02f1209001e3c4826d0ee50016002800b00560c9400f8025004e0084315862d061a01c419981a8800b001c015801f004e00741d78005062611f421e81ad03d21822002c01f0056007445c81e9033e009c1d7831308f21244002807d069a1954465865a8057105c003800b003a001403e817507f617a41a685fd005617ac12c81af064a17cc43d824f0bf2180c13d85f1110e17b413688fd08ad00ae012801f00160ebc2fd83250bf224bc199847308fe1ffc2f74007806e002c192802b0d621aa400386c08057007c01f800b064a00ac00e830d08e6)))) (q (q (ReplayFast.packedGroup 6 0x8c00d852f0a5a000c11f83730a06128c1688437009a140c1688403000a00e406e80eb036601141a983490486056c1f8889902de14841f4815f0a2e07e40e482850a4a07ec4408330808b0b441bf8385008e14ac02284b9076a0cea011c005079e006c297852d047e0dcc281848f05a211e4011804d81a60c7429588dd0a4e0ed425c40238a5e140c168852d0806000c002803901ba03ac0d9804d065e0c9c023835300460d240bf818107e2139c0fd85210a2e0fa40af40518656080c0ff804f8136023a00ec20303fe027404d8327111a07e200dc0050006006c00e828f050e16ec0bc85ac803b173c11f855105a205f41e78327003a054c01c837f070a0f542e683e507ce102c139401d862a0f3c06e80eb03660074197834d07da07f406883ab0dba1c1c03f81c4803b033c168817d06a60cc419f807b003a16ec20583e500ba0f441ea85ab0b920d241b08243093604ac173401d819e0b4417982e308da173421984350485006e00283cf07f2000c11f801d06ba0f5407e893706da0f94247840b08f20c7400d828f0b7a16dc2a685b9076a0b441c084b880370014027801b01d60c3443b86ea809f06cc026832f064e01240d6404d83fa25641f6404986a60cc41b18087033201c200ec005000608fc00e828f022a044414380490a9a05e42a24049850e0a3c1e7803901d606cc19380490b7a05e42d7404981d603741e7840305a201241bf834d025a03440eb824b04f2169c16985a880930b441a98331069201ec121815b07e204ac0b6816f00a6051c0fc8721085a165c15385a6808f0c9c36e825b1119007611f83cf003a154c10c803901ba03ac0d98327008e0cbc1a681fd07da0344383802709560efc3cc81e90fed011e20183530692090c0ad83f102de014c2a481f905760fa40af8540803b08fc1e7821900720374075801d0366172c0788327008e0cbc1a681fd07da03441d58707096a0ba2023c5cb06a60d24121815b07e222440b6816f00a616d42e2872103f20ed42d7859907a607ca01cc2bd002208ec3b0401d85a205f410c80dd01d606cc00e832700460cbc1a681fd07da089c068824b0e0e020410484aa8047033c168840306a60cc41a4807b1132090c0ad88810256014c0528147025210c422784a503de0ee40d383b5023d00760be83bb098210cc00e834d064e034436e401d819e0b441a98349048604ac4b581468007000c2858111022e001400e84eb0ae60f3c39480230a6a061c01c85710aea0116201814a80730e14448401d8006142c08a8573003a0f54128856d0aea0ed420183b9098611bc33f80490ad100762ba8005079e1ca429a83f9064e142c085811508060b4404e856d06460ed40268051099a0ee42b484c1032607ec00e855d02560252011c2190da21bd4075895b03661b5a001c0030a16029401c80230dd900e619380a5000a0864087803912b601140c380a7063e011c05e886502d5011e07580dd036600644b18700808b1e5c458874e807302944158023897e061a001c573000a086400186eb12b61b4c0d980390d9a0f3c394815306b21bc429a8385067e224c06385708007142c08784eb000a01140d988650072251c0b5887700061cdc44583d70e7606d40f581448007008c01e81f1118607fc1d580030581011619384eb0a16001402280b70f22027402387651272209c44681fb0136088c336848b011e116c125878e808f008c01e81f1118607fc1d582c104c21e7a022c32709d608644ad88a7013a01143eb882700a622340fe80af011a016a022c8a712a20eb40158830804302a40104005808a157c022800501de01140278005800a011c0d880450abe1e6c061840b07be2104148824105c21d440aa86c281871e6c45382f105d9001602280050186157c077c28b0a15030e022855f000a0114027c40b00ba142c1418560800b01142af8005078a011c022850b0ae6013c2b4857503060afc11783f30fd1013e175802b000b011428580450abe06c4027840b00ba06940898109008a013c20583e507aa15d41e8805d07f206c42b98561080600141dd84bb08b209bc02bc83d04561e5a002c57300ae15b40c383b503f6064c1dc83270aba130419180950256001202bc09d097d013e022850b008a157c023804509c613942b485730aea0afc0c1845308d2119c3f4849d09420fd41f983b507660edc1c382350ada15741e483c706fe028c1728315094e0d4c19f813c808f156c022c04500ae011c02780c30502146a061c28d0339013e45383d7027e011402b8047048a091c29240478362229c4a9879b0186073c0e5804f00961fe40f381e9104a1c7c0a7893503f6011a061c1b10f360f5c06183df114e007a061c3d707ca102c0ff820303ee1fe406181e71049015e0dd80ef037606c402288a70dde254c0e781cb026e0054015879b023207ec10983170a1a015c276411990821e6c2c1858f080e04620ddc045037a06ea04cc099058906f62be828d0a2506ee1eb81b1114e254c16783d707ca102c0ff820303ee030c148857c823315f428985830b1608f4120811881df0b24150850c808b01141ed804901dd04fe205801e808b03bc20581b1008a0f94161805d07a20f542be81a50197144c2c785810b22032c02b84ef03f604fc2bb41a58da61bc411582410dca2024366413f880604fa077c0450a26) (q (ReplayFast.packedGroup 6 0xb4c0a0401b8092080a00cc53b001b102449f400980aa000a003c2eb005d000619288a7005602c405688a7000202ac0328043008e0af2000c8a70062006c045801d015a0cc41a682ff098e092c130825703f6133c0d98219001a006400088b9000e156c0e987cd0fc21f943ee891d07860c3a003c95d0ab5000600c800100761f04003878907fa1eba000c00900021bf43b187710ed6233411940098f02016c3d687b102861e9a000c00900021e1a004c00911da1214208841508e6247411986fe8033006445c879b0f261c043b2879911b608ca00cc82f10161f5c41481611059003601880b10156009400d808b003a02b4198834d0496098412b81fb099e06cc10c800d00c206dc12c801903360c0c4ad83af115e01b4239847b10e6008c408883f010e1f6a011c95b007e074c01187f105461f4a006c031016202ac01280490036022c00e80ad06620d3417f824b04c2095c0fd84cf03660864006802700ba0d940308105003200fc3d5876f0f76014c3d9403f844a256c07681d303d21f2a013c0ad0092022c10c80ab003607ec01881b3099e007412b8261049602c40128331069a003417f805d06ca0184082801900da00fc022805f004e014c004c78300121eda029c8ed090a120c2088415081e11cc48e823300ed009e3b686fd0ec61dac01381a100a5017e4ad83af115e074c239847908fe0e3c248805f123a231c3e8405f8f9e22a43f5404584aa017c15583ad077e0f2c262841110e623b405f8818807f00fc12a805f1006212c0398850807f008c3c38771000300043e1402392b622bc0e984730fda1f9c23f88c6801b0fb40fe800d04121e9200ec01b01160114160401b856a02c40558025011600c40d981ff00360184243801d055200fc0158264803b07fc01880190366012415a80cf015602b402a8133027604e40c081f906620d440dc888706fe099402e8205080200740b88227004615d41078568804701240c080230b7a16c4098854c80470a3c044401d80920604011855b003a0202011c55b0046077200dc1ff00620ad4055808b015a092c00d82a88117012405880ab015a229c15940898a0614bc29080e3096d01de03680770e221c54463871280b7016c3c840878786070c0df82e480430124010408588be1612040c51300930124056807f800601a6453802e809301a4024407981e60364091407185f607fa02fc70903d21f2200fc3dd07c622f400f4047808e0daa00dc3d70035016e49d876880af027c0fc4053860a02ea028c8fb09dd011e0b68173008d013e489853c8037006c13d404d809a1c8c0f681e70e190136381877903d61e82025c151029a00da024c947031a02cc04b8120808f01e4080404585360ad201dc7c51172216201cc091011203ca01ac0c10429006e0b980fa801b1e4c3ba87970eca01cc3ca400984da0ff2001c00300120e7c1014009832a000a002c0571019000e0018009000a017c10140058006003407c8009000a07fa006c0090006221410140098006063c09380f510ce0024100809d128100260c7812701ea218c0e7817303f1001619383350645000e0028003001202040dc801b0346222c02e840100a2144c0c0855b003a00d2004c039000a000c00688a70076064c205801f07aa156c004886500b500e645382030816011400f401d851e160a006c01b036600344588865034600140018047114e0274193838904c6007c200840b00a2021c04081810071006e00e8005008e020404e83270036223200ec0050006011c45382190076102c00f805d07a20f542ad8513003a04a445c80cb0da5011e10188a70056102c1f2804587aa080419a8327111a21a40fc403b881607ec16081cb07ae03fc12683e480370f541e783e508160b7409b808b03a20c8411f801b01d60d34024801880730ab40dc80350a26045c08886cf0356160a01ac55b03b6008e224846b03ea160a00ec2870b01002604c89528007000c4538005043200ac01a8039003a06cc44588b1008a003402e820b0492073420582b9017a07dc101808f014a05c442288470eaa1d4c1d5800905f1007600280390006229c01a8169003a092c023401d809a00ac133801b0096014c027801d05a6008a01cc005000600d4453802b011a0ac4026808108160bf416983e500ba0f5402d803b116200e201dc219041a026431a8253019e00ec066405b833e0c9a01dc20103f221a41b480c700fe14d201ac8a70056219401d809b040602a4057809d064e22344138053010a016c01a80da80772194453802b0432030c04c808d05620134038840b05a60c9c1f2805d01260f5406780b7014a09dc01d80c7019b1b644ad86f6818f0864063895b0d4e217a063c7af128a0972061c865043220bc4a9895b0f3502f606682b902d6055c08681eb0e7902de074890f126a08b2049c267049e085c0088017018a0474049409b88160cac02e81cf039607ec49a409588ea0dc2046c08108160b0418086810401021e040824911160f5c0da82ef00a205b40ef408183fe080c04d81f880f7102c180805d0d6e085a038c1ff040602a40fc401b84fa006c0e74045808a222a027c89b026d013616c878b009e080a023c327008a209a01cc02b00a2219401c83d5003e102c0bd838904050116177848b0039008e20582fd00ba084410b401b8816036a001c005079e) (ReplayFast.packedGroup 5 0x9601c805c8043004c3d581d903a61bd444387de802701a4013400784d2099c16988b2800b01a41608201000a020c20580690602059c1548002800b0bd40038005004a22ca002c2f5000a0d62003c06908161adc180400591620bd4002829b04ca030403d4005800e1084205801300d2065c0c4830102c6059c0108035088a0a4c0268004800f001c1604013802601a4205830102ca20240818720802701a410d400f8026003c01d401980961fba002c01900a200142be401b8006006c44380570006006c443806300ce07e40b38078806300c401d803f08a1010e000807e8033163c2c9818b073e0e6c00c80850b0a0e0c2c68405008614540be82f708ce12842368465086604bc1c082a506ee05241e2833f019e0782021c1910b1d00e6205802f80fe00041014005800a00e43c2401f8086007c11b822104721caa00fc02f003e087c021404580a6220a014c029007500e601c8004805b00b4022405380c6019c073402d84fe00e43464009905e20ec00486ef064a20d4019879b075e00b402587db062611cc20888f7106d00e611b8038809f000c025873700661cb419287490e960ebc016874f062611cc20888f70e99012e0008887059a017201bc3c1005a1a6a015c031005602b4487893100ea00da024c18f01ee0a52023c3b1038d0116421879d0456204a021c177008600bc114801e808708ac3a0403f914e012a015c8a7005500f6453807c806f229c02c4029914e00da00dc0290842006a014c17907ae00f40148174807b0b6c07b801b031e228a01ac2ad006900ee000806a8043229c010401d85b20072017c03b00061874017403b807600cc39a403b8eb20ebc016875f064a1d6c3ae8333062611cc23f87ff0e7d00e610e801e8053061407080390052048a01cc03901c2061401d40398072038416b80df053a035201cc0e1030a0f84091803d0072118a01ec0e1030a0f84091803b853205cc064813480530a7c00d402588160a5c357402384721d4a00fc01f014a206c012878d00761f5401481c10dcd007e01d87d500521b9c01e80250f1a075401188210cde206c1d788c312b611740538219020e1c5c015801f043500a640d882100761f54012878d115e11cc2088325103a23dc40f402380461b9c014881a80470c94011402980761f54012878d0e8a237c08788228047207440d80250f1a1d14014803b0faa0ebc189847d087a00fc40a804303aa008c373404380520ebc1898473087e125c4ad81f100e2035a01fc1d3123100ee337802f00121b9c443800105de080a010c021009d00ae0aa80210881009601280278066000a012c66f005d008e000801e803b))) (q (q (ReplayFast.packedGroup 3 0x1a40918125031e147a003c2f500d2001c00580130012256c0e980190022041c08880170e720c940d482bc8023004c005800912b6001c0e98019115e11e4247837106ba0042004c00b000e00cc4ab87bf0e621ef40888023016a02541ae82bc800f00cc0058797002a07c44578473087e00bc027883d0012012c19287d91066011c13580b91072001c43080371019004e10c81af02350046017800505fa0af40088013002d00860218292802f010c444401580860802000c001000a080a009c017002a01e2005c80100d220ac012802100261eac03f804b00020c943ef8201109207c40fc80a100360104037800b0e4d) (ReplayFast.packedGroup 2 0xbc002889900d2000c16c815d06610016002802e800f01a4001800b001a01a41928015005e028c0108007000a006c018400b83620bd400580690436007c008802d02b20b7c17082af05fa05bc022803d00050046034800b05ea06c400f821b117600ac001400b804a084c06080c500d2002400b80028013)) (q (ReplayFast.packedGroup 1 0x1fc01780030012001407580dd00020bf4007801d005100260178003002e0bd415e400380d2039400a800300920024443806700ae03ca002c007070a) (ReplayFast.packedGroup 0 0x403482f507aa00e41f24001800e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13962 : (runProg 6 (evenMask 217) (s13962,get4 s13962 0) p13962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  intro h48 h84 h86 h88 h104 h106 h108 h116 h118 h126
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u116 (R u113 Z2568 113) 116) 118)
  have u52 := (R u116 Z2647 116)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u116 (R u88 Z2898 88) 116) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u117 := (R (R (R u118 (R (R Z2801 u86 86) u114 114) 118) u120 120) u126 126)
  have u102 := (R (R (R u118 (R (R Z2805 u86 86) u114 114) 118) u120 120) u126 126)
  have u38 := (R u102 Z1924 102)
  have u115 := (R u117 (R u113 Z2530 113) 117)
  have u121 := (R u117 (R u113 Z2534 113) 117)
  have u97 := (R u117 (R u113 Z2535 113) 117)
  have u81 := (R u117 (R u113 Z2536 113) 117)
  have u124 := (R (R u116 (R (R (R Z2695 u84 84) u114 114) u115 115) 116) u120 120)
  have u100 := (R (R u116 (R (R (R Z2696 u84 84) u114 114) u115 115) 116) u120 120)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u118 (R u117 (R u113 Z2727 113) 117) 118)
  have u125 := (R u118 (R u117 (R u113 Z2731 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2732 113) 117) 118)
  have u85 := (R u118 (R u117 (R u113 Z2733 113) 117) 118)
  have u60 := (R u124 Z3071 124)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s13962 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z7446 u85 85) u98 98) u104 104),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),Z3264,Z6088⟩,⟨Z264,Z1396,Z3644,Z6480⟩,⟨(R u79 Z556 79),Z1655,Z4910,Z6905⟩,⟨(R u15 Z761 15),Z2358,(R (R Z5348 u48 48) u86 86),(R Z7217 u98 98)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7617 u104 104),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1292,Z3380,Z6172⟩,⟨(R u79 Z343 79),(R Z1441 u84 84),Z3726,(R Z6576 u104 104)⟩,⟨(R Z613 u108 108),(R u100 Z1800 100),(R Z4998 u48 48),Z6981⟩,⟨(R u49 (R u1 Z831 1) 49),(R u49 Z2509 49),(R Z5573 u48 48),(R Z7241 u104 104)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7681 u108 108),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1308,Z3500,Z6260⟩,⟨(R u65 Z440 65),Z1512,Z3831,(R Z6688 u108 108)⟩,⟨Z669,(R Z2107 u42 42),(R Z5098 u48 48),Z7095⟩,⟨Z938,(R u49 Z2921 49),(R Z5824 u48 48),(R Z7278 u108 108)⟩⟩,⟨⟨(R u100 Z174 100),Z1333,Z3591,(R Z6412 u98 98)⟩,⟨(R u106 Z498 106),(R (R Z1552 u86 86) u126 126),(R Z4035 u48 48),(R Z6781 u85 85)⟩,⟨(R u15 Z741 15),Z2215,(R (R Z5243 u48 48) u84 84),(R Z7166 u108 108)⟩,⟨Z1025,(R u124 (R u116 Z3112 116) 124),Z6008,(R Z7356 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z7567,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1259,(R u127 (R u124 Z3296 124) 127),(R Z6112 u85 85)⟩,⟨(R u102 Z282 102),Z1405,Z3651,Z6512⟩,⟨Z574,(R u49 (R u1 Z1679 1) 49),(R Z4931 u84 84),(R Z6922 u98 98)⟩,⟨(R u79 Z787 79),(R u106 Z2387 106),(R (R Z5393 u48 48) u86 86),(R Z7222 u108 108)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7643 u98 98),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1296,Z3420,(R Z6196 u98 98)⟩,⟨(R u88 Z382 88),Z1479,Z3735,Z6600⟩,⟨(R Z617 u108 108),Z1886,(R Z5043 u48 48),(R (R Z6996 u98 98) u108 108)⟩,⟨Z887,(R (R u49 Z2524 49) u53 53),(R Z5604 u48 48),(R (R Z7249 u98 98) u101 101)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7734 u98 98) u104 104),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1319,Z3512,(R Z6276 u108 108)⟩,⟨(R u65 Z449 65),Z1516,Z3848,(R Z6726 u108 108)⟩,⟨Z694,(R (R Z2135 u97 97) u121 121),(R Z5134 u48 48),(R Z7108 u98 98)⟩,⟨Z960,Z2983,(R (R Z5857 u48 48) u120 120),(R (R Z7297 u85 85) u98 98)⟩⟩,⟨⟨(R u100 Z185 100),Z1340,Z3616,Z6428⟩,⟨(R u106 Z504 106),(R u63 (R u15 Z1573 15) 63),(R Z4764 u48 48),Z6818⟩,⟨(R u79 Z745 79),(R Z2238 u108 108),(R (R Z5264 u48 48) u84 84),(R Z7178 u98 98)⟩,⟨Z1082,(R u63 Z3128 63),Z6032,(R Z7365 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7573 u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1283 u81 81) u121 121),Z3318,(R Z6132 u98 98)⟩,⟨(R u102 Z291 102),Z1423,Z3691,(R Z6536 u98 98)⟩,⟨Z581,(R (R Z1736 u36 36) u42 42),(R Z4941 u86 86),Z6962⟩,⟨(R u79 Z791 79),(R u63 (R u15 Z2421 15) 63),(R (R (R Z5414 u48 48) u86 86) u126 126),(R Z7228 u98 98)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7651 u98 98),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1300,Z3455,Z6212⟩,⟨(R u88 Z396 88),Z1500,Z3765,(R Z6628 u101 101)⟩,⟨(R u79 Z645 79),(R (R u102 (R (R Z1972 u98 98) u101 101) 102) u104 104),(R Z5061 u84 84),(R Z7046 u104 104)⟩,⟨(R (R (R (R Z912 u81 81) u84 84) u86 86) u114 114),(R u49 Z2610 49),(R Z5659 u48 48),(R Z7256 u98 98)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7742 u98 98) u101 101),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1323,Z3536,(R (R Z6312 u85 85) u98 98)⟩,⟨Z462,Z1520,Z3866,(R Z6741 u104 104)⟩,⟨Z709,(R u106 Z2181 106),(R (R Z5187 u48 48) u120 120),(R Z7113 u108 108)⟩,⟨(R (R Z969 u81 81) u115 115),Z3018,Z5960,(R Z7324 u101 101)⟩⟩,⟨⟨(R u1 Z201 1),Z1366,Z3620,Z6448⟩,⟨(R u15 Z519 15),(R u127 (R u79 Z1599 79) 127),(R Z4822 u48 48),Z6828⟩,⟨(R u79 Z750 79),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R Z5303 u48 48) u84 84),Z7182⟩,⟨Z1129,(R u63 Z3234 63),Z6052,(R Z7391 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z7588 u98 98),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1288,Z3351,(R Z6152 u108 108)⟩,⟨(R u79 Z331 79),(R u124 Z1430 124),Z3706,(R (R Z6552 u98 98) u108 108)⟩,⟨Z588,(R Z1788 u36 36),Z4973,Z6971⟩,⟨Z810,(R u127 (R u79 Z2447 79) 127),(R (R Z5505 u48 48) u126 126),Z7232⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7667 u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1304,Z3488,Z6244⟩,⟨(R u1 Z415 1),Z1508,Z3827,(R Z6652 u104 104)⟩,⟨(R u79 Z657 79),Z2040,(R Z5077 u86 86),(R Z7061 u104 104)⟩,⟨Z917,(R (R (R Z2881 u24 24) u52 52) u54 54),(R Z5743 u48 48),(R (R Z7267 u101 101) u108 108)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z7762 u98 98) u108 108),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1328,Z3575,(R Z6336 u85 85)⟩,⟨(R u106 Z489 106),Z1538,Z3878,(R Z6759 u108 108)⟩,⟨Z716,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R Z5197 u84 84) u86 86),(R Z7136 u98 98)⟩,⟨Z984,(R u127 Z3063 127),Z5984,(R Z7336 u104 104)⟩⟩,⟨⟨(R (R Z244 u85 85) u101 101),Z1389,Z3637,(R Z6464 u101 101)⟩,⟨(R u79 Z545 79),(R Z1631 u24 24),(R Z4894 u48 48),Z6889⟩,⟨(R u79 Z755 79),(R (R Z2342 u101 101) u125 125),(R Z5327 u86 86),(R (R Z7195 u85 85) u104 104)⟩,⟨(R (R Z1181 u85 85) u119 119),(R u127 Z3252 127),Z6068,(R (R Z7429 u85 85) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7447 u85 85) u98 98),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R u63 Z3266 63),Z6100⟩,⟨(R Z270 u38 38),Z1397,Z3645,Z6492⟩,⟨(R u79 Z557 79),(R u49 (R u1 Z1669 1) 49),(R Z4917 u48 48),(R Z6910 u104 104)⟩,⟨(R u15 Z764 15),(R u102 Z2376 102),(R (R Z5369 u48 48) u86 86),Z7218⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7626 u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1293,Z3412,Z6184⟩,⟨(R u79 Z346 79),Z1447,Z3727,Z6580⟩,⟨(R Z614 u108 108),(R (R Z1817 u97 97) u115 115),(R Z5001 u126 126),(R Z6985 u104 104)⟩,⟨Z864,(R u49 Z2511 49),(R (R Z5581 u48 48) u120 120),(R Z7243 u108 108)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7684,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1315,Z3505,(R Z6264 u101 101)⟩,⟨(R u65 Z441 65),Z1513,Z3832,Z6700⟩,⟨Z688,(R Z2108 u42 42),Z5104,Z7096⟩,⟨Z940,(R u49 Z2932 49),(R (R Z5832 u48 48) u120 120),Z7282⟩⟩,⟨⟨(R u100 Z176 100),Z1334,Z3595,Z6416⟩,⟨(R u106 Z500 106),(R u63 (R u15 Z1563 15) 63),(R (R Z4237 u48 48) u84 84),(R (R Z6788 u85 85) u108 108)⟩,⟨(R u79 Z742 79),Z2230,(R Z5247 u84 84),Z7175⟩,⟨(R Z1046 u53 53),(R u124 (R u116 Z3115 116) 124),(R Z6012 u108 108),(R (R Z7357 u98 98) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7568 u98 98),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1262,(R u127 (R u124 Z3297 124) 127),Z6120⟩,⟨Z284,Z1406,Z3661,(R Z6516 u108 108)⟩,⟨Z575,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z4933 u48 48) u84 84),(R Z6925 u104 104)⟩,⟨(R u79 Z788 79),(R u106 (R u102 Z2392 102) 106),(R (R Z5404 u48 48) u86 86),Z7223⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7645 u98 98) u104 104),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1297,Z3437,Z6200⟩,⟨(R u88 Z385 88),(R Z1496 u125 125),Z3739,(R Z6608 u101 101)⟩,⟨Z618,(R (R Z1894 u38 38) u53 53),(R Z5047 u48 48),Z7040⟩,⟨Z888,(R u49 Z2549 49),(R Z5640 u120 120),(R (R Z7250 u98 98) u104 104)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7735 u98 98),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1320,Z3517,Z6280⟩,⟨(R u65 Z450 65),Z1517,Z3849,Z6731⟩,⟨Z695,(R u106 Z2168 106),(R Z5137 u126 126),Z7109⟩,⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R (R Z2989 u42 42) u60 60),(R (R Z5859 u48 48) u126 126),(R (R Z7300 u85 85) u104 104)⟩⟩,⟨⟨(R Z188 u84 84),Z1341,Z3617,(R Z6432 u108 108)⟩,⟨(R u106 Z505 106),(R u127 (R u79 Z1589 79) 127),(R (R Z4780 u48 48) u84 84),(R Z6819 u98 98)⟩,⟨(R u79 Z746 79),(R Z2240 u108 108),(R (R Z5267 u84 84) u126 126),Z7179⟩,⟨Z1084,(R Z3199 u54 54),Z6036,Z7369⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7574,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1285 u81 81) u121 121),Z3320,Z6136⟩,⟨(R Z294 u86 86),(R u124 Z1424 124),Z3697,(R (R Z6540 u98 98) u101 101)⟩,⟨Z583,(R (R Z1737 u38 38) u42 42),(R (R Z4948 u48 48) u86 86),(R Z6963 u101 101)⟩,⟨(R u79 Z792 79),(R u127 (R u79 Z2437 79) 127),(R (R (R Z5416 u86 86) u120 120) u126 126),Z7229⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7653 u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1301,Z3456,(R Z6216 u108 108)⟩,⟨(R Z401 u104 104),Z1502,Z3773,(R Z6632 u104 104)⟩,⟨(R u79 Z646 79),Z1978,(R Z5062 u84 84),(R Z7048 u108 108)⟩,⟨(R (R (R (R Z913 u81 81) u84 84) u86 86) u114 114),(R u63 Z2811 63),(R Z5662 u126 126),(R Z7258 u104 104)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7743 u98 98) u101 101) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1324,Z3540,(R Z6316 u85 85)⟩,⟨(R Z481 u42 42),Z1527,Z3868,Z6752⟩,⟨Z711,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R Z5189 u48 48) u126 126),Z7117⟩,⟨Z972,(R u63 Z3037 63),Z5964,(R Z7327 u108 108)⟩⟩,⟨⟨(R u1 Z213 1),Z1369,Z3632,Z6452⟩,⟨(R u79 Z539 79),(R Z1628 u24 24),(R Z4834 u48 48),(R Z6834 u108 108)⟩,⟨(R u79 Z751 79),(R (R (R (R Z2268 u36 36) u42 42) u48 48) u60 60),(R (R (R Z5307 u48 48) u84 84) u120 120),(R Z7183 u108 108)⟩,⟨(R Z1151 u24 24),(R u63 Z3238 63),Z6056,(R Z7423 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7596 u98 98),Z35,Z35⟩,Z1289,Z3352,Z6156⟩,⟨(R u79 Z334 79),(R u124 Z1433 124),Z3718,(R Z6556 u98 98)⟩,⟨Z593,(R Z1789 u36 36),(R Z4975 u48 48),(R Z6972 u98 98)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z2501 u104 104) u108 108),(R Z5517 u48 48),(R Z7233 u108 108)⟩⟩,⟨⟨⟨Z88,(R (R Z7668 u104 104) u108 108),Z88,Z88⟩,Z1305,Z3489,Z6248⟩,⟨(R u1 Z426 1),Z1509,Z3828,(R Z6656 u108 108)⟩,⟨(R u79 Z658 79),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R Z5084 u48 48) u86 86),(R Z7070 u85 85)⟩,⟨Z922,(R (R (R Z2882 u24 24) u52 52) u54 54),(R (R Z5747 u48 48) u120 120),(R Z7272 u104 104)⟩⟩,⟨⟨(R Z164 u36 36),Z1329,Z3577,(R Z6348 u85 85)⟩,⟨(R u106 Z492 106),(R (R Z1548 u86 86) u126 126),Z3879,Z6768⟩,⟨Z718,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R (R Z5204 u48 48) u84 84) u86 86),Z7144⟩,⟨(R (R Z992 u24 24) u52 52),(R u124 (R u116 Z3099 116) 124),Z5988,(R Z7338 u108 108)⟩⟩,⟨⟨Z247,Z1390,Z3639,Z6472⟩,⟨(R u79 Z550 79),(R u88 Z1643 88),(R (R Z4900 u48 48) u126 126),(R Z6896 u108 108)⟩,⟨(R u79 Z757 79),(R (R Z2345 u101 101) u125 125),(R Z5329 u86 86),(R (R Z7197 u85 85) u108 108)⟩,⟨(R u88 Z1216 88),(R u127 Z3258 127),(R Z6072 u101 101),(R Z7433 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z7448 u85 85) u98 98) u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1235,(R u63 Z3268 63),Z6104⟩,⟨Z275,Z1399,Z3647,(R Z6496 u98 98)⟩,⟨Z562,(R u49 (R u1 Z1675 1) 49),(R Z4920 u126 126),(R Z6912 u108 108)⟩,⟨(R u79 Z785 79),(R u106 (R u102 Z2379 102) 106),(R (R Z5370 u86 86) u120 120),(R Z7220 u104 104)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7638 u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1294,Z3413,Z6188⟩,⟨Z353,Z1470,Z3729,(R Z6584 u108 108)⟩,⟨(R Z615 u108 108),(R u116 (R u100 Z1854 100) 116),(R Z5008 u48 48),(R Z6987 u108 108)⟩,⟨Z875,(R u49 Z2513 49),(R (R Z5583 u48 48) u126 126),Z7247⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7692 u98 98) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1316,Z3506,(R Z6268 u104 104)⟩,⟨(R u65 Z446 65),Z1514,Z3842,Z6713⟩,⟨Z689,(R u106 Z2110 106),(R Z5123 u48 48),Z7106⟩,⟨Z941,Z2965,(R (R Z5834 u48 48) u126 126),(R Z7286 u108 108)⟩⟩,⟨⟨(R u100 Z180 100),Z1336,Z3613,(R Z6420 u101 101)⟩,⟨(R u106 Z501 106),(R u63 (R u15 Z1569 15) 63),(R (R Z4239 u48 48) u84 84),Z6806⟩,⟨(R u79 Z743 79),(R Z2236 u108 108),(R Z5253 u84 84),Z7176⟩,⟨(R Z1049 u53 53),(R u124 (R Z3120 u108 108) 124),Z6016,(R Z7361 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7571 u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1264,(R u127 Z3300 127),Z6124⟩,⟨(R u102 Z286 102),Z1408,Z3663,Z6520⟩,⟨Z579,(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z4938 u86 86),(R (R Z6939 u85 85) u104 104)⟩,⟨(R u79 Z789 79),(R u63 (R u15 Z2417 15) 63),(R (R Z5409 u86 86) u120 120),Z7226⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7646 u98 98),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1298,Z3451,(R Z6204 u101 101)⟩,⟨(R u88 Z391 88),(R (R Z1497 u85 85) u125 125),Z3756,(R (R Z6612 u101 101) u108 108)⟩,⟨(R u15 Z621 15),(R (R Z1896 u38 38) u53 53),(R (R Z5051 u48 48) u120 120),Z7041⟩,⟨Z889,(R u49 Z2550 49),(R (R Z5647 u48 48) u120 120),(R Z7251 u98 98)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7736 u98 98) u108 108),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1321,Z3519,Z6292⟩,⟨(R u65 Z452 65),Z1518,Z3854,Z6736⟩,⟨Z703,(R u106 Z2169 106),(R Z5144 u48 48),(R Z7110 u101 101)⟩,⟨(R (R (R Z966 u81 81) u84 84) u115 115),(R (R Z2991 u42 42) u60 60),(R (R Z5863 u48 48) u120 120),(R Z7322 u98 98)⟩⟩,⟨⟨Z194,Z1343,Z3618,Z6436⟩,⟨Z506,(R u127 (R u79 Z1595 79) 127),(R Z4785 u86 86),(R Z6822 u104 104)⟩,⟨(R u79 Z747 79),(R (R (R (R Z2263 u36 36) u42 42) u48 48) u60 60),(R (R Z5288 u48 48) u84 84),(R Z7180 u101 101)⟩,⟨Z1093,Z3200,Z6040,(R Z7371 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7577,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1286 u81 81) u121 121),Z3324,(R Z6144 u104 104)⟩,⟨(R u15 Z320 15),Z1426,Z3703,(R (R Z6544 u98 98) u104 104)⟩,⟨Z584,Z1765,(R (R Z4949 u86 86) u120 120),(R Z6964 u104 104)⟩,⟨(R u79 Z793 79),(R u127 (R u79 Z2443 79) 127),(R Z5427 u48 48),(R Z7230 u101 101)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7655 u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1302,Z3458,Z6220⟩,⟨Z406,Z1503,Z3823,(R (R Z6636 u104 104) u108 108)⟩,⟨(R u79 Z647 79),(R (R (R Z2027 u101 101) u104 104) u119 119),(R (R Z5069 u48 48) u84 84),Z7052⟩,⟨(R (R (R Z914 u81 81) u84 84) u114 114),(R u63 Z2814 63),(R (R Z5704 u48 48) u126 126),(R Z7260 u108 108)⟩⟩,⟨⟨⟨Z141,(R (R Z7747 u98 98) u101 101),Z141,Z141⟩,Z1325,Z3553,(R Z6328 u85 85)⟩,⟨(R Z483 u42 42),Z1529,Z3874,Z6753⟩,⟨Z714,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R Z5194 u84 84) u86 86),(R Z7123 u108 108)⟩,⟨Z973,(R u127 (R u124 Z3050 124) 127),Z5968,Z7331⟩⟩,⟨⟨(R u65 Z221 65),Z1381,Z3633,(R Z6456 u98 98)⟩,⟨(R u79 Z543 79),Z1629,(R Z4845 u48 48),(R (R Z6841 u98 98) u104 104)⟩,⟨(R u79 Z753 79),Z2300,(R (R (R Z5309 u48 48) u84 84) u126 126),(R Z7190 u85 85)⟩,⟨(R Z1153 u24 24),(R u63 Z3241 63),Z6060,(R (R Z7424 u85 85) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7604,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1290,Z3355,Z6166⟩,⟨(R u79 Z335 79),(R u124 Z1436 124),Z3719,(R Z6568 u98 98)⟩,⟨Z602,(R u100 Z1796 100),(R Z4987 u48 48),(R Z6975 u104 104)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z2502 u104 104) u108 108),(R Z5538 u48 48),Z7234⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7672 u104 104),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1306,Z3496,Z6252⟩,⟨(R u65 Z434 65),Z1510,Z3829,Z6660⟩,⟨(R u79 Z659 79),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R Z5085 u86 86) u120 120),(R (R Z7077 u85 85) u108 108)⟩,⟨Z924,(R (R (R Z2885 u24 24) u52 52) u54 54),(R (R Z5749 u48 48) u126 126),(R (R Z7273 u104 104) u108 108)⟩⟩,⟨⟨(R Z165 u36 36),Z1331,Z3579,Z6404⟩,⟨(R u106 Z495 106),(R (R Z1550 u86 86) u126 126),Z3881,(R Z6772 u104 104)⟩,⟨Z719,Z2189,(R (R Z5218 u48 48) u84 84),(R Z7151 u101 101)⟩,⟨(R (R Z995 u24 24) u52 52),(R u124 (R u116 Z3106 116) 124),(R Z5992 u98 98),(R Z7353 u98 98)⟩⟩,⟨⟨Z255,Z1392,Z3641,(R Z6474 u108 108)⟩,⟨(R u79 Z551 79),(R u88 Z1646 88),Z4907,Z6901⟩,⟨(R u15 Z759 15),(R (R Z2347 u101 101) u125 125),(R (R Z5336 u48 48) u86 86),Z7215⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u127 Z3259 127),Z6080,(R (R Z7437 u85 85) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7452 u85 85) u98 98),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1236,(R u63 Z3273 63),Z6108⟩,⟨(R u102 Z277 102),Z1402,Z3649,Z6500⟩,⟨Z565,(R u49 (R u1 Z1678 1) 49),(R (R Z4921 u84 84) u86 86),Z6920⟩,⟨(R u79 Z786 79),(R u106 (R u102 Z2385 102) 106),(R (R Z5372 u86 86) u126 126),Z7221⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7642,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1295,Z3417,Z6192⟩,⟨Z366,Z1471,Z3730,Z6588⟩,⟨(R Z616 u108 108),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R Z5032 u48 48),(R (R Z6994 u98 98) u104 104)⟩,⟨Z876,(R u49 Z2515 49),(R Z5594 u48 48),(R Z7248 u98 98)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7726 u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1317,Z3510,Z6272⟩,⟨(R u65 Z447 65),Z1515,Z3847,Z6719⟩,⟨Z692,(R u106 Z2113 106),Z5127,Z7107⟩,⟨Z943,Z2972,(R Z5853 u48 48),Z7289⟩⟩,⟨⟨(R u100 Z182 100),Z1338,Z3615,(R Z6424 u104 104)⟩,⟨(R u106 Z503 106),(R u63 (R u15 Z1572 15) 63),(R Z4747 u48 48),Z6817⟩,⟨(R u79 Z744 79),(R Z2237 u108 108),(R (R Z5257 u84 84) u126 126),Z7177⟩,⟨Z1081,(R u63 Z3127 63),Z6028,Z7364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7572,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1282 u81 81),Z3317,Z6128⟩,⟨(R u102 Z288 102),Z1411,Z3665,Z6532⟩,⟨Z580,(R (R Z1735 u36 36) u38 38),(R Z4939 u86 86),(R (R Z6941 u85 85) u108 108)⟩,⟨(R u79 Z790 79),(R u63 (R u15 Z2420 15) 63),(R (R (R Z5412 u48 48) u86 86) u120 120),Z7227⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7647 u98 98) u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1299,Z3452,(R Z6208 u104 104)⟩,⟨(R u88 Z393 88),(R (R Z1499 u85 85) u125 125),Z3763,(R Z6616 u101 101)⟩,⟨(R u15 Z622 15),(R u118 (R u102 Z1970 102) 118),(R (R Z5053 u48 48) u126 126),Z7042⟩,⟨(R (R (R Z911 u81 81) u84 84) u86 86),(R u49 Z2551 49),(R (R Z5649 u48 48) u126 126),(R (R Z7252 u98 98) u108 108)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7740 u98 98),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1322,Z3531,(R Z6300 u85 85)⟩,⟨Z459,Z1519,Z3861,Z6737⟩,⟨Z705,(R u106 Z2172 106),(R Z5147 u126 126),(R Z7111 u104 104)⟩,⟨(R (R (R Z967 u81 81) u84 84) u115 115),(R u124 (R u106 Z3007 106) 124),(R (R (R Z5870 u48 48) u120 120) u126 126),Z7323⟩⟩,⟨⟨(R u1 Z200 1),Z1364,Z3619,Z6446⟩,⟨(R u15 Z518 15),(R u127 (R u79 Z1598 79) 127),(R (R Z4795 u48 48) u86 86),(R Z6824 u108 108)⟩,⟨(R u79 Z748 79),(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R Z5299 u48 48) u84 84),(R Z7181 u104 104)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z3201 u54 54),(R Z6044 u85 85),(R (R Z7378 u104 104) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7587,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1287 u81 81) u121 121),Z3328,Z6148⟩,⟨(R u79 Z328 79),(R u124 Z1427 124),Z3704,(R Z6548 u98 98)⟩,⟨Z585,Z1783,(R Z4962 u48 48),Z6970⟩,⟨(R u79 Z794 79),(R u127 (R u79 Z2446 79) 127),(R Z5439 u48 48),(R Z7231 u104 104)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7662 u101 101) u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1303,Z3465,Z6232⟩,⟨(R u1 Z414 1),Z1504,Z3826,(R Z6640 u104 104)⟩,⟨(R u79 Z656 79),(R (R Z2028 u104 104) u119 119),(R (R Z5072 u84 84) u126 126),Z7056⟩,⟨(R (R (R Z915 u81 81) u86 86) u114 114),(R u63 Z2815 63),(R Z5728 u48 48),Z7264⟩⟩,⟨⟨⟨Z158,(R (R (R Z7749 u98 98) u104 104) u108 108),Z158,Z158⟩,Z1326,Z3560,(R (R Z6332 u85 85) u108 108)⟩,⟨(R Z484 u42 42),Z1532,Z3875,(R Z6757 u104 104)⟩,⟨Z715,(R (R u106 Z2185 106) u108 108),(R (R Z5195 u84 84) u86 86),Z7127⟩,⟨Z978,(R u127 (R u124 Z3051 124) 127),Z5980,(R Z7333 u98 98)⟩⟩,⟨⟨(R u65 Z225 65),Z1382,Z3635,Z6460⟩,⟨(R u79 Z544 79),(R Z1630 u24 24),(R Z4890 u48 48),(R (R Z6843 u98 98) u108 108)⟩,⟨(R u79 Z754 79),Z2318,(R (R Z5323 u48 48) u86 86),(R (R Z7192 u85 85) u98 98)⟩,⟨(R u88 Z1161 88),(R u127 Z3251 127),(R Z6064 u98 98),(R Z7428 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7611 u101 101),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1291,Z3359,Z6168⟩,⟨(R u79 Z340 79),(R u124 Z1439 124),Z3725,(R Z6572 u101 101)⟩,⟨Z605,(R u100 Z1798 100),Z4991,(R Z6977 u108 108)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z2505 u104 104) u108 108),(R Z5562 u48 48),Z7237⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7673 u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1307,Z3498,(R Z6256 u98 98)⟩,⟨(R u65 Z437 65),Z1511,Z3830,Z6672⟩,⟨(R u79 Z660 79),Z2083,(R (R Z5087 u86 86) u126 126),(R Z7081 u85 85)⟩,⟨Z926,(R u49 Z2920 49),Z5823,(R Z7277 u104 104)⟩⟩,⟨⟨Z172,Z1332,Z3589,Z6408⟩,⟨Z497,(R (R Z1551 u86 86) u126 126),(R Z4033 u48 48),(R Z6774 u108 108)⟩,⟨(R u15 Z732 15),Z2191,(R (R Z5231 u48 48) u84 84),(R Z7157 u104 104)⟩,⟨(R (R Z996 u24 24) u52 52),(R u124 (R u116 Z3108 116) 124),Z5996,(R (R Z7355 u98 98) u104 104)⟩⟩,⟨⟨Z261,Z1394,Z3642,(R Z6476 u108 108)⟩,⟨(R u79 Z555 79),(R u88 Z1647 88),Z4909,Z6904⟩,⟨(R u15 Z760 15),Z2348,(R Z5346 u86 86),Z7216⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R Z6084 u108 108),(R (R Z7439 u85 85) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13962 ok13962)
